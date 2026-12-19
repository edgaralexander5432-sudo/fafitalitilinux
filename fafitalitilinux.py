#!/usr/bin/env python3
"""FafiTalitiLinux - autoclicker para Omarchy / Hyprland (Wayland).

Uso:
  fafitalitilinux                abre la ventana
  fafitalitilinux --toggle       activa/desactiva los clicks (lo usa el atajo)
  fafitalitilinux --daemon       motor residente (se inicia solo con Hyprland)
  fafitalitilinux --apply-hotkey reescribe el atajo en Hyprland y lo verifica
  fafitalitilinux --auto-update  busca e instala actualizaciones en silencio
  fafitalitilinux --doctor       muestra un diagnóstico
  fafitalitilinux --version      muestra la versión
"""
import collections
import copy
import fcntl
import glob
import json
import os
import re
import select
import shutil
import signal
import struct
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path

APP = "FafiTalitiLinux"
VERSION = "1.6.0"
UPDATE_FILE = "fafitalitilinux.py"
HOME = Path.home()
CONFIG_DIR = HOME / ".config" / "fafitalitilinux"
CONFIG_FILE = CONFIG_DIR / "config.json"
HYPR_CONF = HOME / ".config" / "hypr" / "fafitalitilinux.conf"
BINDINGS = HOME / ".config" / "hypr" / "bindings.conf"
EXE = HOME / ".local" / "bin" / "fafitalitilinux"
LOG_FILE = HOME / ".local" / "state" / "fafitalitilinux" / "log.txt"
RUNTIME = Path(os.environ.get("XDG_RUNTIME_DIR", "/tmp"))
PIDFILE = RUNTIME / "fafitalitilinux.pid"        # pid del motor residente
STATE_FILE = RUNTIME / "fafitalitilinux.state"   # "on" / "off"
STATS_FILE = RUNTIME / "fafitalitilinux.stats"   # "clicks_totales clicks_por_segundo_reales"
TRIGGER_FILE = RUNTIME / "fafitalitilinux.trigger"  # "hora origen" del último disparo del atajo
LISTENER_FILE = RUNTIME / "fafitalitilinux.listener"  # estado del detector directo de teclado

BUTTON_CODES = {"left": "0xC0", "right": "0xC1", "middle": "0xC2"}  # solo modo compatible
BUTTON_EVDEV = {"left": 272, "right": 273, "middle": 274}
BUTTON_NAMES = [("left", "Izquierdo"), ("right", "Derecho"), ("middle", "Medio")]
MOD_ORDER = ["SUPER", "CTRL", "ALT", "SHIFT"]
MAX_CPS = 1000
PRESETS = [1, 10, 100, 300, 600, 1000]
MAX_BURST = 6  # clicks por escritura: lotes pequeños para no desbordar el buffer del compositor

MOUSE_NAMES = {272: "Clic izquierdo", 273: "Clic derecho", 274: "Clic central",
               275: "Botón lateral (atrás)", 276: "Botón lateral (adelante)"}
GDK_TO_EVDEV = {1: 272, 2: 274, 3: 273, 8: 275, 9: 276}
ESSENTIAL_KEYS = {"space", "Return", "BackSpace", "Tab", "Delete", "Escape", "Up", "Down",
                  "Left", "Right", "Home", "End", "Prior", "Next", "Insert"}

DEFAULT_HOTKEY = {"mods": ["SUPER", "ALT"], "type": "key", "keycode": None,
                  "name": "c", "code": None}
DEFAULTS = {
    "cps": 10,
    "button": "left",
    "hotkey": DEFAULT_HOTKEY,
    "repo": "",
    "auto_update": True,
    "bg_image": "",
    "bg_dim": 45,
}


# ---------------------------------------------------------------- registro
def log(msg):
    try:
        LOG_FILE.parent.mkdir(parents=True, exist_ok=True)
        if LOG_FILE.exists() and LOG_FILE.stat().st_size > 100_000:
            LOG_FILE.write_text("")
        with LOG_FILE.open("a") as f:
            f.write(f"{time.strftime('%Y-%m-%d %H:%M:%S')} {msg}\n")
    except Exception:
        pass


def read_text(path, default=""):
    try:
        return path.read_text().strip()
    except Exception:
        return default


def write_text(path, text):
    try:
        path.write_text(text)
    except Exception:
        pass


# ---------------------------------------------------------------- atajo (modelo)
def _normalize_hotkey(raw):
    hk = copy.deepcopy(DEFAULT_HOTKEY)
    if isinstance(raw, dict):
        hk.update(raw)
    hk["mods"] = [m for m in MOD_ORDER if m in (hk.get("mods") or [])]
    try:
        if hk["type"] == "mouse":
            hk["code"] = int(hk["code"])
        elif hk["type"] == "scroll":
            if hk["code"] not in ("up", "down"):
                raise ValueError
        elif hk["type"] == "key":
            hk["name"] = str(hk["name"])
            hk["keycode"] = int(hk["keycode"]) if hk.get("keycode") else None
            if not hk["name"]:
                raise ValueError
        else:
            raise ValueError
    except Exception:
        hk = copy.deepcopy(DEFAULT_HOTKEY)
    return hk


def hotkey_unsafe(hk):
    """True si el atajo, sin modificadores, bloquearía algo esencial (escribir, hacer clic, scroll)."""
    if hk["mods"]:
        return False
    if hk["type"] == "scroll":
        return True
    if hk["type"] == "mouse":
        return hk["code"] in (272, 273)
    return len(hk["name"]) == 1 or hk["name"] in ESSENTIAL_KEYS


def hotkey_base(hk):
    if hk["type"] == "mouse":
        return MOUSE_NAMES.get(hk["code"], f"Botón {hk['code']}")
    if hk["type"] == "scroll":
        return "Rueda ↑" if hk["code"] == "up" else "Rueda ↓"
    n = hk["name"]
    return n.upper() if len(n) == 1 else n


def hotkey_label(hk):
    return " + ".join(hk["mods"] + [hotkey_base(hk)])


def hotkey_text(cfg):
    return hotkey_label(cfg["hotkey"])


def hotkey_spec(hk):
    """Cómo se escribe la tecla/botón en la configuración de Hyprland."""
    if hk["type"] == "mouse":
        return f"mouse:{hk['code']}"
    if hk["type"] == "scroll":
        return "mouse_up" if hk["code"] == "up" else "mouse_down"
    if hk.get("keycode"):
        return f"code:{hk['keycode']}"
    return hk["name"]


def hotkey_conflict(cfg):
    hk = cfg["hotkey"]
    if hk["type"] == "mouse" and hk["code"] == BUTTON_EVDEV[cfg["button"]]:
        return ("El atajo es el mismo botón con el que el autoclicker hace clic: "
                "se apagaría solo. Elige otro botón de atajo o cambia el botón del mouse.")
    return None


def bind_args(cfg):
    hk = cfg["hotkey"]
    return f"{' '.join(hk['mods'])}, {hotkey_spec(hk)}, {APP}, exec, {EXE} --toggle"


# ---------------------------------------------------------------- config
def load_config():
    data = {}
    try:
        data = json.loads(CONFIG_FILE.read_text())
    except Exception:
        pass
    cfg = copy.deepcopy(DEFAULTS)
    for k in DEFAULTS:
        if k in data:
            cfg[k] = data[k]
    if "hotkey" not in data and ("key" in data or "mods" in data):  # config de versiones viejas
        cfg["hotkey"] = {"mods": data.get("mods", DEFAULT_HOTKEY["mods"]), "type": "key",
                         "keycode": None, "name": str(data.get("key", "c")), "code": None}
    cfg["hotkey"] = _normalize_hotkey(cfg["hotkey"])
    if hotkey_unsafe(cfg["hotkey"]):
        cfg["hotkey"]["mods"] = ["CTRL", "ALT"]
    try:
        cfg["cps"] = max(1, min(MAX_CPS, int(cfg["cps"])))
    except Exception:
        cfg["cps"] = DEFAULTS["cps"]
    try:
        cfg["bg_dim"] = max(0, min(90, int(cfg["bg_dim"])))
    except Exception:
        cfg["bg_dim"] = DEFAULTS["bg_dim"]
    if cfg["button"] not in BUTTON_CODES:
        cfg["button"] = "left"
    cfg["auto_update"] = bool(cfg["auto_update"])
    return cfg


def save_config(cfg):
    CONFIG_DIR.mkdir(parents=True, exist_ok=True)
    tmp = CONFIG_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(cfg, indent=2))
    tmp.replace(CONFIG_FILE)


# ---------------------------------------------------------------- utilidades
def notify(msg):
    try:
        subprocess.run(["notify-send", "-a", APP, APP, msg],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=3)
    except Exception:
        pass


def ydotool_env():
    env = dict(os.environ)
    if not env.get("YDOTOOL_SOCKET"):
        for c in (RUNTIME / ".ydotool_socket", Path("/tmp/.ydotool_socket")):
            if c.exists():
                env["YDOTOOL_SOCKET"] = str(c)
                break
    return env


# ---------------------------------------------------------------- mouse virtual (rápido)
class VirtualMouse:
    """Mouse virtual vía /dev/uinput: permite cientos de clicks por segundo."""
    UI_SET_EVBIT = 0x40045564
    UI_SET_KEYBIT = 0x40045565
    UI_SET_RELBIT = 0x40045566
    UI_DEV_SETUP = 0x405C5503
    UI_DEV_CREATE = 0x5501
    UI_DEV_DESTROY = 0x5502
    EV_SYN, EV_KEY, EV_REL = 0, 1, 2
    BTN = {"left": 0x110, "right": 0x111, "middle": 0x112}

    def __init__(self):
        self.fd = os.open("/dev/uinput", os.O_WRONLY | os.O_NONBLOCK)
        try:
            fcntl.ioctl(self.fd, self.UI_SET_EVBIT, self.EV_KEY)
            for code in self.BTN.values():
                fcntl.ioctl(self.fd, self.UI_SET_KEYBIT, code)
            fcntl.ioctl(self.fd, self.UI_SET_EVBIT, self.EV_REL)
            for rel in (0, 1, 8):  # REL_X, REL_Y, REL_WHEEL
                fcntl.ioctl(self.fd, self.UI_SET_RELBIT, rel)
            setup = struct.pack("HHHH80sI", 3, 0x1234, 0x5678, 1,
                                b"FafiTalitiLinux virtual mouse", 0)
            fcntl.ioctl(self.fd, self.UI_DEV_SETUP, setup)
            fcntl.ioctl(self.fd, self.UI_DEV_CREATE)
        except Exception:
            os.close(self.fd)
            raise
        syn = self._ev(self.EV_SYN, 0, 0)
        self._pair = {b: (self._ev(self.EV_KEY, c, 1) + syn + self._ev(self.EV_KEY, c, 0) + syn)
                      for b, c in self.BTN.items()}
        time.sleep(0.5)  # deja que el compositor detecte el dispositivo

    @staticmethod
    def _ev(etype, code, value):
        return struct.pack("llHHi", 0, 0, etype, code, value)

    def click(self, button, n=1):
        """n clicks completos (pulsar + soltar) en una sola escritura al kernel."""
        os.write(self.fd, self._pair[button] * n)

    def close(self):
        try:
            fcntl.ioctl(self.fd, self.UI_DEV_DESTROY)
        except Exception:
            pass
        try:
            os.close(self.fd)
        except Exception:
            pass


# ---------------------------------------------------------------- motor residente
def daemon_pid():
    """Pid del motor residente si está vivo, o None."""
    try:
        pid = int(PIDFILE.read_text().strip())
        os.kill(pid, 0)
        cmd = Path(f"/proc/{pid}/cmdline").read_bytes().decode(errors="ignore")
        if "--daemon" in cmd:
            return pid
    except Exception:
        pass
    return None


def clicking():
    return daemon_pid() is not None and read_text(STATE_FILE) == "on"


def spawn_daemon(start=False):
    script = str(EXE) if EXE.exists() else str(Path(__file__).resolve())
    args = [sys.executable, script, "--daemon"] + (["--start"] if start else [])
    proc = subprocess.Popen(args, start_new_session=True,
                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    write_text(PIDFILE, str(proc.pid))
    return proc.pid


def ensure_daemon():
    if daemon_pid() is None:
        spawn_daemon(False)


def restart_daemon_if_idle():
    """Tras una actualización: reinicia el motor residente con el código nuevo."""
    pid = daemon_pid()
    if pid and read_text(STATE_FILE) != "on":
        try:
            os.kill(pid, signal.SIGTERM)
            time.sleep(0.4)
            spawn_daemon(False)
        except Exception:
            pass


def daemon(start=False):
    other = None
    try:
        other = int(PIDFILE.read_text().strip())
    except Exception:
        pass
    if other and other != os.getpid():
        try:
            os.kill(other, 0)
            if "--daemon" in Path(f"/proc/{other}/cmdline").read_bytes().decode(errors="ignore"):
                return  # ya hay un motor residente corriendo
        except Exception:
            pass
    write_text(PIDFILE, str(os.getpid()))

    st = {"click": bool(start), "quit": False}
    wake = threading.Event()

    def on_start(*_):
        st["click"] = True
        write_text(STATE_FILE, "on")
        wake.set()

    def on_stop(*_):
        st["click"] = False
        write_text(STATE_FILE, "off")
        wake.set()

    def on_quit(*_):
        st["quit"] = True
        st["click"] = False
        wake.set()

    signal.signal(signal.SIGUSR1, on_start)
    signal.signal(signal.SIGUSR2, on_stop)
    signal.signal(signal.SIGTERM, on_quit)
    signal.signal(signal.SIGINT, on_quit)
    write_text(STATE_FILE, "on" if start else "off")
    write_text(STATS_FILE, "0 0")

    mouse = None
    try:
        mouse = VirtualMouse()
        log("motor: mouse virtual listo")
    except Exception as e:  # noqa: BLE001
        log(f"motor: sin acceso a /dev/uinput ({e}); modo compatible")
        notify("Modo compatible: velocidad limitada (~100 clicks/seg). "
               "Revisa los permisos de /dev/uinput.")
    env = ydotool_env()
    cfg = load_config()
    HotkeyListener(lambda: toggle("evdev")).start()

    try:
        while not st["quit"]:
            if not st["click"]:
                wake.wait(1.0)
                wake.clear()
                continue
            # ---- sesión de clicks: arranca YA, a la velocidad configurada
            cfg = load_config()
            count = 0
            t0 = time.monotonic()
            win_t0, win_n = t0, 0   # ritmo: el click k toca en win_t0 + k/cps (se corrige solo)
            last_stat_t, last_stat_n, last_cfg_t = t0, 0, t0
            log(f"clicks: inicio a {cfg['cps']}/s botón {cfg['button']}")
            while st["click"] and not st["quit"]:
                now = time.monotonic()
                cps = cfg["cps"]
                due = int((now - win_t0) * cps) + 1 - win_n
                if due > max(MAX_BURST, int(cps * 0.05)):  # muy atrasado: no soltar una ráfaga enorme
                    win_t0, win_n, due = now, 0, 1
                if due > 0:
                    n = min(due, MAX_BURST)
                    try:
                        if mouse:
                            mouse.click(cfg["button"], n)
                        else:
                            for _ in range(n):
                                subprocess.run(["ydotool", "click", BUTTON_CODES[cfg["button"]]],
                                               env=env, stdout=subprocess.DEVNULL,
                                               stderr=subprocess.DEVNULL)
                        count += n
                    except BlockingIOError:
                        pass
                    except OSError as e:
                        log(f"clicks: error de escritura ({e}); modo compatible")
                        mouse = None
                    win_n += n
                    if due > n:
                        time.sleep(0.0003)  # va atrasado: deja respirar al compositor
                wait = win_n / cps - (time.monotonic() - win_t0)
                if wait > 0:
                    time.sleep(min(wait, 0.004))
                now = time.monotonic()
                if now - last_stat_t >= 0.5:
                    write_text(STATS_FILE, f"{count} {(count - last_stat_n) / (now - last_stat_t):.1f}")
                    last_stat_t, last_stat_n = now, count
                if now - last_cfg_t >= 0.5:  # permite cambiar la velocidad en vivo
                    new = load_config()
                    if new["cps"] != cfg["cps"]:
                        win_t0, win_n = now, 0
                    cfg = new
                    last_cfg_t = now
            write_text(STATS_FILE, f"{count} 0")
            log(f"clicks: fin ({count} clicks)")
    finally:
        if mouse:
            mouse.close()
        write_text(STATE_FILE, "off")
        write_text(LISTENER_FILE, "none")
        if read_text(PIDFILE) == str(os.getpid()):
            try:
                PIDFILE.unlink()
            except Exception:
                pass


def _last_trigger():
    parts = read_text(TRIGGER_FILE).split()
    try:
        return float(parts[0]), (parts[1] if len(parts) > 1 else "")
    except Exception:
        return 0.0, ""


def toggle(source="bind"):
    """Activa o desactiva los clicks. Devuelve True si quedaron activados.

    source: "bind" (atajo de Hyprland), "evdev" (detector directo) o "gui" (botón).
    Si el atajo llega por las dos vías a la vez, solo se cuenta una."""
    now = time.time()
    last_t, last_src = _last_trigger()
    if (source != "gui" and last_src in ("bind", "evdev") and last_src != source
            and now - last_t < DEDUP_SECS):
        log(f"atajo: {source} ignorado (ya lo atendió {last_src})")
        return clicking()
    write_text(TRIGGER_FILE, f"{now} {source}")
    cps = load_config()["cps"]
    pid = daemon_pid()
    if pid is None:
        log("atajo: no había motor; iniciando con clicks")
        spawn_daemon(start=True)
        notify(f"Activado: {cps} clicks por segundo")
        return True
    if read_text(STATE_FILE) == "on":
        os.kill(pid, signal.SIGUSR2)
        notify("Desactivado")
        return False
    os.kill(pid, signal.SIGUSR1)
    notify(f"Activado: {cps} clicks por segundo")
    return True


# ---------------------------------------------------------------- detector directo de teclado
# Lee /dev/input/event* (grupo "input"), así el atajo funciona aunque Hyprland no lo registre.
EVIOCGNAME = 0x81004506  # _IOR('E', 0x06, char[256])
EVDEV_MODS = {125: "SUPER", 126: "SUPER", 29: "CTRL", 97: "CTRL",
              56: "ALT", 100: "ALT", 42: "SHIFT", 54: "SHIFT"}
DEDUP_SECS = 0.6


def _build_evdev_keys():
    t = {}
    for i, ch in enumerate("qwertyuiop"):
        t[ch] = 16 + i
    for i, ch in enumerate("asdfghjkl"):
        t[ch] = 30 + i
    for i, ch in enumerate("zxcvbnm"):
        t[ch] = 44 + i
    for i, ch in enumerate("1234567890"):
        t[ch] = 2 + i
    for i in range(1, 11):
        t[f"f{i}"] = 58 + i
    t["f11"], t["f12"] = 87, 88
    for i in range(13, 25):
        t[f"f{i}"] = 183 + (i - 13)
    t.update({"space": 57, "return": 28, "tab": 15, "backspace": 14, "escape": 1,
              "insert": 110, "delete": 111, "home": 102, "end": 107, "prior": 104,
              "next": 109, "up": 103, "down": 108, "left": 105, "right": 106})
    return t


EVDEV_KEYS = _build_evdev_keys()


def evdev_target(hk):
    """Qué evento de /dev/input corresponde al atajo: (tipo, código) o None."""
    if hk["type"] == "mouse":
        return ("mouse", hk["code"])
    if hk["type"] == "scroll":
        return ("scroll", hk["code"])
    if hk.get("keycode"):
        return ("key", int(hk["keycode"]) - 8)  # keycode de GTK/xkb = evdev + 8
    code = EVDEV_KEYS.get(str(hk["name"]).lower())
    return ("key", code) if code else None


def listener_status_text():
    s = read_text(LISTENER_FILE).split()
    if s and s[0] == "ok" and len(s) > 1:
        return f"Detector directo de teclado: activo ({s[1]} dispositivos)"
    if s and s[0] == "denied":
        return ("Detector directo: sin permiso para leer /dev/input. "
                "Cierra sesión y vuelve a entrar (grupo input).")
    return "Detector directo: inactivo"


class HotkeyListener(threading.Thread):
    def __init__(self, on_trigger):
        super().__init__(daemon=True)
        self.on_trigger = on_trigger
        self.paths = {}     # ruta -> fd (o None si se ignora)
        self.fds = {}       # fd -> ruta
        self.held = set()
        self.tgt = None
        self.mods = []
        self._cfg_t = 0.0
        self._status = None

    def _set_status(self, s):
        if s != self._status:
            self._status = s
            write_text(LISTENER_FILE, s)
            log(f"detector: {s}")

    def _refresh_cfg(self):
        now = time.monotonic()
        if now - self._cfg_t > 1.0:
            hk = load_config()["hotkey"]
            self.tgt, self.mods, self._cfg_t = evdev_target(hk), hk["mods"], now

    def _scan(self):
        denied = 0
        for path in sorted(glob.glob("/dev/input/event*")):
            if path in self.paths:
                continue
            try:
                fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK)
            except PermissionError:
                denied += 1
                continue
            except OSError:
                continue
            try:
                name = fcntl.ioctl(fd, EVIOCGNAME, b"\0" * 256).split(b"\0", 1)[0]
                name = name.decode(errors="ignore")
            except Exception:
                name = ""
            if "FafiTalitiLinux" in name or "ydotool" in name.lower():
                os.close(fd)  # nuestro propio mouse virtual: no escucharlo
                self.paths[path] = None
                continue
            self.paths[path] = fd
            self.fds[fd] = path
        if self.fds:
            self._set_status(f"ok {len(self.fds)}")
        else:
            self._set_status("denied" if denied else "none")

    def _drop(self, fd):
        path = self.fds.pop(fd, None)
        if path:
            self.paths.pop(path, None)
        self.held.clear()
        try:
            os.close(fd)
        except OSError:
            pass

    def _handle(self, etype, code, val):
        if etype == 1 and code in EVDEV_MODS:
            (self.held.add if val else self.held.discard)(code)
            return
        self._refresh_cfg()
        if not self.tgt:
            return
        kind, tcode = self.tgt
        if etype == 1 and kind in ("key", "mouse") and val == 1 and code == tcode:
            pass
        elif etype == 2 and kind == "scroll" and code == 8 and val:  # REL_WHEEL
            if (val > 0) != (tcode == "up"):
                return
        else:
            return
        if {EVDEV_MODS[c] for c in self.held} != set(self.mods):
            return
        log("detector: atajo detectado")
        threading.Thread(target=self.on_trigger, daemon=True).start()

    def run(self):
        last_scan = -10.0
        while True:
            now = time.monotonic()
            if now - last_scan > 3.0:
                try:
                    self._scan()
                except Exception as e:  # noqa: BLE001
                    log(f"detector: error al buscar dispositivos ({e})")
                last_scan = now
            if not self.fds:
                time.sleep(1.0)
                continue
            try:
                ready, _, _ = select.select(list(self.fds), [], [], 1.0)
            except (OSError, ValueError):
                for fd in list(self.fds):
                    try:
                        os.fstat(fd)
                    except OSError:
                        self._drop(fd)
                continue
            for fd in ready:
                try:
                    data = os.read(fd, 24 * 64)
                except BlockingIOError:
                    continue
                except OSError:
                    self._drop(fd)
                    continue
                for off in range(0, len(data) - 23, 24):
                    _, _, etype, code, val = struct.unpack_from("llHHi", data, off)
                    self._handle(etype, code, val)


# ---------------------------------------------------------------- atajo en Hyprland
def hyprctl(*args, timeout=5):
    r = subprocess.run(["hyprctl", *args], capture_output=True, text=True, timeout=timeout)
    return r.stdout.strip()


def verify_binding():
    """Pregunta a Hyprland si de verdad tiene registrado el atajo."""
    try:
        binds = json.loads(hyprctl("binds", "-j"))
    except FileNotFoundError:
        return False, "No encontré hyprctl (¿estás dentro de Hyprland?)."
    except Exception as e:  # noqa: BLE001
        return False, f"No pude hablar con Hyprland ({e})."
    for b in binds:
        if "fafitalitilinux" in str(b.get("arg", "")):
            return True, "Hyprland registró el atajo ✔"
    errors = ""
    try:
        lines = [ln for ln in hyprctl("configerrors").splitlines() if "fafitalitilinux" in ln]
        errors = " ".join(lines)[:220]
    except Exception:
        pass
    return False, "Hyprland no registró el atajo." + (f" Error: {errors}" if errors else "")


def apply_hotkey(reload=True):
    """Escribe el atajo, recarga Hyprland y lo verifica. Devuelve (ok, mensaje)."""
    cfg = load_config()
    HYPR_CONF.parent.mkdir(parents=True, exist_ok=True)
    HYPR_CONF.write_text(
        "# Generado por FafiTalitiLinux. No lo edites a mano.\n"
        f"exec-once = {EXE} --daemon\n"
        f"bindd = {bind_args(cfg)}\n")
    source_line = "source = ~/.config/hypr/fafitalitilinux.conf"
    BINDINGS.parent.mkdir(parents=True, exist_ok=True)
    text = BINDINGS.read_text() if BINDINGS.exists() else ""
    if "fafitalitilinux.conf" not in text:
        if text and not text.endswith("\n"):
            text += "\n"
        BINDINGS.write_text(text + source_line + "\n")
    if not reload:
        return True, ""
    try:
        hyprctl("reload")
        time.sleep(0.5)
    except Exception as e:  # noqa: BLE001
        log(f"atajo: no pude recargar Hyprland ({e})")
    ok, msg = verify_binding()
    if not ok:
        try:  # plan B: registrarlo en vivo (dura hasta que se recargue Hyprland)
            hyprctl("keyword", "bindd", bind_args(cfg))
            time.sleep(0.2)
            ok2, _ = verify_binding()
            if ok2:
                msg += (" Lo registré en vivo, pero se perderá al reiniciar: "
                        "revisa que Hyprland cargue ~/.config/hypr/bindings.conf.")
                ok = True
        except Exception:
            pass
    log(f"atajo: {hotkey_text(cfg)} -> {msg}")
    return ok, msg


# ---------------------------------------------------------------- diagnóstico
def virtual_mouse_node():
    for p in sorted(glob.glob("/sys/class/input/event*/device/name")):
        if "FafiTalitiLinux" in read_text(Path(p)):
            return "/dev/input/" + p.split("/")[4]
    return None


def debounce_status():
    """¿Existe la regla de libinput que desactiva el antirrebote para el mouse virtual?"""
    node = virtual_mouse_node()
    if not node:
        return "no pude comprobarlo (el mouse virtual no existe: ¿motor corriendo?)"
    try:
        out = subprocess.run(["libinput", "quirks", "list", node], capture_output=True,
                             text=True, timeout=5).stdout
    except FileNotFoundError:
        return "no pude comprobarlo (falta el comando libinput)"
    except Exception as e:  # noqa: BLE001
        return f"no pude comprobarlo ({e})"
    if "ModelBouncingKeys" in out:
        return "regla instalada ✔ (si es nueva, cierra sesión y vuelve a entrar)"
    return "SIN regla: ejecuta el instalador; sin ella libinput descarta clicks muy seguidos"


def doctor():
    cfg = load_config()
    print(f"{APP} {VERSION}")
    print("Atajo configurado :", hotkey_text(cfg), f"  ({bind_args(cfg)})")
    print("/dev/uinput       :", "escritura OK" if os.access("/dev/uinput", os.W_OK)
          else "SIN permiso de escritura (modo compatible, lento)")
    pid = daemon_pid()
    print("Motor residente   :", f"activo (pid {pid}), estado: {read_text(STATE_FILE) or '?'}"
          if pid else "no está corriendo")
    print("Atajo en Hyprland :", verify_binding()[1])
    print("Detector directo  :", listener_status_text())
    print("Antirrebote       :", debounce_status())
    try:
        import grp
        g = grp.getgrnam("input")
        user = os.environ.get("USER", "")
        if g.gr_gid in os.getgroups():
            print("Grupo input       : OK en esta sesión")
        elif user in g.gr_mem:
            print("Grupo input       : agregado, pero FALTA cerrar sesión y volver a entrar")
        else:
            print("Grupo input       : tu usuario NO está en el grupo (sudo usermod -aG input $USER)")
    except Exception:
        pass
    last_t, last_src = _last_trigger()
    print("Último disparo    :", f"hace {int(time.time() - last_t)} s (vía {last_src})"
          if last_t else "nunca en esta sesión")
    print("Último registro:")
    try:
        for ln in LOG_FILE.read_text().splitlines()[-10:]:
            print("  ", ln)
    except Exception:
        print("   (vacío)")


# ---------------------------------------------------------------- actualizaciones
REPO_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")


def _fetch(repo):
    """Descarga el archivo de la app desde un repositorio público de GitHub."""
    last = None
    for branch in ("main", "master"):
        url = f"https://raw.githubusercontent.com/{repo}/{branch}/{UPDATE_FILE}"
        try:
            req = urllib.request.Request(url, headers={"User-Agent": APP})
            with urllib.request.urlopen(req, timeout=10) as r:
                return r.read().decode("utf-8")
        except Exception as e:  # noqa: BLE001
            last = e
    raise last


def parse_version(src):
    m = re.search(r'^VERSION\s*=\s*"([0-9]+(?:\.[0-9]+)*)"', src, re.M)
    return m.group(1) if m else None


def _vtuple(v):
    return tuple(int(x) for x in v.split("."))


def check_update(repo):
    """Devuelve (hay_nueva, version_remota, codigo)."""
    if not REPO_RE.match(repo or ""):
        raise ValueError("Escribe el repositorio como usuario/repositorio")
    try:
        src = _fetch(repo)
    except urllib.error.HTTPError as e:
        if e.code == 404:
            raise ValueError(f"No encontré {UPDATE_FILE} en ese repositorio "
                             "(¿es público y el archivo está subido?)")
        raise
    ver = parse_version(src)
    if not ver:
        raise ValueError("El archivo del repositorio no tiene una versión válida")
    return _vtuple(ver) > _vtuple(VERSION), ver, src


def install_update(src):
    """Reemplaza esta app por la versión descargada (deja copia .bak)."""
    compile(src, UPDATE_FILE, "exec")  # falla si el código está roto
    if "def main" not in src or parse_version(src) is None:
        raise ValueError("El archivo descargado no parece válido")
    EXE.parent.mkdir(parents=True, exist_ok=True)
    tmp = EXE.with_suffix(".new")
    tmp.write_text(src)
    tmp.chmod(0o755)
    if EXE.exists():
        shutil.copy2(EXE, EXE.with_suffix(".bak"))
    tmp.replace(EXE)
    try:
        restart_daemon_if_idle()
    except Exception:
        pass


def auto_update():
    """Busca e instala actualizaciones sin abrir la ventana (temporizador del sistema)."""
    cfg = load_config()
    if not cfg.get("auto_update") or not cfg.get("repo"):
        return
    try:
        newer, ver, src = check_update(cfg["repo"])
        if newer:
            install_update(src)
            notify(f"Actualizado a la versión {ver}. Se aplica al abrir la app.")
    except Exception:
        pass


# ---------------------------------------------------------------- interfaz
CSS = """
.root {
  background-color: #12141c;
  background-image: linear-gradient(135deg, #12162a, #241638);
}
.card {
  background-color: rgba(20, 22, 32, 0.72);
  border-radius: 18px;
  padding: 18px;
  border: 1px solid rgba(255, 255, 255, 0.09);
}
.root label, .root checkbutton, .root button.fancy { color: #e8eaf2; }
.root label.dim-label { color: #aab0c6; opacity: 1.0; }
.root separator { background-color: rgba(255, 255, 255, 0.14); min-height: 1px; }
.root entry, .root spinbutton {
  background-color: rgba(255, 255, 255, 0.09);
  color: #e8eaf2;
  border: 1px solid rgba(255, 255, 255, 0.16);
  border-radius: 10px;
  box-shadow: none;
}
.root spinbutton button { background-image: none; color: #e8eaf2; box-shadow: none; }
.testzone {
  background-color: rgba(91, 141, 239, 0.12);
  border: 1px dashed rgba(143, 176, 255, 0.6);
  border-radius: 14px;
  min-height: 84px;
}
.testzone label { font-size: 18px; font-weight: 700; }
.title { font-size: 28px; font-weight: 800; }
.section { font-size: 12px; font-weight: 800; letter-spacing: 2px; opacity: 0.75; }
.bignum { font-size: 42px; font-weight: 800; color: #8fb0ff; }

button.fancy {
  background-image: none;
  background-color: rgba(255, 255, 255, 0.08);
  border: 1px solid rgba(255, 255, 255, 0.14);
  border-radius: 12px;
  padding: 8px 16px;
  box-shadow: none;
  transition: all 200ms ease;
}
button.fancy:hover {
  background-color: rgba(91, 141, 239, 0.35);
  border-color: rgba(143, 176, 255, 0.95);
  box-shadow: 0 0 16px rgba(91, 141, 239, 0.65);
}
button.fancy:active {
  background-color: rgba(91, 141, 239, 0.65);
  box-shadow: inset 0 3px 9px rgba(0, 0, 0, 0.5);
}
button.fancy:checked {
  background-color: #5b8def;
  border-color: #a9c2ff;
  color: #ffffff;
  box-shadow: 0 0 18px rgba(91, 141, 239, 0.8);
}
button.capturing {
  background-color: rgba(255, 193, 7, 0.28);
  border-color: #ffc107;
  animation: blinkborder 700ms ease-in-out infinite alternate;
}
@keyframes blinkborder {
  from { box-shadow: 0 0 4px rgba(255, 193, 7, 0.3); }
  to   { box-shadow: 0 0 20px rgba(255, 193, 7, 0.95); }
}

button.go, button.stop {
  background-image: none;
  color: #ffffff;
  font-size: 20px;
  font-weight: 800;
  letter-spacing: 3px;
  min-height: 64px;
  border-radius: 18px;
  border: none;
  transition: all 250ms ease;
}
button.go {
  background-color: #2ea043;
  box-shadow: 0 4px 20px rgba(46, 160, 67, 0.55);
}
button.go:hover {
  background-color: #3fb950;
  box-shadow: 0 6px 30px rgba(63, 185, 80, 0.9);
}
button.go:active { box-shadow: inset 0 4px 12px rgba(0, 0, 0, 0.5); }
button.stop {
  background-color: #da3633;
  box-shadow: 0 4px 20px rgba(218, 54, 51, 0.6);
  animation: pulse 900ms ease-in-out infinite alternate;
}
button.stop:hover { background-color: #f04b48; }
@keyframes pulse {
  from { box-shadow: 0 0 6px rgba(218, 54, 51, 0.35); }
  to   { box-shadow: 0 0 30px rgba(218, 54, 51, 1.0); }
}

label.dot-on { color: #ff6b6b; animation: blink 800ms ease-in-out infinite alternate; }
label.dot-off { color: rgba(255, 255, 255, 0.45); }
@keyframes blink {
  from { opacity: 1.0; }
  to   { opacity: 0.2; }
}
"""


def run_gui():
    import gi
    gi.require_version("Gtk", "4.0")
    gi.require_version("Gdk", "4.0")
    from gi.repository import Gdk, Gio, GLib, Gtk

    MODIFIER_PREFIXES = ("Shift", "Control", "Alt", "Super", "Meta", "Hyper",
                         "ISO_Level", "Caps_Lock", "Num_Lock")

    def load_css(provider, css):
        try:
            provider.load_from_string(css)
        except AttributeError:
            provider.load_from_data(css.encode())

    class Win(Gtk.ApplicationWindow):
        def __init__(self, app):
            super().__init__(application=app, title=APP)
            self.set_default_size(860, 780)
            self.cfg = load_config()
            self.hk = copy.deepcopy(self.cfg["hotkey"])  # atajo en edición
            self.capturing = False
            self.pending = None
            self.test_times = collections.deque()
            self.test_total = 0
            self.test_peak = 0

            try:
                ensure_daemon()
            except Exception as e:  # noqa: BLE001
                log(f"gui: no pude iniciar el motor ({e})")

            display = Gdk.Display.get_default()
            Gtk.Settings.get_default().set_property("gtk-application-prefer-dark-theme", True)
            base = Gtk.CssProvider()
            load_css(base, CSS)
            Gtk.StyleContext.add_provider_for_display(
                display, base, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
            self.bg_provider = Gtk.CssProvider()
            Gtk.StyleContext.add_provider_for_display(
                display, self.bg_provider, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION + 1)

            root = Gtk.Box()
            root.add_css_class("root")
            self.set_child(root)
            sw = Gtk.ScrolledWindow()
            sw.set_hexpand(True)
            sw.set_vexpand(True)
            sw.set_policy(Gtk.PolicyType.NEVER, Gtk.PolicyType.AUTOMATIC)
            root.append(sw)

            grid = Gtk.Grid(column_spacing=18, row_spacing=18, column_homogeneous=True)
            for side in ("top", "bottom", "start", "end"):
                getattr(grid, f"set_margin_{side}")(22)
            sw.set_child(grid)

            # ---------- encabezado
            head = Gtk.Box(spacing=10)
            title = Gtk.Label(label=APP, xalign=0)
            title.add_css_class("title")
            title.set_hexpand(True)
            ver = Gtk.Label(label=f"v{VERSION}")
            ver.add_css_class("dim-label")
            head.append(title)
            head.append(ver)
            grid.attach(head, 0, 0, 2, 1)

            # ---------- tarjeta izquierda: control
            left = self._card()
            left.append(self._section("Velocidad"))
            self.big = Gtk.Label(xalign=0)
            self.big.add_css_class("bignum")
            left.append(self.big)

            row = Gtk.Box(spacing=12)
            self.adj = Gtk.Adjustment(value=self.cfg["cps"], lower=1, upper=MAX_CPS,
                                      step_increment=1, page_increment=10)
            scale = Gtk.Scale(orientation=Gtk.Orientation.HORIZONTAL, adjustment=self.adj)
            scale.set_hexpand(True)
            scale.set_draw_value(False)
            spin = Gtk.SpinButton(adjustment=self.adj, climb_rate=1, digits=0)
            row.append(scale)
            row.append(spin)
            left.append(row)

            presets = Gtk.Box(spacing=8, homogeneous=True)
            for n in PRESETS:
                b = Gtk.Button(label=str(n))
                b.add_css_class("fancy")
                b.connect("clicked", lambda _b, n=n: self.adj.set_value(n))
                presets.append(b)
            left.append(presets)
            self.adj.connect("value-changed", self.on_speed)
            self._update_big()

            left.append(self._section("Botón del mouse"))
            mrow = Gtk.Box(spacing=8, homogeneous=True)
            first = None
            for key, name in BUTTON_NAMES:
                tb = Gtk.ToggleButton(label=name)
                tb.add_css_class("fancy")
                if first is None:
                    first = tb
                else:
                    tb.set_group(first)
                tb.set_active(key == self.cfg["button"])
                tb.connect("toggled", self.on_mouse_button, key)
                mrow.append(tb)
            left.append(mrow)
            grid.attach(left, 0, 1, 1, 1)

            # ---------- tarjeta derecha: atajo y fondo
            right = self._card()
            right.append(self._section("Atajo para activar / desactivar"))
            mods_row = Gtk.Box(spacing=14)
            self.mod_checks = {}
            for m in MOD_ORDER:
                cb = Gtk.CheckButton(label=m.capitalize())
                cb.set_active(m in self.cfg["hotkey"]["mods"])
                self.mod_checks[m] = cb
                mods_row.append(cb)
            right.append(mods_row)

            key_row = Gtk.Box(spacing=10)
            key_row.append(Gtk.Label(label="Botón:"))
            self.key_btn = Gtk.Button(label=self._hk_btn_label())
            self.key_btn.add_css_class("fancy")
            self.key_btn.set_hexpand(True)
            self.key_btn.connect("clicked", self.on_capture)
            key_row.append(self.key_btn)
            right.append(key_row)

            apply_btn = Gtk.Button(label="Aplicar atajo")
            apply_btn.add_css_class("fancy")
            apply_btn.connect("clicked", self.on_apply_hotkey)
            right.append(apply_btn)
            self.hotkey_lbl = Gtk.Label(xalign=0)
            self.hotkey_lbl.set_wrap(True)
            self.hotkey_lbl.add_css_class("dim-label")
            right.append(self.hotkey_lbl)
            self.hk_msg = Gtk.Label(xalign=0)
            self.hk_msg.set_wrap(True)
            self.hk_msg.add_css_class("dim-label")
            right.append(self.hk_msg)
            self.trigger_lbl = Gtk.Label(xalign=0)
            self.trigger_lbl.add_css_class("dim-label")
            right.append(self.trigger_lbl)
            self.listener_lbl = Gtk.Label(xalign=0)
            self.listener_lbl.set_wrap(True)
            self.listener_lbl.add_css_class("dim-label")
            right.append(self.listener_lbl)
            self._refresh_hotkey_label()

            right.append(Gtk.Separator())
            right.append(self._section("Fondo"))
            bgrow = Gtk.Box(spacing=8, homogeneous=True)
            pick = Gtk.Button(label="Elegir imagen…")
            pick.add_css_class("fancy")
            pick.connect("clicked", self.on_pick_bg)
            clear = Gtk.Button(label="Quitar fondo")
            clear.add_css_class("fancy")
            clear.connect("clicked", self.on_clear_bg)
            bgrow.append(pick)
            bgrow.append(clear)
            right.append(bgrow)
            dimrow = Gtk.Box(spacing=10)
            dimrow.append(Gtk.Label(label="Oscurecer"))
            self.dim = Gtk.Scale.new_with_range(Gtk.Orientation.HORIZONTAL, 0, 90, 1)
            self.dim.set_value(self.cfg["bg_dim"])
            self.dim.set_hexpand(True)
            self.dim.set_draw_value(False)
            self.dim.connect("value-changed", self.on_dim)
            dimrow.append(self.dim)
            right.append(dimrow)
            grid.attach(right, 1, 1, 1, 1)

            # ---------- boton principal
            bottom = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=10)
            self.main_btn = Gtk.Button()
            self.main_btn.connect("clicked", self.on_toggle)
            bottom.append(self.main_btn)
            srow = Gtk.Box(spacing=8, halign=Gtk.Align.CENTER)
            self.dot = Gtk.Label(label="●")
            self.status = Gtk.Label()
            srow.append(self.dot)
            srow.append(self.status)
            bottom.append(srow)
            grid.attach(bottom, 0, 2, 2, 1)

            # ---------- zona de prueba
            test = self._card()
            test.append(self._section("Zona de prueba"))
            hint = Gtk.Label(
                label="Pon el mouse sobre este recuadro y activa los clicks con tu atajo: "
                      "aquí ves cuántos clicks recibe de verdad el sistema.", xalign=0)
            hint.set_wrap(True)
            hint.add_css_class("dim-label")
            test.append(hint)
            zone = Gtk.Box()
            zone.add_css_class("testzone")
            self.test_lbl = Gtk.Label(label="Recibidos: 0")
            self.test_lbl.set_hexpand(True)
            self.test_lbl.set_vexpand(True)
            zone.append(self.test_lbl)
            zc = Gtk.GestureClick()
            zc.set_button(0)
            zc.connect("pressed", self.on_test_press)
            zone.add_controller(zc)
            test.append(zone)
            reset = Gtk.Button(label="Reiniciar contador")
            reset.add_css_class("fancy")
            reset.connect("clicked", self.on_test_reset)
            test.append(reset)
            grid.attach(test, 0, 3, 2, 1)

            # ---------- actualizaciones
            upd = self._card()
            upd.append(self._section("Actualizaciones"))
            urow = Gtk.Box(spacing=10)
            self.repo_entry = Gtk.Entry()
            self.repo_entry.set_hexpand(True)
            self.repo_entry.set_placeholder_text("usuario/repositorio de GitHub")
            self.repo_entry.set_text(self.cfg.get("repo", ""))
            self.upd_btn = Gtk.Button(label="Buscar actualizaciones")
            self.upd_btn.add_css_class("fancy")
            self.upd_btn.connect("clicked", self.on_update_click)
            urow.append(self.repo_entry)
            urow.append(self.upd_btn)
            upd.append(urow)
            self.auto_cb = Gtk.CheckButton(
                label="Actualizar automáticamente (al abrir la app y cada 6 horas)")
            self.auto_cb.set_active(self.cfg["auto_update"])
            self.auto_cb.connect("toggled", self.on_auto_toggle)
            upd.append(self.auto_cb)
            self.upd_lbl = Gtk.Label(xalign=0)
            self.upd_lbl.set_wrap(True)
            self.upd_lbl.add_css_class("dim-label")
            self.upd_lbl.set_text(f"Versión instalada: {VERSION}")
            upd.append(self.upd_lbl)
            grid.attach(upd, 0, 4, 2, 1)

            # ---------- captura del atajo: teclas, botones del mouse y rueda
            kctrl = Gtk.EventControllerKey()
            kctrl.set_propagation_phase(Gtk.PropagationPhase.CAPTURE)
            kctrl.connect("key-pressed", self.on_key)
            self.add_controller(kctrl)

            click = Gtk.GestureClick()
            click.set_button(0)  # cualquier botón
            click.set_propagation_phase(Gtk.PropagationPhase.CAPTURE)
            click.connect("pressed", self.on_mouse_press)
            self.add_controller(click)

            sctrl = Gtk.EventControllerScroll.new(Gtk.EventControllerScrollFlags.VERTICAL)
            sctrl.set_propagation_phase(Gtk.PropagationPhase.CAPTURE)
            sctrl.connect("scroll", self.on_scroll)
            self.add_controller(sctrl)

            self.apply_bg()
            self.refresh()
            GLib.timeout_add(300, self.refresh)
            if self.cfg.get("repo"):
                self.start_check(silent=True)

        # ---- helpers de interfaz
        def _card(self):
            box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=12)
            box.add_css_class("card")
            return box

        def _section(self, text):
            lbl = Gtk.Label(label=text.upper(), xalign=0)
            lbl.add_css_class("section")
            return lbl

        def _hk_btn_label(self):
            return hotkey_base(self.hk) + "   (clic para cambiar)"

        def _refresh_hotkey_label(self):
            self.hotkey_lbl.set_text("Atajo activo: " + hotkey_text(load_config()))

        def _update_big(self):
            self.big.set_markup(
                f"{self.cfg['cps']} <span size='14336' weight='normal' foreground='#aab4d4'>"
                "clicks por segundo</span>")

        def _checked_mods(self):
            return [m for m in MOD_ORDER if self.mod_checks[m].get_active()]

        # ---- velocidad y boton
        def on_speed(self, adj):
            self.cfg["cps"] = int(adj.get_value())
            save_config(self.cfg)
            self._update_big()

        def on_mouse_button(self, tb, key):
            if tb.get_active():
                self.cfg["button"] = key
                save_config(self.cfg)
                warn = hotkey_conflict(self.cfg)
                self.hk_msg.set_text(("⚠ " + warn) if warn else "")

        # ---- captura del atajo
        def start_capture(self):
            self.capturing = True
            self.key_btn.add_css_class("capturing")
            self.key_btn.set_label("Presiona tecla, botón del mouse o rueda… (Esc cancela)")

        def stop_capture(self):
            self.capturing = False
            self.key_btn.remove_css_class("capturing")
            self.key_btn.set_label(self._hk_btn_label())

        def on_capture(self, _btn):
            if time.monotonic() - getattr(self, "_cap_time", 0) < 0.4:
                return
            self.start_capture()

        def set_captured(self, **fields):
            self._cap_time = time.monotonic()
            self.hk.update({"type": "key", "keycode": None, "name": "", "code": None})
            self.hk.update(fields)
            self.stop_capture()
            self.hk_msg.set_text(f"Capturado: {hotkey_base(self.hk)}. Pulsa «Aplicar atajo» para guardarlo.")

        def on_key(self, _ctrl, keyval, keycode, _state):
            if not self.capturing:
                return False
            name = Gdk.keyval_name(Gdk.keyval_to_lower(keyval)) or ""
            if name.startswith(MODIFIER_PREFIXES):
                return True  # espera la tecla principal
            if name == "Escape":
                self._cap_time = time.monotonic()
                self.stop_capture()
                return True
            self.set_captured(type="key", keycode=int(keycode), name=name or f"code{keycode}")
            return True

        def on_mouse_press(self, gesture, _n, x, y):
            btn = gesture.get_current_button()
            if not self.capturing:
                # empezar la captura al presionar sobre el botón del atajo
                if btn == 1 and time.monotonic() - getattr(self, "_cap_time", 0) > 0.4:
                    w = self.pick(x, y, Gtk.PickFlags.DEFAULT)
                    if w is not None and (w is self.key_btn or w.is_ancestor(self.key_btn)):
                        self._cap_time = time.monotonic()
                        self.start_capture()
                return
            self._cap_time = time.monotonic()
            if btn == 1:  # solo el clic izquierdo se "reclama" para que no pulse lo que tenga debajo
                gesture.set_state(Gtk.EventSequenceState.CLAIMED)
            code = GDK_TO_EVDEV.get(btn)
            if code is None:
                return
            if code == 272 and not self._checked_mods():
                self.hk_msg.set_text("El clic izquierdo solo puede usarse junto con un "
                                     "modificador: marca Ctrl, Alt… o usa otro botón.")
                return
            self.set_captured(type="mouse", code=code)

        def on_scroll(self, _ctrl, _dx, dy):
            if not self.capturing or dy == 0:
                return False
            self.set_captured(type="scroll", code="up" if dy < 0 else "down")
            return True

        def on_apply_hotkey(self, _btn):
            hk = copy.deepcopy(self.hk)
            hk["mods"] = self._checked_mods()
            if hotkey_unsafe(hk):
                self.hk_msg.set_text("Ese botón se usa para escribir o hacer clic: marca un "
                                     "modificador (Ctrl, Alt…) o elige otro, como F8.")
                return
            trial = dict(self.cfg)
            trial["hotkey"] = hk
            conflict = hotkey_conflict(trial)
            if conflict:
                self.hk_msg.set_text("⚠ " + conflict)
                return
            self.cfg["hotkey"] = hk
            self.hk = copy.deepcopy(hk)
            save_config(self.cfg)
            self.hk_msg.set_text("Aplicando…")

            def work():
                ok, msg = apply_hotkey()
                GLib.idle_add(self.apply_done, ok, msg)

            threading.Thread(target=work, daemon=True).start()

        def apply_done(self, ok, msg):
            self.hk_msg.set_text(msg)
            self._refresh_hotkey_label()
            return False

        # ---- fondo
        def apply_bg(self):
            img = self.cfg.get("bg_image", "")
            css = ""
            if img and Path(img).exists():
                a = self.cfg["bg_dim"] / 100
                uri = Gio.File.new_for_path(img).get_uri()
                css = (".root { background-image: "
                       f"linear-gradient(rgba(0,0,0,{a:.2f}), rgba(0,0,0,{a:.2f})), "
                       f'url("{uri}"); '
                       "background-size: cover, cover; "
                       "background-position: center, center; "
                       "background-repeat: no-repeat, no-repeat; }")
            load_css(self.bg_provider, css)
            self.dim.set_sensitive(bool(css))

        def on_pick_bg(self, _btn):
            dlg = Gtk.FileDialog()
            dlg.set_title("Elige una imagen de fondo")
            flt = Gtk.FileFilter()
            flt.set_name("Imágenes")
            flt.add_mime_type("image/*")
            store = Gio.ListStore.new(Gtk.FileFilter)
            store.append(flt)
            dlg.set_filters(store)
            dlg.open(self, None, self._bg_chosen)

        def _bg_chosen(self, dlg, res):
            try:
                f = dlg.open_finish(res)
            except GLib.Error:
                return
            src = f.get_path()
            if not src:
                return
            try:
                CONFIG_DIR.mkdir(parents=True, exist_ok=True)
                for old in CONFIG_DIR.glob("background.*"):
                    old.unlink()
                dest = CONFIG_DIR / ("background" + Path(src).suffix.lower())
                shutil.copy2(src, dest)
            except Exception as e:  # noqa: BLE001
                self.upd_lbl.set_text(f"No se pudo usar la imagen: {e}")
                return
            self.cfg["bg_image"] = str(dest)
            save_config(self.cfg)
            self.apply_bg()

        def on_clear_bg(self, _btn):
            self.cfg["bg_image"] = ""
            save_config(self.cfg)
            for old in CONFIG_DIR.glob("background.*"):
                try:
                    old.unlink()
                except Exception:
                    pass
            self.apply_bg()

        def on_dim(self, scale):
            self.cfg["bg_dim"] = int(scale.get_value())
            save_config(self.cfg)
            self.apply_bg()

        # ---- zona de prueba
        def on_test_press(self, _gesture, _n, _x, _y):
            self.test_times.append(time.monotonic())
            self.test_total += 1

        def on_test_reset(self, _btn):
            self.test_times.clear()
            self.test_total = 0
            self.test_peak = 0

        # ---- iniciar / detener
        def on_toggle(self, _btn):
            toggle("gui")
            self.refresh()

        def refresh(self):
            active = clicking()
            self.main_btn.set_label("DETENER" if active else "INICIAR")
            for cls in ("go", "stop"):
                self.main_btn.remove_css_class(cls)
            self.main_btn.add_css_class("stop" if active else "go")
            for cls in ("dot-on", "dot-off"):
                self.dot.remove_css_class(cls)
            self.dot.add_css_class("dot-on" if active else "dot-off")
            if active:
                try:
                    total, rate = read_text(STATS_FILE, "0 0").split()
                    real = f" · enviados: {float(rate):.0f}/s · {int(total)} clicks"
                except Exception:
                    real = ""
                self.status.set_text(f"Clickeando a {self.cfg['cps']} clicks/seg{real}")
            else:
                self.status.set_text("Detenido")
            last_t, last_src = _last_trigger()
            if last_t:
                ago = time.time() - last_t
                via = {"bind": "atajo de Hyprland", "evdev": "detector directo",
                       "gui": "botón de la ventana"}.get(last_src)
                self.trigger_lbl.set_text(
                    (f"Último disparo: hace {int(ago)} s" if ago < 120
                     else f"Último disparo: hace {int(ago // 60)} min")
                    + (f" ({via})" if via else ""))
            else:
                self.trigger_lbl.set_text("El atajo aún no se ha usado en esta sesión")
            self.listener_lbl.set_text(listener_status_text())
            cutoff = time.monotonic() - 1.0
            while self.test_times and self.test_times[0] < cutoff:
                self.test_times.popleft()
            rate_now = len(self.test_times)
            self.test_peak = max(self.test_peak, rate_now)
            self.test_lbl.set_text(f"Recibidos: {self.test_total}   ·   ahora: {rate_now}/s"
                                   f"   ·   máximo: {self.test_peak}/s")
            return True

        # ---- actualizaciones
        def on_auto_toggle(self, cb):
            self.cfg["auto_update"] = cb.get_active()
            save_config(self.cfg)

        def on_update_click(self, _btn):
            if self.pending:
                self.do_install()
            else:
                self.start_check(silent=False)

        def start_check(self, silent):
            repo = self.repo_entry.get_text().strip()
            self.cfg["repo"] = repo
            save_config(self.cfg)
            if not silent:
                self.upd_lbl.set_text("Buscando…")
            self.upd_btn.set_sensitive(False)

            def work():
                try:
                    newer, ver, src = check_update(repo)
                    GLib.idle_add(self.check_done, newer, ver, src, None, silent)
                except Exception as e:  # noqa: BLE001
                    GLib.idle_add(self.check_done, False, None, None, e, silent)

            threading.Thread(target=work, daemon=True).start()

        def check_done(self, newer, ver, src, err, silent):
            self.upd_btn.set_sensitive(True)
            if err is not None:
                self.pending = None
                self.upd_btn.set_label("Buscar actualizaciones")
                self.upd_lbl.set_text(f"Versión instalada: {VERSION}" if silent
                                      else f"No se pudo buscar: {err}")
            elif newer:
                self.pending = (ver, src)
                self.upd_btn.set_label(f"Instalar versión {ver}")
                self.upd_lbl.set_text(f"Hay una versión nueva: {ver} (tienes {VERSION})")
                if silent and self.cfg.get("auto_update"):
                    self.upd_lbl.set_text(f"Actualizando automáticamente a la versión {ver}…")
                    self.do_install()
            else:
                self.pending = None
                self.upd_btn.set_label("Buscar actualizaciones")
                self.upd_lbl.set_text(f"Estás al día (versión {VERSION})")
            return False

        def do_install(self):
            ver, src = self.pending
            try:
                install_update(src)
            except Exception as e:  # noqa: BLE001
                self.upd_lbl.set_text(f"No se pudo actualizar: {e}")
                return
            self.upd_lbl.set_text(f"Versión {ver} instalada. Reiniciando…")
            subprocess.Popen(["sh", "-c", f"sleep 1; exec '{EXE}'"], start_new_session=True,
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            GLib.timeout_add(300, lambda: (self.get_application().quit(), False)[1])

    class App(Gtk.Application):
        def __init__(self):
            super().__init__(application_id="local.fafitalitilinux.app")

        def do_activate(self):
            win = self.props.active_window or Win(self)
            win.present()

    return App().run([sys.argv[0]])


# ---------------------------------------------------------------- main
def main():
    arg = sys.argv[1] if len(sys.argv) > 1 else ""
    if arg == "--toggle":
        toggle("bind")
    elif arg == "--daemon":
        daemon(start="--start" in sys.argv)
    elif arg == "--auto-update":
        auto_update()
    elif arg == "--apply-hotkey":
        ok, msg = apply_hotkey()
        print(msg)
    elif arg == "--doctor":
        doctor()
    elif arg == "--version":
        print(VERSION)
    else:
        sys.exit(run_gui())


if __name__ == "__main__":
    main()
