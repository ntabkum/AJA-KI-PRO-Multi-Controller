#!/usr/bin/env python3
"""NT REST/API multi KI PRO Controller (AJA) by นวปฎล ทับคำ v 1.2
kipro_bridge.py - the whole Ki Pro controller in one file (Python 3.8+, standard library only).

    python kipro_bridge.py --init                       # write an example devices.json
    python kipro_bridge.py                              # serve on http://127.0.0.1:5556 (DRY RUN) and open the UI;
                                                        # closing the browser tab exits the program
    python kipro_bridge.py --live --host 0.0.0.0 --token SECRET
    python kipro_bridge.py --params [FILTER] [--unit KP1]   # list a unit's parameters (desc.json)
    python kipro_bridge.py --enum TransportState [--unit KP1]

Put index.html next to this file (or pass --ui). Contents, top to bottom: constants, Status,
KiPro (one unit), ACTIONS (command catalogue), Fleet (groups, parallel commands, polling,
events), Bridge (HTTP + Server-Sent Events). Use it as a library with `import kipro_bridge`.

HTTP API: GET /api/health /devices /groups /status[?refresh=1] /actions /config /events (SSE);
POST /api/command {"action", "targets" | "group" | "all", "args"}; POST /api/mode {"live"};
PUT /api/config {"devices": [...], "interval": 1.0}; POST /api/shutdown.
"""
import argparse
import hmac
import http.client
import ipaddress
import json
import logging
import math
import mimetypes
import os
import queue
import re
import select
import socket
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, replace
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple, Union
from urllib.parse import parse_qs, unquote, urlparse

__version__ = "0.4.0"

MAX_REPLY = 8 * 1024 * 1024          # a unit's reply is never read beyond this many bytes
MAX_UNITS = 24
_NAME_RE = re.compile(r"^[^\x00-\x1f\x7f<>\"'&]{1,40}$")
_HOST_RE = re.compile(r"^(?=.{1,253}$)[A-Za-z0-9]([A-Za-z0-9-]{0,61}[A-Za-z0-9])?"
                      r"(\.[A-Za-z0-9]([A-Za-z0-9-]{0,61}[A-Za-z0-9])?)*$")


def valid_host(value: Any) -> bool:
    """True for an IPv4/IPv6 literal or a plain DNS hostname (no scheme, path, port or credentials)."""
    if not isinstance(value, str):
        return False
    try:
        ipaddress.ip_address(value.strip("[]"))
        return True
    except ValueError:
        return bool(_HOST_RE.match(value))


def _write_private(path: str, text: str) -> None:
    """Write a file readable only by its owner (the config holds unit passwords)."""
    tmp = f"{path}.tmp"
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        fh.write(text)
    try:
        os.chmod(tmp, 0o600)
    except OSError:
        pass
    os.replace(tmp, path)

# ========================================================================
# constants: parameter ids and value tables
# ========================================================================

PREFIX = "eParamID_"
STATE_PARAM = PREFIX + "TransportState"
SPEED_PARAM = PREFIX + "TransportCurrentSpeed"
COMMAND_PARAM = PREFIX + "TransportCommand"

# eParamID_TransportCommand values (from the unit's own parameter export, menu 125.1).
# Not exposed: 11 Variable Speed Play, 12 Preroll, 13 Assemble Edit, 14 Cue, 15 Shutdown,
# 16/17 Play/Record At System Time (they need extra setup, and Shutdown is risky).
TRANSPORT_COMMANDS = {
    "play": 1,
    "record": 3,
    "stop": 4,
    "ff": 5,
    "rew": 6,
    "step": 7,
    "stepback": 8,
    "next": 9,
    "prev": 10,
    "idle": 18,
}

TRANSPORT_HELP = {
    "play": "Play",
    "record": "Record",
    "stop": "Stop (pauses a playing clip; send twice to stop)",
    "ff": "Fast forward",
    "rew": "Fast reverse",
    "step": "Single step forward",
    "stepback": "Single step reverse",
    "next": "Next clip",
    "prev": "Previous clip",
    "idle": "Go to idle",
}

# eParamID_TransportState values, as used by the Bitfocus Companion module for this
# device. Used only when a unit's /desc.json doesn't supply labels.
TRANSPORT_STATES = {
    0: "UNKNOWN", 1: "IDLE", 2: "RECORDING", 3: "FORWARD", 8: "FORWARD_STEP",
    14: "REVERSE_STEP", 15: "PAUSED", 16: "IDLE_ERROR", 17: "RECORD_ERROR",
    18: "PLAY_ERROR", 19: "PAUSE_ERROR", 20: "SHUTDOWN",
}
# In these states the real speed is in eParamID_TransportCurrentSpeed.
SPEED_STATES = {3, 4, 5, 6, 7, 9, 10, 11, 12, 13}
SPEEDS = {
    2: "FORWARD_2X", 4: "FORWARD_4X", 8: "FORWARD_8X", 16: "FORWARD_16X", 32: "FORWARD_32X",
    -1: "REVERSE", -2: "REVERSE_2X", -4: "REVERSE_4X", -8: "REVERSE_8X",
    -16: "REVERSE_16X", -32: "REVERSE_32X",
}

# After a transport command the state label is checked against these keywords.
# Stop accepts PAUSED because Stop on a playing clip pauses it first.
EXPECTED_STATE = {
    "record": ("record",),
    "play": ("forward", "play"),
    "stop": ("idle", "stop", "pause"),
    "idle": ("idle",),
}

MEDIA_MODES = {"0": "record", "1": "lan"}   # eParamID_MediaState

# ========================================================================
# models: Status
# ========================================================================

@dataclass
class Status:
    """A point-in-time snapshot of one unit. JSON-friendly via to_dict()."""
    name: str
    online: bool = False
    state: Optional[str] = None          # e.g. "RECORDING" (label from the unit or built-in table)
    state_raw: Optional[str] = None      # the raw enum value as the unit reports it
    timecode: Optional[str] = None
    clip: Optional[str] = None
    free_percent: Optional[int] = None
    system_name: Optional[str] = None
    media_mode: Optional[str] = None     # "record" (play/record) | "lan" (data)
    error: Optional[str] = None          # why the unit is offline
    simulated: bool = False              # True when shown from dry-run simulation
    updated: float = 0.0                 # unix time of this snapshot

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)

    def changed_from(self, other: Optional["Status"]) -> bool:
        """True if anything other than the 'updated' timestamp differs."""
        if other is None:
            return True
        a, b = asdict(self), asdict(other)
        a.pop("updated"), b.pop("updated")
        return a != b

    def summary(self) -> str:
        if not self.online:
            return f"OFFLINE ({self.error})" if self.error else "OFFLINE"
        state = self.state or "?"
        if self.state_raw is not None:
            state += f" [{self.state_raw}]"
        free = f"{self.free_percent}%" if self.free_percent is not None else "?"
        return "  |  ".join([state, f"tc {self.timecode or '?'}", f"clip {self.clip or '?'}",
                             f"free {free}", f"name {self.system_name or '?'}"])

    __str__ = summary

# ========================================================================
# client: one Ki Pro unit (REST)
# ========================================================================

class KiProError(Exception):
    """Base class for everything this library raises about a unit."""


class KiProConnectionError(KiProError):
    """The unit couldn't be reached, timed out, or answered with an HTTP error."""


class KiProAuthError(KiProError):
    """Login to a password-protected unit failed."""


_NET_ERRORS = (urllib.error.URLError, OSError, http.client.HTTPException)


def _to_int(value: Any) -> Optional[int]:
    try:
        return int(float(value))
    except (TypeError, ValueError, OverflowError):
        return None


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    """A unit must never be able to bounce us (and our session cookie) to another host."""
    def redirect_request(self, *args: Any, **kwargs: Any) -> None:
        return None


_OPENER = urllib.request.build_opener(_NoRedirect, urllib.request.ProxyHandler({}))


class KiPro:
    def __init__(self, name: str, ip: str, port: int = 80, timeout: float = 3.0,
                 password: Optional[str] = None, enabled: bool = True, monitor: bool = False):
        if not isinstance(name, str) or not _NAME_RE.match(name):
            raise ValueError(f"invalid unit name {name!r} (1-40 characters, no control characters or <>\"'&)")
        ip = ip.strip() if isinstance(ip, str) else ip
        if ip != "" and not valid_host(ip):          # a blank IP is allowed: the unit is parked (Off)
            raise ValueError(f"{name}: invalid IP address or hostname {ip!r}")
        if isinstance(port, bool) or not isinstance(port, (int, str)) or not 1 <= int(port) <= 65535:
            raise ValueError(f"{name}: port must be 1-65535")
        timeout = float(timeout)
        if not (math.isfinite(timeout) and 0.2 <= timeout <= 30):
            raise ValueError(f"{name}: timeout must be between 0.2 and 30 seconds")
        # A unit with no IP address can never be contacted, so it is always Off (never enabled / monitored).
        self.enabled = ip != "" and enabled is not False and enabled not in (0, "false", "False")
        # monitor-only: polled and shown, but never sent a command (only meaningful when not enabled)
        self.monitor = monitor is True and not self.enabled and ip != ""
        self.name, self.ip, self.port, self.timeout = name, ip.strip("[]"), int(port), timeout
        self.password = password if isinstance(password, str) and password else None
        self.lock = threading.RLock()          # serialises commands to this unit
        self.poll_lock = threading.Lock()      # serialises status polls (a slow poll must never delay STOP)
        self._auth_lock = threading.Lock()     # guards login / cookie
        self._cookie: Optional[str] = None
        self._desc: Optional[Dict[str, dict]] = None

    def __repr__(self) -> str:
        return f"KiPro({self.name!r}, {self.ip}:{self.port})"

    # ------------------------------------------------------------ HTTP layer
    def _url(self, path: str) -> str:
        host = f"[{self.ip}]" if ":" in self.ip else self.ip
        return f"http://{host}:{self.port}{path}"

    @staticmethod
    def _read(resp: Any) -> str:
        data = resp.read(MAX_REPLY + 1)
        if len(data) > MAX_REPLY:
            raise KiProConnectionError("reply too large")
        return data.decode("utf-8", "replace")

    def _login(self) -> None:
        data = urllib.parse.urlencode({"password_provided": self.password}).encode()
        req = urllib.request.Request(
            self._url("/authenticator/login"), data=data,
            headers={"Content-Type": "application/x-www-form-urlencoded"})
        with _OPENER.open(req, timeout=self.timeout) as resp:
            body = self._read(resp)
            cookie = resp.headers.get("Set-Cookie")
        try:
            result = json.loads(body).get("login")
        except (ValueError, AttributeError):
            result = None
        if result != "success" or not cookie:
            raise KiProAuthError(f"{self.name}: login failed ({result or 'no response'})")
        self._cookie = cookie.split(";")[0]

    def _open(self, path: str, timeout: Optional[float] = None, retry: bool = True) -> str:
        try:
            if self.password and not self._cookie:
                with self._auth_lock:
                    if not self._cookie:
                        self._login()
            req = urllib.request.Request(self._url(path))
            if self._cookie:
                req.add_header("Cookie", self._cookie)
            with _OPENER.open(req, timeout=timeout or self.timeout) as resp:
                return self._read(resp)
        except urllib.error.HTTPError as exc:
            if exc.code in (401, 403) and self.password and retry:
                self._cookie = None            # session expired: log in again, retry once
                return self._open(path, timeout, retry=False)
            raise KiProConnectionError(f"{self.name}: HTTP {exc.code}") from exc
        except _NET_ERRORS as exc:
            raise KiProConnectionError(f"{self.name}: {getattr(exc, 'reason', exc)}") from exc

    def _json(self, path: str, timeout: Optional[float] = None) -> Dict[str, Any]:
        body = self._open(path, timeout)
        try:
            data = json.loads(body)
        except ValueError:
            return {"raw": body.strip()}
        return data if isinstance(data, dict) else {"raw": data}

    # ------------------------------------------------------------ parameters
    @staticmethod
    def pid(paramid: str) -> str:
        """Accept 'SysName' or 'eParamID_SysName'."""
        return paramid if paramid.startswith(PREFIX) else PREFIX + paramid

    def get(self, paramid: str) -> Dict[str, Any]:
        q = urllib.parse.urlencode({"action": "get", "paramid": self.pid(paramid)})
        return self._json(f"/config?{q}")

    def set(self, paramid: str, value: Any, **extra: Any) -> Dict[str, Any]:
        q = urllib.parse.urlencode({"action": "set", "paramid": self.pid(paramid),
                                    "value": value, **extra})
        return self._json(f"/config?{q}")

    def value(self, paramid: str, default: Any = None) -> Any:
        """Just the value of a parameter, or `default` if it can't be read."""
        try:
            r = self.get(paramid)
        except KiProError:
            return default
        v = r.get("value", r.get("raw"))
        return default if v in (None, "") else v

    def set_checked(self, paramid: str, value: Any, readback: Optional[str] = None,
                    **extra: Any) -> Dict[str, Any]:
        """Set a parameter, then report what it reads back as (informational only)."""
        self.set(paramid, value, **extra)
        time.sleep(0.2)
        return {"sent": True, "readback": self.value(readback or paramid)}

    def descriptors(self) -> Dict[str, dict]:
        """Parameter descriptors from the unit's own /desc.json, keyed by param_id (cached)."""
        if self._desc is None:
            try:
                data = json.loads(self._open("/desc.json", self.timeout * 3))
                self._desc = {d.get("param_id"): d for d in data}
            except (ValueError, AttributeError, TypeError) as exc:
                raise KiProError(f"{self.name}: unreadable desc.json") from exc
        return self._desc

    def enum_label(self, paramid: str, value: Any) -> Optional[str]:
        try:
            desc = self.descriptors().get(paramid, {})
        except KiProError:
            return None
        for e in desc.get("enum_values", []):
            if str(e.get("value")) == str(value):
                return e.get("text")
        return None

    # ------------------------------------------------------------ transport
    def state_parts(self) -> Tuple[Optional[str], Optional[str]]:
        """(raw state value, best label). Raises KiProError if the unit can't be read."""
        r = self.get(STATE_PARAM)
        raw = r.get("value", r.get("raw"))
        label = r.get("value_name") or self.enum_label(STATE_PARAM, raw)
        n = _to_int(raw)
        label = label or TRANSPORT_STATES.get(n)
        if n in SPEED_STATES:
            speed = _to_int(self.value(SPEED_PARAM))
            label = SPEEDS.get(speed, label)
        return (None if raw is None else str(raw)), label

    def transport(self, command: str, settle: float = 0.3, patience: float = 2.0) -> Dict[str, Any]:
        """Send a transport command, wait `settle` seconds, and read the state back.

        If the state doesn't match yet it is re-read for up to `patience` seconds (a unit can
        take a moment to enter RECORDING), so a slow unit isn't reported as a failure.
        `matched` is True/False when the label could be compared with what the command
        should produce, or None when there's nothing to compare (e.g. 'ff', 'next').
        """
        self.set(COMMAND_PARAM, TRANSPORT_COMMANDS[command])
        want = EXPECTED_STATE.get(command)
        deadline = time.monotonic() + (patience if want else 0.0)
        time.sleep(settle)
        while True:
            raw, label = self.state_parts()
            matched = any(w in label.lower() for w in want) if (label and want) else None
            if matched is not False or time.monotonic() >= deadline:
                break
            time.sleep(0.3)
        return {"state": label, "raw": raw, "matched": matched,
                "expected": list(want) if want else None}

    def set_clipname(self, name: str) -> Dict[str, Any]:
        self.set("UseCustomClipName", 1)
        return self.set_checked("CustomClipName", name)

    def snapshot(self, previous: Optional[Status] = None, slow: bool = True) -> Status:
        """Read the unit's current status.

        State and timecode are read every time. The slower-changing fields (clip, free
        space, system name, media mode) are only re-read when `slow` is True; otherwise
        they're carried over from `previous`. Raises KiProError if the unit is unreachable.
        """
        raw, label = self.state_parts()
        tc = self.value("DisplayTimecode")
        st = Status(name=self.name, online=True, state=label, state_raw=raw,
                    timecode=None if tc is None else str(tc), updated=time.time())
        if slow or previous is None or not previous.online:
            clip, sysname = self.value("CurrentClip"), self.value("SysName")
            st.clip = None if clip is None else str(clip)
            st.free_percent = _to_int(self.value("CurrentMediaAvailable"))
            st.system_name = None if sysname is None else str(sysname)
            st.media_mode = MEDIA_MODES.get(str(self.value("MediaState")))
        else:
            st.clip, st.free_percent = previous.clip, previous.free_percent
            st.system_name, st.media_mode = previous.system_name, previous.media_mode
        return st

# ========================================================================
# actions: the command catalogue
# ========================================================================

class ActionError(ValueError):
    """Unknown action, or bad/missing arguments."""


# ---- argument parsers (raise ValueError with a human-readable message)
def int_range(lo: int, hi: int) -> Callable[[Any], int]:
    def parse(value: Any) -> int:
        if isinstance(value, bool):
            raise ValueError("expected a whole number")
        try:
            n = int(value)
        except (TypeError, ValueError):
            raise ValueError(f"'{value}' is not a whole number")
        if not lo <= n <= hi:
            raise ValueError(f"{n} is outside {lo}-{hi}")
        return n
    parse.range = (lo, hi)  # type: ignore[attr-defined]
    return parse


def choice(*options: str) -> Callable[[Any], str]:
    def parse(value: Any) -> str:
        s = str(value).strip().lower()
        if s not in options:
            raise ValueError(f"must be one of: {', '.join(options)}")
        return s
    parse.choices = options  # type: ignore[attr-defined]
    return parse


def text(max_len: int = 200) -> Callable[[Any], str]:
    def parse(value: Any) -> str:
        s = str(value)
        if not s.strip():
            raise ValueError("must not be empty")
        if len(s) > max_len:
            raise ValueError(f"longer than {max_len} characters")
        return s
    return parse


@dataclass(frozen=True)
class Arg:
    name: str
    parse: Callable[[Any], Any]
    help: str = ""
    optional: bool = False

    @property
    def choices(self) -> Optional[Tuple[str, ...]]:
        return getattr(self.parse, "choices", None)

    @property
    def range(self) -> Optional[Tuple[int, int]]:
        return getattr(self.parse, "range", None)

    @property
    def metavar(self) -> str:
        if self.choices:
            return "{" + "|".join(self.choices) + "}"
        if self.range:
            return f"{self.range[0]}-{self.range[1]}"
        return self.name

    def describe(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {"name": self.name, "help": self.help, "optional": self.optional}
        if self.choices:
            d["choices"] = list(self.choices)
        if self.range:
            d["min"], d["max"] = self.range
        return d


@dataclass(frozen=True)
class Action:
    name: str
    help: str
    args: Tuple[Arg, ...]
    run: Callable[[KiPro, Dict[str, Any]], Any]
    raw: bool = False        # raw parameter access; the bridge hides these unless allowed

    def describe(self) -> Dict[str, Any]:
        return {"name": self.name, "help": self.help, "raw": self.raw,
                "args": [a.describe() for a in self.args]}

    def validate(self, supplied: Dict[str, Any]) -> Dict[str, Any]:
        known = {a.name for a in self.args}
        unknown = set(supplied) - known
        if unknown:
            raise ActionError(f"{self.name}: unknown argument(s): {', '.join(sorted(unknown))}")
        clean: Dict[str, Any] = {}
        for a in self.args:
            value = supplied.get(a.name)
            if value is None:
                if not a.optional:
                    raise ActionError(f"{self.name}: missing argument '{a.name}'")
                continue
            try:
                clean[a.name] = a.parse(value)
            except ValueError as exc:
                raise ActionError(f"{self.name}: {a.name}: {exc}") from exc
        return clean


ACTIONS: Dict[str, Action] = {}


def _add(action: Action) -> None:
    ACTIONS[action.name] = action


_add(Action("status", "Read state, timecode, clip, free space", (),
            lambda d, a: d.snapshot()))
for _name in TRANSPORT_COMMANDS:
    _add(Action(_name, TRANSPORT_HELP[_name], (),
                (lambda n: lambda d, a: d.transport(n))(_name)))

_add(Action("clipname", "Set the custom clip name",
            (Arg("name", text(), "Clip name"),),
            lambda d, a: d.set_clipname(a["name"])))
_add(Action("take", "Set the custom take number",
            (Arg("number", int_range(0, 999), "Take number"),),
            lambda d, a: d.set_checked("CustomTake", a["number"], configid=0)))
_add(Action("load", "Go to a clip by name",
            (Arg("clip", text(), "Clip name"),),
            lambda d, a: d.set_checked("GoToClip", a["clip"], readback="CurrentClip")))
_add(Action("loop", "Loop play on/off",
            (Arg("state", choice("on", "off")),),
            lambda d, a: d.set_checked("LoopPlay", 1 if a["state"] == "on" else 0)))
_add(Action("tc", "Timecode preset: hour value (0-23 gives HH:00:00:00)",
            (Arg("hour", int_range(0, 23)),),
            lambda d, a: d.set_checked("TimecodeValue", a["hour"])))
_add(Action("media", "Media state: 'record' (play/record) or 'lan' (data)",
            (Arg("mode", choice("record", "lan")),),
            lambda d, a: d.set_checked("MediaState", 0 if a["mode"] == "record" else 1)))
_add(Action("get", "Read any parameter (raw)",
            (Arg("paramid", text(120), "e.g. SysName or eParamID_SysName"),),
            lambda d, a: d.get(a["paramid"]), raw=True))
_add(Action("set", "Write any parameter (raw)",
            (Arg("paramid", text(120), "e.g. eParamID_LoopPlay"),
             Arg("value", text(500), "Value to write"),
             Arg("configid", int_range(0, 99), "Extra configid, if the parameter needs one",
                 optional=True)),
            lambda d, a: d.set(a["paramid"], a["value"],
                               **({"configid": a["configid"]} if "configid" in a else {})),
            raw=True))

# ========================================================================
# fleet: many units, groups, polling, events
# ========================================================================

class FleetError(Exception):
    """Bad device/group selection."""


class ConfigError(FleetError):
    """Problem with the devices configuration."""


SIM_STATE = {"record": "RECORDING", "play": "FORWARD", "stop": "IDLE", "idle": "IDLE",
             "ff": "FORWARD_4X", "rew": "REVERSE_4X"}
READ_ONLY = ("status", "get")     # allowed in dry-run mode


def jsonable(value: Any) -> Any:
    return value.to_dict() if hasattr(value, "to_dict") else value


@dataclass
class Result:
    """Outcome of one action on one unit."""
    ok: bool
    value: Any = None
    error: Optional[str] = None

    def to_dict(self) -> Dict[str, Any]:
        return {"ok": True, "value": jsonable(self.value)} if self.ok else \
               {"ok": False, "error": self.error}


class Fleet:
    """
    >>> fleet = Fleet.from_config("devices.json")
    >>> fleet.perform("record", group="stage")          # parallel, one Result per unit
    >>> fleet.start_polling(); q = fleet.subscribe()    # live status events
    """

    def __init__(self, devices: Sequence[KiPro], groups: Optional[Dict[str, List[str]]] = None,
                 poll_interval: float = 1.0, slow_interval: float = 5.0,
                 offline_interval: float = 5.0, live: bool = True):
        if not devices:
            raise ConfigError("no devices configured")
        self._devices: Dict[str, KiPro] = {}
        self._by_key: Dict[str, KiPro] = {}
        for d in devices:
            if d.name.lower() in self._by_key:
                raise ConfigError(f"duplicate device name '{d.name}'")
            self._devices[d.name] = d
            self._by_key[d.name.lower()] = d
        # The same IP:port on two units is a mistake. The first unit keeps it; later ones are switched
        # Off so two cards can never drive one machine. (The web UI clears their IP on Save & apply.)
        seen: Dict[Tuple[str, int], str] = {}
        for d in devices:
            if not d.ip:
                continue
            first = seen.setdefault((d.ip.lower(), d.port), d.name)
            if first != d.name:
                log.warning("%s repeats the IP address of %s (%s) - switched Off", d.name, first, d.ip)
                d.enabled = d.monitor = False
        self.groups: Dict[str, List[str]] = {}
        for g, members in (groups or {}).items():
            bad = [m for m in members if m.lower() not in self._by_key]
            if bad:
                raise ConfigError(f"group '{g}' lists unknown device(s): {', '.join(bad)}")
            self.groups[g] = [self._by_key[m.lower()].name for m in members]
        self.poll_interval, self.slow_interval = poll_interval, slow_interval
        self.offline_interval = offline_interval
        self._status: Dict[str, Status] = {}
        self._lock = threading.Lock()
        self._subs: set = set()
        self._stop = threading.Event()
        self._threads: List[threading.Thread] = []
        self.live = live              # False = dry run: writes are simulated, never sent
        self._sim: Dict[str, str] = {}

    # ------------------------------------------------------------ construction
    @classmethod
    def from_config(cls, source: Union[str, os.PathLike, Dict[str, Any]]) -> "Fleet":
        """Build from a devices.json path or an already-loaded dict."""
        if isinstance(source, (str, os.PathLike)):
            try:
                cfg = json.loads(Path(source).read_text(encoding="utf-8"))
            except FileNotFoundError:
                raise ConfigError(f"config file not found: {source}")
            except (ValueError, OSError) as exc:
                raise ConfigError(f"{source}: cannot read ({exc})")
        else:
            cfg = source
        if not isinstance(cfg, dict):
            raise ConfigError("config must be a JSON object")
        allowed = {"name", "ip", "port", "timeout", "password", "enabled", "monitor"}
        raw_devices = cfg.get("devices", [])
        if not isinstance(raw_devices, list):
            raise ConfigError("'devices' must be a list")
        if len(raw_devices) > MAX_UNITS:
            raise ConfigError(f"at most {MAX_UNITS} units are supported")
        devices = []
        for i, d in enumerate(raw_devices):
            if not isinstance(d, dict) or "name" not in d or "ip" not in d:
                raise ConfigError(f"devices[{i}] needs at least 'name' and 'ip'")
            extra = set(d) - allowed
            if extra:
                raise ConfigError(f"devices[{i}] ({d['name']}): unknown key(s): "
                                  f"{', '.join(sorted(extra))}")
            try:
                devices.append(KiPro(**d))
            except (TypeError, ValueError) as exc:
                raise ConfigError(f"devices[{i}]: {exc}")
        poll = cfg.get("poll", {})
        groups = cfg.get("groups")
        if not isinstance(poll, dict) or not (groups is None or isinstance(groups, dict)):
            raise ConfigError("'poll' and 'groups' must be objects")
        if groups and not all(isinstance(m, list) and all(isinstance(x, str) for x in m)
                              for m in groups.values()):
            raise ConfigError("each group must be a list of unit names")
        times = []
        for key, default in (("interval", 1.0), ("slow_interval", 5.0), ("offline_interval", 5.0)):
            try:
                v = float(poll.get(key, default))
            except (TypeError, ValueError):
                raise ConfigError(f"poll.{key} must be a number")
            if not (math.isfinite(v) and 0.2 <= v <= 300):
                raise ConfigError(f"poll.{key} must be between 0.2 and 300 seconds")
            times.append(v)
        return cls(devices, groups, poll_interval=times[0], slow_interval=times[1],
                   offline_interval=times[2])

    # ------------------------------------------------------------ selection
    @property
    def devices(self) -> List[KiPro]:
        return list(self._devices.values())

    def device(self, name: str) -> KiPro:
        try:
            return self._by_key[name.lower()]
        except KeyError:
            raise FleetError(f"unknown device '{name}'")

    def groups_of(self, name: str) -> List[str]:
        return [g for g, members in self.groups.items() if name in members]

    def select(self, names: Optional[Sequence[str]] = None,
               group: Optional[str] = None) -> List[KiPro]:
        """names=None and group=None means every unit. Names and a group are combined."""
        if names is None and group is None:
            return self.devices
        wanted = list(names or [])
        if group is not None:
            if group not in self.groups:
                raise FleetError(f"unknown group '{group}'"
                                 f" (groups: {', '.join(self.groups) or 'none'})")
            wanted += self.groups[group]
        if not wanted:
            raise FleetError("no devices selected")
        missing = [n for n in wanted if n.lower() not in self._by_key]
        if missing:
            raise FleetError(f"unknown device(s): {', '.join(missing)}")
        picked: Dict[str, KiPro] = {}
        for n in wanted:
            d = self._by_key[n.lower()]
            picked.setdefault(d.name, d)
        return list(picked.values())

    # ------------------------------------------------------------ commands
    def perform(self, action: str, args: Optional[Dict[str, Any]] = None,
                names: Optional[Sequence[str]] = None, group: Optional[str] = None,
                publish: bool = True) -> Dict[str, Result]:
        """Run an action (see actions.ACTIONS) on the selected units, in parallel.

        One unit failing never stops the others: you get a Result per unit.
        Raises ActionError / FleetError for a bad action, arguments or selection.
        """
        act = ACTIONS.get(action)
        if act is None:
            raise ActionError(f"unknown action '{action}'")
        clean = act.validate(args or {})
        devices = self.select(names, group)

        def run_one(dev: KiPro) -> Result:
            if not dev.enabled and not (dev.monitor and act.name in READ_ONLY):
                return Result(False, error=f"{dev.name}: unit is " +
                              ("monitor-only (no commands)" if dev.monitor else "disabled"))
            if not self.live and act.name not in READ_ONLY:
                return self._simulate(dev, act.name)
            with dev.lock:
                try:
                    return Result(True, act.run(dev, clean))
                except KiProError as exc:
                    return Result(False, error=str(exc))
                except Exception as exc:  # a bug or odd reply from one unit must not sink the batch
                    return Result(False, error=f"{type(exc).__name__}: {exc}")

        with ThreadPoolExecutor(max_workers=len(devices)) as pool:
            futures = [(d.name, pool.submit(run_one, d)) for d in devices]
        results = {name: fut.result() for name, fut in futures}
        if publish:
            self._publish({"type": "command", "action": action, "args": clean,
                           "results": {n: r.to_dict() for n, r in results.items()}})
        return results

    # ------------------------------------------------------------ dry run / config
    def _overlay(self, st: Status) -> Status:
        sim = None if self.live else self._sim.get(st.name)
        if sim:
            st = replace(st, online=True, state=sim, state_raw=None, error=None, simulated=True)
        return st

    def _simulate(self, dev: KiPro, action: str) -> Result:
        state = SIM_STATE.get(action)
        if state:
            with self._lock:
                self._sim[dev.name] = state
                prev = self._status.get(dev.name) or Status(name=dev.name, updated=time.time())
                st = self._overlay(prev)
                self._status[dev.name] = st
            if st.changed_from(prev):
                self._publish({"type": "status", "device": dev.name, "status": st.to_dict()})
        return Result(True, {"simulated": True, "state": state, "matched": True} if state
                      else {"simulated": True, "sent": False})

    def set_live(self, live: bool) -> None:
        self.live = bool(live)
        if self.live:
            with self._lock:
                self._sim.clear()
        self._publish({"type": "mode", "live": self.live})

    def to_config(self) -> Dict[str, Any]:
        devices = []
        for d in self.devices:
            e: Dict[str, Any] = {"name": d.name, "ip": d.ip, "port": d.port, "enabled": d.enabled}
            if d.monitor:
                e["monitor"] = True
            if d.password:
                e["password"] = d.password
            if d.timeout != 3.0:
                e["timeout"] = d.timeout
            devices.append(e)
        return {"devices": devices, "groups": {g: list(m) for g, m in self.groups.items()},
                "poll": {"interval": self.poll_interval, "slow_interval": self.slow_interval,
                         "offline_interval": self.offline_interval}}

    # ------------------------------------------------------------ status
    def _snapshot(self, dev: KiPro, slow: bool) -> Status:
        with self._lock:
            prev = self._status.get(dev.name)
        with dev.poll_lock:          # not dev.lock: a slow poll must never delay a STOP command
            try:
                st = dev.snapshot(previous=prev, slow=slow)
            except KiProError as exc:
                st = Status(name=dev.name, online=False, error=str(exc), updated=time.time())
            except Exception as exc:
                st = Status(name=dev.name, online=False, updated=time.time(),
                            error=f"{type(exc).__name__}: {exc}")
        with self._lock:
            st = self._overlay(st)
            self._status[dev.name] = st
        if st.changed_from(prev):
            self._publish({"type": "status", "device": dev.name, "status": st.to_dict()})
        return st

    def statuses(self) -> Dict[str, Status]:
        """Latest known status of every unit (from the poller or earlier refreshes)."""
        with self._lock:
            return {d.name: self._status.get(d.name) or
                    Status(name=d.name, online=False, error="not polled yet")
                    for d in self.devices}

    def refresh(self, names: Optional[Sequence[str]] = None,
                group: Optional[str] = None) -> Dict[str, Status]:
        """Read fresh status from the selected units now (in parallel)."""
        devices = [d for d in self.select(names, group) if d.enabled or d.monitor]
        if not devices:
            return {}
        with ThreadPoolExecutor(max_workers=len(devices)) as pool:
            futures = [(d.name, pool.submit(self._snapshot, d, True)) for d in devices]
        return {name: fut.result() for name, fut in futures}

    # ------------------------------------------------------------ polling
    def start_polling(self) -> None:
        if self._threads:
            return
        self._stop = threading.Event()
        for dev in (d for d in self.devices if d.enabled or d.monitor):
            t = threading.Thread(target=self._poll_loop, args=(dev, self._stop),
                                 name=f"poll-{dev.name}", daemon=True)
            t.start()
            self._threads.append(t)

    def stop_polling(self, wait: float = 2.0) -> None:
        """Signal the poll threads and wait up to `wait` seconds in total (they are daemon threads)."""
        self._stop.set()
        deadline = time.monotonic() + wait
        for t in self._threads:
            t.join(timeout=max(0.0, deadline - time.monotonic()))
        self._threads = []

    def _poll_loop(self, dev: KiPro, stop: threading.Event) -> None:
        last_slow = 0.0
        while not stop.is_set():
            slow = (time.monotonic() - last_slow) >= self.slow_interval
            st = self._snapshot(dev, slow)
            if slow and st.online:
                last_slow = time.monotonic()
            stop.wait(self.poll_interval if st.online else self.offline_interval)

    def close(self) -> None:
        self.stop_polling()

    def __enter__(self) -> "Fleet":
        return self

    def __exit__(self, *exc: Any) -> None:
        self.close()

    # ------------------------------------------------------------ events
    def subscribe(self, maxsize: int = 500) -> "queue.Queue[Dict[str, Any]]":
        """Get a queue of events: {'type': 'status'|'command', ...}. Call unsubscribe() when done.

        A consumer that falls behind loses events rather than blocking the poller.
        """
        q: "queue.Queue[Dict[str, Any]]" = queue.Queue(maxsize)
        with self._lock:
            self._subs.add(q)
        return q

    def unsubscribe(self, q: "queue.Queue[Dict[str, Any]]") -> None:
        with self._lock:
            self._subs.discard(q)

    def _publish(self, event: Dict[str, Any]) -> None:
        event["ts"] = time.time()
        with self._lock:
            subs = list(self._subs)
        for q in subs:
            try:
                q.put_nowait(event)
            except queue.Full:
                pass

# ========================================================================
# bridge: HTTP + Server-Sent Events
# ========================================================================

log = logging.getLogger("kipro.bridge")
MAX_BODY = 64 * 1024
DEFAULT_PORT = 5556
PORT_TRIES = 20          # how many consecutive ports to try if the requested one is busy
MAX_CONNECTIONS = 64          # simultaneous HTTP connections (each one costs a thread)
MAX_EVENT_STREAMS = 16        # simultaneous browser tabs listening for live status
AUTH_FAIL_LIMIT, AUTH_FAIL_WINDOW = 10, 60.0
LOOPBACK = ("127.0.0.1", "localhost", "::1")
STATIC_TYPES = {".html", ".css", ".js", ".svg", ".png", ".jpg", ".jpeg", ".gif", ".ico", ".webp",
                ".woff", ".woff2", ".txt", ".map"}


class _HttpError(Exception):
    def __init__(self, status: int, message: str):
        super().__init__(message)
        self.status, self.message = status, message


class _Server(ThreadingHTTPServer):
    daemon_threads = True
    # On Windows SO_REUSEADDR lets another program bind the same port and steal connections.
    allow_reuse_address = os.name != "nt"

    def __init__(self, *args: Any, **kwargs: Any):
        self._slots = threading.BoundedSemaphore(MAX_CONNECTIONS)
        super().__init__(*args, **kwargs)

    def server_bind(self) -> None:
        if os.name == "nt" and hasattr(socket, "SO_EXCLUSIVEADDRUSE"):
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
        super().server_bind()

    def process_request(self, request: Any, client_address: Any) -> None:
        if not self._slots.acquire(blocking=False):      # too many open connections: drop this one
            self.shutdown_request(request)
            return
        super().process_request(request, client_address)

    def process_request_thread(self, request: Any, client_address: Any) -> None:
        try:
            super().process_request_thread(request, client_address)
        finally:
            self._slots.release()


def _host_only(header: str) -> str:
    """'localhost:5556' -> 'localhost', '[::1]:5556' -> '::1'."""
    h = header.strip().lower()
    if h.startswith("["):
        return h[1:h.find("]")] if "]" in h else h
    return h.rsplit(":", 1)[0] if h.count(":") == 1 else h


class Bridge:
    def __init__(self, fleet: Fleet, host: str = "127.0.0.1", port: int = DEFAULT_PORT, *,
                 token: Optional[str] = None, cors_origin: Optional[str] = None,
                 static_dir: Optional[str] = None, allow_raw: bool = False,
                 keepalive: float = 15.0, config_path: Optional[str] = None,
                 exit_when_ui_closes: bool = False, exit_grace: float = 10.0,
                 allowed_hosts: Sequence[str] = (), insecure: bool = False):
        self.fleet, self.host, self.port = fleet, host, port
        self.token, self.cors_origin, self.allow_raw = token or None, cors_origin, allow_raw
        self.static_dir = Path(static_dir or Path(__file__).with_name("index.html")).resolve()
        self.config_path = config_path
        self.keepalive = keepalive
        self.stopping = threading.Event()
        self.exit_event = threading.Event()        # set when the program should quit
        self.exit_reason = ""
        # Only a loopback-bound bridge may quit when its tab closes: a remote viewer closing
        # their tab must not shut down the machine that controls the units.
        self.loopback = host in LOOPBACK
        self.exit_when_ui_closes = exit_when_ui_closes and self.loopback
        self.exit_grace = exit_grace
        # DNS-rebinding defence: with no token, only answer requests addressed to these hosts.
        self.allowed_hosts = None if (self.token or insecure or not self.loopback) else \
            {h.lower() for h in (*LOOPBACK, host, *allowed_hosts)}
        self._clients, self._ever_connected = 0, False
        self._clients_lock = threading.Lock()
        self._reload_lock = threading.Lock()
        self._auth_fails: Dict[str, List[float]] = {}
        self._auth_lock = threading.Lock()
        self._exit_timer: Optional[threading.Timer] = None
        self._server: Optional[_Server] = None
        self._thread: Optional[threading.Thread] = None

    def auth_blocked(self, ip: str) -> bool:
        now = time.monotonic()
        with self._auth_lock:
            fails = [t for t in self._auth_fails.get(ip, []) if now - t < AUTH_FAIL_WINDOW]
            self._auth_fails[ip] = fails
            return len(fails) >= AUTH_FAIL_LIMIT

    def auth_failed(self, ip: str) -> None:
        with self._auth_lock:
            if len(self._auth_fails) > 1000:
                self._auth_fails.clear()
            self._auth_fails.setdefault(ip, []).append(time.monotonic())

    @property
    def url(self) -> str:
        host = f"[{self.host}]" if ":" in self.host else self.host
        return f"http://{host}:{self.port}"

    def start(self) -> None:
        """Start polling and serving in background threads."""
        bridge = self

        class Handler(_Handler):
            pass
        Handler.bridge = bridge
        # If the port is taken (e.g. another copy is running), try the next ones: 5556, 5557, 5558, ...
        wanted, last_exc = self.port, None
        for port in ([wanted] if wanted == 0 else range(wanted, min(wanted + PORT_TRIES, 65536))):
            try:
                self._server = _Server((self.host, port), Handler)
                break
            except OSError as exc:
                last_exc = exc
        else:
            raise last_exc
        self.port = self._server.server_address[1]      # real port if 0 was requested
        if wanted and self.port != wanted:
            print(f"Port {wanted} is in use - using {self.port} instead.")
        self.stopping.clear()
        self.fleet.start_polling()
        self._thread = threading.Thread(target=self._server.serve_forever,
                                        name="kipro-bridge", daemon=True)
        self._thread.start()

    def reload(self, cfg: Dict[str, Any]) -> None:
        """Validate and save a new device config, then swap in a fresh Fleet."""
        with self._reload_lock:                       # two saves at once must not interleave
            new = Fleet.from_config(cfg)              # raises ConfigError before anything changes
            new.live = self.fleet.live
            if self.config_path:
                _write_private(self.config_path, json.dumps(cfg, indent=2))
            old, self.fleet = self.fleet, new
            old._publish({"type": "reload"})          # tells open event streams to reconnect
            old.stop_polling()
            new.start_polling()

    def stop(self) -> None:
        """Close the listening socket and stop polling. Safe to call twice."""
        if self.stopping.is_set():
            return
        self.stopping.set()
        if self._exit_timer:
            self._exit_timer.cancel()
        if self._server:
            self._server.shutdown()
            self._server.server_close()
        self.fleet.stop_polling()

    def request_exit(self, reason: str = "") -> None:
        """Ask whoever runs the bridge (main loop) to shut down."""
        self.exit_reason = self.exit_reason or reason
        self.exit_event.set()

    def client_connected(self) -> bool:
        """Register a live-status stream. False if too many are already open."""
        with self._clients_lock:
            if self._clients >= MAX_EVENT_STREAMS:
                return False
            self._clients += 1
            self._ever_connected = True
            if self._exit_timer:
                self._exit_timer.cancel()
                self._exit_timer = None
            return True

    def client_disconnected(self) -> None:
        """When the last web UI goes away, exit after `exit_grace` seconds (a page reload reconnects)."""
        with self._clients_lock:
            self._clients = max(0, self._clients - 1)
            if self._clients or self.stopping.is_set() or not (self.exit_when_ui_closes and self._ever_connected):
                return
            self._exit_timer = threading.Timer(self.exit_grace, self._exit_if_idle)
            self._exit_timer.daemon = True
            self._exit_timer.start()

    def _exit_if_idle(self) -> None:
        with self._clients_lock:
            idle = self._clients == 0
        if idle:
            self.request_exit("the web UI was closed")


class _Handler(BaseHTTPRequestHandler):
    bridge: Bridge
    server_version = "KiProBridge/1.0"
    timeout = 30            # a client that stalls mid-request can't hold a thread forever

    def log_message(self, fmt: str, *args: Any) -> None:
        line = re.sub(r"(token=)[^&\s]*", r"\1***", fmt % args)    # never log the bearer token
        log.debug("%s - %s", self.address_string(), line)

    def _security_headers(self) -> None:
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")                # no clickjacking of REC/STOP/Exit
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Content-Security-Policy",
                         "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; "
                         "connect-src 'self'; img-src 'self' data:; base-uri 'none'; "
                         "form-action 'none'; frame-ancestors 'none'")

    def _guard(self, method: str) -> None:
        """Reject requests a malicious web page could cause the user's browser to make."""
        b = self.bridge
        host = self.headers.get("Host", "")
        if b.allowed_hosts is not None and _host_only(host) not in b.allowed_hosts:
            raise _HttpError(403, "unexpected Host header")        # DNS rebinding
        origin = self.headers.get("Origin")
        if origin:                                                  # browsers always send it cross-origin
            allowed = b.cors_origin
            same = urlparse(origin).netloc.lower() == host.strip().lower()
            if not same and not (allowed and (allowed == "*" or allowed == origin)):
                raise _HttpError(403, "cross-origin request refused")   # CSRF
        if method in ("POST", "PUT"):
            ctype = (self.headers.get("Content-Type") or "").split(";")[0].strip().lower()
            if ctype != "application/json":
                raise _HttpError(415, "Content-Type must be application/json")

    # ---- plumbing
    def do_GET(self) -> None:
        self._handle("GET")

    def do_POST(self) -> None:
        self._handle("POST")

    def do_PUT(self) -> None:
        self._handle("PUT")

    def do_OPTIONS(self) -> None:
        self._handle("OPTIONS")

    def _cors(self) -> None:
        origin = self.bridge.cors_origin
        if origin:
            self.send_header("Access-Control-Allow-Origin", origin)
            self.send_header("Access-Control-Allow-Headers", "Content-Type, Authorization")
            self.send_header("Access-Control-Allow-Methods", "GET, POST, PUT, OPTIONS")
            if origin != "*":
                self.send_header("Vary", "Origin")

    def _send_json(self, status: int, obj: Any) -> None:
        body = json.dumps(obj).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self._security_headers()
        self._cors()
        self.end_headers()
        self.wfile.write(body)

    def _read_json(self) -> Dict[str, Any]:
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            raise _HttpError(400, "bad Content-Length")
        if length < 0:                      # read(-1) would block until the client hangs up
            raise _HttpError(400, "bad Content-Length")
        if length > MAX_BODY:
            raise _HttpError(413, "request body too large")
        raw = self.rfile.read(length) if length else b""
        try:
            data = json.loads(raw or b"{}")
        except ValueError:
            raise _HttpError(400, "body must be valid JSON")
        if not isinstance(data, dict):
            raise _HttpError(400, "body must be a JSON object")
        return data

    def _check_token(self, query: Dict[str, Any]) -> None:
        expected = self.bridge.token
        if not expected:
            return
        ip = self.client_address[0]
        if self.bridge.auth_blocked(ip):
            raise _HttpError(429, "too many failed attempts; wait a minute")
        supplied = ""
        auth = self.headers.get("Authorization", "")
        if auth.lower().startswith("bearer "):
            supplied = auth[7:].strip()
        elif "token" in query:                      # EventSource can't set headers
            supplied = query["token"][0]
        if not hmac.compare_digest(supplied.encode(), expected.encode()):
            self.bridge.auth_failed(ip)
            raise _HttpError(401, "missing or invalid token")

    def _handle(self, method: str) -> None:
        parsed = urlparse(self.path)
        path, query = parsed.path, parse_qs(parsed.query)
        try:
            if method == "OPTIONS":
                self.send_response(204)
                self._cors()
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            self._guard(method)
            if not path.startswith("/api/"):
                if method != "GET":
                    raise _HttpError(405, "method not allowed")
                return self._static(path)
            routes: Dict[tuple, Callable[[Dict[str, Any]], None]] = {
                ("GET", "/api/health"): self._health,
                ("GET", "/api/devices"): self._devices,
                ("GET", "/api/groups"): self._groups,
                ("GET", "/api/status"): self._status,
                ("GET", "/api/actions"): self._actions,
                ("GET", "/api/events"): self._events,
                ("POST", "/api/command"): self._command,
                ("GET", "/api/config"): self._config_get,
                ("PUT", "/api/config"): self._config_put,
                ("POST", "/api/mode"): self._mode,
                ("POST", "/api/shutdown"): self._shutdown,
            }
            handler = routes.get((method, path))
            if handler is None:
                if any(p == path for _, p in routes):
                    raise _HttpError(405, "method not allowed")
                raise _HttpError(404, "not found")
            if path != "/api/health":
                self._check_token(query)
            handler(query)
        except _HttpError as exc:
            self._send_json(exc.status, {"error": exc.message})
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception:
            log.exception("unhandled error for %s %s", method, self.path)
            try:
                self._send_json(500, {"error": "internal error"})
            except OSError:
                pass

    # ---- endpoints
    def _health(self, query: Dict[str, Any]) -> None:
        self._send_json(200, {"ok": True, "devices": len(self.bridge.fleet.devices)})

    def _devices(self, query: Dict[str, Any]) -> None:
        fleet = self.bridge.fleet
        statuses = fleet.statuses()
        self._send_json(200, {"devices": [
            {"name": d.name, "ip": d.ip, "port": d.port, "auth": bool(d.password), "enabled": d.enabled, "monitor": d.monitor,
             "groups": fleet.groups_of(d.name), "status": statuses[d.name].to_dict()}
            for d in fleet.devices]})

    def _groups(self, query: Dict[str, Any]) -> None:
        self._send_json(200, {"groups": self.bridge.fleet.groups})

    def _status(self, query: Dict[str, Any]) -> None:
        fleet = self.bridge.fleet
        statuses = fleet.refresh() if query.get("refresh", ["0"])[0] in ("1", "true") \
            else fleet.statuses()
        self._send_json(200, {"statuses": {n: s.to_dict() for n, s in statuses.items()}})

    def _actions(self, query: Dict[str, Any]) -> None:
        self._send_json(200, {"actions": [a.describe() for a in ACTIONS.values()
                                          if self.bridge.allow_raw or not a.raw]})

    def _command(self, query: Dict[str, Any]) -> None:
        body = self._read_json()
        action = body.get("action")
        if not isinstance(action, str) or action not in ACTIONS:
            raise _HttpError(400, f"unknown action {action!r}")
        if ACTIONS[action].raw and not self.bridge.allow_raw:
            raise _HttpError(403, f"'{action}' (raw parameter access) is disabled on this bridge")
        targets, group, everyone = body.get("targets"), body.get("group"), body.get("all") is True
        if targets is not None and (not isinstance(targets, list) or
                                    not all(isinstance(t, str) for t in targets)):
            raise _HttpError(400, "'targets' must be a list of device names")
        if group is not None and not isinstance(group, str):
            raise _HttpError(400, "'group' must be a string")
        if not (targets or group or everyone):
            raise _HttpError(400, "choose 'targets', 'group', or set \"all\": true")
        if everyone and (targets or group):
            raise _HttpError(400, "'all' can't be combined with 'targets' or 'group'")
        args = body.get("args") or {}
        if not isinstance(args, dict):
            raise _HttpError(400, "'args' must be an object")
        try:
            results = self.bridge.fleet.perform(action, args, names=None if everyone else
                                                (targets or None), group=group)
        except (ActionError, FleetError) as exc:
            raise _HttpError(400, str(exc))
        self._send_json(200, {"action": action, "ok": all(r.ok for r in results.values()),
                              "results": {n: r.to_dict() for n, r in results.items()}})

    def _config_get(self, query: Dict[str, Any]) -> None:
        fleet = self.bridge.fleet
        cfg = fleet.to_config()
        for d in cfg["devices"]:
            d["has_password"] = "password" in d
            d.pop("password", None)                     # passwords are never sent to the browser
        cfg.update(live=fleet.live, editable=bool(self.bridge.config_path), max_units=MAX_UNITS)
        self._send_json(200, cfg)

    def _config_put(self, query: Dict[str, Any]) -> None:
        if not self.bridge.config_path:
            raise _HttpError(409, "bridge was started without a config file; settings are read-only")
        body = self._read_json()
        devs = body.get("devices")
        if not isinstance(devs, list) or not all(isinstance(d, dict) for d in devs):
            raise _HttpError(400, "'devices' must be a list of objects")
        if not 1 <= len(devs) <= MAX_UNITS:
            raise _HttpError(400, f"configure between 1 and {MAX_UNITS} units")
        cfg = self.bridge.fleet.to_config()
        old = {d["name"]: d for d in cfg["devices"]}
        new_devs = []
        seen: Dict[Tuple[str, int], str] = {}
        blanked: List[str] = []
        renamed: Dict[str, str] = {}
        for i, d in enumerate(devs):
            name, ip, port, enabled = d.get("name"), d.get("ip"), d.get("port", 80), d.get("enabled", True)
            monitor = d.get("monitor", False)
            if not isinstance(name, str) or not _NAME_RE.match(name):
                raise _HttpError(400, f"unit {i + 1}: name must be 1-40 characters without control characters or <>\"'&")
            if not isinstance(ip, str) or (ip.strip() and not valid_host(ip.strip())):
                raise _HttpError(400, f"{name}: IP address must be blank or a plain IP or hostname (no http://, path or port)")
            if isinstance(port, bool) or not isinstance(port, int) or not 1 <= port <= 65535:
                raise _HttpError(400, f"{name}: port must be a whole number from 1 to 65535")
            if not isinstance(enabled, bool) or not isinstance(monitor, bool):
                raise _HttpError(400, f"{name}: 'enabled' and 'monitor' must be true or false")
            ip = ip.strip().strip("[]")
            # Blank IP = parked unit. A repeat of an earlier unit's IP:port is blanked too (first one wins).
            if ip:
                first = seen.setdefault((ip.lower(), port), name)
                if first != name:
                    ip = ""
                    blanked.append(name)
            if not ip:
                enabled = monitor = False
            # The UI sends 'orig' = the unit's name before editing, so renaming keeps its settings.
            orig = d.get("orig") if isinstance(d.get("orig"), str) else name
            keep = old.get(orig, {})
            if orig != name and orig in old:
                renamed[orig] = name
            entry = {"name": name, "ip": ip, "port": port, "enabled": enabled}
            if monitor and not enabled:
                entry["monitor"] = True
            pw = d.get("password")
            if pw is not None and not isinstance(pw, str):
                raise _HttpError(400, f"{name}: password must be text")
            # Blank = keep the stored password, but never hand it to a different host:
            # changing the IP/port requires typing the password again.
            if not pw and keep.get("ip") == ip and keep.get("port") == port:
                pw = keep.get("password")
            if pw:
                entry["password"] = pw
            if "timeout" in keep:
                entry["timeout"] = keep["timeout"]
            new_devs.append(entry)
        names = {d["name"] for d in new_devs}
        cfg["devices"] = new_devs
        cfg["groups"] = {g: [renamed.get(m, m) for m in ms if renamed.get(m, m) in names]
                         for g, ms in cfg["groups"].items()}
        try:
            if "interval" in body:
                iv = float(body["interval"])
                if not math.isfinite(iv):
                    raise ValueError("poll interval must be a finite number")
                cfg["poll"]["interval"] = min(60.0, max(0.2, iv))
            self.bridge.reload(cfg)
        except (ConfigError, ValueError, TypeError) as exc:
            raise _HttpError(400, str(exc))
        except OSError as exc:
            raise _HttpError(500, f"could not save the config file: {exc}")
        self._send_json(200, {"ok": True, "blanked": blanked})

    def _mode(self, query: Dict[str, Any]) -> None:
        live = self._read_json().get("live")
        if not isinstance(live, bool):
            raise _HttpError(400, "'live' must be true or false")
        self.bridge.fleet.set_live(live)
        self._send_json(200, {"live": live})

    def _shutdown(self, query: Dict[str, Any]) -> None:
        self._send_json(200, {"ok": True})
        self.bridge.request_exit("Exit was requested from the web UI")

    def _client_gone(self) -> bool:
        """True once the browser has closed this event stream (checked without writing)."""
        try:
            readable, _, _ = select.select([self.connection], [], [], 0)
            return bool(readable) and not self.connection.recv(1, socket.MSG_PEEK)
        except (OSError, ValueError):
            return True

    def _sse(self, event: str, data: Any) -> None:
        self.wfile.write(f"event: {event}\ndata: {json.dumps(data)}\n\n".encode())
        self.wfile.flush()

    def _events(self, query: Dict[str, Any]) -> None:
        fleet = self.bridge.fleet
        if not self.bridge.client_connected():
            raise _HttpError(429, "too many open event streams")
        q = fleet.subscribe()
        try:
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Cache-Control", "no-cache")
            self.send_header("X-Accel-Buffering", "no")
            self._security_headers()
            self._cors()
            self.end_headers()
            self.close_connection = True
            self._sse("snapshot", {"type": "snapshot", "live": fleet.live,
                                   "statuses": {n: s.to_dict() for n, s in fleet.statuses().items()}})
            last_beat = time.monotonic()
            while not self.bridge.stopping.is_set():
                try:
                    event = q.get(timeout=min(1.0, self.bridge.keepalive))
                except queue.Empty:
                    if self._client_gone():
                        break
                    if time.monotonic() - last_beat >= self.bridge.keepalive:
                        self.wfile.write(b": keepalive\n\n")
                        self.wfile.flush()
                        last_beat = time.monotonic()
                    continue
                self._sse(event["type"], event)
                if event["type"] == "reload":
                    break
        except OSError:
            pass                                      # client went away
        finally:
            fleet.unsubscribe(q)
            self.bridge.client_disconnected()

    def _static(self, path: str) -> None:
        """Serve the web UI. A single file is served only at / and /index.html, so the config
        (with passwords) and this script sitting next to it are never exposed."""
        ui = self.bridge.static_dir
        if ui.is_file():
            if path not in ("/", "/index.html"):
                raise _HttpError(404, "not found")
            target = ui
        else:
            try:
                target = (ui / (unquote(path).lstrip("/") or "index.html")).resolve()
                if os.path.commonpath([str(ui), str(target)]) != str(ui):
                    raise _HttpError(404, "not found")           # path traversal attempt
                if target.is_dir():
                    target = target / "index.html"
                rel = target.relative_to(ui)
            except (ValueError, OSError):                        # e.g. embedded null byte
                raise _HttpError(404, "not found")
            # Only web assets: never devices.json, scripts, or hidden files, even if --ui points at
            # the folder that holds them.
            if (target.suffix.lower() not in STATIC_TYPES or any(x.startswith(".") for x in rel.parts)
                    or target.name.lower().startswith("devices")):
                raise _HttpError(404, "not found")
        if not target.is_file():
            raise _HttpError(404, "web UI not found: put index.html next to kipro_bridge.py or use --ui")
        body = target.read_bytes()
        ctype = mimetypes.guess_type(target.name)[0] or "application/octet-stream"
        self.send_response(200)
        self.send_header("Content-Type", ctype + ("; charset=utf-8" if ctype.startswith("text/") else ""))
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-cache")
        self._security_headers()
        self.end_headers()
        self.wfile.write(body)


# ========================================================================
# command line
# ========================================================================

EXAMPLE_CONFIG = {
    "devices": [{"name": "KP1", "ip": "192.168.1.101"},
                {"name": "KP2", "ip": "192.168.1.102", "password": "only-if-auth-is-enabled"},
                {"name": "KP3", "ip": "192.168.1.103", "port": 80}],
    "groups": {"stage": ["KP1", "KP2"], "backup": ["KP3"]},
    "poll": {"interval": 1.0, "slow_interval": 5.0, "offline_interval": 5.0},
}


def _describe(dev: KiPro, args: argparse.Namespace) -> None:
    """--params / --enum: read one unit's /desc.json."""
    try:
        descs = dev.descriptors()
    except KiProError as exc:
        sys.exit(f"{dev.name}: could not read desc.json: {exc}")
    print(f"[{dev.name} {dev.ip}]")
    if args.enum:
        d = descs.get(dev.pid(args.enum))
        if not d:
            sys.exit(f"No parameter '{args.enum}'. Try:  --params <part of the name>")
        print(f"{d['param_id']}  ({d.get('param_type')})  {d.get('param_name')}")
        for e in d.get("enum_values", []):
            print(f"  {e['value']:>4}  {e.get('text')}")
        return
    needle = (args.params or "").lower()
    rows = sorted((pid, d.get("param_type", ""), d.get("param_name", "")) for pid, d in descs.items()
                  if not needle or needle in str(pid).lower() or needle in str(d.get("param_name", "")).lower())
    for pid, ptype, pname in rows:
        print(f"  {pid:<50} {ptype:<8} {pname}")
    print(f"{len(rows)} parameter(s)")


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(prog="kipro_bridge.py", description="Web bridge for ganged control of AJA Ki Pro Ultra units.")
    ap.add_argument("--config", default=os.environ.get("KIPRO_CONFIG", "devices.json"),
                    help="devices file, editable from the UI (default: ./devices.json or $KIPRO_CONFIG)")
    ap.add_argument("--host", default="127.0.0.1", help="use 0.0.0.0 to allow other computers")
    ap.add_argument("--port", type=int, default=DEFAULT_PORT)
    ap.add_argument("--token", help="require this bearer token (or set $KIPRO_TOKEN)")
    ap.add_argument("--cors-origin", help="allow this browser origin (only if the UI is hosted elsewhere)")
    ap.add_argument("--ui", "--static", dest="ui", metavar="PATH",
                    help="index.html (or a folder) to serve; default: index.html next to this script")
    ap.add_argument("--live", action="store_true", help="start in LIVE mode (default: dry run, nothing sent)")
    ap.add_argument("--allow-raw", action="store_true", help="enable the raw get/set actions")
    ap.add_argument("--no-browser", action="store_true", help="do not open the web UI automatically")
    ap.add_argument("--keep-running", action="store_true", help="do not exit when the web UI is closed")
    ap.add_argument("--exit-grace", type=float, default=10.0, metavar="SEC",
                    help="seconds to wait after the last web UI closes before exiting (default 10)")
    ap.add_argument("--allowed-host", action="append", default=[], metavar="HOST",
                    help="extra Host name accepted when no token is set (e.g. a local DNS name); repeatable")
    ap.add_argument("--allow-insecure", action="store_true",
                    help="allow a non-local --host without --token (anyone on the network can control the units)")
    ap.add_argument("--init", action="store_true", help="write an example devices.json and exit")
    ap.add_argument("--params", nargs="?", const="", metavar="FILTER", help="list a unit's parameters and exit")
    ap.add_argument("--enum", metavar="PARAM", help="show a parameter's enum values and exit")
    ap.add_argument("--unit", metavar="NAME", help="unit for --params/--enum (default: first)")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args(argv)
    logging.basicConfig(level=logging.DEBUG if args.verbose else logging.WARNING)
    if args.init:
        if os.path.exists(args.config):
            sys.exit(f"{args.config} already exists; not overwriting.")
        _write_private(args.config, json.dumps(EXAMPLE_CONFIG, indent=2))
        print(f"Wrote {args.config} - edit it with your Ki Pro IP addresses.")
        return 0
    try:
        fleet = Fleet.from_config(args.config)
        if args.params is not None or args.enum:
            _describe(fleet.select([args.unit] if args.unit else None)[0], args)
            return 0
    except (ConfigError, FleetError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    if len(fleet.devices) > MAX_UNITS:
        print(f"error: at most {MAX_UNITS} units are supported", file=sys.stderr)
        return 2
    token = args.token or os.environ.get("KIPRO_TOKEN")
    if args.host not in LOOPBACK and not token:
        if not args.allow_insecure:
            print("error: refusing to listen on a non-local address without a token; anyone who can reach "
                  "this port could control your Ki Pros.\nSet $KIPRO_TOKEN (preferred over --token, which "
                  "shows in the process list) or pass --allow-insecure.", file=sys.stderr)
            return 2
        print("WARNING: listening on a non-local address without a token.", file=sys.stderr)
    fleet.live = args.live                      # the bridge starts in DRY RUN unless --live is given
    bridge = Bridge(fleet, args.host, args.port, token=token, cors_origin=args.cors_origin,
                    static_dir=args.ui, allow_raw=args.allow_raw, config_path=args.config,
                    exit_when_ui_closes=not args.keep_running, exit_grace=args.exit_grace,
                    allowed_hosts=args.allowed_host, insecure=args.allow_insecure)
    try:
        bridge.start()
    except OSError as exc:
        print(f"error: cannot listen on {args.host}:{args.port}-{args.port + PORT_TRIES - 1}: {exc}\n"
              "(use --port to pick a different range)", file=sys.stderr)
        return 2
    shown = "127.0.0.1" if args.host in ("0.0.0.0", "", "::") else args.host
    url = f"http://{f'[{shown}]' if ':' in shown else shown}:{bridge.port}/"
    print(f"Bridge listening on {bridge.url}  ({len(fleet.devices)} units, token {'on' if token else 'off'}, "
          f"{'LIVE' if args.live else 'DRY RUN'}, raw access {'on' if args.allow_raw else 'off'})")
    if not bridge.static_dir.exists():
        print(f"WARNING: web UI not found at {bridge.static_dir}", file=sys.stderr)
    elif not args.no_browser:
        print(f"Opening {url}")
        webbrowser.open(url)
    print("Ctrl-C or the Exit button stops the program" +
          ("; closing the browser tab does too." if bridge.exit_when_ui_closes else "."))
    try:
        while not bridge.exit_event.wait(0.5):      # short waits keep Ctrl-C responsive on Windows
            pass
        print(f"Exiting: {bridge.exit_reason}.")
    except KeyboardInterrupt:
        print("\nStopping...")
    finally:
        try:
            bridge.stop()
        except KeyboardInterrupt:                    # a second Ctrl-C: leave without a traceback
            pass
    print("Ki Pro bridge closed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
