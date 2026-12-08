import os
import json
import logging
import asyncio
import random
import time
from datetime import datetime, timedelta, timezone
from aiohttp import web

from telegram import Update
from telegram.error import RetryAfter, TimedOut, NetworkError
from telegram.ext import Application, MessageHandler, ContextTypes, filters

# ----------------------------------------------
#  TOKENS & MULTI-OWNER / SUDO CONFIG
# ----------------------------------------------
# Render Environment Variables:
# BOT_TOKEN = one bot token OR BOT_TOKENS = comma-separated tokens
# OWNER_ID = deployer's Telegram user ID (added without removing built-in owners)
# OWNER_NAME = optional fallback display name
# The two built-in owner IDs are intentionally preserved.
BUILTIN_OWNER_IDS = {8831661619, 9032431566}

_token_text = os.environ.get("BOT_TOKENS", "").strip()
if not _token_text:
    _token_text = os.environ.get("BOT_TOKEN", "").strip()
TOKENS = [token.strip() for token in _token_text.replace("\n", ",").split(",") if token.strip()]

DEPLOYER_OWNER_ID = os.environ.get("OWNER_ID", "").strip()
DEPLOYER_OWNER_ID = int(DEPLOYER_OWNER_ID) if DEPLOYER_OWNER_ID.lstrip("-").isdigit() else None
_env_owner_ids = {
    int(value.strip())
    for value in os.environ.get("OWNER_IDS", "").split(",")
    if value.strip().lstrip("-").isdigit()
}
OWNER_IDS = set(BUILTIN_OWNER_IDS) | _env_owner_ids
if DEPLOYER_OWNER_ID is not None:
    OWNER_IDS.add(DEPLOYER_OWNER_ID)

OWNER_DISPLAY_NAME = os.environ.get("OWNER_NAME", "OWNER").strip() or "OWNER"

STATE_FILE = "nc_state.json"
FORWARD_STATE_FILE = "forward_state.json"
GC_STATE_FILE = "known_gcs.json"
SUDO_STATE_FILE = "sudo_users.json"

# Minimal emojis (needed for NC title variation)
EMOJIS = ["🔥", "⚡", "💀", "🚀", "🌞", "✅", "💋", "😝"]

# Mode presets (seconds)
MODES = {
    "perma": {
        "label": "🛡️ PERMA (30-Day Safe)",
        "pace_label": "~1.3s / GC",
        "speed_label": "1.3s Safe (Perma)",
        "min_delay": 1.3,
        "max_delay": 15.0,
    },
    "turbo": {
        "label": "⚡ TURBO (0.72s War)",
        "pace_label": "~0.72s / GC",
        "speed_label": "0.72s Rocket (Zero-Flood)",
        "min_delay": 0.72,
        "max_delay": 15.0,
    },
}

IST = timezone(timedelta(hours=5, minutes=30))
START_TIME = time.monotonic()
START_DT_IST = datetime.now(IST)


# ----------------------------------------------
#  PERSISTENT STATE HELPERS
# ----------------------------------------------
def load_json_state(path: str, default):
    if os.path.exists(path):
        try:
            with open(path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return default


def save_json_state(path: str, payload):
    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(payload, f)
    except Exception as e:
        logging.error(f"State save error ({path}): {e}")


def format_uptime(seconds: float) -> str:
    total_sec = max(0, int(seconds))
    days, rem = divmod(total_sec, 86400)
    hours, rem = divmod(rem, 3600)
    minutes, secs = divmod(rem, 60)
    return f"{days} din, {hours} ghante, {minutes} minute, {secs} second"


def format_short_hours(seconds: float) -> str:
    total_sec = max(0, int(seconds))
    hours, rem = divmod(total_sec, 3600)
    minutes, secs = divmod(rem, 60)
    return f"{hours}h {minutes}m {secs}s"


def get_process_ram_mb() -> float:
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    kb = int(line.split()[1])
                    return round(kb / 1024.0, 2)
    except Exception:
        pass
    base = 28.0 + (len(bots) * 4.2) + (len(ctrl.active) * 1.1) + (len(ctrl.fwd_active) * 1.1)
    return round(base, 2)


def get_total_ram_mb() -> float:
    try:
        with open("/proc/meminfo", "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("MemTotal:"):
                    kb = int(line.split()[1])
                    return round(kb / 1024.0, 2)
    except Exception:
        pass
    return 512.0


def build_gauge(pct: float) -> str:
    pct = max(0.0, min(100.0, pct))
    filled = int(round((pct / 100.0) * 10))
    return "[" + ("■" * filled) + ("□" * (10 - filled)) + "]"


def next_6pm_ist(now_ist: datetime) -> datetime:
    target = now_ist.replace(hour=18, minute=0, second=0, microsecond=0)
    if now_ist >= target:
        target = target + timedelta(days=1)
    return target


# ----------------------------------------------
#  CONTROLLER
# ----------------------------------------------
class Controller:
    def __init__(self):
        self.active = {}
        self.stop_flags = {}
        self.saved_targets = load_json_state(STATE_FILE, {})

        self.fwd_active = {}
        self.fwd_stop_flags = {}
        self.saved_forwards = load_json_state(FORWARD_STATE_FILE, {})

        raw_sudos = load_json_state(SUDO_STATE_FILE, [])
        self.sudo_users = set(
            int(x) for x in raw_sudos if str(x).lstrip("-").isdigit()
        )

        self.mode = "perma"
        self.total_renames = 0
        self.total_forwards = 0
        self.last_clean_str = START_DT_IST.strftime("%d-%b %H:%M:%S IST")

    def save_sudos(self):
        save_json_state(SUDO_STATE_FILE, sorted(list(self.sudo_users)))

    def all_authorized_ids(self) -> set:
        return set(OWNER_IDS) | set(self.sudo_users)

    def is_owner(self, user_id: int) -> bool:
        return user_id in OWNER_IDS

    def is_authorized(self, user_id: int) -> bool:
        return user_id in OWNER_IDS or user_id in self.sudo_users

    def add_sudo(self, user_id: int) -> bool:
        if user_id in OWNER_IDS or user_id in self.sudo_users:
            return False
        self.sudo_users.add(user_id)
        self.save_sudos()
        return True

    def del_sudo(self, user_id: int) -> bool:
        if user_id in self.sudo_users:
            self.sudo_users.remove(user_id)
            self.save_sudos()
            return True
        return False

    def current_mode_cfg(self) -> dict:
        return MODES.get(self.mode, MODES["perma"])

    def set_mode(self, mode_name: str) -> bool:
        mode_name = mode_name.lower().strip()
        if mode_name in MODES:
            self.mode = mode_name
            return True
        return False

    # --- NC methods ---
    def start_chat(self, chat_id: int, target: str, persist: bool = True):
        self.stop_chat(chat_id, persist=False)
        self.active[chat_id] = {}
        self.stop_flags[chat_id] = {}
        for b in bots:
            tid = f"{b['id']}_{time.time()}_{random.randint(1, 99999)}"
            self.stop_flags[chat_id][tid] = False
            self.active[chat_id][tid] = asyncio.create_task(
                nc_loop(b['bot'], chat_id, target, tid)
            )
        if persist:
            self.saved_targets[str(chat_id)] = target
            save_json_state(STATE_FILE, self.saved_targets)

    def stop_chat(self, chat_id: int, persist: bool = True):
        if chat_id in self.active:
            for tid, task in list(self.active[chat_id].items()):
                self.stop_flags.setdefault(chat_id, {})[tid] = True
                task.cancel()
            del self.active[chat_id]
        if chat_id in self.stop_flags:
            del self.stop_flags[chat_id]
        if persist and str(chat_id) in self.saved_targets:
            del self.saved_targets[str(chat_id)]
            save_json_state(STATE_FILE, self.saved_targets)

    def stop_all_nc(self):
        for cid in list(self.active.keys()):
            self.stop_chat(cid, persist=False)
        self.saved_targets = {}
        save_json_state(STATE_FILE, self.saved_targets)

    def stop_all(self):
        self.stop_all_nc()
        self.stop_all_forwards()

    def should_stop(self, chat_id, task_id):
        return self.stop_flags.get(chat_id, {}).get(task_id, False)

    # --- Forward methods ---
    def start_forward(self, chat_id: int, from_chat_id: int, message_id: int, persist: bool = True):
        self.stop_forward(chat_id, persist=False)
        self.fwd_active[chat_id] = {}
        self.fwd_stop_flags[chat_id] = {}
        for b in bots:
            tid = f"fwd_{b['id']}_{time.time()}_{random.randint(1, 99999)}"
            self.fwd_stop_flags[chat_id][tid] = False
            self.fwd_active[chat_id][tid] = asyncio.create_task(
                forward_loop(b['bot'], chat_id, from_chat_id, message_id, tid)
            )
        if persist:
            self.saved_forwards[str(chat_id)] = {
                "from_chat_id": int(from_chat_id),
                "message_id": int(message_id),
            }
            save_json_state(FORWARD_STATE_FILE, self.saved_forwards)

    def stop_forward(self, chat_id: int, persist: bool = True):
        if chat_id in self.fwd_active:
            for tid, task in list(self.fwd_active[chat_id].items()):
                self.fwd_stop_flags.setdefault(chat_id, {})[tid] = True
                task.cancel()
            del self.fwd_active[chat_id]
        if chat_id in self.fwd_stop_flags:
            del self.fwd_stop_flags[chat_id]
        if persist and str(chat_id) in self.saved_forwards:
            del self.saved_forwards[str(chat_id)]
            save_json_state(FORWARD_STATE_FILE, self.saved_forwards)

    def stop_all_forwards(self):
        for cid in list(self.fwd_active.keys()):
            self.stop_forward(cid, persist=False)
        self.saved_forwards = {}
        save_json_state(FORWARD_STATE_FILE, self.saved_forwards)

    def should_stop_forward(self, chat_id, task_id):
        return self.fwd_stop_flags.get(chat_id, {}).get(task_id, False)

    def auto_purge_tick(self):
        now_ist = datetime.now(IST)
        if now_ist.hour == 18 and now_ist.minute == 0:
            stamp = now_ist.strftime("%d-%b %H:%M:%S IST")
            if self.last_clean_str != stamp:
                self.last_clean_str = stamp
                stale_nc = [k for k, v in self.active.items() if not v]
                for k in stale_nc:
                    del self.active[k]
                stale_fwd = [k for k, v in self.fwd_active.items() if not v]
                for k in stale_fwd:
                    del self.fwd_active[k]


ctrl = Controller()
bots = []
known_gcs = set(int(x) for x in load_json_state(GC_STATE_FILE, []) if str(x).lstrip("-").isdigit() and int(x) < 0)


def register_gc(chat_id: int):
    if isinstance(chat_id, int) and chat_id < 0:
        if chat_id not in known_gcs:
            known_gcs.add(chat_id)
            save_json_state(GC_STATE_FILE, sorted(list(known_gcs)))


def track_gc(update: Update):
    chat = update.effective_chat
    if chat and chat.type in ("group", "supergroup"):
        register_gc(chat.id)


def get_all_gc_ids() -> list:
    ids = set(known_gcs)
    for cid in list(ctrl.active.keys()) + list(ctrl.fwd_active.keys()):
        if isinstance(cid, int) and cid < 0:
            ids.add(cid)
    for cid_str in list(ctrl.saved_targets.keys()) + list(ctrl.saved_forwards.keys()):
        try:
            cid_int = int(cid_str)
            if cid_int < 0:
                ids.add(cid_int)
        except ValueError:
            pass
    return sorted(list(ids))


# ----------------------------------------------
#  HUD & CYBER ENGINE FORMATTERS
# ----------------------------------------------
def render_hud() -> str:
    cfg = ctrl.current_mode_cfg()
    active_nc_count = sum(1 for tasks in ctrl.active.values() if tasks)
    status_line = "🟢 ᴀᴄᴛɪᴠᴇ" if (active_nc_count > 0 or ctrl.fwd_active) else "⚪ ꜱᴛᴀɴᴅʙʏ"
    live_count = max(1, active_nc_count + sum(1 for tasks in ctrl.fwd_active.values() if tasks))

    used_mb = get_process_ram_mb()
    total_mb = get_total_ram_mb()
    est_monthly_gb = round((ctrl.total_renames * 0.0025) + 0.15, 2)

    return (
        "▛▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▀▜\n"
        f"   ⚡ 𝙆𝘼𝙔𝘼𝙈𝘼𝙏 𝙓 {OWNER_DISPLAY_NAME}  ⚡\n"
        "▙▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▄▟\n\n"
        f"  ◈ 𝐒𝐓𝐀𝐓𝐔𝐒 ▸ {status_line}\n"
        f"  ◈ 𝐆𝐄𝐀𝐑   ▸ {cfg['label']}\n"
        f"  ◈ 𝐏𝐀𝐂𝐄   ▸ {cfg['pace_label']} ({live_count} Live)\n"
        f"  ◈ 𝐃𝐀𝐓𝐀   ▸ {used_mb} MB / {total_mb:.0f} MB (~{est_monthly_gb}GB/mo)\n\n"
        "───〔 𝐐𝐔𝐈𝐂𝐊 𝐂𝐎𝐍𝐓𝐑𝐎𝐋𝐒 〕───\n"
        "  ▸ /start ⇝ Open Control Panel\n"
        "  ▸ /kayamat ⇝ Open Control Panel\n"
        "  ▸ /nc <name> ⇝ Fire NC Here\n"
        "  ▸ /nc <gc_id> - <name> ⇝ Remote GC Fire\n"
        "  ▸ /nc stop ⇝ Halt NC Here\n"
        "  ▸ /nc <gc_id> - stop ⇝ Remote GC Halt\n"
        "  ▸ /allgc <name> ⇝ Fire All GCs\n"
        "  ▸ /allgc stop ⇝ Halt All GCs\n"
        "  ▸ /mode perma ⇝ Safe Gear\n"
        "  ▸ /mode turbo ⇝ 0.72s War Gear\n"
        "  ▸ /listgc ⇝ Group Radar\n"
        "  ▸ /forword ⇝ Reply Msg Forward\n"
        "  ▸ /stopforward ⇝ Halt Forward\n"
        "  ▸ /addsudo <id> ⇝ Add Sudo (or Reply)\n"
        "  ▸ /delsudo <id> ⇝ Remove Sudo (or Reply)\n"
        "  ▸ /sudolist ⇝ View Owners & Sudos\n"
        "  ▸ /uptime ⇝ Hosted Uptime\n"
        "  ▸ /gc ⇝ Total GC Count\n\n"
        f"  👑 Hosted by KAYAMAT X {OWNER_DISPLAY_NAME}"
    )


def render_cyber_engine() -> str:
    cfg = ctrl.current_mode_cfg()
    now_ist = datetime.now(IST)
    next_clean = next_6pm_ist(now_ist)
    rem_clean = next_clean - now_ist

    used_ram = get_process_ram_mb()
    total_ram = max(1.0, get_total_ram_mb())
    free_ram = max(0.0, round(total_ram - used_ram, 2))
    used_pct = round((used_ram / total_ram) * 100.0, 1)
    gauge = build_gauge(used_pct)

    gc_ids = get_all_gc_ids()
    active_nc_count = sum(1 for tasks in ctrl.active.values() if tasks)
    registered_count = max(len(gc_ids), active_nc_count)
    elapsed_sec = time.monotonic() - START_TIME
    total_auth = len(ctrl.all_authorized_ids())

    return (
        f"◢█◣ ⟨ 𝙆𝘼𝙔𝘼𝙈𝘼𝙏 𝙓 {OWNER_DISPLAY_NAME} ⟩ ◢█◣\n"
        "❖═━•〔 𝐂𝐲𝐛𝐞𝐫 𝐄𝐧𝐠𝐢𝐧𝐞 𝐕3.0 〕•━═❖\n"
        "⚡ 𝐂𝐎𝐑𝐄 𝐒𝐓𝐀𝐓𝐔𝐒: ONLINE (24/7/365)\n\n"
        "╭─◆〔 𝐌𝐞𝐦𝐨𝐫𝐲 & 𝐒𝐭𝐨𝐫𝐚𝐠𝐞 〕\n"
        f"├─▹ 𝐔𝐬𝐞𝐝 𝐑𝐀𝐌: {used_ram} MB ({used_pct}%)\n"
        f"├─▹ 𝐅𝐫𝐞𝐞 𝐑𝐀𝐌: {free_ram} MB ({round(100.0 - used_pct, 1)}%)\n"
        f"├─▹ 𝐆𝐚𝐮𝐠𝐞: {gauge}\n"
        "╰─▹ 𝐃𝐢𝐬𝐤: 0.0 MB (Pure RAM)\n\n"
        "╭─◆〔 𝐀𝐮𝐭𝐨-𝐏𝐮𝐫𝐠𝐞 𝐒𝐲𝐬𝐭𝐞𝐦 〕\n"
        f"├─▹ 𝐋𝐚𝐬𝐭 𝐂𝐥𝐞𝐚𝐧: {ctrl.last_clean_str}\n"
        f"├─▹ 𝐍𝐞𝐱𝐭 𝐂𝐥𝐞𝐚𝐧: {next_clean.strftime('%d-%b %H:%M IST')} ({format_short_hours(rem_clean.total_seconds())} baaki)\n"
        "╰─▹ 𝐑𝐞𝐬𝐞𝐭 𝐂𝐲𝐜𝐥𝐞: Daily 6:00 PM IST\n\n"
        "╭─◆〔 𝐍𝐂 𝐌𝐚𝐭𝐫𝐢𝐱 𝐒𝐭𝐚𝐭𝐬 〕\n"
        f"├─▹ 𝐀𝐜𝐭𝐢𝐯𝐞 𝐆𝐂𝐬: {active_nc_count} / {registered_count} Registered\n"
        f"├─▹ 𝐓𝐨𝐭𝐚𝐥 𝐑𝐞𝐧𝐚𝐦𝐞𝐬: {ctrl.total_renames}\n"
        f"├─▹ 𝐒𝐩𝐞𝐞𝐝: {cfg['speed_label']}\n"
        f"├─▹ 𝐁𝐨𝐭 𝐂𝐡𝐚𝐢𝐧: {len(bots)} Active\n"
        f"├─▹ 𝐎𝐰𝐧𝐞𝐫 / 𝐒𝐮𝐝𝐨 𝐈𝐃𝐬: {total_auth} ({len(OWNER_IDS)} Owner, {len(ctrl.sudo_users)} Sudo)\n"
        f"╰─▹ 𝐔𝐩𝐭𝐢𝐦𝐞: {format_short_hours(elapsed_sec)}\n"
        f"❖═━•〔 Hosted by KAYAMAT X {OWNER_DISPLAY_NAME}〕•━═❖"
    )


# ----------------------------------------------
#  ADAPTIVE NC LOOP (Auto slow & fast, no timeout)
# ----------------------------------------------
async def nc_loop(bot, chat_id, text, task_id):
    cfg = ctrl.current_mode_cfg()
    delay = cfg["min_delay"]

    while True:
        try:
            if ctrl.should_stop(chat_id, task_id):
                break

            ctrl.auto_purge_tick()
            cfg = ctrl.current_mode_cfg()
            min_d = cfg["min_delay"]
            max_d = cfg["max_delay"]

            e = random.choice(EMOJIS)
            title = f"{e}{text}{e}"[:255]
            start_t = time.monotonic()

            try:
                await bot.set_chat_title(chat_id=chat_id, title=title)
                ctrl.total_renames += 1
                elapsed = time.monotonic() - start_t

                if elapsed > 1.5:
                    delay = min(max_d, max(min_d, delay * 1.4))
                else:
                    delay = max(min_d, delay * 0.85)

            except RetryAfter as r:
                wait_sec = float(getattr(r, "retry_after", 5)) + 1.0
                delay = min(max_d, max(min_d, delay * 1.5, wait_sec))
                await asyncio.sleep(wait_sec)
                continue

            except (TimedOut, NetworkError):
                delay = min(max_d, max(min_d, delay * 1.6))

            except Exception:
                delay = min(max_d, max(min_d, delay * 1.5))

            await asyncio.sleep(delay)

        except asyncio.CancelledError:
            break
        except Exception:
            await asyncio.sleep(2.0)


# ----------------------------------------------
#  ADAPTIVE FORWARD LOOP (Same delay logic as NC)
# ----------------------------------------------
async def forward_loop(bot, chat_id, from_chat_id, message_id, task_id):
    cfg = ctrl.current_mode_cfg()
    delay = cfg["min_delay"]

    while True:
        try:
            if ctrl.should_stop_forward(chat_id, task_id):
                break

            ctrl.auto_purge_tick()
            cfg = ctrl.current_mode_cfg()
            min_d = cfg["min_delay"]
            max_d = cfg["max_delay"]

            start_t = time.monotonic()
            try:
                await bot.forward_message(
                    chat_id=chat_id,
                    from_chat_id=from_chat_id,
                    message_id=message_id,
                )
                ctrl.total_forwards += 1
                elapsed = time.monotonic() - start_t

                if elapsed > 1.5:
                    delay = min(max_d, max(min_d, delay * 1.4))
                else:
                    delay = max(min_d, delay * 0.85)

            except RetryAfter as r:
                wait_sec = float(getattr(r, "retry_after", 5)) + 1.0
                delay = min(max_d, max(min_d, delay * 1.5, wait_sec))
                await asyncio.sleep(wait_sec)
                continue

            except (TimedOut, NetworkError):
                delay = min(max_d, max(min_d, delay * 1.6))

            except Exception:
                delay = min(max_d, max(min_d, delay * 1.5))

            await asyncio.sleep(delay)

        except asyncio.CancelledError:
            break
        except Exception:
            await asyncio.sleep(2.0)


# ----------------------------------------------
#  COMMAND PARSER & ROUTER
# ----------------------------------------------
def parse_remote_gc_arg(raw_arg: str):
    if " - " not in raw_arg:
        return None
    left, right = raw_arg.split(" - ", 1)
    left = left.strip()
    right = right.strip()
    if not right:
        return None
    try:
        gc_id = int(left)
        return gc_id, right
    except ValueError:
        return None


def extract_target_user_id(update: Update, args: list):
    if update.message and update.message.reply_to_message and update.message.reply_to_message.from_user:
        return update.message.reply_to_message.from_user.id
    if args:
        raw = args[0].strip()
        if raw.lstrip("-").isdigit():
            return int(raw)
    return None


async def router(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.message:
        return

    track_gc(update)
    user = update.effective_user

    text = update.message.text or ""
    parts = text.split(maxsplit=1)
    if not parts or not parts[0].startswith("/") or len(parts[0]) < 2:
        return

    cmd = parts[0][1:].split("@")[0].lower()
    raw_args = parts[1].strip() if len(parts) > 1 else ""
    args = raw_args.split() if raw_args else []

    # Public panel commands: anyone can view the menu, but control commands
    # below still require an authorized Owner or Sudo account.
    if cmd in ("start", "kayamat"):
        await update.message.reply_text(f"{render_hud()}\n\n{render_cyber_engine()}")
        return

    # Protect all operational commands.
    if not user or not ctrl.is_authorized(user.id):
        if text.startswith("/"):
            await update.message.reply_text("NORMIE NOT ALLOW")
        return

    if cmd == "addsudo":
        if not ctrl.is_owner(user.id):
            await update.message.reply_text("❌ Sirf Main Owner hi sudo add kar sakta hai.")
            return
        target_id = extract_target_user_id(update, args)
        if not target_id:
            await update.message.reply_text("Usage: /addsudo <user_id> ya kisi user ke message par reply karke /addsudo likho.")
            return
        if target_id in OWNER_IDS:
            await update.message.reply_text(f"ℹ️ User `{target_id}` pehle se Main Owner hai.")
            return
        if ctrl.add_sudo(target_id):
            await update.message.reply_text(f"✅ SUDO ADDED: {target_id}")
        else:
            await update.message.reply_text(f"ℹ️ User {target_id} pehle se Sudo list me hai.")

    elif cmd == "delsudo":
        if not ctrl.is_owner(user.id):
            await update.message.reply_text("❌ Sirf Main Owner hi sudo remove kar sakta hai.")
            return
        target_id = extract_target_user_id(update, args)
        if not target_id:
            await update.message.reply_text("Usage: /delsudo <user_id> ya kisi user ke message par reply karke /delsudo likho.")
            return
        if target_id in OWNER_IDS:
            await update.message.reply_text("❌ Main Owner ID ko /delsudo se nahi hata sakte.")
            return
        if ctrl.del_sudo(target_id):
            await update.message.reply_text(f"🗑️ SUDO REMOVED: {target_id}")
        else:
            await update.message.reply_text(f"⚠️ User {target_id} Sudo list me nahi mila.")

    elif cmd == "sudolist":
        owners_fmt = "\n".join([f"• `{oid}` (Main Owner)" for oid in sorted(OWNER_IDS)])
        if ctrl.sudo_users:
            sudos_fmt = "\n".join([f"• `{sid}` (Sudo)" for sid in sorted(ctrl.sudo_users)])
        else:
            sudos_fmt = "• Koi extra Sudo user nahi hai"
        await update.message.reply_text(
            f"👑 𝐎𝐖𝐍𝐄𝐑 & 𝐒𝐔𝐃𝐎 𝐋𝐈𝐒𝐓\n\n"
            f"Main Owners ({len(OWNER_IDS)}):\n{owners_fmt}\n\n"
            f"Sudo Users ({len(ctrl.sudo_users)}):\n{sudos_fmt}"
        )

    elif cmd == "nc":
        if not raw_args:
            await update.message.reply_text(
                "Usage:\n"
                "• /nc <name>\n"
                "• /nc <gc_id> - <name>\n"
                "• /nc stop\n"
                "• /nc <gc_id> - stop"
            )
            return

        if raw_args.lower() == "stop":
            chat_id = update.effective_chat.id
            if ctrl.active.get(chat_id) or str(chat_id) in ctrl.saved_targets:
                ctrl.stop_chat(chat_id, persist=True)
                await update.message.reply_text(f"🛑 NC HALTED HERE ({chat_id})")
            else:
                await update.message.reply_text("NO ACTIVE NC HERE")
            return

        remote = parse_remote_gc_arg(raw_args)
        if remote:
            target_gc_id, action_or_title = remote
            register_gc(target_gc_id)

            if action_or_title.lower() == "stop":
                if ctrl.active.get(target_gc_id) or str(target_gc_id) in ctrl.saved_targets:
                    ctrl.stop_chat(target_gc_id, persist=True)
                    await update.message.reply_text(f"🛑 REMOTE NC HALTED: {target_gc_id}")
                else:
                    await update.message.reply_text(f"NO ACTIVE NC IN GC: {target_gc_id}")
                return

            ctrl.start_chat(target_gc_id, action_or_title, persist=True)
            await update.message.reply_text(
                f"🔥 REMOTE NC FIRED: {target_gc_id} ⇝ {action_or_title} | {len(bots)} bots"
            )
            return

        chat_id = update.effective_chat.id
        ctrl.start_chat(chat_id, raw_args, persist=True)
        await update.message.reply_text(
            f"🔥 NC FIRED HERE: {raw_args} | {len(bots)} bots"
        )

    elif cmd == "allgc":
        if not raw_args:
            await update.message.reply_text("Usage: /allgc <name> ya /allgc stop")
            return

        if raw_args.lower() == "stop":
            ctrl.stop_all_nc()
            await update.message.reply_text("🛑 ALL GCs NC HALTED")
            return

        gc_ids = get_all_gc_ids()
        if not gc_ids:
            await update.message.reply_text("⚠️ Koi registered/known GC nahi mila abhi.")
            return

        for gid in gc_ids:
            ctrl.start_chat(gid, raw_args, persist=True)

        await update.message.reply_text(
            f"⚡ ALL GCs NC FIRED: {raw_args} | Total GCs: {len(gc_ids)} | {len(bots)} bots"
        )

    elif cmd == "mode":
        if not args:
            cfg = ctrl.current_mode_cfg()
            await update.message.reply_text(
                f"Current Mode: {cfg['label']} ({cfg['min_delay']}s)\n"
                "Usage: /mode perma ya /mode turbo"
            )
            return

        chosen = args[0].lower()
        if ctrl.set_mode(chosen):
            cfg = ctrl.current_mode_cfg()
            await update.message.reply_text(
                f"✅ MODE SWITCHED: {cfg['label']} | Pace: {cfg['min_delay']}s"
            )
        else:
            await update.message.reply_text("❌ Invalid mode. Use: /mode perma ya /mode turbo")

    elif cmd == "listgc":
        gc_ids = get_all_gc_ids()
        if not gc_ids:
            await update.message.reply_text("📡 Group Radar: Koi GC registered nahi hai.")
            return

        lines = ["📡 𝐆𝐑𝐎𝐔𝐏 𝐑𝐀𝐃𝐀𝐑 (Registered GCs)\n"]
        for idx, gid in enumerate(gc_ids, start=1):
            is_running = bool(ctrl.active.get(gid))
            state_badge = "🟢 LIVE" if is_running else "⚪ IDLE"
            title_info = ctrl.saved_targets.get(str(gid), "-")
            lines.append(f"{idx}. {state_badge} | ID: {gid} | NC: {title_info}")

        await update.message.reply_text("\n".join(lines))

    elif cmd == "stop":
        chat_id = update.effective_chat.id
        if ctrl.active.get(chat_id) or str(chat_id) in ctrl.saved_targets:
            ctrl.stop_chat(chat_id, persist=True)
            await update.message.reply_text("STOPPED")
        else:
            await update.message.reply_text("NO ACTIVE NC")

    elif cmd == "stopall":
        ctrl.stop_all()
        await update.message.reply_text("ALL STOPPED")

    elif cmd == "uptime":
        elapsed_total = time.monotonic() - START_TIME
        await update.message.reply_text(
            f"Bot Hosted Uptime:\n{format_uptime(elapsed_total)}"
        )

    elif cmd == "gc":
        gc_ids = get_all_gc_ids()
        await update.message.reply_text(f"Total GC: {len(gc_ids)}")

    elif cmd in ("forword", "forward"):
        replied = update.message.reply_to_message
        if not replied:
            await update.message.reply_text("Kisi message par reply karke /forword likho.")
            return

        target_chat_id = update.effective_chat.id
        from_chat_id = replied.chat.id if replied.chat else target_chat_id
        message_id = replied.message_id

        ctrl.start_forward(target_chat_id, from_chat_id, message_id, persist=True)
        await update.message.reply_text(
            f"FORWARD STARTED (Auto-Resume ON) | Msg ID: {message_id} | {len(bots)} bots"
        )

    elif cmd == "stopforward":
        target_chat_id = update.effective_chat.id
        if ctrl.fwd_active.get(target_chat_id) or str(target_chat_id) in ctrl.saved_forwards:
            ctrl.stop_forward(target_chat_id, persist=True)
            await update.message.reply_text("FORWARD STOPPED")
        else:
            await update.message.reply_text("NO ACTIVE FORWARD")


# ----------------------------------------------
#  KEEP-ALIVE WEB SERVER (Render timeout rokne ke liye)
# ----------------------------------------------
async def start_web_server():
    app = web.Application()
    app.router.add_get("/", lambda request: web.Response(text="OK - Bot Running"))
    app.router.add_get("/health", lambda request: web.Response(text="OK"))
    runner = web.AppRunner(app)
    await runner.setup()
    port = int(os.environ.get("PORT", 10000))
    site = web.TCPSite(runner, "0.0.0.0", port)
    await site.start()
    print(f"Web server active on port {port}")


# ----------------------------------------------
#  OWNER DISPLAY NAME
# ----------------------------------------------
async def resolve_owner_display_name():
    global OWNER_DISPLAY_NAME
    if not OWNER_IDS or not bots:
        return

    owner_id = DEPLOYER_OWNER_ID if DEPLOYER_OWNER_ID is not None else min(OWNER_IDS)
    for item in bots:
        try:
            owner_chat = await item["bot"].get_chat(owner_id)
            name = " ".join(
                part for part in [
                    getattr(owner_chat, "first_name", None),
                    getattr(owner_chat, "last_name", None)
                ] if part
            ).strip()
            if not name:
                name = getattr(owner_chat, "username", None)
            if name:
                OWNER_DISPLAY_NAME = name
                return
        except Exception as exc:
            logging.info("Owner name lookup unavailable: %s", exc)

    # Telegram may hide profile details until the owner has started the bot.
    OWNER_DISPLAY_NAME = os.environ.get("OWNER_NAME", str(owner_id)).strip() or str(owner_id)


# ----------------------------------------------
#  MAIN
# ----------------------------------------------
async def main():
    logging.basicConfig(level=logging.INFO)

    if not TOKENS:
        raise RuntimeError("Render Environment me BOT_TOKEN ya BOT_TOKENS set karo.")
    if not OWNER_IDS:
        raise RuntimeError("Built-in owner IDs ya Render OWNER_ID set karo.")

    await start_web_server()

    for tok in TOKENS:
        tok = tok.strip()
        if not tok or len(tok) < 10:
            continue
        try:
            app = Application.builder().token(tok).build()
            app.add_handler(MessageHandler(filters.ALL, router))
            await app.initialize()
            me = await app.bot.get_me()
            await app.start()
            if app.updater:
                await app.updater.start_polling(drop_pending_updates=True)
            bots.append({'id': me.id, 'bot': app.bot, 'app': app})
            print(f"Started @{me.username}")
        except Exception as e:
            print(f"Fail: {e}")

    print(f"\n{len(bots)} bots online | Owners: {OWNER_IDS} | Sudos: {ctrl.sudo_users}")

    # Auto-resume active NC tasks
    if bots and ctrl.saved_targets:
        for cid_str, target in list(ctrl.saved_targets.items()):
            try:
                cid = int(cid_str)
                register_gc(cid)
                ctrl.start_chat(cid, target, persist=False)
                print(f"Auto-resumed NC in chat {cid} -> {target}")
            except Exception as e:
                print(f"Auto-resume NC error for {cid_str}: {e}")

    # Auto-resume active Forward tasks
    if bots and ctrl.saved_forwards:
        for cid_str, info in list(ctrl.saved_forwards.items()):
            try:
                cid = int(cid_str)
                register_gc(cid)
                from_cid = int(info["from_chat_id"])
                msg_id = int(info["message_id"])
                ctrl.start_forward(cid, from_cid, msg_id, persist=False)
                print(f"Auto-resumed Forward in chat {cid} -> msg {msg_id}")
            except Exception as e:
                print(f"Auto-resume Forward error for {cid_str}: {e}")

    await asyncio.Event().wait()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        ctrl.stop_all()
        for b in bots:
            try:
                asyncio.create_task(b['app'].stop())
            except Exception:
                pass
        print("Shutdown")
