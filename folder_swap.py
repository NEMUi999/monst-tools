# -*- coding: utf-8 -*-
"""
LDPlayer データ入れ替えツール v7（絆メーター確認つき）
・上書き先 = LDPlayerのインスタンス3台（ADBで接続）
・バックアップ = Windowsのフォルダ（中に data10.bin などを入れておく）
・バックアップをクリック → 選んでいるインスタンスのアプリ内データを上書き
・「次のセットへ」→ 一覧を3つずつのセットとして、次のセットを1〜3台目にそれぞれ上書き
・スロットの「保存」→ そのインスタンスのアプリのデータを丸ごとバックアップとして取り込み
  （設定の「除外するもの」以外。バックアップフォルダの中の appdata フォルダに入ります）
・丸ごと形式のバックアップは、アプリのデータを丸ごと入れ替えます（除外したものはそのまま）
・古い形式（data10.binだけのフォルダ）は、そのファイルだけ上書きします
"""
import hashlib
import json
import os
import queue
import re
import secrets
import shutil
import socket
import stat
import subprocess
import sys
import tempfile
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import urllib.request
from urllib.parse import parse_qs, urlsplit

# ---------------------------------------------------------------- 自動更新(GitHubから新しい版を取ってくる)
# exeは「ランチャー」版(.pyを読み込んで動くもの)のときだけ、.pyを自分で置き換えられる。
UPDATE_BASE = "https://raw.githubusercontent.com/NEMUi999/monst-tools/main/"
UPDATE_NAME = "folder_swap"
FS_VERSION = "7.9"


def _vkey(v):
    try:
        return tuple(int(x) for x in str(v).strip().split("."))
    except Exception:
        return (0,)


def upd_fetch(name, timeout=20):
    req = urllib.request.Request((os.environ.get("MONST_UPDATE_BASE") or UPDATE_BASE) + name + "?t=%d" % int(time.time()),
                                 headers={"User-Agent": "monst-tools-updater", "Cache-Control": "no-cache"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


def upd_script_path():
    p = globals().get("__file__") or ""
    return p if p.lower().endswith(".py") and os.path.isfile(p) else ""


def upd_check(name, cur):
    """新しい版があるか確認する"""
    try:
        m = json.loads(upd_fetch("versions.json").decode("utf-8")).get(name) or {}
    except Exception as e:
        return {"ok": False, "msg": "更新を確認できませんでした(%s)" % type(e).__name__}
    latest = str(m.get("version", ""))
    return {"ok": True, "latest": latest, "sha": str(m.get("sha256", "")),
            "new": bool(latest) and _vkey(latest) > _vkey(cur), "can": bool(upd_script_path())}


def upd_apply(name, info):
    """新しい.pyをダウンロードして、今の.pyと入れ替える(元のファイルは .bak に残す)"""
    path = upd_script_path()
    if not path:
        return {"ok": False, "msg": "このexeは自動更新に対応していません(ランチャー版にしてください)"}
    try:
        data = upd_fetch(name + ".py", 90)
    except Exception as e:
        return {"ok": False, "msg": "ダウンロードできませんでした(%s)" % type(e).__name__}
    if info.get("sha") and hashlib.sha256(data).hexdigest() != info["sha"]:
        return {"ok": False, "msg": "ダウンロードしたファイルが一致しません(あとでもう一度)"}
    try:
        compile(data.decode("utf-8"), name + ".py", "exec")
    except Exception:
        return {"ok": False, "msg": "新しいファイルに問題があったため、更新しませんでした"}
    try:
        tmp = path + ".new"
        with open(tmp, "wb") as f:
            f.write(data)
        shutil.copy2(path, path + ".bak")
        os.replace(tmp, path)
    except Exception as e:
        return {"ok": False, "msg": "ファイルを置き換えられませんでした(%s)" % type(e).__name__}
    return {"ok": True}


def upd_restart():
    """自分をもう一度起動する(呼んだあと、このプロセスは終了させる)"""
    env = dict(os.environ)
    env.update({"MONST_RESTART_WAIT": "1", "MONST_JUST_UPDATED": "1", "PYINSTALLER_RESET_ENVIRONMENT": "1"})
    cmd = [sys.executable] + (sys.argv[1:] if getattr(sys, "frozen", False) else sys.argv)
    flags = (0x00000008 | 0x00000200) if os.name == "nt" else 0       # DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP
    subprocess.Popen(cmd, env=env, creationflags=flags, close_fds=True)


def app_icon_path(name):
    """アイコン(.ico)の場所を探す(exeに同梱 → exeのフォルダ → .pyのフォルダ)"""
    dirs = [getattr(sys, "_MEIPASS", ""), os.path.dirname(os.path.abspath(sys.executable)),
            os.path.dirname(os.path.abspath(globals().get("__file__") or "."))]
    for d in dirs:
        p = os.path.join(d, name + ".ico") if d else ""
        if p and os.path.isfile(p):
            return p
    return ""

CONFIG_PATH = Path.home() / ".folder_swap_config.json"
MAX_SLOTS = 3          # 台の設定は最大3台ぶん保存しておく
SLOT_COUNT = 3         # いま1セットに入れる台数（2 か 3。load_config / 切替で書き換わる）
DEFAULT_PKG = "jp.co.mixi.monsterstrike"
DEFAULT_FILES = "data10.bin"
REMOTE_TMP = "/data/local/tmp"
APP_LAUNCH_GAP = 30  # 3台起動時、モンストを起動する間隔（秒）。同時に起動すると重くなるため
# LDPlayerの窓のタイトル（窓の並べ替えに使う。台のシリアルごとに対応づける）
WINDOW_TITLE_BY_SERIAL = {"emulator-5554": "LDPlayer2", "emulator-5556": "LDPlayer3", "emulator-5558": "LDPlayer5"}
COMPACT_WIDTH = 400  # このツールの窓の幅（論理px）。右端に固定幅で置く
NO_WINDOW = 0x08000000 if sys.platform == "win32" else 0

SAFE_NAME = re.compile(r"^[A-Za-z0-9._-]+$")
SAFE_PKG = re.compile(r"^[A-Za-z0-9._]+$")


def safe_rel(path):
    """フォルダの中のファイルも指定できる名前か（files/abc.dat など）"""
    parts = path.split("/")
    return all(SAFE_NAME.match(p) and p not in (".", "..") for p in parts)


# ---------- ADB まわり ----------
def find_adb():
    if sys.platform == "win32":
        subs = (r"LDPlayer\LDPlayer9", r"Program Files\LDPlayer\LDPlayer9",
                r"Program Files (x86)\LDPlayer\LDPlayer9", r"LDPlayer9", r"Games\LDPlayer\LDPlayer9")
        for drive in "CDEFG":
            for sub in subs:
                p = Path(f"{drive}:\\{sub}\\adb.exe")
                if p.is_file():
                    return str(p)
    return shutil.which("adb") or ""


def run_adb(adb, args, timeout=30):
    p = subprocess.run([adb] + args, capture_output=True, stdin=subprocess.DEVNULL,
                       timeout=timeout, creationflags=NO_WINDOW)
    out = (p.stdout + p.stderr).decode("utf-8", "replace")
    return p.returncode, out


def list_devices(adb):
    _code, out = run_adb(adb, ["devices"], 15)
    devs = []
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[1] == "device":
            devs.append(parts[0])
    return devs


def su_shell(adb, serial, script, timeout=60):
    # 例: adb -s emulator-5554 shell "su -c '…'"
    return run_adb(adb, ["-s", serial, "shell", f"su -c '{script}'"], timeout)


FULL_DIR = "appdata"  # 丸ごとバックアップの中身を入れるフォルダ名
DEFAULT_EXCLUDE = "lib, cache, code_cache"


def target_files(settings):
    return [n for n in re.split(r"[,\s、，]+", settings.get("files", "")) if n]


def exclude_names(settings):
    return [n for n in re.split(r"[,\s、，]+", settings.get("exclude", "")) if n]


def dir_size(path):
    total = 0
    for p in Path(path).rglob("*"):
        try:
            if p.is_file():
                total += p.stat().st_size
        except OSError:
            pass
    return total


def fmt_size(n):
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{n:.0f}{unit}" if unit == "B" else f"{n:.1f}{unit}"
        n /= 1024


def explain_adb_error(out, serial):
    low = out.lower()
    if "not found" in low and ("device" in low or serial.lower() in low):
        return f"{serial} に接続できません。そのLDPlayerが起動しているか確認してください"
    if "offline" in low:
        return f"{serial} がオフラインです。LDPlayerを再起動してみてください"
    if "su: not found" in low or "permission denied" in low or "not allowed" in low:
        return "root権限で実行できませんでした。LDPlayerの設定で「ROOT権限」をオンにしてください"
    lines = [l.strip() for l in out.strip().splitlines() if l.strip()]
    keys = ("error", "fail", "does not exist", "denied", "no such", "cannot", "unable")
    hits = [l for l in lines if any(k in l.lower() for k in keys)]
    pick = hits[-1] if hits else (lines[-1] if lines else "ADBの実行に失敗しました")
    return pick[:200]


BAD_WIN = re.compile(r'[<>:"|?*\x00-\x1f]')


def bad_windows_name(rel):
    return any(BAD_WIN.search(part) or part.endswith((" ", ".")) for part in rel.split("/"))


def remote_files(adb, serial, root):
    """端末側フォルダ内のファイル一覧（相対パス）"""
    _c, out = su_shell(adb, serial, f"cd {root} && find . -type f", 300)
    return [l.strip()[2:] for l in out.splitlines() if l.strip().startswith("./")]


def parse_marks(out):
    res = {"OK": [], "NG": [], "MISS": [], "EMPTY": []}
    for line in out.splitlines():
        m = re.match(r"\s*FS(OK|NG|MISS|EMPTY):(\S+)", line)
        if m:
            res[m.group(1)].append(m.group(2))
    return res


# ---------- 保存場所（アプリのデータは3か所に分かれていることがある） ----------
# (キー, 端末側の場所, バックアップ内のフォルダ名, 表示名)
LOCS = (
    ("data", "/data/data/{pkg}", FULL_DIR, "内部"),
    ("de", "/data/user_de/0/{pkg}", "appdata_de", "DE"),
    ("ext", "/data/media/0/Android/data/{pkg}", "appdata_ext", "外部"),
)
LOC_KEYS = tuple(l[0] for l in LOCS)


def loc_info(k):
    return next(l for l in LOCS if l[0] == k)


def split_loc(name):
    """'de:shared_prefs' → ('de', 'shared_prefs')。場所が付いていなければ内部(data)"""
    if ":" in name:
        k, rest = name.split(":", 1)
        if k in LOC_KEYS:
            return k, rest
    return "data", name


def join_loc(k, rel):
    return rel if k == "data" else f"{k}:{rel}"


def pretty(name):
    k, rel = split_loc(name)
    return f"［{loc_info(k)[3]}］{rel}"


def include_names(settings):
    raw = set()
    for n in re.split(r"[,\s、，]+", settings.get("include", "")):
        k, rel = split_loc(n.strip())
        rel = rel.strip("/")
        if rel:
            raw.add((k, rel))
    out = []
    for k, rel in sorted(raw, key=lambda x: (LOC_KEYS.index(x[0]), x[1].count("/"), x[1])):
        if any(k == ok and (rel == orel or rel.startswith(orel + "/")) for ok, orel in out):
            continue  # 親フォルダを選んでいれば中身は不要
        out.append((k, rel))
    return [join_loc(k, rel) for k, rel in out]


def by_loc(include):
    g = {}
    for n in include:
        k, rel = split_loc(n)
        g.setdefault(k, []).append(rel)
    return {k: g[k] for k in LOC_KEYS if k in g}


def _loop(include, exclude, skip_links=False):
    """対象にするもの（include）があればそれだけ、なければ除外以外ぜんぶを回すループの頭"""
    link = '[ -L "$e" ] && continue; ' if skip_links else ""
    if include:
        return f'for e in {" ".join(include)}; do [ -e "$e" ] || [ -L "$e" ] || continue; {link}'
    return f'for e in * .[!.]*; do [ -e "$e" ] || [ -L "$e" ] || continue; {_skip_case(exclude)}; {link}'


def _skip_case(exclude):
    pat = "|".join(exclude) if exclude else "__none__"
    return f'case "$e" in {pat}) continue;; esac'


def is_full_backup(backup_dir):
    return any((Path(backup_dir) / l[2]).is_dir() for l in LOCS)


UI_HOOKS = {}   # テスト用: 画面の中の操作を外から呼べるようにする


def _natural_key(name):
    return [int(t) if t.isdigit() else t.lower() for t in re.split(r"(\d+)", name)]


def list_backup_candidates(parent, registered_paths):
    """親フォルダの中の、バックアップとして追加できるフォルダ一覧。[(フォルダ名, パス, 登録済みか)] を自然順で返す。
    丸ごと形式(appdataなど)か、中にファイルが入っているフォルダが対象"""
    out = []
    try:
        subs = [p for p in Path(parent).iterdir() if p.is_dir() and not p.name.startswith((".", "$"))]
    except OSError:
        return out
    reg = {os.path.normcase(os.path.abspath(x)) for x in registered_paths}
    for p in sorted(subs, key=lambda q: _natural_key(q.name)):
        try:
            ok = is_full_backup(p) or any(c.is_file() for c in p.iterdir())
        except OSError:
            ok = False
        if ok:
            out.append((p.name, str(p), os.path.normcase(os.path.abspath(str(p))) in reg))
    return out


def push_backup(adb, serial, pkg, backup_dir, names, launch, exclude, include=(), progress=None):
    """バックアップをアプリに入れる。新しい形式なら選んだもの（なければ内部を丸ごと）、古い形式なら指定ファイルだけ。"""
    src = Path(backup_dir)
    if not src.is_dir():
        return 0, "バックアップのフォルダが見つかりません", []
    if is_full_backup(src):
        return push_full(adb, serial, pkg, src, launch, exclude, include, progress or _noop)
    return push_files(adb, serial, pkg, src, names, launch)


def push_files(adb, serial, pkg, src, names, launch):
    files = [n for n in names if (src / n).is_file()]
    if not files:
        return 0, f"バックアップに {'・'.join(names)} が入っていません", []
    for n in files:
        code, out = run_adb(adb, ["-s", serial, "push", str(src / n), f"{REMOTE_TMP}/fs_{n}"], 120)
        if code != 0:
            return 0, explain_adb_error(out, serial), []
    base = f"/data/data/{pkg}"
    parts = [f"am force-stop {pkg}"]
    for n in files:
        parts.append(f"if [ -f {base}/{n} ]; then cat {REMOTE_TMP}/fs_{n} > {base}/{n} "
                     f"&& echo FSOK:{n} || echo FSNG:{n}; else echo FSMISS:{n}; fi; "
                     f"rm -f {REMOTE_TMP}/fs_{n}")
    if launch:
        parts.append(f"monkey -p {pkg} -c android.intent.category.LAUNCHER 1 >/dev/null 2>&1")
    code, out = su_shell(adb, serial, "; ".join(parts))
    marks = parse_marks(out)
    if not any(marks.values()):
        return 0, explain_adb_error(out, serial), []
    fails = [f"{n}：書き込みに失敗しました" for n in marks["NG"]]
    fails += [f"{n}：アプリ側にこのファイルがないので入れていません" for n in marks["MISS"]]
    return len(marks["OK"]), None, fails


BATCH_BYTES = 150 * 1024 * 1024  # 1回に運ぶ量（LDPlayer側の一時置き場があふれないように）
BATCH_FILES = 400
LIST_PATH = f"{REMOTE_TMP}/fs_list.txt"


def _noop(_text):
    pass


def push_text(adb, serial, lines, remote):
    """名前の一覧をファイルにしてLDPlayerに送る（長いコマンドはadbが受け付けないため）"""
    fd, path = tempfile.mkstemp(suffix=".txt")
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write("\n".join(lines) + "\n")
        code, out = run_adb(adb, ["-s", serial, "push", path, remote], 120)
    finally:
        try:
            os.remove(path)
        except OSError:
            pass
    return code == 0, out


def _parse_sizes(out):
    res = []
    for line in out.splitlines():
        m = re.match(r"\s*FSF:(\d+):(?:\./)?(.+)$", line.rstrip("\r"))
        if m:
            res.append((m.group(2), int(m.group(1))))
    return res


def remote_sizes(adb, serial, root, list_file=None):
    """端末側のファイル一覧と大きさ。list_file があれば、その一覧に書いたものの中だけ"""
    if list_file:
        head = f'cd {root} || exit 0; while IFS= read -r e; do [ -e "$e" ] || continue; [ -L "$e" ] && continue; '
        fast = head + f'find "$e" -type f -exec stat -c "FSF:%s:%n" {{}} + 2>/dev/null; done < {list_file}'
        slow = head + (f'find "$e" -type f | while IFS= read -r f; do echo "FSF:$(stat -c %s "$f"):$f"; done; '
                       f'done < {list_file}')
    else:
        fast = f'cd {root} || exit 0; find . -type f -exec stat -c "FSF:%s:%n" {{}} + 2>/dev/null'
        slow = (f'cd {root} || exit 0; find . -type f | while IFS= read -r f; do '
                f'echo "FSF:$(stat -c %s "$f"):$f"; done')
    _c, out = su_shell(adb, serial, fast, 600)
    got = _parse_sizes(out)
    if not got:
        _c, out = su_shell(adb, serial, slow, 1200)
        got = _parse_sizes(out)
    return got


def make_batches(files):
    batches, cur, size = [], [], 0
    for rel, s in files:
        if cur and (size + s > BATCH_BYTES or len(cur) >= BATCH_FILES):
            batches.append(cur)
            cur, size = [], 0
        cur.append((rel, s))
        size += s
    if cur:
        batches.append(cur)
    return batches


def resolve_items(adb, serial, base, rels, exclude):
    """対象のもの一覧。rels が無ければ直下の全部（除外・リンク以外）。場所が無ければ None"""
    if rels is not None:
        _c, out = su_shell(adb, serial, f'if [ -d {base} ]; then echo FSOK:dir; else echo FSMISS:dir; fi', 60)
        marks = parse_marks(out)
        if marks["MISS"]:
            return None
        if not marks["OK"]:
            raise RuntimeError(explain_adb_error(out, "LDPlayer"))
        return list(rels)
    _c, out = su_shell(adb, serial, f'cd {base} 2>/dev/null || {{ echo FSMISS:dir; exit 0; }}; '
                                    f'for e in * .[!.]*; do [ -e "$e" ] || continue; [ -L "$e" ] && continue; '
                                    f'echo "FSITEM:$e"; done; echo FSDONE', 60)
    if "FSMISS:dir" in out:
        return None
    if "FSDONE" not in out:
        raise RuntimeError(explain_adb_error(out, "LDPlayer"))
    names = [m.group(1) for m in re.finditer(r"FSITEM:(.+)", out)]
    return [n.strip("\r") for n in names if n.strip("\r") not in exclude]


def _space_error(out):
    low = out.lower()
    if "no space" in low or "enospc" in low:
        return "LDPlayerの空き容量が足りません。LDPlayerの設定でディスクを広げるか、不要なデータを消してください"
    return None


def force_rmtree(path, tries=6):
    """フォルダを確実に消す（読み取り専用やウイルス対策ソフトの一時ロックにも粘る）"""
    path = Path(path)

    def fix(func, p, _exc):
        try:
            os.chmod(p, stat.S_IWRITE)
            func(p)
        except Exception:
            pass

    for _ in range(tries):
        if not path.exists():
            return True
        try:
            if sys.version_info >= (3, 12):
                shutil.rmtree(path, onexc=fix)
            else:
                shutil.rmtree(path, onerror=fix)
        except Exception:
            pass
        if not path.exists():
            return True
        time.sleep(0.5)
    return not path.exists()


def new_stage(parent, prefix):
    """毎回別名の作業用フォルダを作る（前の作業用フォルダが消せなくても止まらない）"""
    parent = Path(parent)
    parent.mkdir(parents=True, exist_ok=True)
    for old in parent.glob(prefix.rstrip("_") + "*"):  # 前回の残りを片付ける（消せなければそのまま）
        if old.is_dir():
            force_rmtree(old, tries=1)
    return Path(tempfile.mkdtemp(prefix=prefix, dir=parent))


def _merge_into(src_root, target):
    """src_root の中身を target に移す（上書き）"""
    for p in sorted(Path(src_root).rglob("*")):
        if p.is_file():
            dst = Path(target) / p.relative_to(src_root)
            dst.parent.mkdir(parents=True, exist_ok=True)
            os.replace(p, dst)


def pull_loc(adb, serial, base, rels, exclude, target, tmp, progress=_noop, label=""):
    """1か所ぶんを少しずつ target フォルダに取り込む。(状態, 取れなかったもの or エラー文)"""
    items = resolve_items(adb, serial, base, rels, exclude)
    if items is None:
        return "missing", None
    target = Path(target)
    target.mkdir(parents=True, exist_ok=True)
    if not items:
        return "ok", []
    ok, out = push_text(adb, serial, items, LIST_PATH)
    if not ok:
        return "error", explain_adb_error(out, serial)
    progress(f"［{label}］ファイルの一覧を作っています…")
    files = remote_sizes(adb, serial, base, LIST_PATH)
    if not files:
        return "ok", []
    bad, err = pull_files(adb, serial, base, files, target, tmp, progress, label)
    if err:
        return "error", err
    if len(bad) == len(files):
        return "error", "取り込みに失敗しました（1つも取り出せませんでした）"
    return "ok", bad


def pull_files(adb, serial, base, files, target, tmp, progress=_noop, label=""):
    """files=[(相対パス, 大きさ)] を少しずつ target に取り込む。(取れなかったもの, エラー文 or None)"""
    target = Path(target)
    target.mkdir(parents=True, exist_ok=True)
    total = sum(s for _r, s in files)
    free = shutil.disk_usage(target).free
    if free < total * 1.05 + 50 * 1024 * 1024:
        return [], f"パソコンの空き容量が足りません（必要 約{fmt_size(total)}／空き {fmt_size(free)}）"
    bad, done = [], 0
    batch_list = f"{REMOTE_TMP}/fs_batch.txt"
    for batch in make_batches(files):
        ok, out = push_text(adb, serial, [r for r, _s in batch], batch_list)
        if not ok:
            return bad, explain_adb_error(out, serial)
        script = (f'T={tmp}; B={base}; rm -rf $T; mkdir -p $T; cd $B || {{ echo FSNG:cd; exit 0; }}; '
                  f'while IFS= read -r f; do [ -f "$f" ] || continue; mkdir -p "$T/$(dirname "$f")"; '
                  f'cp "$f" "$T/$f" || echo FSNG:cp; done < {batch_list}; '
                  f'chown -R 2000:2000 $T; chmod -R a+rwX $T; echo FSOK:batch')
        _c, out = su_shell(adb, serial, script, 900)
        if "FSOK:batch" not in out or ("FSNG:cp" in out and _space_error(out)):
            su_shell(adb, serial, f"rm -rf {tmp}")
            return bad, _space_error(out) or explain_adb_error(out, serial)
        stage = new_stage(target.parent, f"_stage_{target.name}_")
        _c, pout = run_adb(adb, ["-s", serial, "pull", tmp, str(stage)], 3600)
        inner = stage / Path(tmp).name
        src_root = inner if inner.is_dir() and len(list(stage.iterdir())) == 1 else stage
        _merge_into(src_root, target)
        force_rmtree(stage)
        # 取れていない・大きさが違うものは1つずつ取り直す
        for rel, size in batch:
            p = target / rel
            if p.is_file() and p.stat().st_size == size:
                continue
            if bad_windows_name(rel):
                bad.append(rel)
                continue
            p.parent.mkdir(parents=True, exist_ok=True)
            try:
                p.unlink()  # ほかのバックアップと共有しているファイルを書き換えないように
            except OSError:
                pass
            run_adb(adb, ["-s", serial, "pull", f"{tmp}/{rel}", str(p)], 900)
            if not (p.is_file() and p.stat().st_size == size):
                bad.append(rel)
        done += sum(s for _r, s in batch)
        progress(f"［{label}］取り込み中… {fmt_size(done)} / {fmt_size(total)}（{done * 100 // max(total, 1)}%）")
    su_shell(adb, serial, f"rm -rf {tmp} {batch_list} {LIST_PATH}")
    return bad, None


def pull_to_backup(adb, serial, pkg, exclude, dest, include=(), progress=_noop):
    """アプリのデータをWindowsのフォルダに取り込む。(1 or 0, エラー or None, [大きさ, 取れなかったもの])"""
    dest = Path(dest)
    dest.mkdir(parents=True, exist_ok=True)
    groups = by_loc(include) if include else {"data": None}
    bad = []
    try:
        for k, rels in groups.items():
            _k, base_t, sub, label = loc_info(k)
            state, info = pull_loc(adb, serial, base_t.format(pkg=pkg), rels, exclude, dest / sub,
                                   f"{REMOTE_TMP}/fs_pull_{k}", progress, label)
            if state == "missing":
                if k == "data":
                    shutil.rmtree(dest, ignore_errors=True)
                    return 0, "そのLDPlayerにアプリが入っていません", []
                (dest / sub).mkdir(parents=True, exist_ok=True)  # 「無かった」ことを記録
                continue
            if state == "error":
                shutil.rmtree(dest, ignore_errors=True)
                return 0, f"［{label}］{info}", []
            bad += [f"［{label}］{b}" for b in info]
            # 上書きのとき差分だけ運べるよう、指紋を記録しておく
            root = dest / sub
            flist = [(q.relative_to(root).as_posix(), q.stat().st_size) for q in root.rglob("*") if q.is_file()]
            local_manifest(dest, sub, flist, progress, label)
    except Exception as e:
        shutil.rmtree(dest, ignore_errors=True)
        return 0, f"取り込み中にエラーが起きました：{e}", []
    if not include:
        if not any(p.is_file() for p in (dest / FULL_DIR).rglob("*")):
            shutil.rmtree(dest, ignore_errors=True)
            return 0, "アプリのデータが空でした（一度アプリを起動してから試してください）", []
    return 1, None, [fmt_size(dir_size(dest)), bad]


HASH_LIST = f"{REMOTE_TMP}/fs_hash.txt"
DEL_ITEMS = f"{REMOTE_TMP}/fs_del_items.txt"
DEL_FILES = f"{REMOTE_TMP}/fs_del_files.txt"


def md5_file(path):
    h = hashlib.md5()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def manifest_path(backup_root, sub):
    return Path(backup_root) / f"manifest_{sub}.json"


def local_manifest(backup_root, sub, files, progress=_noop, label=""):
    """バックアップの各ファイルの指紋（md5）。記録があれば使い、無い・違うものだけ計算して保存する"""
    mpath = manifest_path(backup_root, sub)
    try:
        with open(mpath, encoding="utf-8") as f:
            cache = json.load(f).get("files", {})
    except Exception:
        cache = {}
    root = Path(backup_root) / sub
    out, changed = {}, False
    total = sum(s for _r, s in files) or 1
    done, last = 0, 0.0
    for rel, size in files:
        c = cache.get(rel)
        if c and c[0] == size:
            out[rel] = (size, c[1])
        else:
            out[rel] = (size, md5_file(root / rel))
            changed = True
            done += size
            if time.time() - last > 1:
                last = time.time()
                progress(f"［{label}］指紋を計算中… {done * 100 // total}%")
    if changed or set(cache) != set(out):
        try:
            with open(mpath, "w", encoding="utf-8") as f:
                json.dump({"files": {k: list(v) for k, v in out.items()}}, f)
        except OSError:
            pass
    return out


def remote_md5(adb, serial, base, rels):
    """LDPlayer側のファイルの指紋。md5sum が使えなければ空"""
    if not rels:
        return {}
    ok, _out = push_text(adb, serial, rels, HASH_LIST)
    if not ok:
        return {}
    _c, out = su_shell(adb, serial, f'cd {base} || exit 0; while IFS= read -r f; do [ -f "$f" ] && '
                                    f'echo "FSM:$(md5sum "$f" | cut -d" " -f1):$f"; done < {HASH_LIST}; '
                                    f'rm -f {HASH_LIST}', 3600)
    res = {}
    for line in out.splitlines():
        m = re.match(r"\s*FSM:([0-9a-fA-F]{32}):(.+)$", line.rstrip("\r"))
        if m:
            res[m.group(2)] = m.group(1).lower()
    return res


def push_loc(adb, serial, base, local_dir, rels, exclude, tmp, progress=_noop, label=""):
    """1か所ぶんの入れ替え。LDPlayer側と比べて、違うファイルだけ入れて、余分なファイルは消す。(成功したか, エラー文)"""
    local_dir = Path(local_dir)
    if rels is not None:
        items = list(rels)
    else:
        items = [p.name for p in local_dir.iterdir() if p.name not in exclude]
        if not items:
            return False, "バックアップの中身が空です"
    files = []
    for r in items:
        p = local_dir / r
        if p.is_file():
            files.append((r, p.stat().st_size))
        elif p.is_dir():
            files += [(q.relative_to(local_dir).as_posix(), q.stat().st_size) for q in p.rglob("*") if q.is_file()]
    _c, out = su_shell(adb, serial, f'if [ -d {base} ]; then echo "FSUG:$(stat -c %u {base}):$(stat -c %g {base})"; '
                                    f'else echo FSMISS:dir; fi', 60)
    if "FSMISS:dir" in out:
        return False, "この場所がLDPlayerにありません"
    m = re.search(r"FSUG:(\d+):(\d+)", out)
    if not m:
        return False, explain_adb_error(out, serial)
    uid, gid = m.group(1), m.group(2)
    ok, out = push_text(adb, serial, items, LIST_PATH)
    if not ok:
        return False, explain_adb_error(out, serial)
    # ---- 今のLDPlayer側と比べる ----
    progress(f"［{label}］今のデータと比べています…")
    remote = dict(remote_sizes(adb, serial, base, LIST_PATH))
    lm = local_manifest(local_dir.parent, local_dir.name, files, progress, label)
    same_size = [r for r, (sz, _m) in lm.items() if remote.get(r) == sz]
    if same_size:
        progress(f"［{label}］同じファイルか確かめています…（{len(same_size)}件）")
    rmd5 = remote_md5(adb, serial, base, same_size)
    send = [(r, sz) for r, (sz, md) in lm.items() if not (remote.get(r) == sz and rmd5.get(r) == md)]
    rm_items = []
    for it in items:
        lp = local_dir / it
        if not lp.exists():
            rm_items.append(it)  # バックアップに無いものは消す
        elif lp.is_file() and any(r.startswith(it + "/") for r in remote):
            rm_items.append(it)  # 向こうはフォルダ、こちらはファイル
        elif lp.is_dir() and it in remote:
            rm_items.append(it)  # 向こうはファイル、こちらはフォルダ
    extras = [r for r in remote if r not in lm
              and not any(r == x or r.startswith(x + "/") for x in rm_items)]
    if rm_items or extras:
        ok1, o1 = push_text(adb, serial, rm_items or ["__none__"], DEL_ITEMS)
        ok2, o2 = push_text(adb, serial, extras or ["__none__"], DEL_FILES)
        if not (ok1 and ok2):
            return False, explain_adb_error(o1 + o2, serial)
        _c, out = su_shell(adb, serial, f'cd {base} || {{ echo FSNG:cd; exit 0; }}; '
                                        f'while IFS= read -r e; do [ "$e" = __none__ ] && continue; '
                                        f'[ -e "$e" ] || [ -L "$e" ] || continue; rm -rf "$e"; done < {DEL_ITEMS}; '
                                        f'while IFS= read -r e; do [ "$e" = __none__ ] && continue; '
                                        f'rm -f "$e"; done < {DEL_FILES}; '
                                        f'rm -f {DEL_ITEMS} {DEL_FILES}; echo FSOK:del', 600)
        if "FSOK:del" not in out:
            return False, explain_adb_error(out, serial)
    files = send
    total = sum(s for _r, s in files)
    progress(f"［{label}］変わったファイル {len(files)}件（{fmt_size(total)}）を入れます"
             f"（同じ{len(lm) - len(files)}件はそのまま）")
    done = 0
    for batch in make_batches(files):
        stage = new_stage(local_dir.parent, f"_push_stage_{local_dir.name}_")
        for rel, _s in batch:
            dst = stage / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            try:
                os.link(local_dir / rel, dst)  # 同じドライブならコピーせずに済む
            except OSError:
                shutil.copy2(local_dir / rel, dst)
        su_shell(adb, serial, f"rm -rf {tmp}")
        run_adb(adb, ["-s", serial, "push", str(stage), tmp], 3600)
        have = dict(remote_sizes(adb, serial, tmp))
        for rel, size in batch:
            if have.get(rel) != size:
                run_adb(adb, ["-s", serial, "push", str(local_dir / rel), f"{tmp}/{rel}"], 900)
        have = dict(remote_sizes(adb, serial, tmp))
        lost = [rel for rel, size in batch if have.get(rel) != size]
        force_rmtree(stage)
        if lost:
            su_shell(adb, serial, f"rm -rf {tmp}")
            return False, (f"{len(lost)}個のファイルをLDPlayerに送れませんでした（例：{lost[0]}）。"
                           "途中まで入っているので、もう一度入れ直してください")
        script = (f'T={tmp}; B={base}; cd $T || {{ echo FSNG:cd; exit 0; }}; '
                  f'find . -type f | while IFS= read -r f; do p="${{f#./}}"; mkdir -p "$B/$(dirname "$p")"; '
                  f'cp "$f" "$B/$p" || echo FSNG:cp; done; cd /; rm -rf $T; echo FSOK:batch')
        _c, out = su_shell(adb, serial, script, 900)
        if "FSOK:batch" not in out or "FSNG:cp" in out:
            return False, (_space_error(out) or explain_adb_error(out, serial)) + \
                "（途中まで入っているので、もう一度入れ直してください）"
        done += sum(s for _r, s in batch)
        progress(f"［{label}］入れ替え中… {fmt_size(done)} / {fmt_size(total)}（{done * 100 // max(total, 1)}%）")
    # 持ち主と権限をアプリのものに直す
    _c, out = su_shell(adb, serial, f'cd {base} || {{ echo FSNG:cd; exit 0; }}; while IFS= read -r e; do '
                                    f'[ -e "$e" ] || continue; chown -R {uid}:{gid} "$e"; p=$(dirname "$e"); '
                                    f'while [ "$p" != "." ]; do chown {uid}:{gid} "$p"; p=$(dirname "$p"); done; '
                                    f'done < {LIST_PATH}; restorecon -R {base} >/dev/null 2>&1; '
                                    f'rm -f {LIST_PATH}; echo FSOK:own', 600)
    if "FSOK:own" not in out:
        return False, explain_adb_error(out, serial)
    return True, None


def push_full(adb, serial, pkg, src, launch, exclude, include=(), progress=_noop):
    """選んだもの（なければ内部を丸ごと）を消してから、バックアップの中身を入れる"""
    src = Path(src)
    groups = by_loc(include) if include else {"data": None}
    plan, warns = [], []
    for k, rels in groups.items():
        _k, base_t, sub, label = loc_info(k)
        if not (src / sub).is_dir():
            warns.append(f"このバックアップには［{label}］のデータが入っていないので、［{label}］はそのままにしました（取り直すと入ります）")
            continue
        plan.append((k, base_t.format(pkg=pkg), src / sub, rels, label))
    if not plan:
        return 0, "バックアップに、入れ替える対象のデータが入っていません（今の設定で取り直してください）", []
    _c, out = su_shell(adb, serial, f"am force-stop {pkg}; echo FSDONE", 60)
    if "FSDONE" not in out:
        return 0, explain_adb_error(out, serial), []
    done = 0
    for k, base, local_dir, rels, label in plan:
        try:
            ok, err = push_loc(adb, serial, base, local_dir, rels, exclude, f"{REMOTE_TMP}/fs_push_{k}",
                               progress, label)
        except Exception as e:
            ok, err = False, f"エラー：{e}"
        if not ok:
            if k == "data" and "ありません" in err:
                err = "そのLDPlayerにアプリが入っていません"
            if done == 0:
                return 0, f"［{label}］{err}", warns
            warns.append(f"［{label}］{err}")
            continue
        done += 1
    if launch:
        su_shell(adb, serial, f"monkey -p {pkg} -c android.intent.category.LAUNCHER 1 >/dev/null 2>&1")
    return done, None, warns


def delete_items(adb, serial, pkg, include, launch):
    """選んだものをアプリのデータから消す。(消した数, エラー or None, 消せなかったもの)"""
    if not include:
        return 0, "消すものが選ばれていません", []
    _c, out = su_shell(adb, serial, f"am force-stop {pkg}; echo FSDONE", 60)
    if "FSDONE" not in out:
        return 0, explain_adb_error(out, serial), []
    oks, ngs = 0, []
    for k, rels in by_loc(include).items():
        base = loc_info(k)[1].format(pkg=pkg)
        ok, out = push_text(adb, serial, rels, LIST_PATH)
        if not ok:
            return 0, explain_adb_error(out, serial), []
        _c, out = su_shell(adb, serial, f'cd {base} 2>/dev/null || {{ echo FSSKIP; exit 0; }}; '
                                        f'while IFS= read -r e; do [ -e "$e" ] || [ -L "$e" ] || continue; '
                                        f'rm -rf "$e" && echo "FSOK:$e" || echo "FSNG:$e"; done < {LIST_PATH}; '
                                        f'rm -f {LIST_PATH}; echo FSDONE', 300)
        if "FSDONE" not in out and "FSSKIP" not in out:
            return 0, explain_adb_error(out, serial), []
        oks += len(re.findall(r"FSOK:", out))
        ngs += [pretty(join_loc(k, n.strip("\r"))) for n in re.findall(r"FSNG:(.+)", out)]
    if launch:
        su_shell(adb, serial, f"monkey -p {pkg} -c android.intent.category.LAUNCHER 1 >/dev/null 2>&1")
    if not oks and not ngs:
        return 0, "消すものがありませんでした（もう入っていません）", []
    return oks, None, ngs


def list_app_items(adb, serial, pkg):
    """3か所の直下にあるもの と 大きさ(KB) の一覧（名前は場所付き）"""
    parts = []
    for k, base_t, _sub, _label in LOCS:
        base = base_t.format(pkg=pkg)
        parts.append(f'if cd {base} 2>/dev/null; then for e in * .[!.]*; do [ -e "$e" ] || continue; '
                     f'[ -L "$e" ] && continue; echo "FSITEM:{k}:$(du -sk "$e" | cut -f1):$e"; done; fi')
    parts.append("echo FSDONE")
    _c, out = su_shell(adb, serial, "; ".join(parts), 180)
    items = []
    for line in out.splitlines():
        m = re.match(r"\s*FSITEM:(\w+):(\d*):(.+)$", line)
        if m and m.group(1) in LOC_KEYS:
            items.append((join_loc(m.group(1), m.group(3).strip()), int(m.group(2) or 0)))
    if not items:
        raise RuntimeError(explain_adb_error(out, serial) if "FSDONE" not in out else "アプリのデータが見つかりません")
    return sorted(items, key=lambda x: (LOC_KEYS.index(split_loc(x[0])[0]), -x[1]))


def list_app_files(adb, serial, pkg):
    """3か所の中のファイル全部（場所付きの相対パス, バイト数）"""
    files = []
    for k, base_t, _sub, _label in LOCS:
        base = base_t.format(pkg=pkg)
        cmd = (f'cd {base} 2>/dev/null || exit 0; find . -type f ! -path "./lib/*" '
               f'-exec stat -c "FSF:%s:%n" {{}} + 2>/dev/null')
        _c, out = su_shell(adb, serial, cmd, 300)
        got = _parse_ff(out)
        if not got:
            cmd = (f'cd {base} 2>/dev/null || exit 0; find . -type f ! -path "./lib/*" | while read f; do '
                   f'echo "FSF:$(stat -c %s "$f"):$f"; done')
            _c, out = su_shell(adb, serial, cmd, 600)
            got = _parse_ff(out)
        files += [(join_loc(k, n), s) for n, s in sorted(got)]
    return files


def _parse_ff(out):
    res = []
    for line in out.splitlines():
        m = re.match(r"\s*FSF:(\d+):\./(.+)$", line)
        if m:
            res.append((m.group(2).rstrip("\r"), int(m.group(1))))
    return res


ACCOUNT_KEYS = ("data10", "account", "user", "auth", "token", "session", "login", "uuid", "device",
                "credential", "secret", "install", "player", "appid", "member", "xflag", "mixi")


def looks_account(name, size=None):
    """アカウントに関係していそうか（★を付ける目安）"""
    k, n = split_loc(name)
    n = n.lower()
    if n in ("data10.bin", "shared_prefs", "databases", "no_backup"):
        return True
    if size is not None and size > 2 * 1024 * 1024:
        return False
    if k == "de" and size is not None and size < 512 * 1024:
        return True  # DE はふだん小さくて、IDが入りやすい
    if any(kw in n for kw in ACCOUNT_KEYS):
        return True
    if n.startswith(("shared_prefs/", "databases/", "no_backup/")):
        return True
    base = n.split("/")[-1]
    if base.startswith(".") and size is not None and size < 256 * 1024:
        return True  # 隠しファイル
    return bool(re.search(r"\.(bin|dat|db|xml|json)$", base)) and n.count("/") <= 1 \
        and size is not None and size < 256 * 1024


# ---------- 書き戻し（今のデータでバックアップを最新にする） ----------
def read_manifest(backup_root, sub):
    try:
        with open(manifest_path(backup_root, sub), encoding="utf-8") as f:
            return {k: tuple(v) for k, v in json.load(f).get("files", {}).items()}
    except Exception:
        return {}


def write_manifest(backup_root, sub, entries):
    try:
        with open(manifest_path(backup_root, sub), "w", encoding="utf-8") as f:
            json.dump({"files": {k: list(v) for k, v in entries.items()}}, f)
    except OSError:
        pass


def scan_files(root):
    root = Path(root)
    if not root.is_dir():
        return []
    return [(q.relative_to(root).as_posix(), q.stat().st_size) for q in root.rglob("*") if q.is_file()]


def remove_path(p):
    p = Path(p)
    if p.is_dir() and not p.is_symlink():
        force_rmtree(p)
    elif p.exists() or p.is_symlink():
        try:
            p.unlink()
        except OSError:
            try:
                os.chmod(p, stat.S_IWRITE)
                p.unlink()
            except OSError:
                pass


def _under(rel, items):
    return any(rel == it or rel.startswith(it + "/") for it in items)


def update_backup(adb, serial, pkg, backup_dir, exclude, include=(), progress=_noop, skip=None):
    """LDPlayerの今のデータに合わせて、既存のバックアップを差分だけ更新する。
    skip(場所付きの名前) が True のファイルは触らない。(成功したか, エラー文, [取り込んだ件数, 大きさ])"""
    backup_dir = Path(backup_dir)
    groups = by_loc(include) if include else {"data": None}
    n_pulled, n_bytes = 0, 0
    for k, rels in groups.items():
        _k, base_t, sub, label = loc_info(k)
        base = base_t.format(pkg=pkg)
        target = backup_dir / sub

        def skipped(rel, k=k):
            return bool(skip) and skip(join_loc(k, rel))

        items = resolve_items(adb, serial, base, rels, exclude)
        if items is None:  # その場所がLDPlayerに無い
            if k == "data":
                return False, "そのLDPlayerにアプリが入っていません", None
            target.mkdir(parents=True, exist_ok=True)
            for it in (rels or []):
                if not skipped(it):
                    remove_path(target / it)
            continue
        target.mkdir(parents=True, exist_ok=True)
        if rels is None:  # 丸ごとの形式：LDPlayer側に無くなった直下のものは消す
            for p in list(target.iterdir()):
                if p.name not in items and p.name not in exclude and not skipped(p.name):
                    remove_path(p)
        if items:
            ok, out = push_text(adb, serial, items, LIST_PATH)
            if not ok:
                return False, explain_adb_error(out, serial), None
            progress(f"［{label}］今のデータと比べています…")
            remote = {r: s for r, s in remote_sizes(adb, serial, base, LIST_PATH) if not skipped(r)}
        else:
            remote = {}
        local = [(r, s) for r, s in scan_files(target) if _under(r, items) and not skipped(r)]
        lm = local_manifest(backup_dir, sub, local, progress, label)
        same = [r for r, s in remote.items() if r in lm and lm[r][0] == s]
        if same:
            progress(f"［{label}］同じファイルか確かめています…（{len(same)}件）")
        rmd5 = remote_md5(adb, serial, base, same)
        to_pull = [(r, s) for r, s in remote.items() if not (r in lm and lm[r][0] == s and rmd5.get(r) == lm[r][1])]
        gone = [r for r, _s in local if r not in remote]
        for r in gone:
            remove_path(target / r)
        for it in items:  # LDPlayer側に無いものは、バックアップからも消す
            if not any(_under(r, [it]) for r in remote) and not skipped(it):
                remove_path(target / it)
        for r, _s in to_pull:
            remove_path(target / r)  # 共有しているファイルを書き換えないよう、先に外す
        if to_pull:
            progress(f"［{label}］変わったファイル {len(to_pull)}件（{fmt_size(sum(s for _r, s in to_pull))}）を取り込みます")
            bad, err = pull_files(adb, serial, base, to_pull, target, f"{REMOTE_TMP}/fs_pull_{k}", progress, label)
            if err:
                return False, f"［{label}］{err}", None
            if bad:
                return False, f"［{label}］{len(bad)}個のファイルを取り込めませんでした（例：{bad[0]}）", None
        n_pulled += len(to_pull)
        n_bytes += sum(s for _r, s in to_pull)
        # 指紋の記録を新しくする（取り込んだもの・消したものは記録を外して計算し直す）
        man = read_manifest(backup_dir, sub)
        for r in [r for r, _s in to_pull] + gone:
            man.pop(r, None)
        for r in list(man):
            if not (target / r).is_file():
                man.pop(r)
        write_manifest(backup_dir, sub, man)
        local_manifest(backup_dir, sub, scan_files(target), progress, label)
    return True, None, [n_pulled, n_bytes]


# ---------- 画面を撮る ----------
SHOT_DIR = Path.home() / ".folder_swap_shots"


def shot_path(serial):
    return SHOT_DIR / (re.sub(r"[^A-Za-z0-9._-]", "_", serial) + ".png")


def capture_screen(adb, serial):
    """LDPlayerの画面を撮ってPNGで保存する。保存先 or None"""
    SHOT_DIR.mkdir(parents=True, exist_ok=True)
    dest = shot_path(serial)
    remote = f"{REMOTE_TMP}/fs_shot.png"
    run_adb(adb, ["-s", serial, "shell", f"screencap -p {remote}"], 60)
    tmp = dest.with_suffix(".tmp")
    try:
        tmp.unlink()
    except OSError:
        pass
    run_adb(adb, ["-s", serial, "pull", remote, str(tmp)], 60)
    run_adb(adb, ["-s", serial, "shell", f"rm -f {remote}"], 30)
    try:
        with open(tmp, "rb") as f:
            if f.read(8) != b"\x89PNG\r\n\x1a\n":
                return None
        os.replace(tmp, dest)
        return dest
    except OSError:
        return None


def capture_direct(adb, serial):
    """端末に一時ファイルを作らず、画面をそのまま受け取って保存する。保存先 or None"""
    SHOT_DIR.mkdir(parents=True, exist_ok=True)
    p = subprocess.run([adb, "-s", serial, "exec-out", "screencap", "-p"], capture_output=True,
                       stdin=subprocess.DEVNULL, timeout=30, creationflags=NO_WINDOW)
    data = p.stdout
    if p.returncode != 0 or not data.startswith(b"\x89PNG\r\n\x1a\n"):
        err = (p.stderr or b"").decode("utf-8", "replace").strip()
        raise RuntimeError("screencap失敗 code=%s %s" % (p.returncode, err[:120]))
    dest = shot_path(serial)
    tmp = dest.with_suffix(".tmp")
    with open(tmp, "wb") as f:
        f.write(data)
    os.replace(tmp, dest)
    return dest


# ---------- 絆メーター確認（書庫周回ツールからの合図を受けて、画面を撮って判定する） ----------
KIZUNA_NAME_PNG = "iVBORw0KGgoAAAANSUhEUgAAAF0AAAAdCAAAAADtQj9zAAAGVElEQVRIDbXBe1SWhR3A8e/ved7nvfBeeAS8kJe8M3c05XgFHakThUNeqnlJA4+67WR5CDNNxbbKAx41GWZObXh2mkgqpiiSJitdzQxWchS30GFOSREvgRfg5b09e18wV56dtT/08xGdh0h0HiLReZBEAnyP6DwwMcO6PCKXvymv4jui02ZFN0h3c792JZrn24n8H9rnpAghxuGMK7QRnTalQ/D3uM39Ik+4qB7Kj7LMWBxW8kllTSC6/+jJzevecxMiOm32JdDS+bZN+I9h/nMNkRVOjiSKgx+RsawqtabRawBKh72D160mRHRAhpy/vnM8jdG3XQrSM25Q+PuHgMJxuN0uhdovbzVeqyz1EzIqQbOc28oPyS9ySjMvBMbNH+a8XLjlSvvsJ17aLYDogK2w67wXptDQ9Y5Lsa+cHK7SlHAOdkzgLl/VF8VHA4Q8twqOPkkrLamYVv2KLs647F6xzAYEiuZh3x6beBYQHehwPKKhLobrPRp7TVvQ6by/D7yyUSM/BW99lELunooWEVE1gpK3C58mKhaCLEWrjxKyPH1GKcte/Pup2uhUa+CZQ8rIPRt+YwbRgdT1QlBtn4HvdjcVLx2Qb2Lz8w4165FPDkmZgwGngdivVI2gUe+bOTbK5CBIe3fwiHqCKk7Ovt0zvfD8DXfU4UHkLrErWwf1dKiIDqTFOS29u3PtD/Pb3dic0zD6gI3tz1qt0Oht/7XDY8GiqR/W5lYGgKF7HJQPV50ESdZzr+eoEF/0dGlLmGa0tCiPF3SsTy6za0NKEstsiE6QGJ5XlxIQaZh90MvY4jDyU81hvV/5iacxznS1I06VuWvqt77pg8f2RnBiGE5Cns+60t+r8NrUMdWqnUCLNu730c0Z72CxhZUVvehCdEI83pezgcp5XxhiTtxlY32GNmZXOCEX+nh16H0wimNrjnv7FkVzcoTXSciUP3JwJuT1H3/RrkGXaenhTavWeMRuspZeSnKYRKeVljcJqidVGRKmjd5hITNby0vD3xAJvrWZ4aDkzIb6GeXd9j/K6bgmFyFDD2PMKlF2Ro+vcyqQ9awLX13+UpsFS4lnlGYTnRD99TSoGV6LYldJyleZcNi2cyJHkl/NhK/7OAU6Hde/Xfwna3RxDP+Iv+0UgiLOqpQlGRviE644FECJnT4tnJ0Lm7EdrZwuDtEJ6rxluAkq4t0dEqLqaxNWcr1Li3XtAj5ImZcHByZabCT/ed0zv97mkw4HY6kaVe80D4/cBye74X/jzcUZsTV2hSB3IHsRtyadxFG58TUcogO93h5B0N8SXl5uo9XZ+f+qS9inXY3LnIs3+SPFxZFpPTptM8Rq2TOGb3IHDOrbsGobFCRjXE6wVCza5FAIMWVmcGfisbDUtYOqFbvoMGNJdyHos7GXIilomRgFeA7MVQsm+Hf/PIry4Zgc1K7YYmry2CzkPU3Il4srfIa2eHn9xsIz8lGnWBRCZr0RwZmfXe/02dUJNy1W0SE2d4C4c5fyl/Gn+1CQ1r7aDoFFeUrv/Z2BwIJN2LWYz6tizYbfDGt/CTS+l+4JYLUMGZd9C2TOpt++bQJXTHqKBKpTy9VF2Qu3NrkU0YGum+PeWn2Z0icWrVQ9Kd22UjqyObFCc/0qW+DS4Do1csSkecbYMgtBS5ZBzUslzag2E+B2i9kcsaPH1FMxT47uFx44l7/tPIP31z11UZyITlD3rNkNHvlgSvjeeKXC2euvj0+ePafBaiXthb6sLx8z5KdmYPUKB0FzcvzladWIFkaI32MV6Hgg4nfTlVsXqj7+3IM6rqAh6VKTzYLohKg3aTQXTaVn1lMKZ2aeIKIeuwl1/SyabbQpH+83ASnv5OZeQ2ya8D2DN0R/mPOV1+c36LVw+s0FxxrFIYhOK7/3qq0wDbs9Y+a1uaf8Joe3xS64dj9mGAZGqzsj62xATL9dTahhKj/U7q0xysclp2Vg0mj5dP7VRnEoIDptJEWtKlftEmh34w6KXcUQMMdbmz3+QMAf8Af8/n82OYQgb5PZonA/beCUpEdN+GqOFB9v8EiYCRCde24aWphguD1iV7nLaPSBcJdDJcjvN/NfGI1+80DtTIvf60O1C0Gic48HxURQQIR7vIYQJISowv9g+Ly+AKCYNJMQIjoPlh9F+I7oPET/BtbPUwwTXAmTAAAAAElFTkSuQmCC"
KIZUNA_DIR = Path(os.environ.get("APPDATA") or Path.home()) / "shoko_loop" / "handoff"
KIZUNA_LOG = Path.home() / ".folder_swap_kizuna.log"
KIZUNA_MAIN = "ねむい③"   # メインのアカウント名（この名前の真下のメーターを見る）
_kz_tpl = []


def kizuna_judge(png_path):
    """画面（下までスクロール済み）から、メインのアカウント名の下の絆メーターを見る。
    戻り値: (結果, 詳細)  結果 = "full"(ピンク) / "not_full"(ピンクではない) / "not_found"(名前が見当たらない) / "error" """
    try:
        import base64 as _b64
        import cv2
        import numpy as np
    except ImportError:
        return "error", "OpenCVが入っていません（pip install opencv-python）"
    try:
        img = cv2.imdecode(np.fromfile(str(png_path), dtype=np.uint8), cv2.IMREAD_COLOR)
        if img is None:
            return "error", "画面を読み込めませんでした"
        if img.shape[1] != 432 or img.shape[0] != 768:
            img = cv2.resize(img, (432, 768), interpolation=cv2.INTER_AREA)
        if not _kz_tpl:
            raw = np.frombuffer(_b64.b64decode(KIZUNA_NAME_PNG), dtype=np.uint8)
            _kz_tpl.append(cv2.imdecode(raw, cv2.IMREAD_GRAYSCALE))
        tpl = _kz_tpl[0]
        gray = cv2.cvtColor(img, cv2.COLOR_BGR2GRAY)
        top = 380
        res = cv2.matchTemplate(gray[top:, :], tpl, cv2.TM_CCOEFF_NORMED)
        _mn, mx, _mnl, loc = cv2.minMaxLoc(res)
        if mx < 0.70:
            return "not_found", "名前が見当たりません(一致度%.2f)" % mx
        x0, y0 = loc[0], loc[1] + top
        bx0, bx1 = x0 + 80, min(432, x0 + 252)          # メーターの枠（名前画像の左上からの位置）
        by0, by1 = y0 + 52, min(768, y0 + 64)
        if by1 - by0 < 6 or bx1 - bx0 < 60:
            return "not_found", "メーターが画面の外です"
        hsv = cv2.cvtColor(img[by0:by1, bx0:bx1], cv2.COLOR_BGR2HSV)
        pink = cv2.inRange(hsv, (140, 90, 130), (179, 255, 255)) > 0
        frac = float(pink.any(axis=0).mean())
        return ("full" if frac >= 0.90 else "not_full"), "ピンク%d%%" % round(frac * 100)
    except Exception as e:
        return "error", "判定でエラー: %s" % e


class KizunaWatcher(threading.Thread):
    """書庫周回ツールが handoff フォルダに置く <台>.request.json を見つけたら、
    その台の画面を撮って判定し、<台>.done を作って周回ツールに知らせる"""

    def __init__(self, get_adb, on_result):
        super().__init__(daemon=True)
        self.get_adb = get_adb
        self.on_result = on_result   # (serial, 結果, 詳細) -> None（別スレッドから呼ばれる）
        self.seen = set()

    def run(self):
        while True:
            try:
                self.poll()
            except Exception:
                pass
            time.sleep(0.4)

    def poll(self):
        if not KIZUNA_DIR.is_dir():
            return
        for req in KIZUNA_DIR.glob("*.request.json"):
            try:
                with open(req, encoding="utf-8") as f:
                    j = json.load(f)
            except Exception:
                continue
            serial = str(j.get("serial", ""))
            key = (req.name, j.get("time"))
            if key in self.seen or not SAFE_NAME.match(serial or "x"):
                continue
            self.seen.add(key)
            if len(self.seen) > 200:
                self.seen.clear()
            if time.time() - float(j.get("time") or 0) > 120:
                continue   # 古い合図は無視
            self.handle(req, serial, j)

    def handle(self, req, serial, j):
        safe = re.sub(r"[^A-Za-z0-9._-]", "_", serial)
        done = KIZUNA_DIR / (safe + ".done")
        result, detail = "error", ""
        try:
            adb = self.get_adb()
            png, why = None, ""
            for attempt in range(2):                 # 1回目は直接受け取る方式、だめなら従来の方式、をもう1周
                try:
                    png = capture_direct(adb, serial)
                except Exception as e:
                    why = "%s: %s" % (type(e).__name__, e)
                if png is None:
                    try:
                        png = capture_screen(adb, serial)
                    except Exception as e:
                        why = "%s: %s" % (type(e).__name__, e)
                if png is not None:
                    break
                time.sleep(1.0)
            if png is None:
                detail = "画面を撮れませんでした" + ("（%s）" % why if why else "")
                result = "error"
            else:
                result, detail = kizuna_judge(png)
        except Exception as e:
            detail = "撮影でエラー: %s: %s" % (type(e).__name__, e)
        try:
            with open(KIZUNA_LOG, "a", encoding="utf-8") as f:
                f.write("%s\t%s\t周回%s\t%s\t%s\n" % (time.strftime("%Y-%m-%d %H:%M:%S"), serial, j.get("lap", ""), result, detail))
        except OSError:
            pass
        try:   # 判定が終わったので、周回ツールへ「完了」を知らせる
            with open(done, "w", encoding="utf-8") as f:
                f.write(result)
        except OSError:
            pass
        try:
            self.on_result(serial, result, detail)
        except Exception:
            pass


# ---------- 絆メーター MAX の記録・毎日23時のDiscord通知 ----------
KZ_RESET_HOUR = 0     # 毎日0時にMAX表示をリセット（絆メーターのリセット時刻）
KZ_NOTICE_HOUR = 23   # 毎日23時に、まだ絆が溜まっていないアカウントをDiscordへ知らせる


def game_day(now=None):
    """KZ_RESET_HOUR（0時）で日付が変わる「絆の日」"""
    t = (now or time.time()) - KZ_RESET_HOUR * 3600
    return time.strftime("%Y-%m-%d", time.localtime(t))


def is_kz_max(b):
    return b.get("kz") == game_day()


def discord_url_for(st):
    """このツールの設定。空なら、書庫周回ツールに入れたWebhookを借りる"""
    url = (st.get("discord_url") or "").strip()
    if url:
        return url
    try:
        p = Path(os.environ.get("APPDATA") or Path.home()) / "shoko_loop" / "state.json"
        with open(p, encoding="utf-8") as f:
            return str(json.load(f).get("discord_url", "")).strip()
    except Exception:
        return ""


def discord_send(url, text):
    """Webhookで文字を送る。成功したらTrue"""
    if not re.match(r"^https://(discord|discordapp)\.com/api/webhooks/", url or ""):
        return False
    req = urllib.request.Request(url, data=json.dumps({"content": text[:1900]}).encode("utf-8"),
                                 headers={"Content-Type": "application/json", "User-Agent": "DiscordBot (folder_swap, 1.0)"})
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            return 200 <= r.status < 300
    except Exception:
        return False


def kz_report_text(backups, now=None):
    """23時の通知の文面"""
    day = game_day(now)
    todo = [b["name"] for b in backups if b.get("kz") != day]
    head = "💖 絆メーターの確認（%s分）" % day
    if not backups:
        return head + "\nバックアップが登録されていません"
    if not todo:
        return head + "\n全%d件 💖 MAXでした 🎉" % len(backups)
    lines = ["・" + n for n in todo]
    return head + "\n未達 %d / %d 件（0時にリセットされます）\n" % (len(todo), len(backups)) + "\n".join(lines)


class KizunaFlow:
    """3台とも絆メーターがMAXになったら、周回ツールを止めてもらい、次のセットへ入れ替え、
    終わったら周回ツールへ知らせる（周回ツール側は、ホームまで進めて周回を再開する）"""
    STOP_WAIT = 90        # 周回ツールが止まるのを待つ最大秒数
    BUSY_RETRY = 30       # 他の作業中のとき、2秒おきに待つ回数

    def __init__(self, hdir, all_max, run_next, schedule, say, notify):
        self.dir = Path(hdir)
        self.all_max = all_max        # () -> 3台とも今日MAXか
        self.run_next = run_next      # (after) -> 始めたらTrue / 他の作業中ならFalse
        self.schedule = schedule      # (ミリ秒, 関数)
        self.say = say                # (文章, 種類) 画面下の表示
        self.notify = notify          # (文章) Discord
        self.active = False
        self.id = ""
        self.t0 = 0.0

    def _p(self, name):
        return self.dir / name

    def _rm(self, *names):
        for n in names:
            try:
                self._p(n).unlink()
            except OSError:
                pass

    def _write(self, name, obj):
        try:
            self.dir.mkdir(parents=True, exist_ok=True)
            tmp = self._p(name + ".tmp")
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(obj, f, ensure_ascii=False)
            os.replace(tmp, self._p(name))
        except OSError:
            pass

    def maybe_start(self):
        if self.active or not self.all_max():
            return False
        self.active = True
        self.id = "%.3f" % time.time()
        self.t0 = time.time()
        self._rm("stopped.json", "swapped.json", "swap_failed.json")
        self._write("command.json", {"cmd": "stop_for_swap", "id": self.id, "time": time.time()})
        self.say("💖 %d台ともMAX → 周回ツールが止まるのを待っています" % SLOT_COUNT, "info")
        self.schedule(500, self._poll_stopped)
        return True

    def _poll_stopped(self):
        if not self.active:
            return
        p = self._p("stopped.json")
        if p.exists():
            try:
                with open(p, encoding="utf-8") as f:
                    j = json.load(f)
            except Exception:
                j = {}
            self._rm("stopped.json")
            if str(j.get("id", "")) != self.id:
                self.schedule(500, self._poll_stopped)
                return
            if j.get("refused"):
                self.active = False
                self.say("%d台ともMAXですが、周回ツールが入れ替えに応じなかったため見送りました（絆メーター確認がOFFか、周回が動いていません）" % SLOT_COUNT, "info")
                return
            self._try_swap(0)
            return
        if time.time() - self.t0 > self.STOP_WAIT:
            self._rm("command.json")
            self.active = False
            why = self._why_no_reply()
            self.say("周回ツールが止まらなかったため、入れ替えを見送りました（%s）" % why, "error")
            self.notify("⚠ %d台ともMAXでしたが、入れ替えを見送りました（%s）" % (SLOT_COUNT, why))
            return
        self.schedule(500, self._poll_stopped)

    def _why_no_reply(self):
        """周回ツールが返事をしなかった理由の見当を付ける"""
        try:
            with open(self._p("alive.json"), encoding="utf-8") as fh:
                a = json.load(fh)
            age = time.time() - float(a.get("time", 0))
            if age > 15:
                return "周回ツールの応答が%d秒前で止まっています。固まっている可能性があります(v%s)" % (int(age), a.get("ver", "?"))
            return "周回ツールは動いていますが、停止の返事がありませんでした(v%s)" % a.get("ver", "?")
        except Exception:
            return "周回ツールからの応答の形跡がありません。起動していないか、バージョンが古い可能性があります"

    def _try_swap(self, tries):
        if not self.active:
            return
        started = self.run_next(self._swapped)
        if not started:
            if tries >= self.BUSY_RETRY:
                self._swapped(False, "他の作業中で入れ替えを始められませんでした")
            else:
                self.schedule(2000, lambda: self._try_swap(tries + 1))

    def _swapped(self, ok, text):
        self.active = False
        if ok:
            self._write("swapped.json", {"id": self.id})
            self.notify("🔄 %d台とも💖MAXだったので、次のセットに入れ替えました\n" % SLOT_COUNT + text)
        else:
            self._write("swap_failed.json", {"id": self.id, "msg": text})
            self.notify("⚠ 次のセットへの入れ替えに失敗しました\n" + text)


# ---------- LDPlayerの台を起動する ----------
def find_ldconsole(adb_path=""):
    cands = []
    if adb_path:
        d = Path(adb_path).parent
        cands += [d / "ldconsole.exe", d / "dnconsole.exe"]
    for c in cands:
        if c.is_file():
            return str(c)
    return ""


def default_serial(index):
    return f"emulator-{5554 + 2 * int(index)}"


def wait_boot(adb, serial, timeout=180, progress=_noop, name=""):
    """台が起動しきるまで待つ"""
    start = time.time()
    while time.time() - start < timeout:
        if serial in list_devices(adb):
            _c, out = run_adb(adb, ["-s", serial, "shell", "getprop sys.boot_completed"], 20)
            if out.strip().endswith("1"):
                time.sleep(3)
                return True
        progress(f"{name} の起動を待っています…（{int(time.time() - start)}秒）")
        time.sleep(3)
    return False


def ensure_online(adb, ldconsole, serial, index, progress=_noop, name=""):
    """台が起動していなければ ldconsole で起動する。(使えるか, エラー文)"""
    if serial in list_devices(adb):
        return True, None
    if not ldconsole or not Path(ldconsole).is_file() or index is None or str(index) == "":
        return False, f"{name}（{serial}）が起動していません"
    progress(f"{name} を起動しています…")
    run_adb(ldconsole, ["launch", "--index", str(index)], 60)
    if not wait_boot(adb, serial, 180, progress, name):
        return False, f"{name} を起動しましたが、{serial} に接続できませんでした（LDPlayerの番号と接続先を確認してください）"
    return True, None


def launch_app(adb, serial, pkg):
    """アプリを起動する（root不要）"""
    _c, out = run_adb(adb, ["-s", serial, "shell", f"monkey -p {pkg} -c android.intent.category.LAUNCHER 1"], 60)
    return "injected" in out.lower() or _c == 0


def arrange_windows(serials, progress=_noop, timeout=40, tool_hwnd=None, tool_w=0):
    """LDPlayerの窓を画面の上端に横一列で並べる（Windowsのみ）。見つからなかった台のリストを返す"""
    if sys.platform != "win32":
        return []
    import ctypes
    from ctypes import wintypes

    class RECT(ctypes.Structure):
        _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long),
                    ("right", ctypes.c_long), ("bottom", ctypes.c_long)]

    user32 = ctypes.windll.user32
    EnumProc = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
    order = [s for s in serials if s in WINDOW_TITLE_BY_SERIAL]
    wanted = {WINDOW_TITLE_BY_SERIAL[s]: s for s in order}

    def find_windows():
        found, buf = {}, ctypes.create_unicode_buffer(256)

        def cb(hwnd, _lp):
            if user32.IsWindowVisible(hwnd):
                user32.GetWindowTextW(hwnd, buf, 256)
                serial = wanted.get(buf.value)
                if serial and serial not in found:
                    found[serial] = hwnd
            return True
        user32.EnumWindows(EnumProc(cb), 0)
        return found

    found, deadline = {}, time.time() + timeout
    while True:
        found = find_windows()
        if len(found) == len(order) or time.time() > deadline:
            break
        progress("LDPlayerの窓を待っています…")
        time.sleep(1)
    if not found:
        return order

    class MONITORINFO(ctypes.Structure):
        _fields_ = [("cbSize", wintypes.DWORD), ("rcMonitor", RECT),
                    ("rcWork", RECT), ("dwFlags", wintypes.DWORD)]

    monitors = []  # 接続されている全モニターの情報を集める
    MonProc = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HANDLE, wintypes.HDC,
                                 ctypes.POINTER(RECT), wintypes.LPARAM)

    def mon_cb(hmon, _hdc, _rc, _lp):
        mi = MONITORINFO()
        mi.cbSize = ctypes.sizeof(MONITORINFO)
        if user32.GetMonitorInfoW(hmon, ctypes.byref(mi)):
            monitors.append(mi)
        return True
    user32.EnumDisplayMonitors(None, None, MonProc(mon_cb), 0)

    # メインモニター以外（サブモニター）を優先して、そこに並べる。1枚しかなければそれを使う
    others = [m for m in monitors if not (m.dwFlags & 1)]  # 1 = MONITORINFOF_PRIMARY
    pick = others[0] if others else (monitors[0] if monitors else None)
    work = RECT()  # タスクバーを除いた作業領域
    if pick is not None:
        work = pick.rcWork
    else:
        user32.SystemParametersInfoW(0x0030, 0, ctypes.byref(work), 0)
    placed = [s for s in order if s in found]
    height = work.bottom - work.top
    SWP_FLAGS = 0x0004 | 0x0010  # SWP_NOZORDER | SWP_NOACTIVATE
    # データ入れ替えの窓は右端に置き、残りの幅にLDPlayerの窓を左から詰めて並べる
    if tool_hwnd and tool_w:
        tool_w = min(tool_w, (work.right - work.left) // 2)
        user32.SetWindowPos(tool_hwnd, 0, work.right - tool_w, work.top, tool_w, height, SWP_FLAGS)
    else:
        tool_w = 0
    # 窓の大きさは変えず(SWP_NOSIZE)、今の大きさのまま上端に左から横一列に並べる。
    # 全部の幅が入りきらないときだけ、少しずつ重ねて収める
    SWP_NOSIZE = 0x0001
    sizes = []
    for s in placed:
        rc = RECT()
        user32.GetWindowRect(found[s], ctypes.byref(rc))
        sizes.append(rc.right - rc.left)
    avail = work.right - work.left - tool_w
    total = sum(sizes)
    x = work.left
    for i, s in enumerate(placed):
        user32.SetWindowPos(found[s], 0, x, work.top, 0, 0, SWP_FLAGS | SWP_NOSIZE)
        if total <= avail or len(placed) < 2:
            x += sizes[i]
        else:   # 入りきらない: 最後の窓の右端が作業領域の右端に合うよう、間隔を詰める
            x += max(1, (avail - sizes[-1]) // (len(placed) - 1))
    return [s for s in order if s not in found]


# ---------- ゲームの更新をバックアップに反映 ----------
def account_matcher(account_files):
    """アカウント情報のファイル一覧から『触らないもの』の判定を作る"""
    acc = [split_loc(n) for n in account_files]

    def is_acc(name):
        k, rel = split_loc(name)
        return any(k == ak and (rel == ar or rel.startswith(ar + "/")) for ak, ar in acc)
    return is_acc


def refresh_common(adb, serial, pkg, exclude, include, account_files, backups, cache_dir, progress=_noop):
    """基準の台のゲームデータ（アカウント情報以外）で、全バックアップを新しくする。
    同じ中身のファイルはハードリンクで共有するので、容量もほとんど増えない。(成功したか, エラー文, 結果の文)"""
    is_acc = account_matcher(account_files)
    cache_dir = Path(cache_dir)
    progress("基準の台から、ゲームのデータを取り込んでいます…")
    ok, err, info = update_backup(adb, serial, pkg, cache_dir, exclude, include, progress, skip=is_acc)
    if not ok:
        return False, err, None
    groups = by_loc(include) if include else {"data": None}
    updated, changed_total = 0, 0
    for bi, b in enumerate(backups):
        bdir = Path(b["path"])
        if not is_full_backup(bdir):
            continue
        progress(f"バックアップを更新中…（{bi + 1}/{len(backups)}）{b['name']}")
        changed = 0
        for k, rels in groups.items():
            sub = loc_info(k)[2]
            csub, bsub = cache_dir / sub, bdir / sub
            if not csub.is_dir():
                continue
            bsub.mkdir(parents=True, exist_ok=True)
            cm = local_manifest(cache_dir, sub, scan_files(csub))
            bm = local_manifest(bdir, sub, scan_files(bsub))
            scope = rels if rels is not None else None

            def in_scope(rel, scope=scope):
                if scope is None:
                    return rel.split("/")[0] not in exclude
                return _under(rel, scope)

            man = dict(bm)
            for rel, val in cm.items():
                if is_acc(join_loc(k, rel)) or not in_scope(rel):
                    continue
                if bm.get(rel) == val:
                    continue
                dst = bsub / rel
                remove_path(dst)
                dst.parent.mkdir(parents=True, exist_ok=True)
                try:
                    os.link(csub / rel, dst)
                except OSError:
                    shutil.copy2(csub / rel, dst)
                man[rel] = val
                changed += 1
            for rel in list(bm):
                if rel in cm or is_acc(join_loc(k, rel)) or not in_scope(rel):
                    continue
                remove_path(bsub / rel)
                man.pop(rel, None)
                changed += 1
            write_manifest(bdir, sub, man)
        if changed:
            updated += 1
            changed_total += changed
    return True, None, f"{updated}件のバックアップを更新しました（変わったファイル 合計{changed_total}件）"


# ---------- アカウント情報を探す（台どうしの比較） ----------
SCAN_PATH = Path.home() / ".folder_swap_scan.json"


def _parse_md5(out):
    res = {}
    for line in out.splitlines():
        m = re.match(r"\s*([0-9a-fA-F]{32})\s+\*?(?:\./)?(.+)$", line.rstrip("\r"))
        if m:
            res[m.group(2)] = m.group(1).lower()
    return res


def snapshot(adb, serial, pkg, progress=_noop):
    """1台ぶん、3か所の全ファイルの {場所付きの名前: [大きさ, md5]}"""
    res = {}
    for k, base_t, _sub, label in LOCS:
        base = base_t.format(pkg=pkg)
        progress(f"{serial}［{label}］の指紋を取っています…")
        _c, out = su_shell(adb, serial, f"cd {base} 2>/dev/null || exit 0; "
                                        f"find . -type f -exec md5sum {{}} + 2>/dev/null", 3600)
        hashes = _parse_md5(out)
        if not hashes:
            _c, out = su_shell(adb, serial, f'cd {base} 2>/dev/null || exit 0; find . -type f | '
                                            f'while IFS= read -r f; do md5sum "$f"; done', 3600)
            hashes = _parse_md5(out)
        if not hashes:
            continue
        sizes = dict(remote_sizes(adb, serial, base))
        for rel, h in hashes.items():
            res[join_loc(k, rel)] = [sizes.get(rel, 0), h]
    if not res:
        raise RuntimeError(f"{serial} のアプリのデータを読めませんでした（アプリが入っているか、rootがオンか確認してください）")
    return res


def find_candidates(snaps, noise, skip_cache=True):
    """台どうしで違うファイルを探す。戻り値: [(名前, 大きさ, 種類, ノイズか)]"""
    serials = [s for s in snaps if snaps[s]]
    if len(serials) < 2:
        return []
    noisy = set()
    for s, second in noise.items():
        first = snaps.get(s)
        if not first:
            continue
        for n in set(first) | set(second):
            if (first.get(n) or [0, None])[1] != (second.get(n) or [0, None])[1]:
                noisy.add(n)
    names = set()
    for s in serials:
        names |= set(snaps[s])
    out = []
    for n in names:
        top = split_loc(n)[1].split("/")[0]
        if skip_cache and top in ("cache", "code_cache"):
            continue
        vals = [snaps[s].get(n) for s in serials]
        hs = [v[1] if v else None for v in vals]
        if len(set(hs)) == 1:
            continue
        kind = "一部の台にだけある" if None in hs else "台ごとに中身が違う"
        size = max(v[0] for v in vals if v)
        out.append((n, size, kind, n in noisy))
    out.sort(key=lambda x: (x[3], x[1], x[0]))
    return out


def load_scan():
    try:
        with open(SCAN_PATH, encoding="utf-8") as f:
            d = json.load(f)
        return {"snaps": d.get("snaps", {}), "noise": d.get("noise", {}), "times": d.get("times", {}),
                "pkg": d.get("pkg", "")}
    except Exception:
        return {"snaps": {}, "noise": {}, "times": {}, "pkg": ""}


def save_scan(scan):
    try:
        with open(SCAN_PATH, "w", encoding="utf-8") as f:
            json.dump(scan, f)
    except OSError:
        pass


def group_count(backups):
    return (len(backups) + SLOT_COUNT - 1) // SLOT_COUNT


def safe_folder_name(name):
    s = re.sub(r'[\\/:*?"<>|]+', "_", name).strip(" .")
    return s or "backup"


# ---------- 設定ファイル ----------
def empty_slot(i):
    return {"name": f"{i + 1}台目", "serial": f"emulator-{5554 + 2 * i}", "applied": None, "index": str(i)}


def load_config(data=None):
    if data is None:
        try:
            with open(CONFIG_PATH, encoding="utf-8") as f:
                data = json.load(f)
        except Exception:
            data = {}
    if not isinstance(data, dict):
        data = {}

    backups = list(data.get("backups", []))
    for s in data.get("slots", []):
        backups.extend(s.get("backups", []))
    seen, uniq = set(), []
    for b in backups:
        if b.get("path") and b["path"] not in seen:
            seen.add(b["path"])
            uniq.append({"name": b.get("name") or Path(b["path"]).name, "path": b["path"],
                         "memo": str(b.get("memo", "")), "last_used": str(b.get("last_used", "")),
                         "kz": str(b.get("kz", ""))})

    global SLOT_COUNT
    per = data.get("per_set", 3)
    per = per if per in (2, 3) else 3
    SLOT_COUNT = per
    slots = []
    old = data.get("slots", [])
    for i in range(MAX_SLOTS):
        base = empty_slot(i)
        s = old[i] if i < len(old) else {}
        if s.get("serial"):  # v6以降の設定だけ引き継ぐ
            base.update({k: s[k] for k in ("name", "serial", "applied", "index") if k in s})
            base["index"] = str(base.get("index", ""))
        if base["applied"] not in seen:
            base["applied"] = None
        slots.append(base)

    st = {"adb": "", "pkg": DEFAULT_PKG, "files": DEFAULT_FILES, "exclude": DEFAULT_EXCLUDE, "include": "",
          "launch": True, "backup_dir": "", "writeback": True, "shot": True, "shot_wait": "20",
          "ldconsole": "", "account_files": [], "remote_token": "", "discord_url": "", "kz_notice": "", "auto_update": True, "reduce_motion": False}
    st.update({k: v for k, v in (data.get("settings") or {}).items() if k in st})
    if not isinstance(st["account_files"], list):
        st["account_files"] = []
    st["shot_wait"] = str(st["shot_wait"])
    if not st["adb"] or not Path(st["adb"]).is_file():
        st["adb"] = find_adb() or st["adb"]
    if not st["ldconsole"] or not Path(st["ldconsole"]).is_file():
        st["ldconsole"] = find_ldconsole(st["adb"]) or st["ldconsole"]

    sel = data.get("selected", 0)
    if not isinstance(sel, int) or not 0 <= sel < per:
        sel = 0
    group = data.get("group", 0)
    if not isinstance(group, int) or group < 0:
        group = 0
    mini_pos = data.get("mini_pos")
    if not (isinstance(mini_pos, list) and len(mini_pos) == 2 and all(isinstance(v, int) for v in mini_pos)):
        mini_pos = None
    slots_open = data.get("slots_open", True) is not False  # 上書きLDPlayerの欄を開いているか
    return {"settings": st, "slots": slots[:per], "slots_spare": slots[per:], "per_set": per,
            "backups": uniq, "selected": sel, "group": group,
            "mini_pos": mini_pos, "slots_open": slots_open}


def save_config(cfg):
    try:
        out = dict(cfg)
        out["slots"] = list(cfg["slots"]) + list(cfg.get("slots_spare") or [])  # 使っていない台の設定も残す
        out.pop("slots_spare", None)
        with open(CONFIG_PATH, "w", encoding="utf-8") as f:
            json.dump(out, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def check_ready(cfg):
    st = cfg["settings"]
    if not st["adb"] or not Path(st["adb"]).is_file():
        return "adb.exe が見つかりません。右上の「設定」で場所を指定してください"
    if not SAFE_PKG.match(st["pkg"] or ""):
        return "パッケージ名が正しくありません（設定を確認してください）"
    names = target_files(st)
    if not names or not all(SAFE_NAME.match(n) for n in names):
        return "入れ替えるファイル名が正しくありません（設定を確認してください）"
    if not all(SAFE_NAME.match(n) for n in exclude_names(st)) or not all(safe_rel(split_loc(n)[1]) for n in include_names(st)):
        return "除外する名前が正しくありません（設定を確認してください）"
    return None


# ---------- デザイン ----------
BG = "#f2f3f7"
CARD = "#ffffff"
CARD_HOVER = "#f8f9fc"
LINE = "#e6e8ef"
TEXT = "#1b1d26"
SUB = "#5d6275"      # 文字のコントラストを4.5:1以上に
MUTED = "#7d8294"
ACCENT = "#4a6cf7"
ACCENT_HOVER = "#3d5ee8"
ACCENT_SOFT = "#eaefff"
OK = "#1fae7a"
ERR = "#ec4867"
ERR_HOVER = "#d93a58"
WARN = "#e8930c"
GRAY_BTN = "#eceef3"
GRAY_BTN_HOVER = "#e1e4eb"
SLOT_COLORS = ["#2f9bff", "#8a63f6", "#f0609e"]


def blend(c1, c2, t):
    """c1をt、c2を(1-t)の割合で混ぜた色"""
    a = [int(c1[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(c2[i:i + 2], 16) for i in (1, 3, 5)]
    return "#%02x%02x%02x" % tuple(int(a[k] * t + b[k] * (1 - t) + 0.5) for k in range(3))


def soft(color, t=0.12):
    return blend(color, "#ffffff", t)


# ---------- 動き（短く・出るときはease-out・頻繁な操作には付けない。OSの「動きを減らす」にも従う） ----------
DUR_QUICK, DUR_BASE = 0.12, 0.22
REDUCED = {"on": False}


def os_reduced_motion():
    if sys.platform != "win32":
        return False
    try:
        import ctypes
        v = ctypes.c_int(1)
        ctypes.windll.user32.SystemParametersInfoW(0x1042, 0, ctypes.byref(v), 0)  # SPI_GETCLIENTAREAANIMATION
        return v.value == 0
    except Exception:
        return False


def ease_out(p):
    return 1 - (1 - p) ** 3


def tween(w, dur, step, key="t", done=None):
    """ウィジェットwで、0→1へease-outで進む動きを付ける。同じkeyの動きは新しいものに置き換わる"""
    tk_ = getattr(w, "_tweens", None)
    if tk_ is None:
        tk_ = w._tweens = {}
    tk_[key] = tok = object()
    if REDUCED["on"] or dur <= 0:
        step(1.0)
        if done:
            done()
        return
    t0 = time.time()

    def f():
        if tk_.get(key) is not tok:
            return
        try:
            p = min(1.0, (time.time() - t0) / dur)
            step(ease_out(p))
            if p < 1.0:
                w.after(16, f)
            elif done:
                done()
        except Exception:
            pass
    f()


# ---------- 画面 ----------
# ---------- スマホから操作するための小さなWebサーバー（同じWi-Fi内だけで使う想定） ----------
REMOTE_PORT = 8766  # スマホ操作用のポート（同じWi-Fiでも外出先でも、このポートに固定）
REMOTE_ACTS = {"select", "backup", "boot", "next", "start3"}
JSON_TYPE = "application/json; charset=utf-8"
remote_q = queue.Queue()  # スマホからの操作。Tk側（画面を動かすスレッド）で取り出して実行する
remote_status = {"text": "", "kind": "info"}  # スマホ画面に出す最後の状態表示

REMOTE_HTML = r"""<!doctype html>
<html lang="ja"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>データ入れ替え</title>
<style>
body{font-family:sans-serif;background:#f2f3f7;margin:0;padding:14px;color:#1d2030;max-width:520px}
h1{font-size:18px;margin:4px 0}
h2{font-size:14px;color:#555;margin:16px 0 6px}
#msg{font-size:13px;color:#555;min-height:18px;margin:6px 0}
.slots{display:flex;gap:8px}
.slot{flex:1;min-width:0;background:#fff;border:2px solid #e1e3ea;border-radius:14px;padding:10px 6px;text-align:center;font-size:13px}
.slot.sel{border-color:#4a6cf7}
.slot b{display:block;font-size:14px}
.sub{font-size:11px;color:#888;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.bt{border:0;border-radius:12px;padding:12px;font-size:15px;background:#4a6cf7;color:#fff}
.ghost{background:#e4e7f0;color:#333}
.row{display:flex;gap:8px;margin-top:10px}
.row .bt{flex:1}
.bk{background:#fff;border-radius:12px;padding:10px 12px;margin:6px 0;display:flex;justify-content:space-between;align-items:center;gap:8px}
.bk .bt{padding:8px 14px;font-size:13px}
.mini{font-size:12px;padding:6px 10px;background:#4a6cf7;color:#fff;border:0;border-radius:10px;margin-top:4px}
.shots{display:grid;grid-template-columns:repeat(3,1fr);gap:6px}
.shots img{width:100%;aspect-ratio:9/16;object-fit:contain;background:#000;border-radius:10px;display:block}
.shots .sub{text-align:center}
.bar{display:flex;justify-content:space-between;align-items:center;font-size:12px;margin:8px 0 4px;color:#555}
</style></head><body>
<h1>データ入れ替え</h1>
<div id="msg"></div>
<div class="bar"><span>画面（PCのLDPlayer）</span><span class="sub">1秒ごとに更新</span></div>
<div class="shots" id="shots"></div>
<div class="bar"><span>上書きするLDPlayer</span></div>
<div class="slots" id="slots"></div>
<div class="row"><button class="bt ghost" onclick="act('next')">次のセットへ</button><button class="bt ghost" id="startbtn" onclick="act('start3')">▶ 3台起動</button></div>
<h2>バックアップ（選んでいる台に入れます）</h2>
<div id="bks"></div>
<script>
const K = new URLSearchParams(location.search).get("k") || "";
const esc = t => String(t).replace(/[&<>"]/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c]));
async function api(path, body) {
  const url = path + (path.includes("?") ? "&" : "?") + "k=" + encodeURIComponent(K);
  const opt = body ? {method: "POST", headers: {"Content-Type": "application/json"}, body: JSON.stringify(body)} : {};
  const r = await fetch(url, opt);
  return r.json();
}
async function act(a, arg) {
  const j = await api("/api/do", {act: a, arg: arg === undefined ? null : arg});
  document.getElementById("msg").textContent = j.ok ? "送信しました" : (j.msg || "失敗しました");
  setTimeout(refresh, 500);
}
function pick(j, name, sel) {
  if (!confirm("「" + name + "」を" + (sel + 1) + "台目に入れますか？\n今の" + (sel + 1) + "台目のデータは上書きされます。")) return;
  act("backup", j);
}
async function refresh() {
  try {
    const s = await api("/api/state");
    document.getElementById("msg").textContent = s.busy ? ("処理中… " + (s.status || "")) : (s.status || "");
    document.getElementById("startbtn").textContent = "▶ " + s.slots.length + "台起動";
    document.getElementById("slots").innerHTML = s.slots.map((sl, i) =>
      `<div class="slot ${i === s.selected ? "sel" : ""}" onclick="act('select',${i})">
         <b>${i + 1}台目</b>
         <div class="sub">${esc(sl.name)}</div>
         <div class="sub">${sl.online ? "● 接続中" : "○ 停止中"}</div>
         <div class="sub">${esc(sl.applied || "―")}</div>
         ${sl.boot ? `<button class="mini" onclick="event.stopPropagation();act('boot',${i})">▶ 起動</button>` : ""}
       </div>`).join("");
    const sel = s.selected;
    document.getElementById("bks").innerHTML = s.backups.map((b, j) =>
      `<div class="bk"><div><b>${esc(b.name)}</b><div class="sub">${esc(b.memo || "")}</div></div>
       <button class="bt" onclick="pick(${j}, '${esc(b.name).replace(/'/g, "")}', ${sel})">入れる</button></div>`).join("")
      || "<div class='sub'>バックアップがありません</div>";
  } catch (e) {
    document.getElementById("msg").textContent = "PCに接続できません（同じWi-Fiか、暗証番号を確認してください）";
  }
}
// 画面の更新：前の画像を受け取ってから次を取りに行く（1秒より早くは取らない。溜まらない）
let autoOn = true, gen = 0;
function shotOne(i, g) {
  const img = document.getElementById("shot" + i);
  const t0 = Date.now();
  img.onload = img.onerror = () => {
    if (!autoOn || g !== gen) return;
    setTimeout(() => shotOne(i, g), Math.max(0, 1000 - (Date.now() - t0)));
  };
  img.src = "/api/shot?k=" + encodeURIComponent(K) + "&i=" + i + "&t=" + Date.now();
}
function shots() { gen++; for (let i = 0; i < 3; i++) shotOne(i, gen); }
// 画面を見ていないとき(別のアプリ・画面オフ)は止めて、戻ったらまた1秒ごとに更新する
document.addEventListener("visibilitychange", () => { autoOn = !document.hidden; gen++; if (autoOn) shots(); });
document.getElementById("shots").innerHTML = [0, 1, 2].map(i =>
  `<div><div class="sub">${i + 1}台目</div>
   <img id="shot${i}" alt="×" onclick="shots()"></div>`).join("");
refresh();
setInterval(refresh, 3000);
shots();
</script></body></html>
"""


def lan_ip():
    """同じWi-Fi内からつなぐためのこのPCのIPアドレス"""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect(("8.8.8.8", 80))  # 実際には送信しない。どの経路のIPかを調べるだけ
            return s.getsockname()[0]
    except Exception:
        return "127.0.0.1"


def qs_first(qs, key, default=""):
    return qs.get(key, [default])[0]


def grab_png(adb, serial):
    """台の今の画面をPNGのまま取る（ファイルは残さない）。失敗したらNone"""
    cmds = [["exec-out", "screencap", "-p"], ["shell", "screencap -p"]]
    for c in cmds:
        try:
            r = subprocess.run([adb, "-s", serial] + c, capture_output=True, timeout=15, creationflags=NO_WINDOW)
        except Exception:
            continue
        data = r.stdout
        if c[0] == "shell":  # shellだとWindowsで改行が変わることがあるので戻す
            data = data.replace(b"\r\n", b"\n")
        if data[:4] == b"\x89PNG":
            return data
    return None


def tailscale_ip():
    """Tailscale（外出先から使う仮想ネットワーク）でのこのPCのIPアドレス。無ければNone"""
    cands = []
    exe = r"C:\Program Files\Tailscale\tailscale.exe"
    if Path(exe).is_file():
        try:
            out = subprocess.run([exe, "ip", "-4"], capture_output=True, text=True, timeout=5,
                                 creationflags=NO_WINDOW).stdout
            cands += out.split()
        except Exception:
            pass
    try:
        cands += [info[4][0] for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET)]
    except Exception:
        pass
    for ip in cands:  # Tailscaleは 100.64.0.0〜100.127.255.255 の範囲のアドレスを使う
        parts = ip.split(".")
        if len(parts) == 4 and parts[0] == "100" and parts[1].isdigit() and 64 <= int(parts[1]) <= 127:
            return ip
    return None


def start_remote(token, snapshot, grab=None):
    """スマホ用の受付を別スレッドで始める。暗証番号（token）が合わない要求は断る"""

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *_a):
            pass

        def _reply(self, code, body, ctype):
            data = body.encode("utf-8") if isinstance(body, str) else body
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(data)

        def _ok_key(self, qs):
            key = qs.get("k", [""])[0]
            return secrets.compare_digest(key.encode("utf-8"), token.encode("utf-8"))

        def _target(self):
            # http.serverはURLを1バイト=1文字で受け取るので、UTF-8に戻してから読む。全角の？も半角として扱う
            raw = self.path.encode("iso-8859-1", errors="replace")
            return urlsplit(raw.decode("utf-8", errors="replace").replace("？", "?"))

        def do_GET(self):
            u = self._target()
            if u.path == "/ping":  # 暗証番号なしで「このツールの受付が動いているか」だけ確認できる
                return self._reply(200, "FolderSwap OK", "text/plain; charset=utf-8")
            if not self._ok_key(parse_qs(u.query)):
                return self._reply(403, json.dumps({"ok": False, "msg": "暗証番号が違います"}, ensure_ascii=False), JSON_TYPE)
            if u.path == "/":
                return self._reply(200, REMOTE_HTML, "text/html; charset=utf-8")
            if u.path == "/api/state":
                return self._reply(200, json.dumps(snapshot(), ensure_ascii=False), JSON_TYPE)
            if u.path == "/api/shot":  # 台の今の画面（PNG）。取れないときは503
                if grab is None:
                    return self._reply(404, "not found", "text/plain; charset=utf-8")
                try:
                    idx = int(qs_first(parse_qs(u.query), "i", "-1"))
                except ValueError:
                    idx = -1
                png = grab(idx)
                if not png:
                    return self._reply(503, "画面を取得できません", "text/plain; charset=utf-8")
                return self._reply(200, png, "image/png")
            self._reply(404, "not found", "text/plain; charset=utf-8")

        def do_POST(self):
            u = self._target()
            if not self._ok_key(parse_qs(u.query)):
                return self._reply(403, json.dumps({"ok": False, "msg": "暗証番号が違います"}, ensure_ascii=False), JSON_TYPE)
            if u.path != "/api/do":
                return self._reply(404, "not found", "text/plain; charset=utf-8")
            try:
                n = int(self.headers.get("Content-Length", "0"))
                req = json.loads(self.rfile.read(min(n, 1000)) or b"{}")
            except Exception:
                req = None
            act = req.get("act") if isinstance(req, dict) else None
            arg = req.get("arg") if isinstance(req, dict) else None
            if act not in REMOTE_ACTS or (act in ("select", "backup", "boot") and not isinstance(arg, int)):
                return self._reply(400, json.dumps({"ok": False, "msg": "操作が正しくありません"}, ensure_ascii=False), JSON_TYPE)
            remote_q.put((act, arg))
            self._reply(200, json.dumps({"ok": True}), JSON_TYPE)

    server = ThreadingHTTPServer(("0.0.0.0", REMOTE_PORT), Handler)  # 別のポートには逃がさない（URLを固定するため）
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server, REMOTE_PORT


def main():
    import tkinter as tk
    import tkinter.font as tkfont
    from tkinter import filedialog, ttk

    if sys.platform == "win32":
        try:
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass

    if os.environ.get("MONST_RESTART_WAIT"):   # 更新直後の再起動: 古い窓が閉じるのを少し待つ
        time.sleep(1.5)
    cfg = load_config()
    if not cfg["settings"].get("remote_token"):  # スマホ用の暗証番号（6桁）。一度作ったら変わらない
        cfg["settings"]["remote_token"] = f"{secrets.randbelow(10 ** 6):06d}"
        save_config(cfg)

    if sys.platform == "win32":     # タスバーに自分のアイコンを出す(Pythonとして扱われないように)
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("monst.folder_swap")
        except Exception:
            pass
    REDUCED["on"] = bool(cfg["settings"].get("reduce_motion")) or os_reduced_motion()
    root = tk.Tk()
    try:
        _ico = app_icon_path("folder_swap")
        if _ico:
            root.iconbitmap(default=_ico)
    except Exception:
        pass
    root.title("データ入れ替え")
    root.configure(bg=BG)
    SC = max(1.0, root.winfo_fpixels("1i") / 96.0)

    def S(v):
        return int(round(v * SC))

    win_h = min(S(860), root.winfo_screenheight() - S(80))
    root.geometry(f"{S(COMPACT_WIDTH)}x{win_h}")
    root.minsize(S(COMPACT_WIDTH), min(S(560), win_h))

    fams = set(tkfont.families())
    FAMILY = next((f for f in ("Yu Gothic UI", "Meiryo UI", "Hiragino Sans",
                               "Hiragino Kaku Gothic ProN", "Noto Sans CJK JP", "Noto Sans JP")
                   if f in fams), tkfont.nametofont("TkDefaultFont").actual("family"))

    def F(size, bold=False):
        return (FAMILY, size, "bold") if bold else (FAMILY, size)

    _fonts = {}

    def shorten(text, spec, maxw, left=False):
        if spec not in _fonts:
            _fonts[spec] = tkfont.Font(root=root, family=spec[0], size=spec[1],
                                       weight="bold" if len(spec) > 2 else "normal")
        f = _fonts[spec]
        if maxw <= 0:
            return ""
        if f.measure(text) <= maxw:
            return text
        rng = range(len(text)) if left else range(len(text), 0, -1)
        for i in rng:
            t = "…" + text[i:] if left else text[:i] + "…"
            if f.measure(t) <= maxw:
                return t
        return "…"

    def text_w(text, spec):
        shorten("", spec, 1)
        return _fonts[spec].measure(text)

    # ===== なめらかな角丸（四隅を画像で描いてギザギザを消す） =====
    _corner_cache = {}

    def _rgb(c):
        return [int(c[i:i + 2], 16) for i in (1, 3, 5)]

    def corner(r, fill, border, bw, bg, q):
        key = (r, fill, border, bw, bg, q)
        if key in _corner_cache:
            return _corner_cache[key]
        f, b, g = _rgb(fill), _rgb(border), _rgb(bg)
        ss = 4 if r <= 24 else 3
        tot = ss * ss
        cx = r if q in (0, 2) else 0
        cy = r if q in (0, 1) else 0
        ro2, ri2 = r * r, max(0, r - bw) ** 2
        offs = [(k + 0.5) / ss for k in range(ss)]
        rows = []
        for y in range(r):
            row = []
            for x in range(r):
                nf = nb = 0
                for oy in offs:
                    py = y + oy - cy
                    for ox in offs:
                        px = x + ox - cx
                        d2 = px * px + py * py
                        if d2 <= ri2:
                            nf += 1
                        elif d2 <= ro2:
                            nb += 1
                ng = tot - nf - nb
                row.append("#%02x%02x%02x" % tuple(
                    int((f[i] * nf + b[i] * nb + g[i] * ng) / tot + 0.5) for i in range(3)))
            rows.append("{" + " ".join(row) + "}")
        img = tk.PhotoImage(width=r, height=r)
        img.put(" ".join(rows))
        _corner_cache[key] = img
        return img

    def rrect(c, x1, y1, x2, y2, r, fill, bg, border=None, bw=0, tags=()):
        x1, y1, x2, y2 = int(x1), int(y1), int(x2), int(y2)
        r = int(min(r, (x2 - x1) // 2, (y2 - y1) // 2))
        if not bw:
            border = fill
        if r < 2:
            c.create_rectangle(x1, y1, x2, y2, fill=fill, outline="", tags=tags)
            return
        for q, (x, y) in enumerate(((x1, y1), (x2 - r, y1), (x1, y2 - r), (x2 - r, y2 - r))):
            c.create_image(x, y, image=corner(r, fill, border, bw, bg, q), anchor="nw", tags=tags)
        c.create_rectangle(x1 + r, y1, x2 - r, y2, fill=fill, outline="", width=0, tags=tags)
        c.create_rectangle(x1, y1 + r, x2, y2 - r, fill=fill, outline="", width=0, tags=tags)
        if bw:
            for rx1, ry1, rx2, ry2 in ((x1 + r, y1, x2 - r, y1 + bw), (x1 + r, y2 - bw, x2 - r, y2),
                                       (x1, y1 + r, x1 + bw, y2 - r), (x2 - bw, y1 + r, x2, y2 - r)):
                c.create_rectangle(rx1, ry1, rx2, ry2, fill=border, outline="", width=0, tags=tags)

    def circle(c, cx, cy, rad, fill, bg, tags=()):
        rrect(c, cx - rad, cy - rad, cx + rad, cy + rad, rad, fill, bg, tags=tags)

    def pill(c, x, cy, text, fg, fill, bg, spec, anchor="w", padx=None, h=None):
        """文字入りの丸いタグ。描いた幅を返す"""
        padx = S(9) if padx is None else padx
        h = h or S(22)
        w = text_w(text, spec) + padx * 2
        x1 = x if anchor == "w" else x - w
        rrect(c, x1, cy - h // 2, x1 + w, cy + h // 2, h // 2, fill, bg)
        c.create_text(x1 + w / 2, cy, text=text, fill=fg, font=spec)
        return w

    def backup_name(path):
        for b in cfg["backups"]:
            if b["path"] == path:
                return b["name"]
        return None

    def clamp_group():
        n = group_count(cfg["backups"])
        if n == 0:
            cfg["group"] = 0
        elif cfg["group"] >= n:
            cfg["group"] = n - 1

    # ===== 部品：丸いボタン =====
    class RoundButton(tk.Canvas):
        def __init__(self, master, text, command, height=40, width=100, color=ACCENT,
                     hover=ACCENT_HOVER, fg="#ffffff", font=None, radius=None, bg=BG):
            super().__init__(master, height=S(height), width=S(width), bg=bg,
                             highlightthickness=0, bd=0, cursor="hand2")
            self.text, self.command = text, command
            self.color, self.hover_color, self.fg = color, hover, fg
            self.font = font or F(10, True)
            self.radius = S(radius) if radius is not None else None
            self.page_bg = bg
            self.enabled = True
            self._hover = self._pressed = False
            self._hv = 0.0
            self.bind("<Configure>", lambda e: self.redraw())
            self.bind("<Enter>", lambda e: self._set(hover=True))
            self.bind("<Leave>", lambda e: self._set(hover=False, pressed=False))
            self.bind("<ButtonPress-1>", lambda e: self._set(pressed=True))
            self.bind("<ButtonRelease-1>", self._click)

        def _set(self, hover=None, pressed=None):
            if hover is not None and hover != self._hover:
                self._hover = hover
                a, b = self._hv, (1.0 if hover else 0.0)
                tween(self, DUR_QUICK, lambda p: self._anim(a + (b - a) * p), key="hv")
            if pressed is not None and pressed != self._pressed:
                self._pressed = pressed
                self.redraw()

        def _anim(self, v):
            self._hv = v
            self.redraw()

        def redraw(self):
            self.delete("all")
            w, h = self.winfo_width(), self.winfo_height()
            if w < 4:
                return
            if self.enabled:
                fill = blend(self.hover_color, self.color, self._hv)
                if self._pressed:
                    fill = blend(fill, "#000000", 0.88)
                fg = self.fg
            else:
                fill, fg = GRAY_BTN, MUTED
            r = self.radius if self.radius is not None else min(h // 2, S(10))
            pi = S(2) if (self._pressed and self.enabled) else 0   # 押している間、少し縮む
            rrect(self, pi, pi, w - pi, h - pi, r, fill, self.page_bg)
            self.create_text(w / 2, h / 2, text=self.text, fill=fg, font=self.font)

        def _click(self, e):
            was = self._pressed
            self._set(pressed=False)
            if was and self.enabled and 0 <= e.x <= self.winfo_width() and 0 <= e.y <= self.winfo_height():
                self.command()

        def config_button(self, text=None, enabled=None):
            if text is not None:
                self.text = text
            if enabled is not None:
                self.enabled = enabled
                self.config(cursor="hand2" if enabled else "arrow")
            self.redraw()

    # ===== 部品：スライドして切り替わるスイッチ（2台 / 3台など） =====
    class SegSwitch(tk.Canvas):
        def __init__(self, master, options, value, command, seg_w=46, height=26, bg=BG):
            super().__init__(master, height=S(height), width=S(seg_w) * len(options), bg=bg,
                             highlightthickness=0, bd=0, cursor="hand2")
            self.options, self.command, self.page_bg = options, command, bg
            self.seg_w = S(seg_w)
            self.value = value
            self._x = float(self._idx(value))
            self.bind("<Configure>", lambda e: self.redraw())
            self.bind("<ButtonRelease-1>", self._click)

        def _idx(self, v):
            return next((i for i, (_, val) in enumerate(self.options) if val == v), 0)

        def set(self, value):
            if value == self.value and abs(self._x - self._idx(value)) < 0.01:
                return
            self.value = value
            a, b = self._x, float(self._idx(value))
            tween(self, DUR_BASE, lambda p: self._move(a + (b - a) * p), key="x")

        def _move(self, x):
            self._x = x
            self.redraw()

        def redraw(self):
            self.delete("all")
            w, h = self.winfo_width(), self.winfo_height()
            if w < 8:
                return
            rrect(self, 0, 0, w, h, S(10), GRAY_BTN, self.page_bg)
            p = S(2)
            x = self._x * self.seg_w
            rrect(self, x + p, p, x + self.seg_w - p, h - p, S(8), ACCENT, GRAY_BTN)
            for i, (label, val) in enumerate(self.options):
                near = max(0.0, 1.0 - abs(self._x - i))
                self.create_text(self.seg_w * i + self.seg_w / 2, h / 2, text=label, font=F(8, True),
                                 fill=blend("#ffffff", TEXT, near))

        def _click(self, e):
            i = max(0, min(len(self.options) - 1, int(e.x // self.seg_w)))
            self.command(self.options[i][1])

    # ===== 部品：確認・入力ダイアログ =====
    # ===== 部品：ダイアログ =====
    def base_dialog(title, message=None):
        d = tk.Toplevel(root)
        d.title(title)
        d.configure(bg=CARD)
        d.transient(root)
        d.resizable(False, False)
        d.minsize(S(420), 1)
        tk.Label(d, text=title, bg=CARD, fg=TEXT, font=F(13, True)).pack(anchor="w", padx=S(24), pady=(S(22), S(4)))
        if message:
            tk.Label(d, text=message, bg=CARD, fg=SUB, font=F(10), justify="left",
                     wraplength=S(380)).pack(anchor="w", padx=S(24), pady=(0, S(6)))
        body = tk.Frame(d, bg=CARD)
        body.pack(fill="x", padx=S(24))
        return d, body

    def field(parent, label, value, focus=False, var=None):
        tk.Label(parent, text=label, bg=CARD, fg=SUB, font=F(9, True)).pack(anchor="w", pady=(S(10), S(4)))
        if var is None:
            var = tk.StringVar(value=value)
        box = tk.Frame(parent, bg=BG, highlightthickness=1, highlightbackground=LINE)
        box.pack(fill="x")
        ent = tk.Entry(box, textvariable=var, bg=BG, fg=TEXT, insertbackground=TEXT,
                       relief="flat", font=F(10), bd=0)
        ent.pack(fill="x", padx=S(10), pady=S(7))
        ent.bind("<FocusIn>", lambda e: box.config(highlightbackground=ACCENT))
        ent.bind("<FocusOut>", lambda e: box.config(highlightbackground=LINE))
        if focus:
            ent.select_range(0, "end")
            ent.focus_set()
        return var, box

    def finish_dialog(d, on_ok, ok_text="OK", cancel_text="キャンセル", danger=False):
        result = {"v": None}
        btns = tk.Frame(d, bg=CARD)
        btns.pack(fill="x", padx=S(24), pady=(S(20), S(22)))

        def ok():
            v = on_ok()
            if v is None:
                return
            result["v"] = v
            d.destroy()

        RoundButton(btns, ok_text, ok, height=40, width=120,
                    color=ERR if danger else ACCENT, hover=ERR_HOVER if danger else ACCENT_HOVER,
                    bg=CARD).pack(side="right")
        if cancel_text:
            RoundButton(btns, cancel_text, d.destroy, height=40, width=120, color=GRAY_BTN,
                        hover=GRAY_BTN_HOVER, fg=TEXT, bg=CARD).pack(side="right", padx=(0, S(8)))
        d.bind("<Return>", lambda e: ok())
        d.bind("<Escape>", lambda e: d.destroy())
        d.update_idletasks()
        x = root.winfo_rootx() + (root.winfo_width() - d.winfo_reqwidth()) // 2
        y = root.winfo_rooty() + (root.winfo_height() - d.winfo_reqheight()) // 4
        y = min(y, d.winfo_screenheight() - d.winfo_reqheight() - S(60))
        d.geometry(f"+{max(0, x)}+{max(0, y)}")
        d.grab_set()
        d.focus_set()
        root.wait_window(d)
        return result["v"]

    def dialog(title, message, entry_text=None, ok_text="OK", cancel_text="キャンセル", danger=False):
        d, body = base_dialog(title, message)
        var = None
        if entry_text is not None:
            var, _ = field(body, "名前", entry_text, focus=True)
        return finish_dialog(d, lambda: var.get() if var is not None else True,
                             ok_text=ok_text, cancel_text=cancel_text, danger=danger)

    def section(text, pady=None):
        f = tk.Frame(root, bg=BG)
        f.pack(fill="x", padx=S(22), pady=pady or (S(20), S(8)))
        tk.Label(f, text=text, bg=BG, fg=TEXT, font=F(10, True)).pack(side="left")
        return f


    # ===== ヘッダー =====
    header = tk.Frame(root, bg=BG)
    header.pack(fill="x", padx=S(18), pady=(S(16), 0))
    tk.Label(header, text="データ入れ替え", bg=BG, fg=TEXT, font=F(17, True)).pack(anchor="w")
    sub_lbl = tk.Label(header, text="", bg=BG, fg=SUB, font=F(8))
    sub_lbl.pack(anchor="w", pady=(S(1), 0))
    upd_st = {"info": None, "busy": False}
    upd_box = tk.Frame(header, bg=BG)
    upd_box.place(relx=1.0, rely=0.0, anchor="ne")
    upd_btn = RoundButton(upd_box, "v" + FS_VERSION, lambda: upd_click(), height=22, width=118,
                          color=GRAY_BTN, hover=GRAY_BTN_HOVER, fg=TEXT, font=F(8, True))
    upd_btn.pack(anchor="e")
    au_btn = RoundButton(upd_box, "", lambda: au_toggle(), height=22, width=118, color=GRAY_BTN,
                         hover=GRAY_BTN_HOVER, fg=TEXT, font=F(8, True))
    au_btn.pack(anchor="e", pady=(S(3), 0))

    def au_draw():
        on = bool(cfg["settings"].get("auto_update", True))
        au_btn.config_button(text="自動更新 " + ("ON" if on else "OFF"))
        au_btn.color, au_btn.hover_color, au_btn.fg = (ACCENT, ACCENT_HOVER, "#ffffff") if on else (GRAY_BTN, GRAY_BTN_HOVER, TEXT)
        au_btn.redraw()

    def au_toggle():
        cfg["settings"]["auto_update"] = not cfg["settings"].get("auto_update", True)
        save_config(cfg)
        au_draw()
    au_draw()

    def upd_set(text, new=False, err=False):
        upd_btn.config_button(text=text)
        upd_btn.color, upd_btn.hover_color, upd_btn.fg = (
            (ACCENT, ACCENT_HOVER, "#ffffff") if new else (GRAY_BTN, GRAY_BTN_HOVER, "#c0392b" if err else TEXT))
        upd_btn.redraw()

    def upd_check_bg(auto=False):
        if upd_st["busy"]:
            return
        upd_st["busy"] = True
        upd_set("確認中…")

        def work():
            r = upd_check(UPDATE_NAME, FS_VERSION)

            def fin(_x):
                upd_st["busy"] = False
                upd_st["info"] = r
                if not r.get("ok"):
                    upd_set("v" + FS_VERSION, err=True)
                elif r.get("new"):
                    upd_set("⬆ 更新あり v" + r["latest"], new=True)
                    # 自動更新ON・何も実行中でない・更新直後でない → そのまま更新して再起動
                    if (auto and r.get("can") and cfg["settings"].get("auto_update", True)
                            and not state["busy"] and not os.environ.get("MONST_JUST_UPDATED")):
                        upd_apply_bg()
                else:
                    upd_set("v" + FS_VERSION)
            jobs.put((fin, None))
        threading.Thread(target=work, daemon=True).start()

    def upd_apply_bg():
        r0 = upd_st["info"] or {}
        if upd_st["busy"]:
            return
        upd_st["busy"] = True
        upd_set("更新中…", new=True)

        def work():
            r = upd_apply(UPDATE_NAME, r0)

            def fin(_x):
                upd_st["busy"] = False
                if r.get("ok"):
                    upd_set("再起動します…", new=True)
                    try:
                        upd_restart()
                    except Exception:
                        upd_set("開き直してください", new=True)
                        return
                    root.after(300, lambda: os._exit(0))
                else:
                    upd_set("更新できません", err=True)
                    set_status(r.get("msg", "更新できませんでした"), "error")
            jobs.put((fin, None))
        threading.Thread(target=work, daemon=True).start()

    def upd_click():
        i = upd_st["info"]
        if i and i.get("ok") and i.get("new"):
            if not i.get("can"):
                set_status("このexeは自動更新に対応していません（ランチャー版にしてください）", "error")
                return
            if state["busy"]:
                set_status("実行中の処理が終わってから更新してください", "error")
                return
            from tkinter import messagebox
            if messagebox.askyesno("更新", "v%s に更新して、再起動します。\nよろしいですか？" % i["latest"], parent=root):
                upd_apply_bg()
        else:
            upd_check_bg()
    btn_row = tk.Frame(root, bg=BG)
    btn_row.pack(fill="x", padx=S(18), pady=(S(10), 0))
    RoundButton(btn_row, "設定", lambda: open_settings(), height=28, width=62, color=GRAY_BTN,
                hover=GRAY_BTN_HOVER, fg=TEXT, font=F(8, True)).pack(side="right")
    start_btn = RoundButton(btn_row, "▶ 3台起動", lambda: start_all(), height=28, width=84, font=F(8, True))
    start_btn.pack(side="right", padx=(0, S(4)))
    RoundButton(btn_row, "更新", lambda: open_refresh(), height=28, width=62, color=GRAY_BTN,
                hover=GRAY_BTN_HOVER, fg=TEXT, font=F(8, True)).pack(side="right", padx=(0, S(4)))
    RoundButton(btn_row, "探す", lambda: open_finder(), height=28, width=62, color=soft(ACCENT, 0.1),
                hover=soft(ACCENT, 0.2), fg=ACCENT, font=F(8, True)).pack(side="right", padx=(0, S(4)))
    RoundButton(btn_row, "スマホ", lambda: open_remote_info(), height=28, width=78, color=soft(ACCENT, 0.1),
                hover=soft(ACCENT, 0.2), fg=ACCENT, font=F(8, True)).pack(side="right", padx=(0, S(4)))

    # ===== ① 上書きするLDPlayer =====
    slot_head = section("上書きするLDPlayer")
    slot_row = tk.Frame(root, bg=BG)
    slot_row.pack(fill="x", padx=S(18), after=slot_head)
    slot_summary = tk.Label(slot_head, bg=BG, fg=MUTED, font=F(8))
    slot_summary.pack(side="left", padx=(S(8), 0))

    def slot_summary_text():  # 閉じているときに、選んでいる台を見出しの横に出す
        sl = cfg["slots"][cfg["selected"]]
        return f"{cfg['selected'] + 1}台目「{sl['name']}」"

    def toggle_slots():
        cfg["slots_open"] = not cfg.get("slots_open", True)
        save_config(cfg)
        apply_slots_open()

    def apply_slots_open():
        if cfg.get("slots_open", True):
            slot_row.pack(fill="x", padx=S(18), after=slot_head)
            slot_summary.config(text="")
            slot_toggle.config_button(text="－")
        else:
            slot_row.pack_forget()
            slot_summary.config(text=slot_summary_text())
            slot_toggle.config_button(text="＋")

    slot_toggle = RoundButton(slot_head, "－", lambda: toggle_slots(), height=26, width=30, color=GRAY_BTN,
                              hover=GRAY_BTN_HOVER, fg=TEXT, font=F(10, True))
    slot_toggle.pack(side="right")
    apply_slots_open()
    state = {"devices": set(), "busy": False, "polling": False, "shots": {}}
    for _sl in cfg["slots"]:
        if shot_path(_sl["serial"]).is_file():
            state["shots"][_sl["serial"]] = (shot_path(_sl["serial"]), "")
    _thumbs = {}

    def thumb_for(path, maxw, maxh):
        """画面の画像を枠に収まる大きさで読み込む（同じものは使い回す）"""
        try:
            mt = os.path.getmtime(path)
        except OSError:
            return None
        key = (str(path), mt, maxw, maxh)
        if key not in _thumbs:
            try:
                img = tk.PhotoImage(file=str(path))
            except Exception:
                return None
            f = max(1, -(-img.width() // max(1, maxw)), -(-img.height() // max(1, maxh)))
            _thumbs[key] = img.subsample(f, f) if f > 1 else img
        return _thumbs[key]

    def ldconsole_ok():
        lc_ = cfg["settings"].get("ldconsole", "")
        return bool(lc_) and Path(lc_).is_file()

    class SlotCard(tk.Canvas):
        def __init__(self, master, i):
            super().__init__(master, height=S(156), bg=BG, highlightthickness=0, bd=0, cursor="hand2")
            self.i = i
            self._hover = False
            self.bind("<Configure>", lambda e: self.redraw())
            self.bind("<Enter>", lambda e: self._set_hover(True))
            self.bind("<Leave>", lambda e: self._set_hover(False))
            self.bind("<ButtonRelease-1>", self._click)

        def _set_hover(self, v):
            self._hover = v
            self.redraw()

        def redraw(self):
            self.delete("all")
            w, h = self.winfo_width(), self.winfo_height()
            if w < 40:
                return
            slot = cfg["slots"][self.i]
            color = SLOT_COLORS[self.i]
            sel = self.i == cfg["selected"]
            m = S(2)
            if sel:
                fill = soft(color, 0.07)
                rrect(self, m, m, w - m, h - m, S(14), fill, BG, border=color, bw=S(2))
            else:
                fill = CARD_HOVER if self._hover else CARD
                rrect(self, m, m, w - m, h - m, S(14), fill, BG, border=LINE, bw=1)
            x0 = m + S(16)
            cy = m + S(28)
            circle(self, x0 + S(14), cy, S(14), color, fill)
            self.create_text(x0 + S(14), cy, text=str(self.i + 1), fill="#ffffff", font=F(10, True))
            if sel:
                circle(self, w - m - S(22), cy, S(10), color, fill)
                self.create_text(w - m - S(22), cy, text="✓", fill="#ffffff", font=F(8, True))
            maxw = w - x0 - S(18)
            self.create_text(x0, cy + S(30), anchor="w", font=F(12, True), fill=TEXT,
                             text=shorten(slot["name"], F(12, True), maxw))
            online = slot["serial"] in state["devices"]
            dot = OK if online else MUTED
            circle(self, x0 + S(4), cy + S(52), S(4), dot, fill)
            boot_w = 0
            if not online and ldconsole_ok() and str(slot.get("index", "")) != "":
                bh_ = S(20)
                boot_w = text_w("▶ 起動", F(8, True)) + S(16)
                bx = w - m - S(12) - boot_w
                rrect(self, bx, cy + S(52) - bh_ // 2, bx + boot_w, cy + S(52) + bh_ // 2, bh_ // 2,
                      soft(OK, 0.14), fill, tags=("boot",))
                self.create_text(bx + boot_w / 2, cy + S(52), text="▶ 起動", fill=OK, font=F(8, True), tags=("boot",))
                boot_w += S(6)
            if not boot_w:  # 起動ボタンが無いときだけ接続先（番号だけの短い形）を出す
                self.create_text(x0 + S(13), cy + S(52), anchor="w", font=F(8), fill=SUB,
                                 text=slot["serial"].replace("emulator-", ""))
            nm = backup_name(slot["applied"]) if slot["applied"] else None
            self.create_text(x0, cy + S(74), anchor="w", font=F(9, True) if nm else F(9),
                             fill=color if nm else MUTED, text=shorten(nm or "―", F(9), maxw))
            # 下のボタン（保存・編集）
            # 幅を3等分して並べるので、カードが狭くても必ず枠の中に収まる
            bh = S(24)
            by = h - m - S(12) - bh
            gap = S(4)
            bx = m + S(10)
            bw_ = max(S(24), (w - 2 * (m + S(10)) - 2 * gap) // 3)
            for key, label, fg_, bg_ in (("gear", "編集", SUB, GRAY_BTN),
                                         ("save", "保存", ACCENT, soft(ACCENT, 0.1)),
                                         ("del", "消去", ERR, soft(ERR, 0.1))):
                rrect(self, bx, by, bx + bw_, by + bh, bh // 2, bg_, fill, tags=(key,))
                self.create_text(bx + bw_ / 2, by + bh / 2, text=label, fill=fg_, font=F(8, True), tags=(key,))
                bx += bw_ + gap

        def _click(self, e):
            tags = set()
            for it in self.find_overlapping(e.x, e.y, e.x, e.y):
                tags.update(self.gettags(it))
            if "gear" in tags:
                edit_slot(self.i)
            elif "boot" in tags:
                boot_slot(self.i)
            elif "save" in tags:
                save_from_slot(self.i)
            elif "del" in tags:
                delete_from_slot(self.i)
            else:
                select_slot(self.i)

    slot_cards = []

    def build_slot_cards():
        for c in slot_cards:
            try:
                c.destroy()
            except Exception:
                pass
        slot_cards.clear()
        for i in range(MAX_SLOTS):
            slot_row.columnconfigure(i, weight=1 if i < SLOT_COUNT else 0, uniform="slot" if i < SLOT_COUNT else "")
        for i in range(SLOT_COUNT):
            c = SlotCard(slot_row, i)
            c.grid(row=0, column=i, sticky="nsew", padx=S(4))
            slot_cards.append(c)

    build_slot_cards()

    def refresh_per_set_text():
        sub_lbl.config(text=f"LDPlayer {SLOT_COUNT}台のデータをまとめて入れ替え")
        start_btn.config_button(text=f"▶ {SLOT_COUNT}台起動")
        per_seg.set(SLOT_COUNT)

    def set_per_set(n):
        global SLOT_COUNT
        if n == SLOT_COUNT or n not in (2, 3):
            return
        if state["busy"]:
            set_status("実行中の処理が終わってから切り替えてください", "error")
            per_seg.set(SLOT_COUNT)
            return
        allsl = list(cfg["slots"]) + list(cfg.get("slots_spare") or [])
        cfg["slots"], cfg["slots_spare"] = allsl[:n], allsl[n:]
        cfg["per_set"] = n
        SLOT_COUNT = n
        if cfg["selected"] >= n:
            cfg["selected"] = 0
        cfg["group"] = 0
        save_config(cfg)
        build_slot_cards()
        refresh_per_set_text()
        draw_all()
        set_status(f"1セット {n}台モードにしました（セットは上から{n}つずつ）", "ok")

    per_seg = SegSwitch(slot_head, [("2台", 2), ("3台", 3)], SLOT_COUNT, lambda n: set_per_set(n))
    per_seg.pack(side="right", padx=(0, S(8)))
    UI_HOOKS["per_set"] = set_per_set

    def select_slot(i):
        cfg["selected"] = i
        save_config(cfg)
        draw_all()

    def edit_slot(i):
        slot = cfg["slots"][i]
        d, body = base_dialog(f"{i + 1}台目の設定", "どのLDPlayerに入れるかを選んでください。")
        name_var, _ = field(body, "表示名", slot["name"])
        tk.Label(body, text="接続先（起動中のLDPlayer）", bg=CARD, fg=SUB, font=F(9, True)
                 ).pack(anchor="w", pady=(S(14), S(4)))
        serial_var = tk.StringVar(value=slot["serial"])
        devs = sorted(state["devices"])
        if devs:
            for dev in devs:
                tk.Radiobutton(body, text=dev, variable=serial_var, value=dev, bg=CARD, fg=TEXT,
                               activebackground=CARD, selectcolor=CARD, font=F(10), anchor="w",
                               highlightthickness=0, bd=0).pack(anchor="w")
        else:
            tk.Label(body, text="起動中のLDPlayerが見つかりません", bg=CARD, fg=MUTED, font=F(9)).pack(anchor="w")
        field(body, "または直接入力", None, var=serial_var)
        tk.Label(body, text="目安：1台目 emulator-5554 ／ 2台目 emulator-5556 ／ 3台目 emulator-5558",
                 bg=CARD, fg=MUTED, font=F(8), justify="left", wraplength=S(380)).pack(anchor="w", pady=(S(6), 0))
        index_var, _ = field(body, "LDPlayerの番号（マルチプレイヤーに出ている番号。自動起動に使います）",
                             str(slot.get("index", "")))
        err_lb = tk.Label(body, text="", bg=CARD, fg=ERR, font=F(9))
        err_lb.pack(anchor="w")

        def fill_serial(*_a):  # 番号を入れたら、接続先が空のときだけ目安を入れる
            v = index_var.get().strip()
            if v.isdigit() and not serial_var.get().strip():
                serial_var.set(default_serial(v))

        index_var.trace_add("write", fill_serial)

        def on_ok():
            idx = index_var.get().strip()
            if idx and not idx.isdigit():
                err_lb.config(text="番号は数字で入れてください")
                return None
            return (name_var.get().strip() or f"{i + 1}台目", serial_var.get().strip(), idx)

        res = finish_dialog(d, on_ok, ok_text="保存")
        if not res or not res[1]:
            return
        if res[1] != slot["serial"]:
            slot["applied"] = None
        slot["name"], slot["serial"], slot["index"] = res
        cfg["selected"] = i
        save_config(cfg)
        draw_all()

    # ===== ② バックアップ一覧 =====
    head = section("バックアップ")
    backup_hint = tk.Label(root, bg=BG, fg=SUB, font=F(8), anchor="w")   # 並べ替え中だけ、見出しの下に出す

    sort_ui = {"on": False, "btn": None}  # バックアップの並べ替えモード（「編集」ボタンで切り替え）

    def add_backup():
        p = filedialog.askdirectory(title="バックアップフォルダを選択")
        if not p:
            return
        if any(b["path"] == p for b in cfg["backups"]):
            dialog("追加できません", "そのフォルダはもう登録されています", cancel_text=None)
            return
        name = dialog("名前を付ける", "このバックアップの表示名（空欄ならフォルダ名）", entry_text=Path(p).name)
        if name is None:
            return
        cfg["backups"].append({"name": name.strip() or Path(p).name, "path": p, "memo": "", "last_used": ""})
        save_config(cfg)
        draw_all()
        root.after(80, lambda: list_canvas.yview_moveto(1.0))

    def add_backups_bulk():
        p = filedialog.askdirectory(title="まとめて追加する元のフォルダを選択（中の各フォルダを、1つずつバックアップにします）")
        if not p:
            return
        cands = list_backup_candidates(p, [b["path"] for b in cfg["backups"]])
        if not cands:
            if is_full_backup(p) or any(c.is_file() for c in Path(p).iterdir()):
                dialog("まとめて追加できません",
                       "選んだフォルダ自体がバックアップのようです。1つだけ追加するときは「＋ 追加」を使ってください。\n"
                       "まとめて追加するときは、バックアップのフォルダがいくつも入っている「親のフォルダ」を選んでください。", cancel_text=None)
            else:
                dialog("まとめて追加できません", "追加できるフォルダが見つかりませんでした", cancel_text=None)
            return
        d, body = base_dialog("バックアップをまとめて追加",
                              f"「{Path(p).name}」の中のフォルダです。追加するものにチェックを入れてください。")
        wrap = tk.Frame(body, bg=BG, highlightthickness=1, highlightbackground=LINE)
        wrap.pack(fill="x", pady=(S(8), 0))
        cv = tk.Canvas(wrap, bg=BG, highlightthickness=0, bd=0, height=S(min(260, 34 * len(cands) + 6)), width=S(380))
        vsb = ttk.Scrollbar(wrap, orient="vertical", command=cv.yview, style="Light.Vertical.TScrollbar")
        lst = tk.Frame(cv, bg=BG)
        lst.bind("<Configure>", lambda e: cv.configure(scrollregion=cv.bbox("all")))
        cv.create_window((0, 0), window=lst, anchor="nw")
        cv.configure(yscrollcommand=vsb.set)
        cv.pack(side="left", fill="x", expand=True)
        if len(cands) * 34 > 260:
            vsb.pack(side="right", fill="y")
        checks = []
        for nm, path, reg in cands:
            v = tk.BooleanVar(value=not reg)
            cb = tk.Checkbutton(lst, text=nm + ("　（登録済み）" if reg else ""), variable=v, bg=BG, activebackground=BG,
                                fg=MUTED if reg else TEXT, font=F(10), anchor="w", state="disabled" if reg else "normal")
            cb.pack(fill="x", padx=S(8), pady=S(2))
            checks.append((nm, path, v, reg))

        def mouse(e):
            cv.yview_scroll(-1 if e.delta > 0 else 1, "units")
        cv.bind("<MouseWheel>", mouse)
        lst.bind("<MouseWheel>", mouse)
        sel = tk.Frame(body, bg=CARD)
        sel.pack(fill="x", pady=(S(6), 0))

        def set_all(on):
            for _n, _p, v, reg in checks:
                if not reg:
                    v.set(on)
        RoundButton(sel, "すべて選ぶ", lambda: set_all(True), height=28, width=96, font=F(9, True), color=GRAY_BTN,
                    hover=GRAY_BTN_HOVER, fg=TEXT, bg=CARD).pack(side="left")
        RoundButton(sel, "すべて外す", lambda: set_all(False), height=28, width=96, font=F(9, True), color=GRAY_BTN,
                    hover=GRAY_BTN_HOVER, fg=TEXT, bg=CARD).pack(side="left", padx=(S(6), 0))
        tk.Label(body, text="名前のつけかた", bg=CARD, fg=SUB, font=F(9, True)).pack(anchor="w", pady=(S(12), S(2)))
        mode = tk.StringVar(value="folder")
        tk.Radiobutton(body, text="フォルダ名のまま登録する", variable=mode, value="folder", bg=CARD, activebackground=CARD,
                       fg=TEXT, font=F(10), anchor="w").pack(fill="x")
        tk.Radiobutton(body, text="1件ずつ名前を付けながら登録する（フォルダ名が入力欄に入ります）", variable=mode, value="ask",
                       bg=CARD, activebackground=CARD, fg=TEXT, font=F(10), anchor="w").pack(fill="x")

        def collect():
            chosen = [(n, pth) for n, pth, v, reg in checks if v.get() and not reg]
            if not chosen:
                return None
            return {"items": chosen, "mode": mode.get()}
        res = finish_dialog(d, collect, ok_text="追加する")
        if not res:
            return
        added = 0
        total = len(res["items"])
        for i, (nm, pth) in enumerate(res["items"], 1):
            name = nm
            if res["mode"] == "ask":
                got = dialog("名前を付ける", f"（{i}/{total}）このバックアップの表示名（空欄ならフォルダ名）\n空欄でキャンセルすると、この1件は追加しません",
                             entry_text=nm)
                if got is None:
                    continue
                name = got.strip() or nm
            cfg["backups"].append({"name": name, "path": pth, "memo": "", "last_used": ""})
            added += 1
        if added:
            save_config(cfg)
            draw_all()
            root.after(80, lambda: list_canvas.yview_moveto(1.0))
        set_status(f"{added}件のバックアップを追加しました", "ok")

    UI_HOOKS["add_bulk"] = add_backups_bulk
    RoundButton(head, "＋ 追加", add_backup, height=30, width=78, font=F(9, True),
                color=ACCENT_SOFT, hover=soft(ACCENT, 0.2), fg=ACCENT).pack(side="right")
    RoundButton(head, "まとめて追加", add_backups_bulk, height=30, width=104, font=F(9, True),
                color=ACCENT_SOFT, hover=soft(ACCENT, 0.2), fg=ACCENT).pack(side="right", padx=(0, S(6)))

    def toggle_sort():
        sort_ui["on"] = not sort_ui["on"]
        draw_all()

    sort_ui["btn"] = RoundButton(head, "編集", toggle_sort, height=30, width=62, font=F(9, True),
                                 color=GRAY_BTN, hover=GRAY_BTN_HOVER, fg=TEXT)
    sort_ui["btn"].pack(side="right", padx=(0, S(6)))

    list_wrap = tk.Frame(root, bg=BG)
    list_wrap.pack(fill="both", expand=True, padx=(S(22), S(10)))
    style = ttk.Style()
    try:
        style.theme_use("clam")
    except Exception:
        pass
    style.configure("Light.Vertical.TScrollbar", background="#d3d6df", troughcolor=BG,
                    bordercolor=BG, lightcolor="#d3d6df", darkcolor="#d3d6df",
                    arrowcolor=BG, gripcount=0, relief="flat", arrowsize=S(6))
    style.map("Light.Vertical.TScrollbar", background=[("active", "#bfc3ce")])
    list_canvas = tk.Canvas(list_wrap, bg=BG, highlightthickness=0, bd=0, height=S(120))
    sb = ttk.Scrollbar(list_wrap, orient="vertical", command=list_canvas.yview,
                       style="Light.Vertical.TScrollbar")
    inner = tk.Frame(list_canvas, bg=BG)
    inner.bind("<Configure>", lambda e: list_canvas.configure(scrollregion=list_canvas.bbox("all")))
    win = list_canvas.create_window((0, 0), window=inner, anchor="nw")
    list_canvas.bind("<Configure>", lambda e: list_canvas.itemconfigure(win, width=e.width))
    list_canvas.configure(yscrollcommand=sb.set)
    list_canvas.pack(side="left", fill="both", expand=True)
    sb.pack(side="right", fill="y", padx=(S(6), 0))

    def on_wheel(e):
        bb = list_canvas.bbox("all")
        if bb and bb[3] <= list_canvas.winfo_height():
            return
        delta = e.delta if abs(e.delta) < 120 else e.delta // 120
        list_canvas.yview_scroll(-delta, "units")

    root.bind_all("<MouseWheel>", on_wheel)
    root.bind_all("<Button-4>", lambda e: list_canvas.yview_scroll(-1, "units"))
    root.bind_all("<Button-5>", lambda e: list_canvas.yview_scroll(1, "units"))

    rows_reg = []
    UI_HOOKS["rows"] = rows_reg
    drag = {"on": False, "row": None, "tgt": None, "tick": None, "line": None}

    def drag_target(ypos):
        t = 0
        for r in rows_reg:
            try:
                if ypos > r.winfo_rooty() + r.winfo_height() / 2:
                    t = r.idx + 1
            except tk.TclError:
                pass
        return t

    def drag_line(t):
        ln = drag["line"]
        if ln is None or not ln.winfo_exists():
            ln = drag["line"] = tk.Frame(inner, bg=ACCENT, height=S(3))
        rows = [r for r in rows_reg if r.winfo_exists()]
        if not rows:
            return
        if t >= len(rows):
            y = rows[-1].winfo_y() + rows[-1].winfo_height()
        else:
            y = rows[t].winfo_y()
        ln.place(x=S(4), y=max(0, y - S(1)), relwidth=1.0, width=-S(8), height=S(3))
        ln.lift()

    def drag_start(row):
        drag.update(on=True, row=row, tgt=row.idx)
        row.configure(cursor="fleur")
        drag_tick()

    def drag_update():
        ypos = root.winfo_pointery()
        drag["tgt"] = drag_target(ypos)
        drag_line(drag["tgt"])

    def drag_tick():
        if not drag["on"]:
            return
        try:
            ypos = root.winfo_pointery()
            top = list_canvas.winfo_rooty()
            bot = top + list_canvas.winfo_height()
            if ypos < top + S(36):
                list_canvas.yview_scroll(-1, "units")
            elif ypos > bot - S(36):
                list_canvas.yview_scroll(1, "units")
            drag_update()
        except tk.TclError:
            pass
        drag["tick"] = root.after(60, drag_tick)

    def drag_finish():
        row, t = drag["row"], drag["tgt"]
        drag["on"] = False
        if drag["tick"]:
            try:
                root.after_cancel(drag["tick"])
            except Exception:
                pass
        ln = drag["line"]
        if ln is not None:
            try:
                ln.destroy()
            except Exception:
                pass
            drag["line"] = None
        if row is None or t is None:
            return
        new = t - 1 if t > row.idx else t
        if new != row.idx:
            move_backup_to(row.idx, new)

    class BackupRow(tk.Canvas):
        ICONS = (("edit", "✎"), ("top", "⤒"), ("up", "↑"), ("down", "↓"), ("bottom", "⤓"), ("del", "×"))

        def __init__(self, master, idx):
            b = cfg["backups"][idx]
            tall = bool(b.get("memo") or b.get("last_used"))
            super().__init__(master, height=S(68 if tall else 60), bg=BG, highlightthickness=0, bd=0,
                             cursor="hand2")
            self.idx = idx
            self._hover = False
            self._hv = 0.0
            self._press = None
            rows_reg.append(self)
            self.bind("<Configure>", lambda e: self.redraw())
            self.bind("<Enter>", lambda e: self._set_hover(True))
            self.bind("<Leave>", lambda e: self._set_hover(False))
            self.bind("<ButtonPress-1>", self._down)
            self.bind("<B1-Motion>", self._drag)
            self.bind("<ButtonRelease-1>", self._up)

        # 並べ替えモードで、左の番号の丸をつかんで動かすと、好きな位置へ移せる(端に寄せると自動でスクロール)
        def _down(self, e):
            self._press = (e.x, e.y) if (sort_ui["on"] and e.x <= S(52)) else None

        def _drag(self, e):
            if self._press is None:
                return
            if not drag["on"] and abs(e.y - self._press[1]) > S(6):
                drag_start(self)
            if drag["on"]:
                drag_update()

        def _up(self, e):
            if drag["on"]:
                drag_finish()
                self._press = None
                return
            self._press = None
            self._click(e)

        def _set_hover(self, v):
            if v == self._hover:
                return
            self._hover = v
            a, b = self._hv, (1.0 if v else 0.0)
            tween(self, DUR_QUICK, lambda p: self._anim(a + (b - a) * p), key="hv")

        def _anim(self, x):
            self._hv = x
            self.redraw()

        def redraw(self):
            self.delete("all")
            w, h = self.winfo_width(), self.winfo_height()
            if w < 60:
                return
            idx = self.idx
            b = cfg["backups"][idx]
            k = idx % SLOT_COUNT
            color = SLOT_COLORS[k]
            using = any(s["applied"] == b["path"] for s in cfg["slots"])
            fill = blend(CARD_HOVER, CARD, self._hv)
            p = S(3)
            if using:
                rrect(self, 0, p, w, h - p, S(12), fill, BG, border=color, bw=S(2))
            else:
                rrect(self, 0, p, w, h - p, S(12), fill, BG, border=LINE, bw=1)
            cy = h / 2
            # 番号の丸（入る先の色）
            circle(self, S(30), cy, S(14), soft(color, 0.14), fill)
            self.create_text(S(30), cy, text=str(idx + 1), fill=color, font=F(9, True))
            if sort_ui["on"]:
                self.create_text(S(30), cy + S(21), text="⠿", fill=MUTED, font=F(7))      # つかめる印
            # 右側：並べ替え・削除
            # 並べ替えモードのときだけ、右側に ✎ ↑ ↓ × を出す
            x = w - S(22) if sort_ui["on"] else w - S(12)
            for key, ch in (reversed(self.ICONS) if sort_ui["on"] else ()):
                circle(self, x, cy, S(13), fill, fill, tags=(key, key + "_bg"))
                self.create_text(x, cy, text=ch, font=F(10, True) if key != "del" else F(9, True),
                                 fill=ERR if key == "del" else (ACCENT if key == "edit" else MUTED), tags=(key,))
                self.tag_bind(key, "<Enter>", lambda e, kk=key: self._icon_hover(kk, True))
                self.tag_bind(key, "<Leave>", lambda e, kk=key: self._icon_hover(kk, False))
                x -= S(29)
            # 入る先のタグ
            right = x + S(10)
            if not sort_ui["on"]:  # 並べ替え中はボタンで幅を使うので、名前の邪魔にならないよう省く
                tgt = shorten(cfg["slots"][k]["name"], F(8, True), S(90))
                tw = pill(self, right, cy, tgt, color, soft(color, 0.12), fill, F(8, True), anchor="e")
                right -= tw + S(6)
            if is_kz_max(b):
                mw = pill(self, right, cy, "💖 MAX", "#D6336C", soft("#D6336C", 0.12), fill, F(8, True), anchor="e")
                right -= mw + S(6)
            if using:
                uw = pill(self, right, cy, "使用中", OK, soft(OK, 0.12), fill, F(8, True), anchor="e")
                right -= uw + S(6)
            spec = F(11, True)
            sub_parts = []
            if b.get("memo"):
                sub_parts.append(b["memo"].replace("\n", " "))
            if b.get("last_used"):
                sub_parts.append(f"最終 {b['last_used']}")
            if sub_parts:
                self.create_text(S(54), cy - S(9), anchor="w", fill=TEXT, font=spec,
                                 text=shorten(b["name"], spec, right - S(62)))
                self.create_text(S(54), cy + S(12), anchor="w", fill=SUB, font=F(8),
                                 text=shorten("　·　".join(sub_parts), F(8), right - S(62)))
            else:
                self.create_text(S(54), cy, anchor="w", fill=TEXT, font=spec,
                                 text=shorten(b["name"], spec, right - S(62)))

        def _icon_hover(self, key, on):
            for it in self.find_withtag(key + "_bg"):
                if self.type(it) == "rectangle":
                    self.itemconfig(it, fill=GRAY_BTN if on else (CARD_HOVER if self._hover else CARD))

        def _click(self, e):
            if not (0 <= e.x <= self.winfo_width() and 0 <= e.y <= self.winfo_height()):
                return
            tags = set()
            for it in self.find_overlapping(e.x, e.y, e.x, e.y):
                tags.update(self.gettags(it))
            if not sort_ui["on"]:  # 通常時は行をタップすると、そのバックアップを入れる
                click_backup(self.idx)
            elif "edit" in tags:
                edit_backup(self.idx)
            elif "top" in tags:
                move_backup_to(self.idx, 0)
            elif "bottom" in tags:
                move_backup_to(self.idx, len(cfg["backups"]) - 1)
            elif "up" in tags:
                move_backup(self.idx, -1)
            elif "down" in tags:
                move_backup(self.idx, 1)
            elif "del" in tags:
                remove_backup(self.idx)

    def edit_backup(idx):
        b = cfg["backups"][idx]
        d, body = base_dialog("バックアップの名前とメモ", b["path"])
        name_var, _ = field(body, "名前", b["name"], focus=True)
        tk.Label(body, text="メモ（モンストID、ランク、何用のアカウントかなど）", bg=CARD, fg=SUB, font=F(9, True)
                 ).pack(anchor="w", pady=(S(10), S(4)))
        box = tk.Frame(body, bg=BG, highlightthickness=1, highlightbackground=LINE)
        box.pack(fill="x")
        memo_txt = tk.Text(box, height=3, bg=BG, fg=TEXT, insertbackground=TEXT, relief="flat", font=F(10),
                           bd=0, wrap="word")
        memo_txt.pack(fill="x", padx=S(10), pady=S(7))
        memo_txt.insert("1.0", b.get("memo", ""))
        last = b.get("last_used") or "まだ使っていません"
        tk.Label(body, text=f"最後に使った日時：{last}", bg=CARD, fg=MUTED, font=F(8)).pack(anchor="w", pady=(S(8), 0))

        def on_ok():
            return (name_var.get().strip() or b["name"], memo_txt.get("1.0", "end").strip())

        memo_txt.bind("<Return>", lambda e: (memo_txt.insert("insert", "\n"), "break")[1])
        res = finish_dialog(d, on_ok, ok_text="保存")
        if res:
            b["name"], b["memo"] = res
            save_config(cfg)
            draw_all()

    def touch_backup(path):
        for b in cfg["backups"]:
            if b["path"] == path:
                b["last_used"] = time.strftime("%m/%d %H:%M")

    UI_HOOKS["sort"] = lambda: toggle_sort()
    UI_HOOKS["move_to"] = lambda i, n: move_backup_to(i, n)

    def move_backup_to(idx, new):
        bl = cfg["backups"]
        new = max(0, min(len(bl) - 1, new))
        if new == idx:
            return
        bl.insert(new, bl.pop(idx))
        save_config(cfg)
        draw_all()

    def move_backup(idx, step):
        j = idx + step
        bl = cfg["backups"]
        if 0 <= j < len(bl):
            bl[idx], bl[j] = bl[j], bl[idx]
            save_config(cfg)
            draw_all()

    def remove_backup(idx):
        b = cfg["backups"][idx]
        if dialog("一覧から外す", f"「{b['name']}」を一覧から外しますか？\nフォルダ自体は消えません。",
                  ok_text="外す", danger=True):
            cfg["backups"].pop(idx)
            for s in cfg["slots"]:
                if s["applied"] == b["path"]:
                    s["applied"] = None
            clamp_group()
            save_config(cfg)
            draw_all()

    def show_fails(fails):
        if mini.get("win"):
            close_mini()
        dialog("一部失敗しました", "上書きできなかったファイル:\n" + "\n".join(fails[:15]), cancel_text=None)

    def swap_one(st, slot, b, applied, prog):
        """（別スレッド用）1台ぶん：起動確認 → 書き戻し → 入れ替え。結果の辞書を返す"""
        adb, pkg = st["adb"], st["pkg"]
        ok, e = ensure_online(adb, st.get("ldconsole", ""), slot["serial"], slot.get("index"), prog, slot["name"])
        if not ok:
            return {"err": e}
        wb = None
        if (st.get("writeback") and applied and applied != b["path"] and Path(applied).is_dir()
                and is_full_backup(applied)):
            prog("今のデータを元のバックアップに書き戻しています…")
            su_shell(adb, slot["serial"], f"am force-stop {pkg}")
            ok, e, info = update_backup(adb, slot["serial"], pkg, applied, exclude_names(st), include_names(st), prog)
            if not ok:
                return {"err": f"書き戻しに失敗したので、入れ替えをやめました：{e}"}
            wb = info
        count, err, fails = push_backup(adb, slot["serial"], pkg, b["path"], target_files(st), st["launch"],
                                        exclude_names(st), include_names(st), prog)
        return {"err": err, "count": count, "fails": fails, "wb": wb}

    def shots_enabled(st):
        return False  # 画面の撮影・表示はなし

    def shot_wait(st):
        try:
            return max(0, min(300, int(float(str(st.get("shot_wait", "20")).strip() or 0))))
        except ValueError:
            return 20

    def take_shots(st, serials, prog):
        """（別スレッド用）アプリが立ち上がるのを待ってから画面を撮る"""
        wait = shot_wait(st)
        for t in range(wait, 0, -1):
            prog(f"アプリの起動を待っています…（あと{t}秒で画面を撮ります）")
            time.sleep(1)
        res = {}
        for sr in serials:
            try:
                res[sr] = capture_screen(st["adb"], sr)
            except Exception:
                res[sr] = None
        return res

    def apply_shots(shots):
        now = time.strftime("%H:%M")
        for sr, pth in (shots or {}).items():
            if pth:
                state["shots"][sr] = (pth, now)

    def wb_note(name, wb):
        if not wb:
            return ""
        return f"（{name} は書き戻し済み：{wb[0]}件）" if wb[0] else f"（{name} は変化なし）"

    def click_backup(idx):
        if state["busy"]:
            return
        err = check_ready(cfg)
        if err:
            set_status(err, "error")
            return
        slot = cfg["slots"][cfg["selected"]]
        b = cfg["backups"][idx]
        st = dict(cfg["settings"])
        applied = slot["applied"]
        applied_name = backup_name(applied) if applied else None
        set_busy(True)
        set_status(f"{b['name']} を {slot['name']} に入れています…")
        prog = make_progress(f"{slot['name']}：")

        def work():
            r = swap_one(st, dict(slot), b, applied, prog)
            if not r.get("err") and r.get("count") and shots_enabled(st):
                r["shots"] = take_shots(st, [slot["serial"]], prog)
            return r

        def done(r):
            set_busy(False)
            if isinstance(r, Exception):
                set_status(f"エラー：{r}", "error")
                return
            if r.get("wb") is not None and applied:
                touch_backup(applied)
            if r.get("err"):
                save_config(cfg)
                draw_all()
                set_status(f"{slot['name']}：{r['err']}", "error")
                return
            if r["count"]:
                slot["applied"] = b["path"]
                touch_backup(b["path"])
            apply_shots(r.get("shots"))
            save_config(cfg)
            draw_all()
            note = wb_note(applied_name, r.get("wb"))
            if r["fails"]:
                set_status(f"{b['name']} → {slot['name']}　{r['count']}件上書き／{len(r['fails'])}件できず{note}", "error")
                show_fails(r["fails"])
            else:
                set_status(f"{b['name']} → {slot['name']}　入れ替えました{note}", "ok")

        run_bg(work, done)

    def boot_slot(i):
        if state["busy"]:
            return
        slot = cfg["slots"][i]
        st = dict(cfg["settings"])
        set_busy(True)
        prog = make_progress("")

        def done(r):
            set_busy(False)
            if isinstance(r, Exception):
                set_status(f"エラー：{r}", "error")
                return
            ok, e = r
            state["devices"] = set()
            set_status(e or f"{slot['name']} を起動しました", "error" if e else "ok")
            draw_all()

        run_bg(lambda: ensure_online(st["adb"], st.get("ldconsole", ""), slot["serial"], slot.get("index"),
                                     prog, slot["name"]), done)

    def view_shot(i):
        slot = cfg["slots"][i]
        shot = state["shots"].get(slot["serial"])
        if not shot:
            return
        img = thumb_for(shot[0], int(root.winfo_screenwidth() * 0.6), int(root.winfo_screenheight() * 0.7))
        if img is None:
            return
        d, body = base_dialog(f"{slot['name']} の画面", f"{shot[1]} に撮った画面です" if shot[1] else None)
        tk.Label(body, image=img, bg=CARD).pack(pady=(S(6), 0))
        finish_dialog(d, lambda: True, ok_text="閉じる", cancel_text=None)

    def draw_backups():
        y = list_canvas.yview()[0]
        rows_reg.clear()
        drag["line"] = None
        for w in inner.winfo_children():
            w.destroy()
        sel = cfg["slots"][cfg["selected"]]
        if sort_ui["on"]:
            backup_hint.config(text="番号の丸をつかんで好きな位置へ / ⤒ 一番上へ　⤓ 一番下へ")
            backup_hint.pack(fill="x", padx=S(24), after=head)
        else:
            backup_hint.pack_forget()
        if sort_ui["btn"] is not None:
            sort_ui["btn"].config_button(text="完了" if sort_ui["on"] else "編集")
        bl = cfg["backups"]
        if not bl:
            tk.Label(inner, text="バックアップがまだありません", bg=BG, fg=TEXT,
                     font=F(11, True)).pack(pady=(S(36), S(4)))
            tk.Label(inner, text="上の各LDPlayerの「保存」で今のデータを取り込むか、\n右上の「＋ 追加」でフォルダを登録してください\n上から" + str(SLOT_COUNT) + "つずつが1セットになります",
                     bg=BG, fg=SUB, font=F(9), justify="center").pack()
            return
        n = group_count(bl)
        nxt = (cfg["group"] + 1) % n
        for idx in range(len(bl)):
            g = idx // SLOT_COUNT
            if idx % SLOT_COUNT == 0:
                hf = tk.Frame(inner, bg=BG)
                hf.pack(fill="x", padx=S(4), pady=(S(14) if idx else S(0), S(4)))
                e = min(idx + SLOT_COUNT, len(bl))
                tk.Label(hf, text=f"SET {g + 1}", bg=BG, fg=TEXT, font=F(10, True)).pack(side="left")
                tk.Label(hf, text=f"{idx + 1}〜{e}", bg=BG, fg=MUTED, font=F(8)).pack(side="left", padx=(S(6), 0))
                if g == cfg["group"] or g == nxt:
                    is_now = g == cfg["group"]
                    pc = tk.Canvas(hf, bg=BG, highlightthickness=0, bd=0, height=S(22), width=S(70))
                    pc.pack(side="left", padx=(S(8), 0))
                    pw = pill(pc, 0, S(11), "いまのセット" if is_now else "次", ACCENT if is_now else SUB,
                              ACCENT_SOFT if is_now else GRAY_BTN, BG, F(8, True))
                    pc.config(width=pw + 2)
            BackupRow(inner, idx).pack(fill="x")
        root.after_idle(lambda: list_canvas.yview_moveto(y))

    # ===== ③ 下部：セットで入れ替え =====
    bottom = tk.Frame(root, bg=CARD)
    bottom.pack(fill="x", side="bottom", before=header)
    tk.Frame(bottom, bg=LINE, height=1).pack(fill="x")

    status_row = tk.Frame(bottom, bg=CARD)
    status_row.pack(fill="x", padx=S(22), pady=(S(12), 0))
    status_dot = tk.Label(status_row, text="●", bg=CARD, fg=MUTED, font=F(8))
    status_dot.pack(side="left", anchor="n", pady=(S(2), 0))
    status = tk.Label(status_row, text="準備OK", bg=CARD, fg=SUB, font=F(9),
                      anchor="w", justify="left", wraplength=S(560))
    status.pack(side="left", fill="x", expand=True, padx=(S(6), 0))

    rot_top = tk.Frame(bottom, bg=CARD)
    rot_top.pack(fill="x", padx=S(22), pady=(S(12), 0))
    rot_info = tk.Label(rot_top, bg=CARD, fg=TEXT, font=F(10, True), anchor="w")
    rot_info.pack(side="left")
    rot_sub = tk.Label(rot_top, bg=CARD, fg=MUTED, font=F(8), anchor="w")
    rot_sub.pack(side="left", padx=(S(8), 0))

    def set_group(g):
        n = group_count(cfg["backups"])
        if n:
            cfg["group"] = g % n
            save_config(cfg)
            draw_all()

    RoundButton(rot_top, "›", lambda: set_group(cfg["group"] + 1), height=30, width=30,
                color=GRAY_BTN, hover=GRAY_BTN_HOVER, fg=TEXT, bg=CARD, font=F(12, True)
                ).pack(side="right")
    RoundButton(rot_top, "‹", lambda: set_group(cfg["group"] - 1), height=30, width=30,
                color=GRAY_BTN, hover=GRAY_BTN_HOVER, fg=TEXT, bg=CARD, font=F(12, True)
                ).pack(side="right", padx=(0, S(6)))
    tk.Label(rot_top, text="セット調整", bg=CARD, fg=MUTED, font=F(8)).pack(side="right", padx=(0, S(8)))
    RoundButton(rot_top, "⧉ ミニ表示", lambda: open_mini(), height=26, width=92, color=soft(ACCENT, 0.1),
                hover=soft(ACCENT, 0.2), fg=ACCENT, bg=CARD, font=F(8, True)).pack(side="right", padx=(0, S(12)))
    rot_warn = tk.Label(bottom, bg=CARD, fg=WARN, font=F(8), anchor="w")

    def run_next(after=None):
        """次のセットへ入れ替える。after(成功か, 文章) は終わったときに呼ぶ。
        他の作業中で始められなかったときだけ、afterを呼ばずにFalseを返す"""
        def fin(ok, text=""):
            if after:
                after(ok, text)
            return True
        if state["busy"]:
            return False
        bl = cfg["backups"]
        n = group_count(bl)
        if n == 0:
            set_status("バックアップが登録されていません", "error")
            return fin(False, "バックアップが登録されていません")
        err = check_ready(cfg)
        if err:
            set_status(err, "error")
            return fin(False, err)
        nxt = (cfg["group"] + 1) % n
        start = nxt * SLOT_COUNT
        plan = [(k, bl[start + k], cfg["slots"][k]) for k in range(SLOT_COUNT) if start + k < len(bl)]
        skipped = [cfg["slots"][k]["name"] for k in range(SLOT_COUNT) if start + k >= len(bl)]
        st = dict(cfg["settings"])
        applied = {k: cfg["slots"][k]["applied"] for k in range(SLOT_COUNT)}
        applied_names = {k: backup_name(v) if v else None for k, v in applied.items()}
        set_busy(True)
        set_status(f"SET {nxt + 1} に入れ替えています…")

        def work():
            out = []
            for k, b, slot in plan:
                try:
                    out.append(swap_one(st, dict(slot), b, applied[k],
                                        make_progress(f"SET {nxt + 1}／{slot['name']}：")))
                except Exception as e:
                    out.append({"err": f"エラー：{e}"})
            shots = None
            ok_serials = [slot["serial"] for (k, b, slot), r in zip(plan, out) if not r.get("err") and r.get("count")]
            if ok_serials and shots_enabled(st):
                shots = take_shots(st, ok_serials, make_progress(f"SET {nxt + 1}："))
            return out, shots

        def done(res):
            set_busy(False)
            if isinstance(res, Exception):
                set_status(f"エラー：{res}", "error")
                fin(False, f"エラー：{res}")
                return
            out, shots = res
            results, msgs, all_fails, notes, errs = [], [], [], [], []
            for (k, b, slot), r in zip(plan, out):
                if r.get("wb") is not None and applied[k]:
                    touch_backup(applied[k])
                    notes.append(wb_note(applied_names[k], r["wb"]))
                if r.get("err"):
                    msgs.append(f"{slot['name']}：{r['err']}")
                    errs.append(f"{slot['name']}：{r['err']}")
                    continue
                if r["count"]:
                    slot["applied"] = b["path"]
                    touch_backup(b["path"])
                    results.append(f"{b['name']}→{slot['name']}")
                all_fails.extend(f"{slot['name']} / {x}" for x in r["fails"])
            msgs += [f"{nm}：このセットにバックアップがないのでそのまま" for nm in skipped]
            apply_shots(shots)
            if results:
                cfg["group"] = nxt
            save_config(cfg)
            draw_all()
            if results:
                text = f"SET {nxt + 1} に入れ替えました：" + "、".join(results) + "".join(notes)
            else:
                text = f"SET {nxt + 1}：入れ替えできませんでした"
            if msgs:
                text += "\n" + "\n".join(msgs)
            set_status(text, "error" if (msgs or all_fails) else "ok")
            if all_fails:
                show_fails(all_fails)
            fin(bool(results) and not errs, text)

        run_bg(work, done)
        return True

    run_btn = RoundButton(bottom, "", run_next, height=54, width=200, font=F(12, True), bg=CARD)
    run_btn.pack(fill="x", padx=S(22), pady=(S(10), S(20)))

    def draw_rotation():
        _draw_rotation()
        if mini.get("win"):
            mini["btn"].config_button(text=run_btn.text, enabled=run_btn.enabled)
            mini["info"].config(text=rot_info.cget("text") + " " + rot_sub.cget("text"))

    def _draw_rotation():
        if state["busy"]:
            run_btn.config_button(text="処理中…", enabled=False)
            return
        bl = cfg["backups"]
        n = group_count(bl)
        rot_warn.pack_forget()
        if n == 0:
            rot_info.config(text="いま：―")
            rot_sub.config(text="")
            run_btn.config_button(text="次のセットへ", enabled=False)
            return
        cur = cfg["group"]
        nxt = (cur + 1) % n
        s, e = nxt * SLOT_COUNT + 1, min(nxt * SLOT_COUNT + SLOT_COUNT, len(bl))
        rot_info.config(text=f"いま SET {cur + 1}")
        rot_sub.config(text=f"／ 全{n}セット")
        if len(bl) % SLOT_COUNT:
            rot_warn.config(text=f"※ バックアップが{len(bl)}個で、{SLOT_COUNT}の倍数ではありません")
            rot_warn.pack(fill="x", padx=S(22), pady=(S(6), 0), before=run_btn)
        run_btn.config_button(text=f"次のセットへ　SET {nxt + 1}（{s}〜{e}）", enabled=True)


    # ===== ミニ表示（「次のセットへ」だけを小さく手前に出す） =====
    mini = {}

    def open_mini():
        if mini.get("win"):
            return
        m = tk.Toplevel(root)
        m.overrideredirect(True)  # 枠なしの小さい窓
        try:
            m.attributes("-topmost", True)
        except Exception:
            pass
        m.configure(bg=LINE)
        fr = tk.Frame(m, bg=CARD)
        fr.pack(fill="both", expand=True, padx=1, pady=1)
        top = tk.Frame(fr, bg=CARD)
        top.pack(fill="x", padx=S(10), pady=(S(8), 0))
        grip = tk.Label(top, text="⠿", bg=CARD, fg=MUTED, font=F(10), cursor="fleur")
        grip.pack(side="left")
        info = tk.Label(top, text="", bg=CARD, fg=TEXT, font=F(9, True), cursor="fleur")
        info.pack(side="left", padx=(S(4), 0))
        RoundButton(top, "元に戻す", close_mini, height=24, width=72, color=GRAY_BTN, hover=GRAY_BTN_HOVER,
                    fg=TEXT, bg=CARD, font=F(8, True)).pack(side="right")
        btn = RoundButton(fr, "", run_next, height=46, width=270, font=F(11, True), bg=CARD)
        btn.pack(fill="x", padx=S(10), pady=(S(8), 0))
        st_lb = tk.Label(fr, text="", bg=CARD, fg=SUB, font=F(8), anchor="w", cursor="fleur")
        st_lb.pack(fill="x", padx=S(12), pady=(S(4), S(8)))
        drag = {}

        def press(e):
            drag["x"], drag["y"] = e.x_root - m.winfo_x(), e.y_root - m.winfo_y()

        def move(e):
            if "x" in drag:
                m.geometry(f"+{e.x_root - drag['x']}+{e.y_root - drag['y']}")

        for w in (fr, top, grip, info, st_lb):
            w.bind("<ButtonPress-1>", press)
            w.bind("<B1-Motion>", move)
        m.update_idletasks()
        pos = cfg.get("mini_pos")
        sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
        if pos and 0 <= pos[0] < sw - S(60) and 0 <= pos[1] < sh - S(60):
            x, y = pos
        else:
            x, y = sw - m.winfo_reqwidth() - S(40), sh - m.winfo_reqheight() - S(90)
        m.geometry(f"+{max(0, x)}+{max(0, y)}")
        mini.update(win=m, btn=btn, info=info, status=st_lb)
        root.withdraw()
        draw_rotation()
        set_status("ミニ表示中です。「元に戻す」で元の画面に戻ります")

    def close_mini():
        m = mini.get("win")
        if not m:
            return
        try:
            cfg["mini_pos"] = [int(m.winfo_x()), int(m.winfo_y())]
            save_config(cfg)
        except Exception:
            pass
        mini.clear()
        try:
            m.destroy()
        except Exception:
            pass
        root.deiconify()
        root.lift()
        draw_rotation()

    def set_status(text, kind="info"):
        remote_status.update(text=(text.splitlines()[0] if text else ""), kind=kind)
        col = {"ok": OK, "error": ERR}.get(kind, ACCENT if state["busy"] else MUTED)
        status_dot.config(fg=col)
        stamp = time.strftime("%H:%M")
        fg_to = TEXT if kind == "ok" else (ERR if kind == "error" else SUB)
        status.config(text=f"{text}　{stamp}" if kind != "info" else text, fg=fg_to)
        if kind in ("ok", "error"):  # 結果の表示だけ、ふわっと出す
            tween(status, DUR_BASE, lambda p: status.config(fg=blend(fg_to, CARD, p)), key="fade")
        if mini.get("win"):
            first = text.splitlines()[0] if text else ""
            mini["status"].config(text="● " + shorten(first, F(8), S(250)),
                                  fg=OK if kind == "ok" else (ERR if kind == "error" else SUB))

    def set_busy(on):
        state["busy"] = on
        root.config(cursor="watch" if on else "")
        draw_rotation()

    # ===== バックグラウンド処理（画面を固めないため） =====
    jobs = queue.Queue()

    def make_progress(prefix=""):
        """作業中の進み具合を下の表示に出す（別スレッドから呼んでOK）"""
        def p(text):
            jobs.put((lambda t: set_status(t) if state["busy"] else None, prefix + text))
        return p

    def run_bg(work, done):
        def t():
            try:
                r = work()
            except Exception as e:
                r = e
            jobs.put((done, r))
        threading.Thread(target=t, daemon=True).start()

    def pump():
        try:
            while True:
                done, r = jobs.get_nowait()
                done(r)
        except queue.Empty:
            pass
        root.after(100, pump)

    def poll_devices():
        adb = cfg["settings"]["adb"]
        if not state["polling"] and adb and Path(adb).is_file():
            state["polling"] = True

            def done(res):
                state["polling"] = False
                devs = set(res) if isinstance(res, list) else set()
                if devs != state["devices"]:
                    state["devices"] = devs
                    for c in slot_cards:
                        c.redraw()
            run_bg(lambda: list_devices(adb), done)
        root.after(4000, poll_devices)

    # ===== 今のデータをバックアップとして保存 =====
    def ensure_backup_dir():
        st = cfg["settings"]
        base = st["backup_dir"]
        if not base or not Path(base).is_dir():
            base = filedialog.askdirectory(title="バックアップを保存する場所を選択（次からはここに保存）")
            if not base:
                return None
            st["backup_dir"] = base
            save_config(cfg)
        return base

    def free_dest(base, name):
        dest = Path(base) / safe_folder_name(name)
        k = 2
        while dest.exists():
            dest = Path(base) / f"{safe_folder_name(name)}_{k}"
            k += 1
        return dest

    # ===== 選んだデータをアプリから消す =====
    def delete_from_slot(i):
        if state["busy"]:
            return
        err = check_ready(cfg)
        if err:
            set_status(err, "error")
            return
        st = dict(cfg["settings"])
        inc = include_names(st)
        if not inc:
            set_status("先に「⚙ 設定」で、保存・入れ替えするものを選んでください（消すのはそれと同じものです）", "error")
            return
        slot = cfg["slots"][i]
        d_, body = base_dialog("選んだデータを消す",
                               f"「{slot['name']}」（{slot['serial']}）のアプリから、次のものを消します。"
                               "アプリは一度止まります。")
        shown = inc[:12]
        more = f"\n…ほか{len(inc) - len(shown)}件" if len(inc) > len(shown) else ""
        tk.Label(body, text="\n".join("・" + pretty(n) for n in shown) + more, bg=BG, fg=TEXT, font=F(10),
                 justify="left", anchor="w", padx=S(12), pady=S(10)).pack(fill="x", pady=(S(6), 0))
        keep_var = tk.BooleanVar(value=True)
        tk.Checkbutton(body, text="消す前に、今のデータをバックアップとして保存する（おすすめ）",
                       variable=keep_var, bg=CARD, fg=TEXT, activebackground=CARD, selectcolor=CARD,
                       font=F(10), highlightthickness=0, bd=0).pack(anchor="w", pady=(S(12), 0))
        tk.Label(body, text="保存しないで消すと、元に戻せません。", bg=CARD, fg=ERR, font=F(9)
                 ).pack(anchor="w", pady=(S(4), 0))
        res = finish_dialog(d_, lambda: {"keep": bool(keep_var.get())}, ok_text="消す", danger=True)
        if not res:
            return
        keep_name, dest = None, None
        if res["keep"]:
            base = ensure_backup_dir()
            if not base:
                return
            keep_name = f"{slot['name']}_消去前_{time.strftime('%m%d_%H%M')}"
            dest = free_dest(base, keep_name)
        set_busy(True)
        set_status(f"{slot['name']} の選んだデータを消しています…")

        def work():
            kept = None
            ok, e = ensure_online(st["adb"], st.get("ldconsole", ""), slot["serial"], slot.get("index"),
                                  make_progress(f"{slot['name']}："), slot["name"])
            if not ok:
                return ("done", None, (0, e, []))
            if dest is not None:
                kept = pull_to_backup(st["adb"], slot["serial"], st["pkg"], exclude_names(st), dest, inc,
                                      make_progress(f"{slot['name']}：消す前の保存 "))
                if kept[1]:
                    return ("keepfail", kept)
            return ("done", kept, delete_items(st["adb"], slot["serial"], st["pkg"], inc, st["launch"]))

        def done(res):
            set_busy(False)
            if isinstance(res, Exception):
                set_status(f"エラー：{res}", "error")
                return
            if res[0] == "keepfail":
                set_status(f"消す前の保存に失敗したので、消すのをやめました：{res[1][1]}", "error")
                return
            _tag, kept, (count, err, ng) = res
            note = ""
            if kept:
                cfg["backups"].append({"name": keep_name, "path": str(dest), "memo": "消去の前に自動で保存",
                                       "last_used": time.strftime("%m/%d %H:%M")})
                note = f"（消す前のデータは「{keep_name}」として保存しました）"
            if err:
                save_config(cfg)
                draw_all()
                set_status(f"{slot['name']}：{err}{note}", "error")
                return
            slot["applied"] = None
            save_config(cfg)
            draw_all()
            if ng:
                set_status(f"{slot['name']}：{count}件消しました／{len(ng)}件消せませんでした{note}", "error")
                show_fails(ng)
            else:
                set_status(f"{slot['name']}：選んだデータを{count}件消しました{note}", "ok")

        run_bg(work, done)

    def save_from_slot(i):
        if state["busy"]:
            return
        err = check_ready(cfg)
        if err:
            set_status(err, "error")
            return
        slot = cfg["slots"][i]
        st = cfg["settings"]
        base = ensure_backup_dir()
        if not base:
            return
        default = f"{slot['name']}_{time.strftime('%m%d_%H%M')}"
        name = dialog("今のデータを保存",
                      f"「{slot['name']}」（{slot['serial']}）の今のデータを、バックアップとして保存します。",
                      entry_text=default, ok_text="保存")
        if name is None:
            return
        name = name.strip() or default
        dest = free_dest(base, name)
        st2 = dict(st)
        set_busy(True)
        set_status(f"{slot['name']} のデータを取り込んでいます…")

        def done(res):
            set_busy(False)
            if isinstance(res, Exception):
                set_status(f"エラー：{res}", "error")
                return
            count, err, info = res
            if err:
                set_status(f"{slot['name']}：{err}", "error")
                return
            cfg["backups"].append({"name": name, "path": str(dest), "memo": "",
                                   "last_used": time.strftime("%m/%d %H:%M")})
            slot["applied"] = str(dest)
            save_config(cfg)
            draw_all()
            root.after(80, lambda: list_canvas.yview_moveto(1.0))
            size = f"（{info[0]}）" if info else ""
            bad = info[1] if len(info) > 1 else []
            if bad:
                set_status(f"「{name}」として保存しました{size}。ただし{len(bad)}個のファイルを取り出せませんでした", "error")
                show_fails(bad)
            else:
                set_status(f"「{name}」として保存しました{size}　一覧の最後に追加しました", "ok")

        def work():
            prog = make_progress(f"{slot['name']}：")
            ok, e = ensure_online(st2["adb"], st2.get("ldconsole", ""), slot["serial"], slot.get("index"),
                                  prog, slot["name"])
            if not ok:
                return 0, e, []
            return pull_to_backup(st2["adb"], slot["serial"], st2["pkg"], exclude_names(st2), dest,
                                  include_names(st2), prog)

        run_bg(work, done)

    # ===== アカウント情報を探す =====
    def open_finder():
        if state["busy"]:
            return
        err = check_ready(cfg)
        if err:
            set_status(err, "error")
            return
        st = cfg["settings"]
        scan = load_scan()
        if scan["pkg"] != st["pkg"]:
            scan = {"snaps": {}, "noise": {}, "times": {}, "pkg": st["pkg"]}
        d, body = base_dialog("アカウント情報を探す",
                              "別々のアカウントが入った台どうしで全ファイルの指紋を比べて、"
                              "アカウントごとに違うファイルを探します。")
        d.minsize(S(640), 1)

        def slot_name(serial):
            for sl in cfg["slots"]:
                if sl["serial"] == serial:
                    return sl["name"]
            return serial

        # ---- ① 指紋を取る ----
        tk.Label(body, text="① 起動中の台（2台以上）の指紋を取る", bg=CARD, fg=TEXT, font=F(10, True)
                 ).pack(anchor="w", pady=(S(10), S(2)))
        tk.Label(body, text="それぞれ違うアカウントが入っている状態で押してください。1台30秒〜1分くらいかかります。",
                 bg=CARD, fg=SUB, font=F(8), wraplength=S(600), justify="left").pack(anchor="w")
        r1 = tk.Frame(body, bg=CARD)
        r1.pack(fill="x", pady=(S(6), 0))
        snap_lb = tk.Label(r1, text="", bg=CARD, fg=SUB, font=F(9), justify="left", anchor="w")
        snap_lb.pack(side="left", fill="x", expand=True)

        # ---- ② ノイズを除く ----
        tk.Label(body, text="② （必要なときだけ）同じアカウントでも変わるファイルを除く", bg=CARD, fg=TEXT,
                 font=F(10, True)).pack(anchor="w", pady=(S(14), S(2)))
        tk.Label(body, text="①のあと、どれか1台でモンストを起動してホーム画面まで進めて終了し、その台を選んで押してください。"
                            "その間に変わったファイルを候補から外します。"
                            "※モンストのように起動のたびにアカウント情報も書き換えるアプリでは、本命まで外れるので使わないでください。",
                 bg=CARD, fg=SUB, font=F(8), wraplength=S(600), justify="left").pack(anchor="w")
        r2 = tk.Frame(body, bg=CARD)
        r2.pack(fill="x", pady=(S(6), 0))
        noise_var = tk.StringVar(value=str(cfg["selected"]))
        for i, sl in enumerate(cfg["slots"]):
            tk.Radiobutton(r2, text=sl["name"], variable=noise_var, value=str(i), bg=CARD, fg=TEXT,
                           activebackground=CARD, selectcolor=CARD, font=F(9), highlightthickness=0,
                           bd=0).pack(side="left", padx=(0, S(10)))
        noise_lb = tk.Label(body, text="", bg=CARD, fg=SUB, font=F(9), anchor="w", justify="left")
        noise_lb.pack(fill="x", pady=(S(4), 0))

        # ---- ③ 結果 ----
        tk.Label(body, text="③ 候補（台ごとに違うファイル）", bg=CARD, fg=TEXT, font=F(10, True)
                 ).pack(anchor="w", pady=(S(14), S(2)))
        r3 = tk.Frame(body, bg=CARD)
        r3.pack(fill="x")
        skip_cache_var = tk.BooleanVar(value=True)
        show_noise_var = tk.BooleanVar(value=False)
        for text, var in (("cache を除く", skip_cache_var), ("除いたノイズも表示", show_noise_var)):
            tk.Checkbutton(r3, text=text, variable=var, command=lambda: draw_results(), bg=CARD, fg=TEXT,
                           activebackground=CARD, selectcolor=CARD, font=F(9), highlightthickness=0,
                           bd=0).pack(side="left", padx=(0, S(14)))
        view_h = min(S(260), int(root.winfo_screenheight() * 0.3))
        lwrap = tk.Frame(body, bg=CARD, highlightthickness=1, highlightbackground=LINE)
        lwrap.pack(fill="both", expand=True, pady=(S(6), 0))
        lc = tk.Canvas(lwrap, bg=CARD, highlightthickness=0, bd=0, height=view_h, width=S(600))
        lsb = ttk.Scrollbar(lwrap, orient="vertical", command=lc.yview, style="Light.Vertical.TScrollbar")
        linner = tk.Frame(lc, bg=CARD)
        linner.bind("<Configure>", lambda e: lc.configure(scrollregion=lc.bbox("all")))
        lwin = lc.create_window((0, 0), window=linner, anchor="nw")
        lc.bind("<Configure>", lambda e: lc.itemconfigure(lwin, width=e.width))
        lc.configure(yscrollcommand=lsb.set)
        lc.pack(side="left", fill="both", expand=True)
        lsb.pack(side="right", fill="y")

        def lwheel(e):
            delta = e.delta if abs(e.delta) < 120 else e.delta // 120
            lc.yview_scroll(-delta, "units")
            return "break"

        d.bind("<MouseWheel>", lwheel)
        d.bind("<Button-4>", lambda e: (lc.yview_scroll(-1, "units"), "break")[1])
        d.bind("<Button-5>", lambda e: (lc.yview_scroll(1, "units"), "break")[1])
        res_lb = tk.Label(body, text="", bg=CARD, fg=SUB, font=F(8), anchor="w", justify="left")
        res_lb.pack(fill="x", pady=(S(4), 0))
        prog_lb = tk.Label(body, text="", bg=CARD, fg=ACCENT, font=F(9), anchor="w", justify="left",
                           wraplength=S(600))
        prog_lb.pack(fill="x", pady=(S(4), 0))

        checks = {}

        def snap_text():
            if not scan["snaps"]:
                return "まだ取っていません"
            return "取得済み：" + "　".join(f"{slot_name(s)}（{scan['times'].get(s, '')}）" for s in scan["snaps"])

        def draw_results():
            snap_lb.config(text=snap_text())
            if scan["noise"]:
                noise_lb.config(text="もう一度取った台：" + "　".join(
                    f"{slot_name(s)}（{scan['times'].get('noise:' + s, '')}）" for s in scan["noise"]))
            else:
                noise_lb.config(text="")
            for w in linner.winfo_children():
                w.destroy()
            cands = find_candidates(scan["snaps"], scan["noise"], skip_cache_var.get())
            n_noise = sum(1 for c in cands if c[3])
            shown = [c for c in cands if show_noise_var.get() or not c[3]]
            for n, size, kind, noisy in shown[:500]:
                if n not in checks:
                    checks[n] = tk.BooleanVar(value=not noisy)
                ok_name = safe_rel(split_loc(n)[1])
                tag = "　※同じ台でも変わる（ノイズ）" if noisy else ""
                tk.Checkbutton(linner, text=f"{pretty(n)}　（{fmt_size(size)}）　{kind}{tag}",
                               variable=checks[n], bg=CARD, fg=(MUTED if noisy else TEXT) if ok_name else MUTED,
                               activebackground=CARD, selectcolor=CARD, font=F(9), highlightthickness=0, bd=0,
                               anchor="w", state="normal" if ok_name else "disabled"
                               ).pack(anchor="w", fill="x", padx=S(10), pady=S(1))
            if len(scan["snaps"]) < 2:
                msg = "2台以上の指紋を取ると、ここに候補が出ます"
            elif not cands:
                msg = "違うファイルが見つかりません。同じアカウントの台どうしを比べていないか確認してください"
            else:
                msg = f"候補 {len(cands) - n_noise}件"
                if n_noise:
                    msg += f"（ノイズとして除いたもの {n_noise}件）"
                if len(shown) > 500:
                    msg += "　※多いので最初の500件だけ表示"
                total = sum(c[1] for c in cands if not c[3])
                msg += f"　合計 約{fmt_size(total)}"
            res_lb.config(text=msg)
            if not shown:
                tk.Label(linner, text="（候補なし）", bg=CARD, fg=MUTED, font=F(9)).pack(pady=S(16))

        def dlg_progress(text):
            jobs.put((lambda t: prog_lb.config(text=t) if prog_lb.winfo_exists() else None, text))

        def take_snaps():
            if state["busy"]:
                return
            serials = []
            for sl in cfg["slots"]:
                if sl["serial"] in state["devices"] and sl["serial"] not in serials:
                    serials.append(sl["serial"])
            if len(serials) < 2:
                prog_lb.config(text="起動中の台が2台以上必要です（カードの点が緑の台）", fg=ERR)
                return
            set_busy(True)
            prog_lb.config(fg=ACCENT)
            adb, pkg = st["adb"], st["pkg"]

            def work():
                return {s: snapshot(adb, s, pkg, dlg_progress) for s in serials}

            def done(res):
                set_busy(False)
                if not prog_lb.winfo_exists():
                    return
                if isinstance(res, Exception):
                    prog_lb.config(text=f"エラー：{res}", fg=ERR)
                    return
                scan["snaps"] = res
                scan["noise"] = {}
                now = time.strftime("%H:%M")
                scan["times"] = {s: now for s in res}
                scan["pkg"] = pkg
                save_scan(scan)
                checks.clear()
                prog_lb.config(text=f"{len(res)}台の指紋を取りました", fg=OK)
                draw_results()

            run_bg(work, done)

        def take_noise():
            if state["busy"]:
                return
            serial = cfg["slots"][int(noise_var.get())]["serial"]
            if serial not in scan["snaps"]:
                prog_lb.config(text="その台は①でまだ指紋を取っていません", fg=ERR)
                return
            if serial not in state["devices"]:
                prog_lb.config(text="その台が起動していません", fg=ERR)
                return
            set_busy(True)
            prog_lb.config(fg=ACCENT)
            adb, pkg = st["adb"], st["pkg"]

            def done(res):
                set_busy(False)
                if not prog_lb.winfo_exists():
                    return
                if isinstance(res, Exception):
                    prog_lb.config(text=f"エラー：{res}", fg=ERR)
                    return
                scan["noise"][serial] = res
                scan["times"]["noise:" + serial] = time.strftime("%H:%M")
                save_scan(scan)
                checks.clear()
                prog_lb.config(text=f"{slot_name(serial)} をもう一度取りました", fg=OK)
                draw_results()

            run_bg(lambda: snapshot(adb, serial, pkg, dlg_progress), done)

        RoundButton(r1, "指紋を取る", take_snaps, height=32, width=120, bg=CARD,
                    font=F(9, True)).pack(side="right")
        RoundButton(r2, "この台をもう一度取る", take_noise, height=32, width=160, color=soft(ACCENT, 0.1),
                    hover=soft(ACCENT, 0.2), fg=ACCENT, bg=CARD, font=F(9, True)).pack(side="right")
        draw_results()

        def on_ok():
            picked = [n for n, v in checks.items() if v.get() and safe_rel(split_loc(n)[1])]
            cands = {c[0] for c in find_candidates(scan["snaps"], scan["noise"], skip_cache_var.get())}
            picked = [n for n in picked if n in cands]
            if not picked:
                prog_lb.config(text="チェックの入った候補がありません", fg=ERR)
                return None
            return picked

        def record_only():
            picked_ = on_ok()
            if not picked_:
                return
            st["account_files"] = picked_
            save_config(cfg)
            prog_lb.config(text=f"{len(picked_)}件をアカウント情報として記録しました"
                                "（「🔄 更新」のときに、各バックアップのこのファイルはそのまま残します）", fg=OK)

        rec_row = tk.Frame(body, bg=CARD)
        rec_row.pack(fill="x", pady=(S(8), 0))
        RoundButton(rec_row, "チェックしたものをアカウント情報として記録だけする", record_only, height=30, width=330,
                    color=GRAY_BTN, hover=GRAY_BTN_HOVER, fg=TEXT, bg=CARD, font=F(8, True)).pack(side="left")

        picked = finish_dialog(d, on_ok, ok_text="チェックしたものを入れ替え対象にする")
        if picked:
            st["include"] = ", ".join(include_names({"include": ", ".join(picked)}))
            st["account_files"] = picked
            save_config(cfg)
            set_status(f"候補 {len(picked)}件を「保存・入れ替えするもの」にしました。"
                       "「保存」で取り直してから入れ替えを試してください", "ok")

    # ===== 3台を起動して、アプリまで立ち上げる =====
    def start_all():
        if state["busy"]:
            return
        err = check_ready(cfg)
        if err:
            set_status(err, "error")
            return
        st = dict(cfg["settings"])
        slots, seen = [], set()
        for sl in cfg["slots"]:
            if sl["serial"] not in seen:
                seen.add(sl["serial"])
                slots.append(dict(sl))
        set_busy(True)
        set_status(f"{len(slots)}台を起動しています…")
        prog = make_progress("▶ ")
        tool_hwnd, tool_px = None, 0  # このツールの窓（Windowsのみ）。右端に並べるため
        if sys.platform == "win32":
            try:
                import ctypes
                tool_hwnd = ctypes.windll.user32.GetAncestor(root.winfo_id(), 2)  # GA_ROOT
                tool_px = S(COMPACT_WIDTH)
            except Exception:
                pass

        def work():
            adb, ldc, pkg = st["adb"], st.get("ldconsole", ""), st["pkg"]
            can_boot = bool(ldc) and Path(ldc).is_file()
            online = set(list_devices(adb))
            problems = {}
            to_boot = [sl for sl in slots if sl["serial"] not in online]
            for sl in to_boot:  # 一度に起動するとLDPlayerが重くなるので、少しずつずらす
                if can_boot and str(sl.get("index", "")).isdigit():
                    prog(f"{sl['name']} を起動しています…")
                    run_adb(ldc, ["launch", "--index", str(sl["index"])], 60)
                    time.sleep(3)
                else:
                    problems[sl["name"]] = "起動していません（⚙ 設定の ldconsole.exe と、台の「編集」の番号を入れると自動で起動できます）"
            for sl in to_boot:
                if sl["name"] in problems:
                    continue
                if not wait_boot(adb, sl["serial"], 240, prog, sl["name"]):
                    problems[sl["name"]] = f"起動を確認できませんでした（接続先 {sl['serial']} と番号を確認してください）"
            try:  # 起動した窓を横一列に並べる（失敗してもモンストの起動は続ける）
                arrange_windows([sl["serial"] for sl in slots if sl["name"] not in problems], prog,
                                tool_hwnd=tool_hwnd, tool_w=tool_px)
            except Exception:
                pass
            started = []
            first_app = True
            for sl in slots:
                if sl["name"] in problems:
                    continue
                if not first_app:  # モンストは同時に起動せず、APP_LAUNCH_GAP秒おきに起動する
                    for left in range(APP_LAUNCH_GAP, 0, -1):
                        prog(f"次のモンストを起動するまで {left} 秒…")
                        time.sleep(1)
                first_app = False
                prog(f"{sl['name']} でモンストを起動しています…")
                if launch_app(adb, sl["serial"], pkg):
                    started.append(sl)
                else:
                    problems[sl["name"]] = "アプリを起動できませんでした"
            shots = None
            if started and shots_enabled(st):
                shots = take_shots(st, [sl["serial"] for sl in started], prog)
            return problems, [sl["name"] for sl in started], shots

        def done(r):
            set_busy(False)
            state["devices"] = set()
            if isinstance(r, Exception):
                set_status(f"エラー：{r}", "error")
                return
            problems, started, shots = r
            apply_shots(shots)
            draw_all()
            text = ("起動しました：" + "、".join(started)) if started else "起動できた台がありません"
            if problems:
                text += "\n" + "\n".join(f"{k}：{v}" for k, v in problems.items())
            set_status(text, "error" if problems else "ok")

        run_bg(work, done)

    # ===== ゲームの更新をバックアップに反映 =====
    def open_refresh():
        if state["busy"]:
            return
        err = check_ready(cfg)
        if err:
            set_status(err, "error")
            return
        st = cfg["settings"]
        acc = list(st.get("account_files") or [])
        if not acc:
            set_status("先に「🔍 探す」で、アカウント情報のファイルを記録してください"
                       "（記録したファイルは、更新のときに各バックアップでそのまま残します）", "error")
            return
        full = [b for b in cfg["backups"] if Path(b["path"]).is_dir() and is_full_backup(b["path"])]
        if not full:
            set_status("更新できるバックアップがありません", "error")
            return
        base = ensure_backup_dir()
        if not base:
            return
        d, body = base_dialog("ゲームの更新をバックアップに反映",
                              "モンストを更新したあとに使います。基準の台にあるゲームのデータで、"
                              "すべてのバックアップを新しくします。各バックアップのアカウント情報はそのまま残ります。")
        tk.Label(body, text="基準にする台（モンストを最新にして、一度起動した台）", bg=CARD, fg=SUB,
                 font=F(9, True)).pack(anchor="w", pady=(S(10), S(4)))
        ref_var = tk.StringVar(value=str(cfg["selected"]))
        for i, sl in enumerate(cfg["slots"]):
            tk.Radiobutton(body, text=f"{sl['name']}（{sl['serial']}）", variable=ref_var, value=str(i), bg=CARD,
                           fg=TEXT, activebackground=CARD, selectcolor=CARD, font=F(10), highlightthickness=0,
                           bd=0).pack(anchor="w")
        tk.Label(body, text=f"対象のバックアップ：{len(full)}件　／　残すアカウント情報：{len(acc)}件",
                 bg=CARD, fg=TEXT, font=F(9)).pack(anchor="w", pady=(S(10), 0))
        tk.Label(body, text="同じ中身のファイルはバックアップどうしで共有するので、ディスクの容量はほとんど増えません。"
                            "初回は基準の台から全部取り込むので時間がかかります。",
                 bg=CARD, fg=MUTED, font=F(8), wraplength=S(380), justify="left").pack(anchor="w", pady=(S(4), 0))
        res = finish_dialog(d, lambda: int(ref_var.get()), ok_text="反映する")
        if res is None:
            return
        slot = cfg["slots"][res]
        stc = dict(st)
        cache = Path(base) / "_common"
        set_busy(True)
        prog = make_progress("🔄 ")

        def work():
            ok, e = ensure_online(stc["adb"], stc.get("ldconsole", ""), slot["serial"], slot.get("index"),
                                  prog, slot["name"])
            if not ok:
                return False, e, None
            su_shell(stc["adb"], slot["serial"], f"am force-stop {stc['pkg']}")
            return refresh_common(stc["adb"], slot["serial"], stc["pkg"], exclude_names(stc),
                                  include_names(stc), acc, full, cache, prog)

        def done(r):
            set_busy(False)
            if isinstance(r, Exception):
                set_status(f"エラー：{r}", "error")
                return
            ok, e, msg = r
            set_status(msg if ok else f"更新できませんでした：{e}", "ok" if ok else "error")

        run_bg(work, done)

    # ===== 設定 =====
    def open_settings():
        st = cfg["settings"]
        d, body = base_dialog("設定")
        d.minsize(S(780), 1)
        cols = tk.Frame(body, bg=CARD)
        cols.pack(fill="x")
        colL = tk.Frame(cols, bg=CARD)
        colR = tk.Frame(cols, bg=CARD)
        colL.grid(row=0, column=0, sticky="nsew", padx=(0, S(14)))
        colR.grid(row=0, column=1, sticky="nsew", padx=(S(14), 0))
        cols.columnconfigure(0, weight=1, uniform="c")
        cols.columnconfigure(1, weight=1, uniform="c")
        adb_var, _ = field(colL, "adb.exe の場所（LDPlayer9 のフォルダの中）", st["adb"])

        def pick_adb():
            p = filedialog.askopenfilename(parent=d, title="adb.exe を選択",
                                           filetypes=[("adb.exe", "adb.exe"), ("すべて", "*.*")])
            if p:
                adb_var.set(p)

        RoundButton(colL, "参照…", pick_adb, height=28, width=70, color=GRAY_BTN, hover=GRAY_BTN_HOVER,
                    fg=TEXT, bg=CARD, font=F(8, True)).pack(anchor="e", pady=(S(6), 0))
        ldc_var, _ = field(colL, "ldconsole.exe の場所（台の自動起動に使います。空欄なら使いません）",
                           st.get("ldconsole", ""))

        def pick_ldc():
            p = filedialog.askopenfilename(parent=d, title="ldconsole.exe を選択",
                                           filetypes=[("ldconsole", "ldconsole.exe dnconsole.exe"), ("すべて", "*.*")])
            if p:
                ldc_var.set(p)

        RoundButton(colL, "参照…", pick_ldc, height=28, width=70, color=GRAY_BTN, hover=GRAY_BTN_HOVER,
                    fg=TEXT, bg=CARD, font=F(8, True)).pack(anchor="e", pady=(S(6), 0))
        pkg_var, _ = field(colL, "アプリのパッケージ名", st["pkg"])
        inc_var, _ = field(colR, "保存・入れ替えするもの（空欄なら下の除外以外ぜんぶ）", st["include"])

        def choose_items():
            slot = cfg["slots"][cfg["selected"]]
            adb, pkg = adb_var.get().strip().strip('"'), pkg_var.get().strip()
            if not adb or not Path(adb).is_file() or not SAFE_PKG.match(pkg):
                err_lb.config(text="先に adb.exe の場所とパッケージ名を正しく入れてください", fg=ERR)
                return
            d.config(cursor="watch")
            d.update()
            try:
                top = [(n, kb * 1024) for n, kb in list_app_items(adb, slot["serial"], pkg)]
            except Exception as e:
                err_lb.config(text=f"{slot['name']}（{slot['serial']}）の中身を読めませんでした：{e}", fg=ERR)
                return
            finally:
                d.config(cursor="")
            sizes = dict(top)
            deep = {"files": None}
            sel = set(include_names({"include": inc_var.get()}))
            cd_, cbody = base_dialog("入れ替えるものを選ぶ",
                                     f"{slot['name']}（{slot['serial']}）のアプリのデータの中身です。"
                                     "★はアカウントに関係していそうなもの（目安）です。"
                                     "［内部］/data/data　［DE］/data/user_de　［外部］Android/data")
            cd_.minsize(S(520), 1)
            q_var, _ = field(cbody, "絞り込み（例：data　xml　account）", "", focus=True)
            opt = tk.Frame(cbody, bg=CARD)
            opt.pack(fill="x", pady=(S(8), 0))
            deep_var = tk.BooleanVar(value=False)
            star_var = tk.BooleanVar(value=False)
            sel_var = tk.BooleanVar(value=False)
            for text, var in (("フォルダの中のファイルも表示", deep_var), ("★だけ", star_var), ("選んだものだけ", sel_var)):
                tk.Checkbutton(opt, text=text, variable=var, command=lambda: refresh(), bg=CARD, fg=TEXT,
                               activebackground=CARD, selectcolor=CARD, font=F(9), highlightthickness=0,
                               bd=0).pack(side="left", padx=(0, S(14)))
            lim_row = tk.Frame(cbody, bg=CARD)
            lim_row.pack(fill="x", pady=(S(6), 0))
            tk.Label(lim_row, text="大きさの上限", bg=CARD, fg=SUB, font=F(9, True)).pack(side="left")
            limit_var = tk.StringVar(value="")
            lim_box = tk.Frame(lim_row, bg=BG, highlightthickness=1, highlightbackground=LINE)
            lim_box.pack(side="left", padx=(S(8), S(4)))
            tk.Entry(lim_box, textvariable=limit_var, width=7, bg=BG, fg=TEXT, insertbackground=TEXT,
                     relief="flat", font=F(10), bd=0, justify="right").pack(padx=S(6), pady=S(4))
            tk.Label(lim_row, text="KB 以下だけ表示（空欄なら制限なし）", bg=CARD, fg=SUB, font=F(9)).pack(side="left")

            def size_limit():
                t = re.sub(r"[^\d.]", "", limit_var.get())
                try:
                    return float(t) * 1024 if t else None
                except ValueError:
                    return None

            bulk = tk.Frame(cbody, bg=CARD)
            bulk.pack(fill="x", pady=(S(8), 0))

            def select_shown(on):
                for name, _size, _star in last_rows:
                    if not safe_rel(split_loc(name)[1]):
                        continue
                    if on:
                        sel.add(name)
                    else:
                        sel.discard(name)
                refresh(keep_scroll=True)

            def bin_preset():
                deep_var.set(True)
                star_var.set(False)
                sel_var.set(False)
                limit_var.set("100")
                q_var.set(".bin")
                refresh()

            RoundButton(bulk, "表示中をすべて選ぶ", lambda: select_shown(True), height=28, width=140,
                        color=soft(ACCENT, 0.1), hover=soft(ACCENT, 0.2), fg=ACCENT, bg=CARD,
                        font=F(8, True)).pack(side="left")
            RoundButton(bulk, "表示中をすべて外す", lambda: select_shown(False), height=28, width=140,
                        color=GRAY_BTN, hover=GRAY_BTN_HOVER, fg=TEXT, bg=CARD,
                        font=F(8, True)).pack(side="left", padx=(S(6), 0))
            RoundButton(bulk, "小さい .bin を表示", bin_preset, height=28, width=130,
                        color=GRAY_BTN, hover=GRAY_BTN_HOVER, fg=TEXT, bg=CARD,
                        font=F(8, True)).pack(side="left", padx=(S(6), 0))
            last_rows = []

            view_h = min(S(380), int(root.winfo_screenheight() * 0.42))
            lwrap = tk.Frame(cbody, bg=CARD, highlightthickness=1, highlightbackground=LINE)
            lwrap.pack(fill="both", expand=True, pady=(S(8), 0))
            lc = tk.Canvas(lwrap, bg=CARD, highlightthickness=0, bd=0, height=view_h, width=S(470))
            lsb = ttk.Scrollbar(lwrap, orient="vertical", command=lc.yview, style="Light.Vertical.TScrollbar")
            linner = tk.Frame(lc, bg=CARD)
            linner.bind("<Configure>", lambda e: lc.configure(scrollregion=lc.bbox("all")))
            lwin = lc.create_window((0, 0), window=linner, anchor="nw")
            lc.bind("<Configure>", lambda e: lc.itemconfigure(lwin, width=e.width))
            lc.configure(yscrollcommand=lsb.set)
            lc.pack(side="left", fill="both", expand=True)
            lsb.pack(side="right", fill="y")
            info_lb = tk.Label(cbody, text="", bg=CARD, fg=SUB, font=F(8), anchor="w", justify="left")
            info_lb.pack(fill="x", pady=(S(6), 0))

            def lwheel(e):
                delta = e.delta if abs(e.delta) < 120 else e.delta // 120
                lc.yview_scroll(-delta, "units")
                return "break"

            cd_.bind("<MouseWheel>", lwheel)
            cd_.bind("<Button-4>", lambda e: (lc.yview_scroll(-1, "units"), "break")[1])
            cd_.bind("<Button-5>", lambda e: (lc.yview_scroll(1, "units"), "break")[1])

            def sel_size():
                total = 0
                for n in sel:
                    if n in sizes:
                        total += sizes[n]
                return total

            def update_info(nmatch, nshown):
                more = (f"（多いので最初の{nshown}件だけ表示。「すべて選ぶ」は{nmatch}件全部に効きます）"
                        if nshown < nmatch else "")
                info_lb.config(text=f"表示 {nshown}/{nmatch}件{more}\n選択中 {len(sel)}件・合計 約{fmt_size(sel_size())}")

            def toggle(name, var):
                if var.get():
                    sel.add(name)
                else:
                    sel.discard(name)
                update_info(*state_info)

            state_info = [0, 0]
            LIMIT = 300

            def refresh(keep_scroll=False):
                if deep_var.get() and deep["files"] is None:
                    cd_.config(cursor="watch")
                    cd_.update()
                    try:
                        deep["files"] = list_app_files(adb, slot["serial"], pkg)
                        sizes.update(dict(deep["files"]))
                    except Exception as e:
                        deep["files"] = []
                        info_lb.config(text=f"ファイル一覧を読めませんでした：{e}", fg=ERR)
                    finally:
                        cd_.config(cursor="")
                src = list(top)
                if deep_var.get() and deep["files"]:
                    src += deep["files"]
                terms = [t for t in re.split(r"[\s　]+", q_var.get().lower()) if t]
                lim = size_limit()
                rows = []
                for name, size in src:
                    star = looks_account(name, size)
                    hay = (name + " " + pretty(name)).lower()
                    if terms and not all(t in hay for t in terms):
                        continue
                    if star_var.get() and not star:
                        continue
                    if sel_var.get() and name not in sel:
                        continue
                    if lim is not None and size > lim:
                        continue
                    rows.append((name, size, star))
                last_rows[:] = rows
                for w in linner.winfo_children():
                    w.destroy()
                for name, size, star in rows[:LIMIT]:
                    v = tk.BooleanVar(value=name in sel)
                    ok_name = safe_rel(split_loc(name)[1])
                    label = f"{'★ ' if star else '　 '}{pretty(name)}　（{fmt_size(size)}）"
                    tk.Checkbutton(linner, text=label, variable=v, command=lambda n=name, v=v: toggle(n, v),
                                   bg=CARD, fg=(ACCENT if star else TEXT) if ok_name else MUTED,
                                   activebackground=CARD, selectcolor=CARD, font=F(10), highlightthickness=0,
                                   bd=0, anchor="w", state="normal" if ok_name else "disabled"
                                   ).pack(anchor="w", fill="x", padx=S(10), pady=S(2))
                if not rows:
                    tk.Label(linner, text="条件に合うものがありません", bg=CARD, fg=MUTED,
                             font=F(9)).pack(pady=S(20))
                if not keep_scroll:
                    lc.yview_moveto(0)
                state_info[:] = [len(rows), min(len(rows), LIMIT)]
                info_lb.config(fg=SUB)
                update_info(*state_info)

            pending = {"id": None}

            def on_query(*_a):
                if pending["id"]:
                    cd_.after_cancel(pending["id"])
                pending["id"] = cd_.after(250, refresh)

            q_var.trace_add("write", on_query)
            limit_var.trace_add("write", on_query)
            refresh()

            def on_ok():
                return sorted(sel) if sel else None

            picked = finish_dialog(cd_, on_ok, ok_text="決定")
            try:
                d.grab_set()
            except Exception:
                pass
            if picked:
                inc_var.set(", ".join(include_names({"include": ", ".join(picked)})))
                err_lb.config(text=f"選んだものの合計：約{fmt_size(sel_size())}", fg=SUB)

        RoundButton(colR, "中身を見て選ぶ…", choose_items, height=28, width=120, color=soft(ACCENT, 0.1),
                    hover=soft(ACCENT, 0.2), fg=ACCENT, bg=CARD, font=F(8, True)).pack(anchor="e", pady=(S(6), 0))
        tk.Label(colR, text="「中身を見て選ぶ」は、上で選んでいるLDPlayerの中身を読みます", bg=CARD, fg=MUTED,
                 font=F(8), wraplength=S(340), justify="left").pack(anchor="w")
        ex_var, _ = field(colR, "除外するもの（上が空欄のときだけ使います）", st["exclude"])
        dir_var, _ = field(colL, "「保存」したバックアップの置き場所", st["backup_dir"])

        def pick_dir():
            p = filedialog.askdirectory(parent=d, title="バックアップの置き場所を選択")
            if p:
                dir_var.set(p)

        RoundButton(colL, "参照…", pick_dir, height=28, width=70, color=GRAY_BTN, hover=GRAY_BTN_HOVER,
                    fg=TEXT, bg=CARD, font=F(8, True)).pack(anchor="e", pady=(S(6), 0))
        launch_var = tk.BooleanVar(value=bool(st["launch"]))
        tk.Checkbutton(colL, text="入れ替えたあとアプリを起動する", variable=launch_var, bg=CARD, fg=TEXT,
                       activebackground=CARD, selectcolor=CARD, font=F(10), highlightthickness=0,
                       bd=0).pack(anchor="w", pady=(S(14), 0))
        shot_var = tk.BooleanVar(value=False)
        wait_var = tk.StringVar(value=str(st.get("shot_wait", "20")))

        wb_var = tk.BooleanVar(value=bool(st.get("writeback")))
        tk.Checkbutton(colR, text="入れ替える前に、今のデータを元のバックアップへ書き戻す", variable=wb_var,
                       bg=CARD, fg=TEXT, activebackground=CARD, selectcolor=CARD, font=F(10),
                       highlightthickness=0, bd=0, wraplength=S(340), justify="left").pack(anchor="w", pady=(S(14), 0))
        tk.Label(colR, text="カードの「現在：〇〇」のバックアップに、違うファイルだけ書き戻します。"
                            "ゲームの中で手でアカウントを切り替えたときは、先に「保存」してください。",
                 bg=CARD, fg=SUB, font=F(8), wraplength=S(340), justify="left").pack(anchor="w")
        rm_var = tk.BooleanVar(value=bool(st.get("reduce_motion")))
        tk.Checkbutton(colR, text="動きを減らす（アニメーションを止める）", variable=rm_var,
                       bg=CARD, fg=TEXT, activebackground=CARD, selectcolor=CARD, font=F(10),
                       highlightthickness=0, bd=0).pack(anchor="w", pady=(S(14), 0))
        acc_n = len(st.get("account_files") or [])
        tk.Label(colR, text=(f"アカウント情報として記録したファイル：{acc_n}件（「🔍 探す」で記録）" if acc_n
                             else "アカウント情報のファイル：未記録（「🔍 探す」で記録できます）"),
                 bg=CARD, fg=SUB, font=F(8), wraplength=S(340), justify="left").pack(anchor="w", pady=(S(10), 0))
        dc_var, _ = field(colR, "Discord通知のWebhook URL（毎日23時に絆がまだ溜まっていないアカウントを知らせます。"
                                "空欄なら書庫周回ツールの設定を使います）", st.get("discord_url", ""))

        def dc_test():
            url = dc_var.get().strip() or discord_url_for({})
            if not url:
                err_lb.config(text="Webhook URLが空です", fg=ERR)
                return
            ok = discord_send(url, "✅ 入れ替えツールからのテスト送信です")
            err_lb.config(text="Discordへ送りました" if ok else "送れませんでした（URLを確認してください）", fg=OK if ok else ERR)

        RoundButton(colR, "テスト送信", dc_test, height=28, width=90, color=GRAY_BTN, hover=GRAY_BTN_HOVER,
                    fg=TEXT, bg=CARD, font=F(8, True)).pack(anchor="e", pady=(S(6), 0))
        io_row = tk.Frame(colR, bg=CARD)
        io_row.pack(anchor="w", pady=(S(12), 0))
        imported = {"done": False}

        def export_settings():
            p = filedialog.asksaveasfilename(parent=d, title="設定を書き出す", defaultextension=".json",
                                             initialfile=f"FolderSwap_settings_{time.strftime('%Y%m%d')}.json",
                                             filetypes=[("設定ファイル", "*.json")])
            if not p:
                return
            data = json.loads(json.dumps(cfg))
            data["app"] = "FolderSwap"
            data["exported_at"] = time.strftime("%Y-%m-%d %H:%M")
            try:
                with open(p, "w", encoding="utf-8") as f:
                    json.dump(data, f, ensure_ascii=False, indent=2)
                err_lb.config(text=f"書き出しました：{p}", fg=OK)
            except OSError as e:
                err_lb.config(text=f"書き出せませんでした：{e}", fg=ERR)

        def import_settings():
            p = filedialog.askopenfilename(parent=d, title="設定を読み込む", filetypes=[("設定ファイル", "*.json")])
            if not p:
                return
            try:
                with open(p, encoding="utf-8") as f:
                    data = json.load(f)
                if not isinstance(data, dict) or not ("settings" in data or "backups" in data):
                    raise ValueError("このツールの設定ファイルではありません")
            except Exception as e:
                err_lb.config(text=f"読み込めませんでした：{e}", fg=ERR)
                return
            n_b = len(data.get("backups") or [])
            ok_ = dialog("設定を読み込む", f"今の設定とバックアップ一覧（{len(cfg['backups'])}件）を、"
                                         f"読み込むもの（バックアップ {n_b}件）に置き換えます。"
                                         "バックアップのフォルダ自体は消えません。", ok_text="置き換える", danger=True)
            try:
                d.grab_set()
            except Exception:
                pass
            if not ok_:
                return
            new = load_config(data)
            cfg.clear()
            cfg.update(new)
            save_config(cfg)
            imported["done"] = True
            d.destroy()

        RoundButton(io_row, "設定を書き出す…", export_settings, height=28, width=120, color=GRAY_BTN,
                    hover=GRAY_BTN_HOVER, fg=TEXT, bg=CARD, font=F(8, True)).pack(side="left")
        RoundButton(io_row, "読み込む…", import_settings, height=28, width=90, color=GRAY_BTN,
                    hover=GRAY_BTN_HOVER, fg=TEXT, bg=CARD, font=F(8, True)).pack(side="left", padx=(S(6), 0))
        err_lb = tk.Label(body, text="", bg=CARD, fg=ERR, font=F(9), justify="left", wraplength=S(720))
        err_lb.pack(anchor="w", pady=(S(8), 0))

        def on_ok():
            new = {"adb": adb_var.get().strip().strip('"'), "pkg": pkg_var.get().strip(),
                   "files": st["files"], "exclude": ex_var.get().strip(),
                   "include": inc_var.get().strip(),
                   "launch": bool(launch_var.get()),
                   "backup_dir": dir_var.get().strip(),
                   "ldconsole": ldc_var.get().strip().strip('"'),
                   "shot": bool(shot_var.get()), "shot_wait": wait_var.get().strip() or "20",
                   "writeback": bool(wb_var.get()), "discord_url": dc_var.get().strip(),
                   "reduce_motion": bool(rm_var.get())}
            if not re.fullmatch(r"\d{1,3}", new["shot_wait"]):
                err_lb.config(text="画面を撮るまでの秒数は、数字で入れてください", fg=ERR)
                return None
            if new["ldconsole"] and not Path(new["ldconsole"]).is_file():
                err_lb.config(text="ldconsole.exe が見つかりません（使わないなら空欄にしてください）", fg=ERR)
                return None
            e = check_ready({"settings": new})
            if e and "adb.exe" not in e:
                err_lb.config(text=e, fg=ERR)
                return None
            return new

        res = finish_dialog(d, on_ok, ok_text="保存")
        if imported["done"]:
            state["devices"] = set()
            draw_all()
            set_status("設定を読み込みました", "ok")
            return
        if res:
            st.update(res)
            REDUCED["on"] = bool(st.get("reduce_motion")) or os_reduced_motion()
            save_config(cfg)
            state["devices"] = set()
            draw_all()
            e = check_ready(cfg)
            set_status(e or "設定を保存しました", "error" if e else "ok")

    def draw_all():
        clamp_group()
        for c in slot_cards:
            c.redraw()
        draw_backups()
        draw_rotation()

    refresh_per_set_text()
    draw_all()
    first = check_ready(cfg)
    if first:
        set_status(first, "error")
    pump()
    poll_devices()
    # ===== スマホからの操作を受け付ける =====
    def remote_snapshot():  # スマホに出す状態（別スレッドから呼ばれる）
        out = []
        for sl in cfg["slots"]:
            online = sl["serial"] in state["devices"]
            nm = backup_name(sl["applied"]) if sl["applied"] else None
            out.append({"name": sl["name"], "online": online, "applied": nm or "",
                        "boot": (not online) and ldconsole_ok() and str(sl.get("index", "")) != ""})
        return {"slots": out, "selected": cfg["selected"], "busy": state["busy"],
                "status": remote_status["text"], "kind": remote_status["kind"],
                "backups": [{"name": b["name"], "memo": b.get("memo", "")} for b in cfg["backups"]]}

    def poll_remote():  # スマホからの操作を、画面を動かすスレッドで実行する
        try:
            while True:
                act, arg = remote_q.get_nowait()
                if act == "select" and 0 <= arg < SLOT_COUNT:
                    select_slot(arg)
                elif act == "backup" and 0 <= arg < len(cfg["backups"]):
                    click_backup(arg)
                elif act == "boot" and 0 <= arg < SLOT_COUNT:
                    boot_slot(arg)
                elif act == "next":
                    run_next()
                elif act == "start3":
                    start_all()
        except queue.Empty:
            pass
        root.after(200, poll_remote)

    def remote_grab(i):  # スマホで見るための、台の今の画面（PNG）
        if not 0 <= i < SLOT_COUNT:
            return None
        sl = cfg["slots"][i]
        adb = cfg["settings"]["adb"]
        if sl["serial"] not in state["devices"] or not adb or not Path(adb).is_file():
            return None
        return grab_png(adb, sl["serial"])

    remote_info = {"port": None}  # 実際に使えたポート

    def open_remote_info():
        port = remote_info["port"]
        if not port:
            dialog("スマホから操作", "スマホ用の受付が始まっていません。PCの画面下の表示を確認してください。",
                   ok_text="閉じる", cancel_text=None)
            return
        tok = cfg["settings"]["remote_token"]
        ip_lan = lan_ip()
        ip_ts = tailscale_ip()
        lines = ["同じWi-Fiのスマホ:", f"http://{ip_lan}:{port}/?k={tok}", ""]
        if ip_ts:
            lines += ["外出先（PCとスマホの両方でTailscaleにログイン中）:", f"http://{ip_ts}:{port}/?k={tok}"]
        else:
            lines += ["外出先用のTailscaleアドレスが見つかりません。PCでTailscaleが起動してログインしているか確認してください。"]
        best = ip_ts or ip_lan  # コピーするのは、外出先でも使えるTailscaleのURL（あれば）
        lines += ["", f"動作確認: http://{best}:{port}/ping が「FolderSwap OK」と出れば受付は動いています。",
                  "URLに暗証番号が入っているので、人に教えないでください。"]
        if dialog("スマホから操作", "\n".join(lines), ok_text="コピーして閉じる", cancel_text="閉じる"):
            root.clipboard_clear()
            root.clipboard_append(f"http://{best}:{port}/?k={tok}")
            set_status("スマホ用のURLをコピーしました", "ok")

    try:
        _srv, port = start_remote(cfg["settings"]["remote_token"], remote_snapshot, remote_grab)
        remote_info["port"] = port
        set_status(f"スマホ操作の受付中（ポート{port}）")
    except Exception:
        set_status(f"スマホ用の受付を開始できませんでした（ポート{REMOTE_PORT}が他のアプリに使われている可能性があります）", "error")
    root.after(200, poll_remote)

    # 書庫周回ツールからの「絆メーター確認」の合図を受ける
    def kz_result(serial, result, detail):
        slot = next((sl for sl in cfg["slots"] if sl.get("serial") == serial), None)
        who = slot["name"] if slot else serial
        bk = next((b for b in cfg["backups"] if slot and slot.get("applied") and b["path"] == slot["applied"]), None)
        if result == "full":
            text = f"💖 絆メーター満タン！（{who}：{bk['name'] if bk else '不明'}）"
            kind = "ok"
        elif result == "not_full":
            text, kind = f"絆メーター未満タン（{who}の画面・{detail}）", "info"
        elif result == "not_found":
            text, kind = f"絆メーター: {who}の画面に{KIZUNA_MAIN}が見当たりません（{detail}）", "info"
        else:
            text, kind = f"絆メーター確認エラー（{who}）: {detail}", "error"

        def show(_r):
            if result == "full" and bk is not None and bk.get("kz") != game_day():
                bk["kz"] = game_day()
                save_config(cfg)
                draw_backups()
            set_status(text, kind)
            if result == "full":
                kz_flow.maybe_start()
                try:
                    import winsound
                    winsound.MessageBeep(winsound.MB_ICONASTERISK)
                except Exception:
                    pass
        jobs.put((show, None))

    def kz_all_max():
        for sl in cfg["slots"]:
            b = next((x for x in cfg["backups"] if sl.get("applied") and x["path"] == sl["applied"]), None)
            if b is None or not is_kz_max(b):
                return False
        return True

    def kz_notify(text):
        url = discord_url_for(cfg["settings"])
        if url:
            threading.Thread(target=lambda: discord_send(url, text), daemon=True).start()

    kz_flow = KizunaFlow(KIZUNA_DIR, kz_all_max, run_next, lambda ms, fn: root.after(ms, fn), set_status, kz_notify)

    KizunaWatcher(lambda: cfg["settings"]["adb"], kz_result).start()

    daily = {"day": game_day()}

    def daily_tick():
        try:
            if daily["day"] != game_day():      # 0時をまたいだ → MAX表示を消す
                daily["day"] = game_day()
                draw_backups()
            st = cfg["settings"]
            today = time.strftime("%Y-%m-%d")
            if time.localtime().tm_hour == KZ_NOTICE_HOUR and st.get("kz_notice") != today:
                url = discord_url_for(st)
                if url and not daily.get("sending"):
                    daily["sending"] = True
                    text = kz_report_text(cfg["backups"])

                    def work():
                        ok = discord_send(url, text)
                        def fin(_r):
                            daily["sending"] = False
                            if ok:
                                st["kz_notice"] = today
                                save_config(cfg)
                        jobs.put((fin, None))
                    threading.Thread(target=work, daemon=True).start()
        except Exception:
            pass
        root.after(30000, daily_tick)

    root.after(5000, daily_tick)
    def upd_first():
        upd_check_bg(auto=True)
        os.environ.pop("MONST_JUST_UPDATED", None)     # 更新直後の1回だけ自動更新を見送る
    root.after(4000, upd_first)

    def upd_loop():                     # 4時間ごとに確認(つけっぱなしでも新しい版に気づける)
        upd_check_bg(auto=True)
        root.after(4 * 3600 * 1000, upd_loop)
    root.after(4 * 3600 * 1000, upd_loop)

    root.mainloop()


if __name__ == "__main__":
    main()
