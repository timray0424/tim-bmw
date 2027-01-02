#!/usr/bin/env python3
"""BMW PO 車個人網站（獨立部署版，與車牌大師完全分開）。

環境變數：
  PUBLIC_LAUNCH=1   正式上線：允許搜尋引擎收錄、robots 放行、提供 sitemap。
                    未設定（預設）＝預覽模式：全站 noindex、robots 全擋，
                    先部署到新網域檢查、確認完成 100% 再打開。
  PREVIEW_PASSWORD  有設定時全站需輸入密碼（HTTP Basic，帳號任意）。
                    正式上線時移除此變數即可公開。
  SITE_URL          正式網址（sitemap 用），預設 https://tim-bmw.com
                    （網域待用戶確認，確認後改此變數即可，不用改程式）
  IMPORT_TOKEN      車源快照推送密鑰（POST /api/import 用，header
                    X-Import-Token）。未設定時 import 一律拒絕。
  TRUST_PROXY=1     限流採用 Render 入口附加的 X-Forwarded-For 最右一跳。
安全防護比照 haopai.tw 公開站：限流、擋惡意/訓練爬蟲、安全標頭、HSTS。
車源：啟動時載入data/cars-merged.json 雙分店種子，之後由 兩店同步程式
推送式更新（POST /api/import），首頁與 /guide/* 指南頁讀同一份快照。
已預訂判定：官網有車但內部可售清單（種子已套用，
POST /api/import-internal-vins 更新）沒有者，視為已預訂（官網手動
更新較慢），status_name 強制「已預訂」、原狀態留 status_bps。
"""
import base64
import copy
import hmac
import html
import json
import math
import os
import re
import tempfile
import threading
import time
from collections import OrderedDict, deque
from datetime import date, datetime, timedelta, timezone
from functools import lru_cache
from http.client import HTTPException
from ipaddress import ip_address
from pathlib import Path
from urllib.parse import quote
from urllib.request import HTTPRedirectHandler, build_opener

from flask import Flask, Response, jsonify, redirect, request

PUBLIC_LAUNCH = os.environ.get("PUBLIC_LAUNCH", "") == "1"
PREVIEW_PASSWORD = os.environ.get("PREVIEW_PASSWORD", "")
SITE_URL = os.environ.get("SITE_URL", "https://tim-bmw.com").rstrip("/")
IMPORT_TOKEN = os.environ.get("IMPORT_TOKEN", "")

_INDEX = Path(__file__).with_name("index.html")
_HTML = _INDEX.read_text(encoding="utf-8")
_DEALER_IDS = {key: url for url, key in re.findall(
    r'"@id"\s*:\s*"([^"]*#(neihu|zhonghe))"', _HTML)}
# 預覽模式在 <head> 注入 noindex；正式上線不注入（可被收錄）
if not PUBLIC_LAUNCH and "noindex" not in _HTML:
    _HTML = _HTML.replace(
        "<head>",
        '<head><meta name="robots" content="noindex, nofollow">',
        1,
    )

app = Flask(__name__)
# 車源快照推送約數百 KB，放寬到 5MB 仍保留上限擋超大請求
app.config["MAX_CONTENT_LENGTH"] = 5 * 1024 * 1024

# --- 車源快照（首次用種子檔，後續用最近成功寫入的更新）---
_DATA = _INDEX.parent / "data"
_BRANCHES = ("台北依鎔德 內湖", "台北依鎔德 中和")
_SNAPSHOT_PATH = _DATA / "cars-merged.json"
_RUNTIME_SNAPSHOT_PATH = Path(__file__).with_name("cars-merged-runtime.json")
_snapshot_lock = threading.Lock()

_CAR_TEXT = (
    "address", "branch", "color_category_name", "color_name", "county", "district",
    "kit_name", "model_engine", "model_name", "model_type", "no", "series_name",
    "show_name", "source_no", "status_name", "store", "transmission",
)
_CAR_NUMBERS = (
    "authtype", "displacement", "fac_month", "fac_year", "lic_month",
    "lic_year", "mileage", "status",
)
_PHOTO_FIELDS = ("filename", "url", "path")
_POWER_FIELDS = (
    "engine", "hp", "power_hp", "torque", "accel", "zero100",
    "consumption", "range", "transmission",
)
_DIMENSION_FIELDS = ("length", "width", "height", "wheelbase", "trunk", "luggage", "weight")
_SPEC_GROUPS = (("power", _POWER_FIELDS), ("dimensions", _DIMENSION_FIELDS))
_SPEC_LISTS = ("equipment", "features")
_PREVIEW_FIELDS = ("vin", "model", "info", "price", "branch", "status")


def _select_fields(data, fields):
    return {key: data[key] for key in fields if key in data}


def _valid_number(value, scale=1):
    if isinstance(value, bool) or not isinstance(value, (int, float, str)):
        return False
    try:
        number = float(value)
    except (ValueError, OverflowError):
        return False
    return number >= 0 and math.isfinite(number * scale)


def _valid_spec_fields(spec, fields):
    return isinstance(spec, dict) and all(
        value is None or isinstance(value, str) or _valid_number(value)
        for value in _select_fields(spec, fields).values()
    )


def _valid_spec(spec):
    return (
        _valid_spec_fields(spec, _POWER_FIELDS + _DIMENSION_FIELDS)
        and all(spec.get(key) is None or _valid_spec_fields(spec[key], fields)
                for key, fields in _SPEC_GROUPS)
        and all(spec.get(key) is None or (
                    isinstance(spec[key], list) and all(isinstance(v, str) for v in spec[key]))
                for key in _SPEC_LISTS)
    )


def _valid_photo(photo):
    return isinstance(photo, str) or (
        isinstance(photo, dict) and all(
            value is None or isinstance(value, str)
            for value in _select_fields(photo, _PHOTO_FIELDS).values()
        )
    )


def _valid_snapshot(data):
    """驗證車源必填欄位、可選欄位與前端使用的巢狀結構。"""
    if not isinstance(data, dict) or not isinstance(data.get("fetched_at", ""), str):
        return False
    cars = data.get("cars")
    if not isinstance(cars, list) or not cars:
        return False
    ids = set()
    for c in cars:
        if not isinstance(c, dict) or c.get("branch") not in _BRANCHES:
            return False
        car_id = c.get("id")
        if isinstance(car_id, int) and not isinstance(car_id, bool):
            numeric_id = car_id
        elif isinstance(car_id, str) and re.fullmatch(r"[0-9]{1,16}", car_id):
            numeric_id = int(car_id)
        else:
            return False
        if not 0 <= numeric_id <= 2**53 - 1 or numeric_id in ids:
            return False
        ids.add(numeric_id)
        series = c.get("series_name")
        if (not isinstance(series, str) or not series.strip()
                or not _valid_number(c.get("price"), 10000)):
            return False
        if any(c.get(key) is not None and not isinstance(c[key], str)
               for key in (*_CAR_TEXT, "status_bps")):
            return False
        if any(c.get(key) is not None and not _valid_number(c[key])
               for key in (*_CAR_NUMBERS, "status_bps_code")):
            return False
        if c.get("photo") is not None and not _valid_photo(c["photo"]):
            return False
        photos = c.get("photos")
        if photos is not None and (not isinstance(photos, list) or not all(map(_valid_photo, photos))):
            return False
        if c.get("spec") is not None and not _valid_spec(c["spec"]):
            return False
    return True


def _load_persisted(runtime, seed, validate, default):
    for path in (runtime, seed):
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError, RecursionError):
            continue
        if validate(data):
            return data
    return default


def _write_json_atomic(path, data):
    temp_path = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                                         prefix=f".{path.name}.", delete=False) as temp:
            temp_path = Path(temp.name)
            json.dump(data, temp, ensure_ascii=False, allow_nan=False)
            temp.flush()
            os.fsync(temp.fileno())
        os.replace(temp_path, path)
        temp_path = None
    finally:
        if temp_path is not None:
            temp_path.unlink(missing_ok=True)


def _strip_equipment(cars):
    """剝除 BPS equipment 欄位（規配表 PDF 相對路徑，前端未使用；
    嵌進頁面會被 Googlebot 抽出套本站網域抓取造成 404）。"""
    for c in cars:
        if isinstance(c, dict):
            c.pop("equipment", None)
            if (c.get("model_engine") or "").strip() == "純電":
                c["displacement"] = 0
    return cars


_snapshot = _load_persisted(
    _RUNTIME_SNAPSHOT_PATH, _SNAPSHOT_PATH, _valid_snapshot, {"cars": []}
)
_strip_equipment(_snapshot.get("cars", []))

# --- 已預訂判定：官網有車、內部可售清單沒有 → 已預訂 ---
# 種子已由雙分店同步程式判定。不可再套只有內湖的舊 vins 或單店 runtime。
_RUNTIME_INTERNAL_VINS_PATH = _INDEX.with_name("internal-vins-merged-runtime.json")


def _valid_internal_vins(data):
    if not isinstance(data, dict) or not isinstance(data.get("updated_at", ""), str):
        return False
    groups = data.get("by_branch")
    if not isinstance(groups, dict) or set(groups) != set(_BRANCHES):
        return False
    all_vins = set()
    for vins in groups.values():
        if not isinstance(vins, list) or not vins:
            return False
        for vin in vins:
            if not isinstance(vin, str) or not vin.strip() or vin.strip() in all_vins:
                return False
            all_vins.add(vin.strip())
    flat = data.get("vins")
    return (isinstance(flat, list) and all(isinstance(v, str) for v in flat)
            and {v.strip() for v in flat} == all_vins)


def _normalize_internal_vins(data):
    return {"updated_at": data.get("updated_at", ""),
            "vins": {v.strip() for v in data["vins"]},
            "by_branch": {k: {v.strip() for v in values}
                          for k, values in data["by_branch"].items()}}


def _load_internal_vins():
    try:
        data = json.loads(_RUNTIME_INTERNAL_VINS_PATH.read_text(encoding="utf-8"))
        if _valid_internal_vins(data):
            return _normalize_internal_vins(data)
    except (OSError, ValueError, RecursionError):
        pass
    return {"updated_at": "", "vins": set(), "by_branch": {}}


_internal_vins = _load_internal_vins()


def _apply_reserved_rule(cars, by_branch):
    """官網有、內部可售沒有 → 已預訂；回到清單內則還原 BPS 原狀態。

    回傳被強制改狀態的台數。只修改尚未發布的快照。
    """
    if not by_branch:
        return 0
    forced = 0
    for c in cars:
        if str(c.get("no") or "") not in by_branch[c["branch"]]:
            if "status_bps" not in c:
                c["status_bps"] = c.get("status_name")
                c["status_bps_code"] = c.get("status")
            if c.get("status_name") != "已預訂":
                c["status_name"] = "已預訂"
                c["status"] = 7
                forced += 1
        elif "status_bps" in c:
            c["status_name"] = c.pop("status_bps")
            c["status"] = c.pop("status_bps_code", c.get("status"))
    return forced


_apply_reserved_rule(_snapshot["cars"], _internal_vins["by_branch"])

# --- 入庫整備中・搶先看（種子檔 + 推送更新；官網上架自動移出）---
_PREVIEW_PATH = _DATA / "preview-merged.json"
_RUNTIME_PREVIEW_PATH = Path(__file__).with_name("preview-merged-runtime.json")


def _valid_preview(data):
    """驗證 preview 結構：dict、preview 為 list、每台有 vin/model。"""
    if not isinstance(data, dict) or not isinstance(data.get("updated_at", ""), str):
        return False
    items = data.get("preview")
    if not isinstance(items, list):
        return False
    for c in items:
        if not isinstance(c, dict) or any(
            not isinstance(c.get(key), str) or not c[key].strip() for key in ("vin", "model")
        ):
            return False
        if c.get("branch") not in _BRANCHES or c.get("status") not in ("可售", "整備中"):
            return False
        if c.get("info") is not None and not isinstance(c["info"], str):
            return False
        price = c.get("price")
        if price is not None and not isinstance(price, str) and not _valid_number(price):
            return False
    return True


_preview = _load_persisted(_RUNTIME_PREVIEW_PATH, _PREVIEW_PATH, _valid_preview, {"preview": []})


def _preview_items(data, snapshot):
    """回傳搶先看清單，自動過濾已出現在車源快照（官網上架）的車。"""
    listed = {c.get("no") for c in snapshot["cars"]}
    return [c for c in _dedupe_preview(data["preview"])
            if c["vin"] not in listed]


def _get_snapshot():
    with _snapshot_lock:
        return _snapshot

# --- 抗攻擊/防爬（低成本、單 worker 記憶體版；Cloudflare 為第一層）---
_BAD_BOTS = re.compile(
    r"scrapy|python-requests|ahrefsbot|semrushbot|mj12bot|dotbot|"
    r"petalbot|bytespider|gptbot|ccbot|claudebot|anthropic-ai|"
    r"google-extended|meta-externalagent|dataforseo|blexbot",
    re.I,
)
_RATE_WINDOW = 60
_RATE_LIMIT = 300
_RATE_MAX_IPS = 20000
_rate = OrderedDict()  # ip -> deque[timestamps]，依最後一次計入的時間排序
_rate_lock = threading.Lock()


def _client_ip():
    if os.environ.get("TRUST_PROXY") == "1":
        # Render 入口附加一跳，從右側只取該跳。
        forwarded = request.headers.get("X-Forwarded-For", "").rpartition(",")[2].strip()
        if "%" not in forwarded:
            try:
                return str(ip_address(forwarded))
            except ValueError:
                pass
    return request.remote_addr or "?"


@app.before_request
def _guard():
    path = request.path
    if path == "/llms.txt" and not PUBLIC_LAUNCH:
        return Response("Not Found", status=404, mimetype="text/plain")
    if path == "/healthz":
        return None
    # /api/import* 自帶 token 驗證，不走預覽密碼與爬蟲 UA 擋（推送腳本非瀏覽器），
    # 但仍走下方限流，防 token 猜測灌爆
    is_import = path in ("/api/import", "/api/import-preview",
                         "/api/import-internal-vins")
    # 預覽密碼（有設定才啟用）：帳號任意、只比對密碼，常數時間比對
    if PREVIEW_PASSWORD and not is_import:
        auth = request.authorization
        if not auth or not hmac.compare_digest(auth.password or "", PREVIEW_PASSWORD):
            resp = Response("Preview only", status=401, mimetype="text/plain")
            resp.headers["WWW-Authenticate"] = 'Basic realm="preview"'
            resp.headers["X-Robots-Tag"] = "noindex, nofollow"
            return resp
    ua = request.headers.get("User-Agent", "")
    if not is_import and _BAD_BOTS.search(ua):
        return jsonify({"error": "forbidden"}), 403
    # 限流：一般頁面 300/分（正常使用者遠低於此）
    ip = _client_ip()
    with _rate_lock:
        now = time.monotonic()
        cutoff = now - _RATE_WINDOW
        while _rate and next(iter(_rate.values()))[-1] <= cutoff:
            _rate.popitem(last=False)
        hits = _rate.get(ip)
        if hits is None:
            if len(_rate) >= _RATE_MAX_IPS:
                _rate.popitem(last=False)
            hits = _rate[ip] = deque()
        while hits and hits[0] <= cutoff:
            hits.popleft()
        if len(hits) >= _RATE_LIMIT:
            resp = jsonify({"error": "rate limited"})
            resp.status_code = 429
            resp.headers["Retry-After"] = str(_RATE_WINDOW)
            return resp
        hits.append(now)
        _rate.move_to_end(ip)
    return None


@app.after_request
def _headers(resp):
    resp.headers.setdefault("X-Content-Type-Options", "nosniff")
    resp.headers.setdefault("X-Frame-Options", "SAMEORIGIN")
    resp.headers.setdefault("Referrer-Policy", "strict-origin-when-cross-origin")
    resp.headers.setdefault(
        "Permissions-Policy", "camera=(), microphone=(), geolocation=()"
    )
    # 單檔頁面含 inline script/style 與 base64 圖片、車照連 bps.bmw.com.tw
    resp.headers.setdefault(
        "Content-Security-Policy",
        "default-src 'self'; "
        "img-src 'self' data: https://bps.bmw.com.tw "
        "https://www.google-analytics.com https://www.googletagmanager.com; "
        "style-src 'self' 'unsafe-inline'; "
        "script-src 'self' 'unsafe-inline' https://www.googletagmanager.com; "
        "font-src 'self' data:; "
        "connect-src 'self' https://www.google-analytics.com "
        "https://region1.google-analytics.com https://www.googletagmanager.com; "
        "frame-ancestors 'self'; base-uri 'self'; object-src 'none'; "
        "form-action 'self'",
    )
    if request.is_secure or request.headers.get("X-Forwarded-Proto") == "https":
        resp.headers.setdefault(
            "Strict-Transport-Security", "max-age=31536000; includeSubDomains"
        )
    if not PUBLIC_LAUNCH:
        resp.headers.setdefault("X-Robots-Tag", "noindex, nofollow")
    return resp


def _home_fallbacks(page, snapshot, preview):
    """匯入後即使 API 暫時失效，也只會顯示本次快照的公開欄位。"""
    cars = [_public_car(c) for c in snapshot["cars"]]
    payload = {"fetched_at": snapshot.get("fetched_at", ""), "total": len(cars), "cars": cars}
    items = [_select_fields(p, _PREVIEW_FIELDS) for p in _preview_items(preview, snapshot)]
    for marker, data in (("let DATA=", payload), ("const PREVIEW_FALLBACK=", items)):
        # index.html 每份備援獨佔一行；避免原始字串提前關閉 script。
        encoded = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
        page = re.sub("^" + re.escape(marker) + r".*;$", lambda _: marker + encoded + ";",
                      page, count=1, flags=re.M)
    return page


def _home_html():
    """首頁靜態數字由目前快照程式產生注入（給不跑 JS 的搜尋/AI 爬蟲看）；
    index.html 佔位為中性文案，快照異常時退回中性文案，不露過期數字、不 500。"""
    try:
        with _snapshot_lock:
            snap, preview = _snapshot, _preview
        cars = snap["cars"]
        stamp = _parse_stamp(snap.get("fetched_at"))
        if not isinstance(cars, list) or stamp is None:
            return _HTML
        fetched = stamp[2].isoformat()
        by_series = {}
        for c in cars:
            by_series.setdefault(str(c.get("series_name") or ""), []).append(c)

        def _meta(m):
            cs = by_series.get(m.group(1), [])
            prices = [price for c in cs
                      if (price := _safe_float(c.get("price"))) is not None]
            if cs and prices:
                text = f"{len(cs)} 台現車・{_fmt_num(min(prices))} 萬起"
            elif cs:
                text = f"{len(cs)} 台現車"
            else:
                text = "目前暫無現車"
            return m.group(0).replace(
                '<span class="meta">看現車</span>',
                f'<span class="meta">{text}</span>', 1)

        out = _HTML.replace('<span id="catTotal">多</span>',
                            f'<span id="catTotal">{len(cars)}</span>', 1)
        out = out.replace('<b id="statTotal">—</b>', f'<b id="statTotal">{len(cars)}</b>', 1)
        out = out.replace('>看全部現車</button>', f'>看全部 {len(cars)} 台</button>', 1)
        for branch in ("", *_BRANCHES):
            count = sum(not branch or car["branch"] == branch for car in cars)
            label = branch or "全部"
            out = out.replace(f'<option value="{branch}">{label}</option>',
                              f'<option value="{branch}">{label}（{count} 台）</option>', 1)
        for key in ("upd", "updNew"):
            out = out.replace(f'<span id="{key}">每日更新</span>',
                              f'<span id="{key}">{fetched}</span>', 1)
        out = re.sub(r'data-series="([^"]+)"[^>]*>.*?<span class="meta">看現車</span>',
                     _meta, out, flags=re.S)
        return _home_fallbacks(out, snap, preview)
    except Exception:
        return _HTML


@app.route("/")
def index():
    resp = Response(_home_html(), mimetype="text/html")
    # 頁面含車源價格，短快取讓 Cloudflare 擋流量、更新也不會太舊
    resp.headers["Cache-Control"] = (
        "public, max-age=300" if PUBLIC_LAUNCH else "private, no-store"
    )
    return resp


# --- 車源快照 API（推送式同步）---
_ASSETS_DIR = Path(__file__).with_name("assets")

@app.route("/assets/<path:fname>")
def site_asset(fname):
    import mimetypes
    p = (_ASSETS_DIR / fname).resolve()
    if _ASSETS_DIR.resolve() not in p.parents or not p.is_file():
        return Response("not found", status=404)
    resp = Response(p.read_bytes(), mimetype=mimetypes.guess_type(p.name)[0] or "application/octet-stream")
    resp.headers["Cache-Control"] = "public, max-age=604800, immutable"
    return resp

def _public_car(car):
    public = _select_fields(car, ("id", "price") + _CAR_TEXT + _CAR_NUMBERS)
    if "photo" in car:
        public["photo"] = _public_photo(car["photo"])
    if isinstance(car.get("photos"), list):
        public["photos"] = [_public_photo(photo) for photo in car["photos"]]
    spec = car.get("spec")
    if spec is not None:
        public_spec = _select_fields(spec, _POWER_FIELDS + _DIMENSION_FIELDS + _SPEC_LISTS)
        for key, fields in _SPEC_GROUPS:
            if spec.get(key) is not None:
                public_spec[key] = _select_fields(spec[key], fields)
        public["spec"] = public_spec
    return public


def _public_photo(photo):
    return _select_fields(photo, _PHOTO_FIELDS) if isinstance(photo, dict) else photo


@app.route("/api/cars")
def api_cars():
    snapshot = _get_snapshot()
    cars = [_public_car(c) for c in snapshot["cars"]]
    resp = jsonify(fetched_at=snapshot.get("fetched_at", ""), total=len(cars), cars=cars)
    resp.headers["Cache-Control"] = "no-store"
    return resp


def _persist_import(path, data):
    try:
        _write_json_atomic(path, data)
    except (ValueError, RecursionError):
        return jsonify(error="invalid JSON data"), 400
    except OSError:
        app.logger.error("Could not persist %s", path.name)
        return jsonify(error="could not persist import"), 503
    return None


def _import_json():
    try:
        return request.get_json(silent=True)
    except RecursionError:
        return None


# --- 匯入冪等性：舊快照不得蓋新資料、同包重放不重寫 ---
# 車源 fetched_at 為完整 ISO 時間；內部清單/搶先看 updated_at 只有日期，
# 同日可能多次推送，故日期型只比到日、同日不同內容仍放行（最後一包為準）。
_TAIPEI = timezone(timedelta(hours=8))


def _parse_stamp(value):
    """回傳 (kind, comparable, local_date)；空/格式錯誤回 None。"""
    if not isinstance(value, str) or not value.strip():
        return None
    text = value.strip()
    try:
        if re.fullmatch(r"\d{4}-\d{2}-\d{2}", text):
            day = date.fromisoformat(text)
            return ("date", day, day)
        moment = datetime.fromisoformat(text.replace("Z", "+00:00"))
        if moment.tzinfo is None:
            moment = moment.replace(tzinfo=_TAIPEI)
        return ("datetime", moment.astimezone(timezone.utc), moment.date())
    except (ValueError, OverflowError):
        return None


def _stamp_order(incoming, current):
    """1=較新、0=同時、-1=較舊（stale）；incoming 無效回 None，超前過多回 "future"。"""
    inc = _parse_stamp(incoming)
    if inc is None:
        return None
    now = datetime.now(_TAIPEI)
    if inc[0] == "date":
        if inc[1] > now.date() + timedelta(days=1):
            return "future"
    elif inc[1] > now + timedelta(hours=1):
        return "future"
    cur = _parse_stamp(current)
    if cur is None:
        return 1
    if inc[0] == "date" or cur[0] == "date":
        left, right = inc[2], cur[2]
    else:
        left, right = inc[1], cur[1]
    return (left > right) - (left < right)


def _canonical(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"))


def _dedupe_preview(items):
    seen, out = set(), []
    for item in items:
        vin = item["vin"].strip()
        if vin in seen:
            continue
        seen.add(vin)
        out.append({**item, "vin": vin})
    return out


@app.route("/api/import", methods=["POST"])
def api_import():
    if not IMPORT_TOKEN:
        return jsonify({"error": "import not configured"}), 403
    token = request.headers.get("X-Import-Token", "")
    if not hmac.compare_digest(token, IMPORT_TOKEN):
        return jsonify({"error": "forbidden"}), 403
    data = _import_json()
    if not _valid_snapshot(data):
        # 驗證失敗保留舊資料，不讓壞快照蓋掉好車源
        return jsonify({"error": "invalid snapshot"}), 400
    global _snapshot
    with _snapshot_lock:
        order = _stamp_order(data.get("fetched_at"), _snapshot.get("fetched_at"))
        if order is None:
            return jsonify({"error": "invalid fetched_at"}), 400
        if order == "future":
            return jsonify({"error": "fetched_at in future"}), 400
        if order < 0:
            return jsonify({"error": "stale snapshot",
                            "current_fetched_at": _snapshot.get("fetched_at", "")}), 409
        candidate = copy.deepcopy(data)
        _strip_equipment(candidate["cars"])
        # 已預訂判定：官網有、內部可售清單沒有 → 已預訂
        forced = _apply_reserved_rule(candidate["cars"], _internal_vins["by_branch"])
        if order == 0:
            if _canonical(candidate) == _canonical(_snapshot):
                return jsonify({"ok": True, "duplicate": True,
                                "total": len(candidate["cars"]),
                                "forced_reserved": forced,
                                "fetched_at": candidate.get("fetched_at", "")})
            return jsonify({"error": "conflicting snapshot",
                            "current_fetched_at": _snapshot.get("fetched_at", "")}), 409
        error = _persist_import(_RUNTIME_SNAPSHOT_PATH, candidate)
        if error is not None:
            return error
        _snapshot = candidate
    return jsonify({"ok": True, "total": len(candidate["cars"]),
                    "forced_reserved": forced,
                    "fetched_at": candidate.get("fetched_at", "")})


@app.route("/api/import-internal-vins", methods=["POST"])
def api_import_internal_vins():
    if not IMPORT_TOKEN:
        return jsonify({"error": "import not configured"}), 403
    token = request.headers.get("X-Import-Token", "")
    if not hmac.compare_digest(token, IMPORT_TOKEN):
        return jsonify({"error": "forbidden"}), 403
    data = _import_json()
    if not _valid_internal_vins(data):
        # 空清單/壞資料保留舊清單，不讓判定誤殺全部車源
        return jsonify({"error": "invalid internal vins"}), 400
    vins = _normalize_internal_vins(data)
    global _internal_vins, _snapshot
    with _snapshot_lock:
        order = _stamp_order(data.get("updated_at"), _internal_vins.get("updated_at"))
        if order is None:
            return jsonify({"error": "invalid updated_at"}), 400
        if order == "future":
            return jsonify({"error": "updated_at in future"}), 400
        if order < 0:
            return jsonify({"error": "stale internal vins",
                            "current_updated_at": _internal_vins.get("updated_at", "")}), 409
        if order == 0 and vins["by_branch"] == _internal_vins["by_branch"]:
            reserved = sum(c.get("status_name") == "已預訂"
                           for c in _snapshot["cars"])
            return jsonify({"ok": True, "duplicate": True,
                            "total": len(vins["vins"]),
                            "updated_at": vins["updated_at"],
                            "forced_reserved": 0, "reserved_total": reserved})
        # 立即重算目前快照：新不在清單者改已預訂、回到清單者還原
        cars = [c.copy() for c in _snapshot["cars"]]
        forced = _apply_reserved_rule(cars, vins["by_branch"])
        reserved = sum(c.get("status_name") == "已預訂" for c in cars)
        deduped = list(dict.fromkeys(v.strip() for v in data["vins"]))
        error = _persist_import(_RUNTIME_INTERNAL_VINS_PATH,
                                {"updated_at": data.get("updated_at", ""),
                                 "vins": deduped, "by_branch": data["by_branch"]})
        if error is not None:
            return error
        _internal_vins = vins
        _snapshot = {**_snapshot, "cars": cars}
    return jsonify({"ok": True, "total": len(vins["vins"]),
                    "updated_at": vins["updated_at"],
                    "forced_reserved": forced, "reserved_total": reserved})


@app.route("/api/preview")
def api_preview():
    with _snapshot_lock:
        preview, snapshot = _preview, _snapshot
    items = _preview_items(preview, snapshot)
    resp = jsonify(updated_at=preview.get("updated_at", ""), total=len(items),
                   preview=[_select_fields(c, _PREVIEW_FIELDS) for c in items])
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/api/import-preview", methods=["POST"])
def api_import_preview():
    if not IMPORT_TOKEN:
        return jsonify({"error": "import not configured"}), 403
    token = request.headers.get("X-Import-Token", "")
    if not hmac.compare_digest(token, IMPORT_TOKEN):
        return jsonify({"error": "forbidden"}), 403
    data = _import_json()
    if not _valid_preview(data):
        return jsonify({"error": "invalid preview"}), 400
    global _preview
    with _snapshot_lock:
        order = _stamp_order(data.get("updated_at"), _preview.get("updated_at"))
        if order is None:
            return jsonify({"error": "invalid updated_at"}), 400
        if order == "future":
            return jsonify({"error": "updated_at in future"}), 400
        if order < 0:
            return jsonify({"error": "stale preview",
                            "current_updated_at": _preview.get("updated_at", "")}), 409
        items = _dedupe_preview(data["preview"])
        if order == 0 and _canonical(items) == _canonical(
                _dedupe_preview(_preview["preview"])):
            return jsonify({"ok": True, "duplicate": True,
                            "total": len(_preview_items(_preview, _snapshot)),
                            "updated_at": data.get("updated_at", "")})
        normalized = {**data, "preview": items, "total": len(items)}
        error = _persist_import(_RUNTIME_PREVIEW_PATH, normalized)
        if error is not None:
            return error
        _preview = normalized
        total = len(_preview_items(normalized, _snapshot))
    return jsonify({"ok": True, "total": total,
                    "updated_at": data.get("updated_at", "")})


# --- SEO 買車指南頁（/guide/*，數字讀車源快照自動產生）---
_GA = ('<!-- Google tag (gtag.js) -->'
       '<script async src="https://www.googletagmanager.com/gtag/js?id=G-1C408J9WS9"></script>'
       "<script>window.dataLayer=window.dataLayer||[];"
       "function gtag(){dataLayer.push(arguments);}"
       "gtag('js',new Date());gtag('config','G-1C408J9WS9');</script>")
_SITE_NAME = "台北依鎔德"
_DEALER_ORG = {
    "@type": "Organization", "name": _SITE_NAME,
    "department": [{"@type": "AutoDealer", "name": name} for name in _BRANCHES],
}
_LINE_URL = "https://line.me/R/ti/p/%40bmw.tim"
_BRANCH_CONTACTS = (
    f'{_BRANCHES[0]}・台北市內湖區行善路 48 巷 15 號・<a href="tel:+886227912558">(02) 2791-2558</a><br>'
    f'{_BRANCHES[1]}・新北市中和區建一路 68 號・<a href="tel:+886222230098">(02) 2223-0098</a>'
)
_CONTACT_FOOTER = (
    f'<b style="color:#fff">陳廷睿｜{_SITE_NAME} BMW 原廠認證中古車銷售顧問</b><br>'
    f'{_BRANCH_CONTACTS}<br>行動電話 <a href="tel:+886975827922">0975-827-922</a>・'
    f'<a href="{_LINE_URL}" target="_blank" rel="noopener">LINE @bmw.tim</a>'
)


def _line_message_url(message):
    return _LINE_URL.replace("/ti/p/", "/oaMessage/") + "/?" + quote(message, safe="")


def _guide_line_url(topic):
    return _line_message_url(f"廷睿您好，我想詢問{_SITE_NAME}內湖、中和兩店的{topic}。")


_GUIDE_CSS = """
*{box-sizing:border-box}body{margin:0;font-family:"Noto Sans TC","PingFang TC",
"Microsoft JhengHei",-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;
color:#16202a;background:#f4f6f8;line-height:1.75;-webkit-font-smoothing:antialiased}
.wrap{max-width:860px;margin:0 auto;padding:0 20px}
header{background:#0b1520;color:#fff;padding:44px 0 36px}
header .kicker{color:#d8b978;font-weight:800;letter-spacing:.12em;font-size:13px}
header h1{margin:8px 0 6px;font-size:30px;line-height:1.35}
header p{margin:0;color:#a9bfd4}
main{padding:28px 0 8px}
.card{background:#fff;border-radius:14px;padding:24px 26px;margin:0 0 18px;
box-shadow:0 1px 4px rgba(11,21,32,.08)}
.card h2{margin:0 0 12px;font-size:21px;color:#0b1520;
border-left:4px solid #b9975b;padding-left:10px}
.card p{margin:0 0 12px}.card ul{margin:0 0 12px;padding-left:22px}
.updated{color:#5a6b7a;font-size:14px}
table{width:100%;border-collapse:collapse;font-size:15px}
th,td{padding:9px 8px;border-bottom:1px solid #e3eaf1;text-align:left;vertical-align:top}
th{color:#43556a;font-size:13px;letter-spacing:.05em}
td.price{font-weight:800;color:#14509e;white-space:nowrap}
a{color:#1c69d4;text-decoration:none}a:hover{text-decoration:underline}
.tag{display:inline-block;background:#eaf0f6;color:#14509e;border-radius:999px;
padding:1px 10px;font-size:12px;font-weight:700;white-space:nowrap}
.tag.reserved{background:#f6e8e8;color:#b3261e}
.cta{display:flex;flex-wrap:wrap;gap:10px;margin:6px 0 26px}
.btn{display:inline-block;background:#1c69d4;color:#fff;font-weight:800;
padding:12px 22px;border-radius:999px}
.btn:hover{text-decoration:none;background:#14509e}
.btn.line{background:#06c755}.btn.line:hover{background:#05a648}
.btn.ghost{background:#fff;color:#1c69d4;border:1px solid #1c69d4}
.faq h3{margin:16px 0 4px;font-size:16px;color:#0b1520}
footer{background:#0b1520;color:#a9bfd4;padding:30px 0 44px;font-size:14px;line-height:1.8}
footer a{color:#9fc3e8}
@media(max-width:640px){header h1{font-size:24px}.card{padding:18px}
th:nth-child(3),td:nth-child(3){display:none}}
"""


def _fmt_num(v):
    try:
        f = float(v)
    except (TypeError, ValueError, OverflowError):
        return str(v)
    return str(int(f)) if f.is_integer() else str(f)


def _car_label(c):
    s = str(c.get("series_name") or "")
    prefix = "" if s in list("123457M") else s + " "
    return f"{c.get('fac_year', '')} BMW {prefix}{c.get('model_name', '')}".strip()


def _auth_label(c):
    return "原廠認證" if c.get("authtype") == 2 else "精選二手"


def _is_reserved(c):
    return c.get("status") == 7 or c.get("status_name") in ("已預訂", "已收訂")


def _series_cars(snap, series):
    return sorted(
        [c for c in snap["cars"] if str(c.get("series_name")) == series
         and _safe_float(c.get("price")) is not None],
        key=lambda c: _safe_float(c.get("price")),
    )


def _safe_float(value):
    try:
        number = float(value or 0)
        return number if number >= 0 and number < float("inf") else None
    except (TypeError, ValueError, OverflowError):
        return None


def _price_range(cars):
    if not cars:
        return "—"
    prices = [price for c in cars if (price := _safe_float(c.get("price"))) is not None]
    if not prices:
        return "—"
    lo, hi = _fmt_num(min(prices)), _fmt_num(max(prices))
    return lo if lo == hi else f"{lo}–{hi}"


def _car_rows(cars):
    rows = []
    for c in cars:
        try:
            car_id = int(c["id"])
            mileage = int(round(float(c.get("mileage") or 0)))
            price = _safe_float(c.get("price"))
            if price is None:
                continue
        except (TypeError, ValueError, OverflowError):
            continue
        tag = ('<span class="tag reserved">已收訂</span>' if _is_reserved(c)
               else f'<span class="tag">{_auth_label(c)}</span>')
        rows.append(
            f'<tr><td><a href="/car/{car_id}">'
            f'{html.escape(_car_label(c))}</a><br><small>{html.escape(c["branch"])}</small></td>'
            f'<td class="price">{_fmt_num(price)} 萬</td>'
            f'<td>{mileage:,} km</td>'
            f'<td>{tag}</td></tr>'
        )
    return "".join(rows) or '<tr><td colspan="4">目前暫無現車，歡迎預約找車。</td></tr>'


def _guide_page(path, title, meta, h1, lead, body_html, faq=None):
    canonical = f"{SITE_URL}{path}"
    faq_ld = ""
    if faq:
        faq_ld = ('<script type="application/ld+json">'
                  + json.dumps({
                      "@context": "https://schema.org",
                      "@type": "FAQPage",
                      "mainEntity": [
                          {"@type": "Question", "name": q,
                           "acceptedAnswer": {"@type": "Answer", "text": a}}
                          for q, a in faq],
                  }, ensure_ascii=False)
                  + "</script>")
    noindex = "" if PUBLIC_LAUNCH else \
        '<meta name="robots" content="noindex, nofollow">'
    article_ld = ('<script type="application/ld+json">'
                  + json.dumps({
                      "@context": "https://schema.org",
                      "@type": "Article",
                      "headline": h1,
                      "description": meta,
                      "inLanguage": "zh-Hant-TW",
                      "author": {"@type": "Person", "name": "陳廷睿",
                                 "jobTitle": "BMW 原廠認證中古車銷售顧問",
                                 "worksFor": _DEALER_ORG},
                      "isPartOf": {"@type": "WebSite", "name": _SITE_NAME},
                      "publisher": {"@type": "Person", "name": "陳廷睿"},
                      "mainEntityOfPage": canonical,
                  }, ensure_ascii=False)
                  + "</script>")
    doc = f"""<!DOCTYPE html><html lang="zh-Hant"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{html.escape(title)}</title>
<meta name="description" content="{html.escape(meta)}">{noindex}
<link rel="canonical" href="{canonical}">
<link rel="icon" type="image/png" href="/favicon.png">
<meta property="og:site_name" content="{_SITE_NAME}">
<meta property="og:type" content="article">
<meta property="og:title" content="{html.escape(title)}">
<meta property="og:description" content="{html.escape(meta)}">
<meta property="og:url" content="{canonical}">
<meta property="og:image" content="{SITE_URL}/og.png">
<meta name="twitter:card" content="summary_large_image">
{_GA}<style>{_GUIDE_CSS}</style>{article_ld}{faq_ld}</head><body>
<header><div class="wrap"><div class="kicker">{_SITE_NAME}｜內湖・中和買車指南</div>
<h1>{html.escape(h1)}</h1><p>{html.escape(lead)}</p></div></header>
<main><div class="wrap">{body_html}</div></main>
<footer><div class="wrap">{_CONTACT_FOOTER}<br>
買車指南：<a href="/guide/bmw-certified">原廠認證中古車</a>・<a href="/guide/x3">X3 行情</a>・<a href="/guide/x5">X5 行情</a>・<a href="/guide/320i">320i 行情</a>・<a href="/guide/520i">520i 行情</a>・<a href="/guide/x1">X1 行情</a>・<a href="/guide/i4">i4 行情</a>・<a href="/guide/loan">貸款試算</a>・<a href="/">看全部現車</a><br>
車源資料來源：BMW BPS 原廠認證中古車官方網站，僅供參考，實際以實車與正式合約為準。本站為銷售顧問個人頁面，非 BMW 官方網站。<br>
© 2026 陳廷睿 tim-bmw.com・本站文字與排版未經同意請勿轉載複製。</div></footer>
</body></html>"""
    resp = Response(doc, mimetype="text/html")
    resp.headers["Cache-Control"] = (
        "public, max-age=300" if PUBLIC_LAUNCH else "private, no-store")
    return resp


def _cta(buttons):
    inner = "".join(
        f'<a class="btn{" " + cls if cls else ""}" href="{href}"'
        f'{" target=_blank rel=noopener" if href.startswith("http") else ""}'
        f'>{label}</a>'
        for label, href, cls in buttons)
    return f'<div class="cta">{inner}</div>'


# --- 車輛詳情頁 ---
def _embedded_map(name):
    """詳情頁與首頁共用同一批經核對的內嵌資料。"""
    try:
        raw = _HTML.split(f"window.{name}=", 1)[1]
        value, _ = json.JSONDecoder().raw_decode(raw)
    except (IndexError, ValueError, RecursionError):
        return {}
    return value if isinstance(value, dict) else {}


_WARRANTY = _embedded_map("WARRANTY")
_SPECS = _embedded_map("SPECS")

_CAR_CSS = """
header h1,.car-specs td{overflow-wrap:anywhere}
.car-summary{display:flex;flex-wrap:wrap;align-items:center;gap:8px 16px}
.car-price{color:#fff;font-size:24px}
.tag.promo{background:#f8ebd4;color:#684609}
.car-main-photo{display:block;width:100%;aspect-ratio:4/3;object-fit:contain;
background:#f4f6f8;border-radius:8px}
.car-thumbs{display:flex;gap:8px;overflow-x:auto;padding:4px;margin-top:8px}
.car-thumbs button{flex:none;padding:0;border:2px solid transparent;
background:#f4f6f8;border-radius:6px;cursor:pointer;overflow:hidden}
.car-thumbs button[aria-pressed="true"]{border-color:#1c69d4}
.car-thumbs img{display:block;width:76px;height:57px;object-fit:cover}
.car-specs th{width:8em}
@media(max-width:360px){.car-specs th{width:7em}}
"""

_CAR_GALLERY_JS = """<script>
const mainPhoto = document.querySelector('.car-main-photo');
const thumbnails = document.querySelectorAll('.car-thumbs button');
thumbnails.forEach(button => button.addEventListener('click', () => {
    const photo = button.querySelector('img');
    mainPhoto.src = photo.src;
    mainPhoto.alt = photo.alt;
    thumbnails.forEach(thumb => thumb.setAttribute('aria-pressed', String(thumb === button)));
}));
</script>"""


def _car_number(value):
    try:
        number = float(value)
    except (TypeError, ValueError, OverflowError):
        return None
    return number if math.isfinite(number) else None


def _car_id(c):
    try:
        car_id = int(str(c.get("id")))
    except ValueError:
        return None
    return car_id if car_id >= 0 else None


def _car_year_month(year, month):
    if not year:
        return "—"
    return f"{year} 年 {month} 月" if month else f"{year} 年"


def _og_path(car):
    photos = car.get("photos")
    path = photos[0] if photos else None
    if (isinstance(path, str) and ".." not in path
            and re.fullmatch(r"/uploads/[A-Za-z0-9_./-]+[.](?i:jpe?g|png|webp)", path)):
        return path
    return None


class _NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


_og_opener = build_opener(_NoRedirect)
_OG_LIMIT = 5 * 1024 * 1024


@lru_cache(maxsize=16)
def _fetch_og(car_id, path):
    with _og_opener.open("https://bps.bmw.com.tw" + path, timeout=8) as upstream:
        mime = upstream.headers.get_content_type()
        if upstream.status != 200 or mime not in ("image/jpeg", "image/png", "image/webp"):
            raise ValueError("invalid image response")
        data = upstream.read(_OG_LIMIT + 1)
        if not data or len(data) > _OG_LIMIT:
            raise ValueError("invalid image size")
        return data, mime


@app.route("/car/<int:car_id>/og.jpg")
def car_og(car_id):
    car = next((c for c in _get_snapshot()["cars"] if _car_id(c) == car_id), {})
    path = _og_path(car)
    if not path:
        return redirect("/og.png")
    try:
        data, mime = _fetch_og(car_id, path)
    except (OSError, HTTPException, ValueError):
        return redirect("/og.png")
    resp = Response(data, mimetype=mime)
    resp.headers["Cache-Control"] = "private, no-store" if PREVIEW_PASSWORD else "public, max-age=86400"
    return resp


@app.route("/car/<int:car_id>")
def car_detail(car_id):
    snap = _get_snapshot()
    c = next((car for car in snap["cars"] if _car_id(car) == car_id), None)
    noindex = "" if PUBLIC_LAUNCH else '<meta name="robots" content="noindex, nofollow">'
    if c is None:
        return Response(f"""<!DOCTYPE html><html lang="zh-Hant"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">{noindex}
<title>找不到這台車｜台北依鎔德內湖、中和</title><style>{_GUIDE_CSS}</style></head><body>
<header><div class="wrap"><div class="kicker">台北依鎔德｜內湖・中和</div><h1>找不到這台車</h1></div></header>
<main><div class="wrap"><section class="card"><p>這台車可能已下架，歡迎回首頁查看內湖、中和兩店的現車。</p>
<a class="btn" href="/">回首頁</a></section></div></main></body></html>""",
                        status=404, mimetype="text/html", headers={"Cache-Control": "no-store"})

    label = _car_label(c)
    branch = c["branch"]
    year = c.get("fac_year") or ""
    price = _car_number(c["price"])
    price_text = f"{_fmt_num(price)}萬" if price is not None else "價格請洽詢"
    mileage = _car_number(c.get("mileage"))
    mileage_text = f"{round(mileage):,} km" if mileage is not None else "里程未提供"
    reserved = _is_reserved(c)
    if reserved:
        status, status_class = "已收訂", " reserved"
    elif c.get("status_name") in ("促銷", "促銷中") or c.get("status") == 5:
        status, status_class = "促銷", " promo"
    else:
        status, status_class = "銷售", ""

    canonical = f"{SITE_URL}/car/{car_id}"
    title = f"{label} {price_text}｜{branch} BMW 原廠認證中古車 陳廷睿"
    description = f"{label}｜年份 {year or '未提供'}，{mileage_text}，{price_text}。所在分店為「{branch}」。內湖、中和兩店的車都可找陳廷睿預約賞車。"

    og_image = f"{canonical}/og.jpg" if _og_path(c) else f"{SITE_URL}/og.png"
    paths = c.get("photos")
    if not isinstance(paths, list):
        paths = []
    photos = [f"https://bps.bmw.com.tw{path}" for path in paths
              if isinstance(path, str) and path.startswith("/uploads/")]
    gallery = ""
    if photos:
        escaped_label = html.escape(label)
        thumbs = "".join(
            f'<button type="button" aria-pressed="{str(i == 1).lower()}">'
            f'<img src="{html.escape(photo)}" alt="{escaped_label} 照片 {i}" '
            'loading="lazy" referrerpolicy="no-referrer">'
            '</button>' for i, photo in enumerate(photos, 1)
        )
        gallery = f"""<section class="card" aria-label="車輛照片">
<img class="car-main-photo" src="{html.escape(photos[0])}" alt="{escaped_label} 照片 1" referrerpolicy="no-referrer">
<div class="car-thumbs">{thumbs}</div></section>"""

    displacement = c.get("displacement")
    specs = [
        ("賞車據點", branch + "・" + "".join(c.get(k) or "" for k in ("county", "district", "address"))),
        ("出廠年月", _car_year_month(year, c.get("fac_month"))),
        ("首次領牌年月", _car_year_month(c.get("lic_year"), c.get("lic_month"))),
        ("排氣量", f"{displacement} cc" if displacement else "—"),
        ("變速箱", c.get("transmission")),
        ("引擎", c.get("model_engine")),
        ("車色", c.get("color_name")),
        ("套件", c.get("kit_name")),
        ("認證別", _auth_label(c)),
        ("車輛編號", c.get("no")),
    ]
    vin = str(c.get("no") or "")
    equipment = (c.get("spec") or _SPECS.get(vin, {})).get("equipment")
    if equipment:
        specs.append(("配備重點", "、".join(equipment)))
    _w = _WARRANTY.get(vin)
    try:
        _w_date = date.fromisoformat(_w) if isinstance(_w, str) and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", _w) else None
    except ValueError:
        _w_date = None
    if _w_date is not None and _w_date >= datetime.now(_TAIPEI).date():
        specs.append(("原廠保固（新車三年保固）", "到 " + _w_date.isoformat().replace("-", ".")))
    elif c.get("authtype") == 2:
        specs.append(("原廠保固", "一年無限里程保固（新領牌日起算）"))
    else:
        specs.append(("原廠保固", "三個月五千公里保固（新領牌日起算）"))
    rows = "".join(f'<tr><th scope="row">{heading}</th><td>{html.escape(str(value or "—"))}</td></tr>'
                   for heading, value in specs)

    inquiry = ("這台已收訂，請幫我留意內湖、中和兩店有沒有同款車。" if reserved
               else "我想確認這台車的車況，並預約賞車。")
    line_url = _line_message_url(f"【{branch}】{label}（編號{car_id}）{price_text}\n廷睿您好，{inquiry}")
    actions = _cta([("LINE 問同款" if reserved else "LINE 預約賞車", line_url, "line"),
                    ("回首頁", "/", "ghost")])

    related = ""
    matches = [other for other in snap["cars"] if c.get("model_name")
               and other.get("model_name") == c["model_name"]
               and _car_id(other) not in (None, car_id)]
    for other in sorted(matches, key=_is_reserved)[:4]:
        amount = _car_number(other.get("price"))
        cost = f"{_fmt_num(amount)}萬" if amount is not None else "價格請洽詢"
        related += f'<p><a href="/car/{_car_id(other)}">{html.escape(_car_label(other))} {cost}</a></p>'
    if related:
        related = f'<section class="card"><h2>同車系車輛</h2>{related}</section>'

    fragment = "neihu" if "內湖" in branch else "zhonghe"
    dealer = {"@id": _DEALER_IDS.get(fragment, f"{SITE_URL}/#{fragment}")}
    offer = {
        "@type": "Offer",
        "url": canonical,
        "priceCurrency": "TWD",
        "availability": f"https://schema.org/{'SoldOut' if reserved else 'InStock'}",
        "seller": dealer, "availableAtOrFrom": dealer,
    }
    if price is not None:
        offer["price"] = round(price * 10000, 2)
    vehicle = {
        "@context": "https://schema.org", "@type": "Vehicle", "name": label,
        "@id": canonical + "#vehicle", "description": description,
        "itemCondition": "https://schema.org/UsedCondition",
        "brand": {"@type": "Brand", "name": "BMW"},
        "model": c.get("model_name") or "", "vehicleModelDate": str(year),
        "color": c.get("color_name") or "", "offers": offer,
    }
    engine = (c.get("model_engine") or "").strip().lower()
    model = (c.get("model_name") or "").strip()
    if "柴油" in engine or "diesel" in engine:
        vehicle["fuelType"] = "Diesel"
    elif "汽油" in engine or engine in ("gasoline", "petrol"):
        vehicle["fuelType"] = "Gasoline"
    elif engine in ("純電", "電動", "electric", "bev") or re.match(r"^i(?:[3457]|X)", model, re.I):
        vehicle["fuelType"] = "Electric"
    elif not engine and re.search(r"\d{2}[di]\b", model, re.I):
        vehicle["fuelType"] = "Diesel" if re.search(r"\d{2}d\b", model, re.I) else "Gasoline"
    if c.get("transmission"):
        vehicle["vehicleTransmission"] = c["transmission"]
    if displacement:
        vehicle["vehicleEngine"] = {
            "@type": "EngineSpecification",
            "engineDisplacement": {"@type": "QuantitativeValue", "value": displacement, "unitCode": "CMQ"},
        }
    if mileage is not None:
        vehicle["mileageFromOdometer"] = {
            "@type": "QuantitativeValue", "value": mileage, "unitCode": "KMT", "unitText": "km",
        }
    if photos:
        vehicle["image"] = photos[0]
    # JSON-LD 在 script 內，轉義 < 以保留原值並防止結束標籤跳出 script。
    vehicle_ld = json.dumps(vehicle, ensure_ascii=False).replace("<", "\\u003c")
    breadcrumb_ld = json.dumps({
        "@context": "https://schema.org", "@type": "BreadcrumbList",
        "itemListElement": [
            {"@type": "ListItem", "position": 1, "name": "首頁", "item": SITE_URL + "/"},
            {"@type": "ListItem", "position": 2, "name": "車輛詳情", "item": canonical},
        ],
    }, ensure_ascii=False)

    doc = f"""<!DOCTYPE html><html lang="zh-Hant"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{html.escape(title)}</title><meta name="description" content="{html.escape(description)}">{noindex}
<link rel="canonical" href="{html.escape(canonical)}"><link rel="icon" type="image/png" href="/favicon.png">
<meta property="og:site_name" content="{_SITE_NAME}">
<meta property="og:type" content="website"><meta property="og:title" content="{html.escape(title)}">
<meta property="og:description" content="{html.escape(description)}">
<meta property="og:url" content="{html.escape(canonical)}">
<meta property="og:image" content="{og_image}">
<meta property="og:image:alt" content="{html.escape(label)}">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:image" content="{og_image}">
<script type="application/ld+json">{breadcrumb_ld}</script>
{_GA}<style>{_GUIDE_CSS}{_CAR_CSS}</style><script type="application/ld+json">{vehicle_ld}</script></head><body>
<header><div class="wrap"><nav class="kicker" aria-label="麵包屑"><a href="/" style="color:inherit">首頁</a> / 車輛詳情</nav>
<div class="kicker">{html.escape(branch)} BMW・車輛詳情</div>
<h1>{html.escape(label)}</h1><p class="car-summary"><strong class="car-price">{html.escape(price_text)}</strong>
<span>{html.escape(mileage_text)}</span><span class="tag{status_class}">{status}</span></p></div></header>
<main><div class="wrap">{gallery}
<section class="card"><h2>車輛規格</h2><table class="car-specs"><tbody>{rows}</tbody></table></section>
{actions}
{related}
<section class="card"><a href="/guide/bmw-certified">原廠認證中古車</a>・<a href="/guide/loan">貸款試算指南</a></section>
</div></main>
<footer><div class="wrap">{_CONTACT_FOOTER}</div></footer>
{_CAR_GALLERY_JS if photos else ''}</body></html>"""
    resp = Response(doc, mimetype="text/html")
    resp.headers["Cache-Control"] = (
        "public, max-age=300" if PUBLIC_LAUNCH else "private, no-store")
    return resp


@app.route("/guide/bmw-certified")
def guide_certified():
    snap = _get_snapshot()
    cars = snap["cars"]
    cert = sum(1 for c in cars if c.get("authtype") == 2)
    selected = len(cars) - cert
    updated = html.escape(str(snap.get("fetched_at") or "")[:10])
    faq = [
        ("保固在哪裡修？",
         "新車保固期間全台 BMW 授權服務中心都可以；認證／精選的保固先就近檢查，後續維修由台北依鎔德安排。"),
        ("可以貸款嗎？",
         "可以。先用站上的車貸試算抓月付預算，再依你的信用條件和車齡確認實際利率。"),
        ("有換購嗎？",
         "有。先估你的愛車價格，再談換購差額，估價不用錢、不用先決定買不買。"),
        ("車子可以先保留嗎？",
         "請先用 LINE 傳車輛編號給我，我會確認車況、所在分店和是否已收訂，再跟你約賞車時間。"),
    ]
    faq_html = "".join(f"<h3>{html.escape(q)}</h3><p>{html.escape(a)}</p>"
                       for q, a in faq)
    empty = "台北依鎔德內湖、中和兩店目前暫無現車，可預約找車，有符合條件的車上架就通知你。"
    if cars:
        rng = _price_range(cars)
        price = f"，價格 {rng} 萬" if rng != "—" else ""
        stock_line = (f"<p>台北依鎔德內湖、中和兩店目前共有 <b>{len(cars)} 台</b> BMW 中古車，原廠認證 {cert} 台、精選二手 {selected} 台{price}。"
                      "1 系列到 X 系列、電動 i 系列都有，點下面按鈕就能看全部現車和每一台的照片、里程、價格。</p>")
        stock_cta = ("看目前現車", "/#cats", "")
    else:
        stock_line = f"<p>{empty}</p>"
        stock_cta = ("預約找車", "/#alert", "")
    body = f"""
<section class="card"><h2>先分清「原廠認證」和「精選二手」</h2>
<p>很多人第一次看 BMW 中古車，會被這兩個名詞搞混，其實差別不難懂：</p>
<p><b>原廠認證</b>：車輛通過 BMW 原廠的檢測標準，附原廠保固（保固範圍與年限依車齡和方案而定，我會逐台跟你說明、寫進合約）。適合想買得安心、後續維修有原廠後盾的人。</p>
<p><b>精選二手</b>：車況經過檢查，價格通常比同年份認證車更親民，保固條件和認證車不同。適合預算優先、願意自己多做一點功課的人，買之前我一樣會把車況和保固條件講清楚。</p>
<p>兩種沒有絕對好壞，差別在你願意為「安心」多付多少。看車時我會把同預算的認證車和精選車一起攤開比給你看，你再決定。</p></section>
<section class="card"><h2>內湖、中和現車</h2>
{stock_line}
<p class="updated">資料更新：{updated}（車輛售出或收訂後會即時更新）</p></section>
<section class="card"><h2>賞車地點</h2>
<p>台北依鎔德的內湖、中和兩店共享車源。每台車都標明所在分店，方便你安排賞車行程。</p>
<p>{_BRANCH_CONTACTS}</p>
<p>我是陳廷睿，2021 年 12 月起在內湖擔任 BMW 原廠認證中古車銷售顧問。兩店的車都能找我預約。出發前先 LINE 給我，我會確認車況、賞車地點和時間。</p></section>
{_cta([stock_cta, ("LINE 問廷睿", _guide_line_url(" BMW 原廠認證中古車"), "line")])}
<section class="card faq"><h2>常見問題</h2>{faq_html}</section>
"""
    return _guide_page(
        "/guide/bmw-certified",
        "台北依鎔德｜內湖、中和 BMW 原廠認證中古車與保固｜陳廷睿",
        "陳廷睿帶你比較 BMW 原廠認證中古車與精選二手車的保固，查詢台北依鎔德內湖、中和兩店的現車與價格，並用 LINE 預約賞車。" if cars else "BMW 原廠認證與精選二手車差別及保固說明。" + empty,
        "BMW 原廠認證中古車與精選二手車",
        "比較認證與精選的保固，再看內湖、中和兩店的現車與價格。" if cars else empty,
        body, faq)


def _guide_series(series, intro, extra_title, extra_html, model=None):
    snap = _get_snapshot()
    if model:
        cars = sorted(
            [c for c in snap["cars"]
             if str(c.get("model_name") or "").startswith(model)
             and _safe_float(c.get("price")) is not None],
            key=lambda c: _safe_float(c.get("price")))
    else:
        cars = _series_cars(snap, series)
    updated = html.escape(str(snap.get("fetched_at") or "")[:10])
    rng = _price_range(cars)
    if cars:
        stock_line = f"<p>內湖、中和兩店目前共有 <b>{len(cars)} 台</b> {series}，價格 {rng} 萬：</p>"
        meta = (f"台北依鎔德內湖、中和兩店共有 {len(cars)} 台 BMW {series} 中古車，價格 {rng} 萬。"
                "逐台比較年份、里程與認證別，找陳廷睿預約賞車。")
        lead = f"內湖、中和兩店共 {len(cars)} 台 {series} 現車，價格 {rng} 萬。點選車款就能查看所在分店。"
        cta_label = f"看 {series} 現車"
    else:
        stock_line = (f"<p>台北依鎔德內湖、中和兩店目前暫無 {series} 現車。{series} 中古車行情主要差在"
                      "年份、里程和認證別；用「預約找車」留下條件，有符合的新車上架"
                      "我會主動通知你，也可以先看其他現車。</p>")
        meta = (f"BMW {series} 中古車行情說明：台北依鎔德內湖、中和兩店目前暫無 {series} 現車，"
                "可預約找車，有符合的新車上架主動通知；價格依年份、里程、認證別而定。")
        lead = f"內湖、中和兩店目前暫無 {series} 現車。留下找車條件，兩店有合適的車就通知你。"
        cta_label = "看全部現車"
    body = f"""
<section class="card"><h2>BMW {series} 中古車現在多少錢？</h2>
<p>{intro}</p>
{stock_line}
<table><thead><tr><th>車款</th><th>價格</th><th>里程</th><th>認證別</th></tr></thead>
<tbody>{_car_rows(cars)}</tbody></table>
<p class="updated">資料更新：{updated}。點車名看照片與詳情，售出／收訂即時反映。</p></section>
<section class="card"><h2>{extra_title}</h2>{extra_html}
<p>找不到想要的年份或顏色？用站上的「預約找車」留下條件，有符合的新車上架我會主動通知你。</p></section>
{_cta([(cta_label, "/#cats", ""), ("預約找車", "/#alert", "ghost"),
        (f"LINE 問 {series}", _guide_line_url(f" BMW {series} 現車"), "line")])}
"""
    return _guide_page(
        f"/guide/{series.lower()}",
        f"BMW {series} 中古車價格行情｜台北依鎔德內湖、中和｜陳廷睿",
        meta,
        f"BMW {series} 中古車價格行情",
        lead,
        body)


@app.route("/guide/x3")
def guide_x3():
    return _guide_series(
        "X3",
        "X3 是 BMW 最熱門的休旅車系之一，中古車價格主要差在四件事：年份、里程、動力（20i 還是 M40i）、是不是原廠認證。",
        "同預算怎麼挑？",
        "<p>預算 100 萬上下，年份稍舊的精選車里程不高、車況我會逐台說明；預算 130–200 萬，可以挑到原廠認證、保固安心的車；想要性能，M40i 是完全不同的駕駛感受，價格也反映在那裡。沒有標準答案，看你重視年份、里程還是動力，我陪你一起比。</p>")


@app.route("/guide/x5")
def guide_x5():
    return _guide_series(
        "X5",
        "X5 比 X3 大一級，空間和氣勢都不同，價格一樣差在年份、里程、動力（25d／30d 柴油、40i 汽油、M50i 性能）和認證別。",
        "柴油還是汽油？",
        "<p>常跑長途、里程高的人，25d／30d 柴油的扭力和油耗很有感；市區短程為主、喜歡安靜順暢，40i 汽油比較合適。M50i 則是給想要 V8 性能的人，買之前先想清楚用車情境，我也可以陪你試乘比較。</p>")


@app.route("/guide/320i")
def guide_320i():
    return _guide_series(
        "320i",
        "320i 是 3 系列最主流的動力，中古車價格主要差在年份、里程、車型（Sedan／Touring／Gran Turismo）和認證別。",
        "320i 怎麼挑？",
        "<p>通勤為主看 Sedan 就夠，載東西多選 Touring，Gran Turismo 後座和行李廂空間更好。同預算先比年份和里程，再看保固條件，我陪你逐台比。</p>",
        model="320i")


@app.route("/guide/520i")
def guide_520i():
    return _guide_series(
        "520i",
        "520i 是 5 系列入門動力，舒適和配備兼顧，中古車價格差在年份、里程、Sedan 還是 Touring、認證別。",
        "520i 適合誰？",
        "<p>想要行政房車的舒適、又不想負擔大排量稅金和油耗，520i 很合適。常載家人或行李選 Touring，商務接待選 Sedan。</p>",
        model="520i")


@app.route("/guide/x1")
def guide_x1():
    return _guide_series(
        "X1",
        "X1 是 BMW 入門休旅，市區好開、空間夠用，中古車價格差在年份、里程、動力（18i／20i）和認證別。",
        "X1 還是 X3？",
        "<p>市區通勤、停車位不大，X1 靈活又省；常載全家出遊、想要更大空間和動力，再往 X3 看。兩台我都有現車，可以同天試乘比較。</p>")


@app.route("/guide/i4")
def guide_i4():
    return _guide_series(
        "i4",
        "i4 是 BMW 純電轎跑，中古車價格差在年份、里程、版本（eDrive40 後驅／M50 雙馬達性能）和認證別。",
        "買 i4 要注意什麼？",
        "<p>先確認家裡或公司能不能裝充電樁，再看日常里程。eDrive40 續航和日常使用平衡，M50 性能強但價格也高。電池保固條件我會逐台說明。</p>")


@app.route("/guide/loan")
def guide_loan():
    body = f"""
<section class="card"><h2>中古車貸款月付怎麼算？</h2>
<p>月付只看三件事：<b>貸款金額、利率、期數</b>。舉例：貸款 100 萬、利率 3.5%、分 60 期，每月約 18,192 元（點下面按鈕用站上試算工具自己拉拉看）。</p>
<ul>
<li><b>期數拉長</b>：月付變低，但總利息變多。60 期和 36 期的月付差很多，總成本也要一起看。</li>
<li><b>頭期款多一點</b>：貸款金額變小、月付跟著降，核貸通常也更穩。</li>
<li><b>利率不是固定的</b>：實際利率依個人信用條件和車齡核定，試算結果是幫你抓預算用，不是核貸承諾。</li>
</ul>
<p>先用試算工具抓出你舒服的月付範圍，再回頭挑車，順序對了，買車壓力小很多。需要我幫你依個人條件確認利率和期數，LINE 告訴我預算和想看的車就好。</p></section>
{_cta([("打開車貸試算", "/#loan", ""), ("LINE 問貸款", _guide_line_url("中古車貸款條件"), "line")])}
"""
    return _guide_page(
        "/guide/loan",
        "BMW 中古車貸款試算｜台北依鎔德內湖、中和｜陳廷睿",
        "先試算月付金額，看期數和頭期款如何影響預算，再找陳廷睿比較台北依鎔德內湖、中和兩店的 BMW 中古車。",
        "BMW 中古車貸款試算",
        "先算月付、期數和頭期款，再從內湖、中和兩店挑選符合預算的車。",
        body)


# LINE/社群分享預覽圖與網站圖示（官方 LINE 頭像同款）
_AVATAR_PNG = base64.b64decode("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vdQLbr5wpqqqWBGTdXBC0xYDptDYxRdsI2v9tNS3utDiJ2EmCCABJojaLLRKlxIPnucxmhoxzYNR1ijJgiCov51erK2rvNQLTtPaaDmjqjpkYbXqqhfaeGZZllFfsXFTYR7W8LhQKCxVGWP53xVBEEACTBC1WamoYD1qjOTC/7WgTcz+Z3tWHaU9EObFWBRFmHcCswwfAGC5UsyBjAWTceSsrggLTmYVldnrSqVSngf30cKOqlQqtT87CTBBrAhxswdAEFuac8ZJaRdHMToalWypE4qiiJYxeqq1kVzMX42tivBXaJuiEqM7V9U0QQIA1uuQmy85giHHaGFjkBQ2XGJCiy/wV+hMxuCpc8Ynaz3VsMClTHJLEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEMQu4utf//rwb/PmN795swe1ZrS0tNx+++0PPvhga2vrJg7jzW9+c9WX/MQTT2zieAhisxA3ewAEsYXw+/3d3d3aLRaLZbMGsyZ0dHRcdtllv/M7v3PNNdfs2bMHN7a3t7/hDW/I5XKbMiSLxVL1JRPE7oQEmNiu7Nmz5x3veEftfbq6uvr6+u6///5SqbQxo1or9Hr9nj17+vv7ZVle0YGNjY0XXHDB6173ute97nWXXXaZ1+tduM/hw4e/9a1v3XLLLaqqrtF4CYIgiF3DW9/6VnV5jI2N3Xzzzcs558MPP1x17DIPXCk/+MEPljPySCTy1a9+9Y1vfKMgCAtPYrFYLrzwwre//e133333d77znZdffjmTySzzO1FV9VOf+tR6fLRzcvPNNy9/kIvi8/k2ZeQEQRAEwEoEGHnsscfOec6tJsCM733vewDQ09Nzxx13/PM///PRo0enp6dXdIaFKIqyTp+uNiTABIGQC5rYLbzpTW9SV+5x/eEPf3jOfb7xjW+8733vW9WglstXvvIVANDpdPfffz/Hced/wlAodPTo0fM/D0EQq4YEmNgt5HK5bRpR9dhjj/36178GgP7+/meeeeZ3fud3VnESVVXHxsZefvnlX//610ePHu3v71/rYa6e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O3LkCO4piuI999xTFUFNEARBbDS1BfjOO+/U/iqXy2Exh60TBc3o7OxsbGzUbnn55Ze176IoisPhWM6pNkuAdTqd1WrF1z09Pf/yL/9Sw8f+5JNPtrS0aA/3er3f//73l9pfUZSjR4++4x3vwELTBLFjoFKUxM6kr69P+6PZbN6zZ89mDWZRvF7v7bff/txzz42OjmotYJ1Od/DgQe2eY2NjqVRqwwe4AiqVSjabveqqqx588MGBgYEPfvCDi5bWKpfLd9555+/93u9VVeSYm5t7+9vf/sd//MfRaHThURzHXXvttd/73veCweD/+T//54ILLlivj0EQBEEsh9oW8OWXX17129/93d+FrbEGDAsSckKhkCAI+KuF6UbLL2e9KRZwS0vLhz70obX9Ymtz7NixT33qU1deeWVVxQ+C2F5QGhKxM5FluWqLtrbwptPX16cVj4aGhuuuu+4Xv/gFAFx11VVVOx8/fnxDB7c89u/f/0d/9Ec33ngjK6CxYVxyySWXXHLJPffck8vlnn766SeeeOLnP//5mTNnNngYBHGekAATO5OFfQLUc/Uk2EiefPLJcDjMkqMA4C/+4i9QgN/61rdW7fzLX/5yQwd3LkRRfPbZZy+77LLNHghYLJYbbrjh+uuvP3XqFAkwse0gASZ2JjfccEPVli21jCrL8ve+9z1tI8I//MM/vOKKK/r6+tBVzkilUi+99NJGj68mkiR9/vOf//GPf7zM/XO53Eq7IdlsNovFssydP/nJTz7++OMrOj9BbAVIgImdw8UXX9za2ioIwutf//o///M/r/rt7OwsANx7770ej4dt1Ov1//iP/2i32895clVV//7v/x5Pwlg0aGiZ/PM///Mdd9yhbcbwhS984Stf+UrVuuaTTz6pdacfOXKkqteQlr1791ZtsVgsH/3oR2sM49///d+TyeSKRg4ADz744De+8Y2FX3I4HB4dHb3iiiu0G7/0pS/dddddKzr/5z73uY9//OPaLSdOnJiYmHjLW96i1+u123/5y19+/vOfX9HJCWKLQAJM7ByuueaaD3zgA4v+Kp1ODw0NAcBPf/pT7fYvf/nLy1FfAOA47uqrr37LW96yVq7skZGRhx9+WOtwvuKKKxbWXHzssce0P77hDW9YtFfSUthsttr7P/jgg6sQYAD4+Mc/fvPNN+PKejwe/9GPfvT973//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")


@app.route("/favicon.png")
@app.route("/favicon.ico")
@app.route("/apple-touch-icon.png")
@app.route("/apple-touch-icon-precomposed.png")
@app.route("/og.png")
def avatar_image():
    resp = Response(_AVATAR_PNG, mimetype="image/png")
    resp.headers["Cache-Control"] = "public, max-age=604800, immutable"
    return resp


@app.route("/healthz")
def healthz():
    return Response("ok", mimetype="text/plain")


@app.route("/robots.txt")
def robots():
    if PUBLIC_LAUNCH:
        body = (
            "User-agent: *\nAllow: /\n"
            "User-agent: OAI-SearchBot\nAllow: /\n"
            "User-agent: Claude-SearchBot\nAllow: /\n"
            "User-agent: PerplexityBot\nAllow: /\n"
            "User-agent: GPTBot\nDisallow: /\n"
            "User-agent: CCBot\nDisallow: /\n"
            "User-agent: ClaudeBot\nDisallow: /\n"
            "User-agent: Google-Extended\nDisallow: /\n"
            f"Sitemap: {SITE_URL}/sitemap.xml\n"
        )
    else:
        body = "User-agent: *\nDisallow: /\n"
    resp = Response(body, mimetype="text/plain")
    resp.headers["Cache-Control"] = "public, max-age=3600"
    return resp


# 依 12/30 依鎔德雙店版指南，12/31 prod-merged135 另修訂認證頁合併說明。
GUIDE_LASTMOD = "2026-12-30"
CERTIFIED_LASTMOD = "2026-12-31"
GUIDE_LINKS = {
    "/guide/bmw-certified": "BMW 原廠認證中古車",
    "/guide/x3": "X3", "/guide/x5": "X5", "/guide/320i": "320i",
    "/guide/520i": "520i", "/guide/x1": "X1", "/guide/i4": "i4",
    "/guide/loan": "中古車貸款試算",
}


@app.route("/llms.txt")
def llms_txt():
    # 非公開版由 before_request 在預覽密碼驗證前回覆 404。
    guides = "".join(f"- [{label}]({SITE_URL}{path})\n"
                     for path, label in GUIDE_LINKS.items())
    body = f"""# 台北依鎔德｜內湖、中和 BMW 原廠認證中古車｜陳廷睿

> 查詢內湖、中和兩店現車、價格與車輛規格，預約賞車。

- [現車首頁]({SITE_URL}/)
- [網站地圖]({SITE_URL}/sitemap.xml)

## 購車指南
{guides}
## 聯絡陳廷睿
- [LINE @bmw.tim]({_LINE_URL})
- 行動電話 0975-827-922
"""
    return Response(body, mimetype="text/plain")


@app.route("/sitemap.xml")
def sitemap():
    if not PUBLIC_LAUNCH:
        return Response("Not Found", status=404, mimetype="text/plain")
    snap = _get_snapshot()
    lastmod = html.escape(snap.get("fetched_at", "")[:10])
    urls = [("/", lastmod)]
    urls.extend((path, CERTIFIED_LASTMOD if path == "/guide/bmw-certified" else GUIDE_LASTMOD)
                for path in GUIDE_LINKS)
    urls.extend((f"/car/{car_id}", lastmod) for c in snap["cars"]
                if (car_id := _car_id(c)) is not None)
    body = (
        '<?xml version="1.0" encoding="UTF-8"?>'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">'
        + "".join(
            f"<url><loc>{SITE_URL}{u}</loc>"
            + (f"<lastmod>{modified}</lastmod>" if modified else "")
            + "</url>"
            for u, modified in urls)
        + "</urlset>"
    )
    resp = Response(body, mimetype="application/xml")
    resp.headers["Cache-Control"] = "public, max-age=3600"
    return resp


# --- 變體網址 301 導向正式版（Search Console 404 修正）---
# 指南尾斜線、/index.html、把首頁錨點打成路徑的變體，導回正式網址；
# 未知路徑仍維持 404，不全導首頁（避免 soft-404 傷 SEO）。
def _redirect301(path):
    qs = request.query_string.decode("utf-8", "ignore")
    if qs:
        if "#" in path:
            base, frag = path.split("#", 1)
            path = f"{base}?{qs}#{frag}"
        else:
            path = f"{path}?{qs}"
    resp = redirect(path, code=301)
    resp.headers["Cache-Control"] = "public, max-age=86400"
    return resp


@app.route("/index.html")
def redirect_index_html():
    return _redirect301("/")


@app.route("/guide/bmw-certified/")
@app.route("/guide/x3/")
@app.route("/guide/x5/")
@app.route("/guide/320i/")
@app.route("/guide/520i/")
@app.route("/guide/x1/")
@app.route("/guide/i4/")
@app.route("/guide/loan/")
def redirect_guide_trailing_slash():
    return _redirect301(request.path.rstrip("/"))


@app.route("/about")
@app.route("/faq")
@app.route("/loan")
@app.route("/estimate")
@app.route("/preview")
@app.route("/alert")
def redirect_anchor_path():
    return _redirect301(f"/#{request.path.strip('/')}")


@app.errorhandler(404)
def not_found(_e):
    resp = Response("Not Found", status=404, mimetype="text/plain")
    resp.headers["Cache-Control"] = "no-store"
    return resp


if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT", "5000")))
