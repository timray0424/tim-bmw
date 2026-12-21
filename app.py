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
安全防護比照 haopai.tw 公開站：限流、擋惡意/訓練爬蟲、安全標頭、HSTS。
"""
import hmac
import os
import re
import threading
import time
from pathlib import Path

from flask import Flask, Response, jsonify, request

PUBLIC_LAUNCH = os.environ.get("PUBLIC_LAUNCH", "") == "1"
PREVIEW_PASSWORD = os.environ.get("PREVIEW_PASSWORD", "")
SITE_URL = os.environ.get("SITE_URL", "https://tim-bmw.com").rstrip("/")

_INDEX = Path(__file__).with_name("index.html")
_HTML = _INDEX.read_text(encoding="utf-8")
# 預覽模式在 <head> 注入 noindex；正式上線不注入（可被收錄）
if not PUBLIC_LAUNCH and "noindex" not in _HTML:
    _HTML = _HTML.replace(
        "<head>",
        '<head><meta name="robots" content="noindex, nofollow">',
        1,
    )

app = Flask(__name__)
app.config["MAX_CONTENT_LENGTH"] = 1 * 1024 * 1024  # 本站無上傳，擋超大請求

# --- 抗攻擊/防爬（低成本、單 worker 記憶體版；Cloudflare 為第一層）---
_BAD_BOTS = re.compile(
    r"scrapy|python-requests|ahrefsbot|semrushbot|mj12bot|dotbot|"
    r"petalbot|bytespider|gptbot|ccbot|claudebot|anthropic-ai|"
    r"google-extended|meta-externalagent|dataforseo|blexbot",
    re.I,
)
_rate = {}  # ip -> [timestamps]
_rate_lock = threading.Lock()


def _client_ip():
    return (
        request.headers.get("CF-Connecting-IP")
        or request.headers.get("X-Forwarded-For", request.remote_addr or "?")
        .split(",")[0]
        .strip()
    )


@app.before_request
def _guard():
    path = request.path
    if path == "/healthz":
        return None
    # 預覽密碼（有設定才啟用）：帳號任意、只比對密碼，常數時間比對
    if PREVIEW_PASSWORD:
        auth = request.authorization
        if not auth or not hmac.compare_digest(auth.password or "", PREVIEW_PASSWORD):
            resp = Response("Preview only", status=401, mimetype="text/plain")
            resp.headers["WWW-Authenticate"] = 'Basic realm="preview"'
            resp.headers["X-Robots-Tag"] = "noindex, nofollow"
            return resp
    ua = request.headers.get("User-Agent", "")
    if _BAD_BOTS.search(ua):
        return jsonify({"error": "forbidden"}), 403
    # 限流：一般頁面 300/分（正常使用者遠低於此）
    now = time.time()
    ip = _client_ip()
    with _rate_lock:
        hits = [t for t in _rate.get(ip, []) if now - t < 60]
        if len(hits) >= 300:
            resp = jsonify({"error": "rate limited"})
            resp.status_code = 429
            resp.headers["Retry-After"] = "60"
            return resp
        hits.append(now)
        _rate[ip] = hits
        if len(_rate) > 20000:  # 防記憶體膨脹：清掉過期 IP
            for k in [k for k, v in _rate.items() if not v or now - v[-1] > 60]:
                del _rate[k]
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


@app.route("/")
def index():
    resp = Response(_HTML, mimetype="text/html")
    # 頁面含車源價格，短快取讓 Cloudflare 擋流量、更新也不會太舊
    resp.headers["Cache-Control"] = (
        "public, max-age=300" if PUBLIC_LAUNCH else "private, no-store"
    )
    return resp


@app.route("/healthz")
def healthz():
    return Response("ok", mimetype="text/plain")


@app.route("/robots.txt")
def robots():
    if PUBLIC_LAUNCH:
        body = (
            "User-agent: *\nAllow: /\n"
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


@app.route("/sitemap.xml")
def sitemap():
    if not PUBLIC_LAUNCH:
        return Response("Not Found", status=404, mimetype="text/plain")
    body = (
        '<?xml version="1.0" encoding="UTF-8"?>'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">'
        f"<url><loc>{SITE_URL}/</loc></url></urlset>"
    )
    resp = Response(body, mimetype="application/xml")
    resp.headers["Cache-Control"] = "public, max-age=3600"
    return resp


@app.errorhandler(404)
def not_found(_e):
    resp = Response("Not Found", status=404, mimetype="text/plain")
    resp.headers["Cache-Control"] = "no-store"
    return resp


if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT", "5000")))
