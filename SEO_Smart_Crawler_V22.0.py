import io
import json
import re
import ipaddress
import socket
import threading
import smtplib
import sqlite3
import os
import time
import unicodedata
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
from email.message import EmailMessage
from html import unescape
from urllib.parse import (
    parse_qs,
    urlencode,
    urljoin,
    urldefrag,
    urlparse,
    urlunparse,
    unquote,
)
import pandas as pd
import requests
from bs4 import BeautifulSoup, Comment
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
import streamlit as st

try:
    import dns.resolver as _dns_resolver
except Exception:
    _dns_resolver = None

# =========================================================
# 1. PAGE & VERSION CONFIGURATION
# =========================================================
VERSION = "23.1"
st.set_page_config(
    page_title=f"SEO Smart Crawler V{VERSION}",
    page_icon="🚀",
    layout="wide",
    initial_sidebar_state="expanded",
)

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
SMTP_CONFIG_FILE = os.path.join(BASE_DIR, "smtp_config.json")
HISTORY_DB = os.path.join(BASE_DIR, "seo_smart_crawler_history.sqlite3")

def load_smtp_config() -> dict:
    default_cfg = {
        "smtp_host": "smtp.gmail.com",
        "smtp_port": 587,
        "smtp_user": "",
        "smtp_password": "",
    }
    try:
        if os.path.exists(SMTP_CONFIG_FILE):
            with open(SMTP_CONFIG_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
                default_cfg.update(data)
    except Exception:
        pass
    return default_cfg

def save_smtp_config(cfg: dict):
    with open(SMTP_CONFIG_FILE, "w", encoding="utf-8") as f:
        json.dump(cfg, f, indent=2)

BLACKLIST_FILE = os.path.join(BASE_DIR, "domain_blacklist.json")

def load_domain_blacklist() -> list:
    try:
        if os.path.exists(BLACKLIST_FILE):
            with open(BLACKLIST_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            return sorted({str(d).strip().lower() for d in data.get("domains", []) if str(d).strip()})
    except Exception:
        pass
    return []

def save_domain_blacklist(domains) -> None:
    try:
        with open(BLACKLIST_FILE, "w", encoding="utf-8") as f:
            json.dump({"domains": sorted(set(domains))}, f, indent=2)
    except Exception:
        pass

# =========================================================
# 2. CONSTANTS & REGEX RULES
# =========================================================
DEFAULT_DELAY = 0.5
DEFAULT_TIMEOUT = 20

SOCIAL_DOMAINS = {
    "instagram.com", "facebook.com", "twitter.com", "x.com", "linkedin.com",
    "youtube.com", "youtu.be", "pinterest.com", "tiktok.com", "reddit.com",
    "t.me", "telegram.me", "whatsapp.com", "threads.net", "tumblr.com",
}
SKIP_SEGMENTS = {
    "contact", "contact-us", "about", "about-us", "privacy", "privacy-policy",
    "terms", "login", "register", "cart", "checkout", "tag", "tags", "author",
    "authors", "wp-admin", "wp-login", "wp-content", "wp-json", "feed", "search",
    "account", "my-account", "cookie-policy", "category", "categories", "topic",
    "topics", "page", "pages", "product-category", "product-tag", "comments",
}
ASSET_EXTENSIONS = (
    ".jpg", ".jpeg", ".png", ".gif", ".webp", ".svg", ".pdf", ".zip", ".mp4",
    ".mp3", ".doc", ".docx", ".xls", ".xlsx", ".css", ".js", ".woff", ".woff2",
)
TRACKING_PARAMS = {
    "utm_source", "utm_medium", "utm_campaign", "utm_term", "utm_content",
    "gclid", "fbclid", "mc_cid", "mc_eid",
}
MULTI_LEVEL_TLDS = {
    "co.uk", "org.uk", "ac.uk", "gov.uk", "co.in", "net.in", "org.in", "gov.in",
    "com.pk", "net.pk", "org.pk", "edu.pk", "gov.pk", "com.au", "net.au",
    "org.au", "co.nz", "com.br", "com.cn", "co.jp", "co.kr", "com.sg", "com.my",
    "com.tr", "com.sa", "co.za", "com.mx", "com.ar", "com.ng", "com.bd", "com.ph",
    "com.vn", "com.eg", "com.ua",
}
CHALLENGE_MARKERS = (
    "just a moment", "checking your browser before accessing", "verify you are human",
    "cf-browser-verification", "attention required! | cloudflare",
    "enable javascript and cookies to continue", "ddos-guard", "sucuri website firewall",
)
SHARE_URL_PATTERNS = (
    "sharer.php", "/share", "intent/tweet", "sharearticle", "api.whatsapp.com/send",
    "t.me/share", "pinterest.com/pin/create",
)
SHARE_TEXT_MARKERS = (
    "share this", "share post", "share article", "share on", "tweet", "pin it", "like & share",
)
EMAIL_REGEX = re.compile(
    r"[A-Za-z0-9.!#$%&'*+/=?^_`{|}~-]+@"
    r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?"
    r"(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?)+",
    re.IGNORECASE,
)
EMAIL_FORMAT_REGEX = re.compile(
    r"^[A-Za-z0-9.!#$%&'*+/=?^_`{|}~-]+@"
    r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?"
    r"(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?)+$"
)
FREE_MAIL_DOMAINS = {
    "gmail.com", "googlemail.com", "yahoo.com", "hotmail.com", "outlook.com", "live.com",
    "icloud.com", "aol.com", "proton.me", "protonmail.com", "yandex.com", "mail.com", "gmx.com",
    "zoho.com", "msn.com", "rediffmail.com", "ymail.com",
}
STOP_WORDS = {
    "a", "an", "and", "are", "as", "at", "be", "by", "for", "from", "has", "have",
    "he", "her", "his", "if", "in", "into", "is", "it", "its", "of", "on", "or",
    "our", "out", "so", "that", "the", "their", "them", "then", "there", "these",
    "they", "this", "to", "up", "was", "we", "were", "what", "when", "where",
    "which", "who", "will", "with", "you", "your", "can", "all", "more", "most",
    "other", "some", "such", "than", "too", "very", "just", "also", "about",
}
VENDOR_GUEST_POST_PHRASES = (
    "write for us", "write-for-us", "guest post", "guest-post", "guest posting",
    "submit a guest post", "submit guest post", "submit an article", "submit article",
    "sponsored post", "sponsored article", "paid post", "link insertion",
    "buy backlinks", "contributor guidelines", "become a contributor",
    "accepting guest posts", "advertise with us", "editorial guidelines",
)
MULTI_NICHE_CLUSTERS = {
    "crypto": ("crypto", "cryptocurrency", "bitcoin", "blockchain", "forex", "trading"),
    "tech_coding": ("coding", "programming", "software", "cloud computing", "cybersecurity", "ai", "technology"),
    "fashion_beauty": ("fashion", "beauty", "skincare", "makeup", "style", "lifestyle"),
    "health_fitness": ("health", "fitness", "wellness", "medical", "nutrition", "cbd"),
    "casino_gaming": ("casino", "gambling", "betting", "poker", "slots", "gaming", "esports"),
    "finance_biz": ("finance", "business", "real estate", "marketing", "seo", "insurance"),
}
UNLIMITED = 10 ** 9
TIER_LIMITS = {
    "Unlimited": {"max_pages": UNLIMITED, "max_articles": UNLIMITED, "max_bulk_urls": UNLIMITED},
}

# =========================================================
# 3. THEME & PROFESSIONAL SAAS STYLING (HIGH CONTRAST)
# =========================================================
def _download_btn_css(idx, c1, c2, h1, h2, border_rgb, glow_rgb):
    return f"""
        div[data-testid="stHorizontalBlock"] > div:nth-child({idx}) div.stDownloadButton > button {{
            background: linear-gradient(135deg, {c1} 0%, {c2} 100%) !important;
            border: 1px solid rgba({border_rgb}, 0.55) !important;
            border-radius: 9px !important;
            color: #ffffff !important;
            -webkit-text-fill-color: #ffffff !important;
            font-weight: 600 !important;
            box-shadow: 0 4px 15px rgba({glow_rgb}, 0.32) !important;
            transition: all 0.16s ease !important;
        }}
        div[data-testid="stHorizontalBlock"] > div:nth-child({idx}) div.stDownloadButton > button:hover {{
            background: linear-gradient(135deg, {h1} 0%, {h2} 100%) !important;
            box-shadow: 0 6px 20px rgba({glow_rgb}, 0.5) !important;
            transform: translateY(-1px) !important;
        }}
    """

def apply_theme(theme_mode: str):
    is_light = theme_mode == "Light"
    if is_light:
        bg_main = "#eef3f9"
        bg_sidebar = "#f8fafc"
        bg_card = "rgba(255, 255, 255, 0.94)"
        border_col = "#cbd5e1"
        border_glow = "rgba(37, 99, 235, 0.28)"
        text_primary = "#0f172a"
        text_secondary = "#475569"
        pill_bg = "rgba(37, 99, 235, 0.12)"
        pill_text = "#1d4ed8"
        input_bg = "#ffffff"
        sec_btn_bg = "linear-gradient(135deg, #ffffff 0%, #f1f5f9 100%)"
        sec_btn_text = "#1e293b"
        sec_btn_border = "#cbd5e1"
        placeholder_col = "#64748b"
    else:
        bg_main = "radial-gradient(circle at 18% 12%, #0e2242 0%, #07101f 48%, #050b14 100%)"
        bg_sidebar = "linear-gradient(180deg, #091324 0%, #060d19 100%)"
        bg_card = "linear-gradient(180deg, rgba(13, 25, 46, 0.92) 0%, rgba(9, 18, 34, 0.96) 100%)"
        border_col = "#1f3a60"
        border_glow = "rgba(56, 189, 248, 0.34)"
        text_primary = "#f8fafc"
        text_secondary = "#cbd5e1"
        pill_bg = "rgba(37, 99, 235, 0.24)"
        pill_text = "#7dd3fc"
        input_bg = "#0a1629"
        sec_btn_bg = "linear-gradient(135deg, rgba(23, 42, 74, 0.88) 0%, rgba(15, 29, 54, 0.94) 100%)"
        sec_btn_text = "#f1f5f9"
        sec_btn_border = "rgba(56, 189, 248, 0.38)"
        placeholder_col = "#94a3b8"

    download_css = (
        _download_btn_css(1, "#059669", "#10b981", "#047857", "#059669", "110, 231, 183", "16, 185, 129")
        + _download_btn_css(2, "#4f46e5", "#7c3aed", "#4338ca", "#6d28d9", "196, 181, 253", "124, 58, 237")
        + _download_btn_css(3, "#0284c7", "#06b6d4", "#0369a1", "#0891b2", "103, 232, 249", "6, 182, 212")
    )

    st.markdown(
        f"""
        <style>
        .stApp, .stAppViewContainer, [data-testid="stAppViewContainer"],
        [data-testid="stMain"], [data-testid="stHeader"] {{
            background: {bg_main} !important;
            color: {text_primary} !important;
            font-family: 'Inter', -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif !important;
        }}
        [data-testid="stHeader"] {{ border-bottom: 1px solid {border_col} !important; }}
        [data-testid="stSidebar"], [data-testid="stSidebar"] > div {{
            background: {bg_sidebar} !important;
            border-right: 1px solid {border_col} !important;
            color: {text_primary} !important;
        }}
        [data-testid="stSidebar"] > div:first-child {{ padding-top: 1.15rem !important; }}
        .block-container {{ max-width: 1480px; padding-top: 1.4rem; padding-bottom: 2.5rem; }}
        label, .stWidgetLabel, [data-testid="stWidgetLabel"] p, [data-testid="stWidgetLabel"] span,
        [data-testid="stCaptionContainer"], [data-testid="stCaptionContainer"] p,
        .stRadio label span, .stCheckbox label span, .stToggle label span,
        .stMarkdown p, .stMarkdown li, .stMarkdown h1, .stMarkdown h2, .stMarkdown h3, .stMarkdown h4 {{
            color: {text_primary} !important;
        }}
        [data-testid="stCaptionContainer"], [data-testid="stCaptionContainer"] p, .page-sub-desc {{
            color: {text_secondary} !important;
        }}
        .brand-box {{ display: flex; align-items: center; gap: 10px; margin-bottom: 8px; }}
        .brand-title {{ font-size: 18px; font-weight: 700; color: {text_primary} !important; letter-spacing: -0.2px; line-height: 1.25; }}
        .ver-badge {{
            background: linear-gradient(90deg, #2563eb, #06b6d4); color: #ffffff !important;
            font-size: 11px; font-weight: 700; padding: 2px 7px; border-radius: 6px;
            margin-left: 4px; vertical-align: middle;
        }}
        .plan-pill {{
            display: inline-block; background: {pill_bg}; color: {pill_text} !important;
            border: 1px solid rgba(59, 130, 246, 0.42); font-size: 11.5px; font-weight: 600;
            padding: 3px 10px; border-radius: 999px; margin-bottom: 14px;
        }}
        .page-header-wrap {{ margin-bottom: 18px; }}
        .page-main-title {{ font-size: 27px; font-weight: 700; color: {text_primary} !important; letter-spacing: -0.3px; margin: 0 0 4px 0; }}
        [data-testid="stVerticalBlockBorderWrapper"] {{
            background: {bg_card} !important; border: 1px solid {border_col} !important;
            border-radius: 14px !important; padding: 18px 20px !important;
            box-shadow: 0 10px 28px rgba(0, 0, 0, 0.24), inset 0 1px 0 rgba(255, 255, 255, 0.04) !important;
        }}
        div[data-testid="stMetric"] {{
            background: {bg_card} !important; border: 1px solid {border_col} !important;
            box-shadow: 0 0 18px {border_glow}, inset 0 1px 0 rgba(255, 255, 255, 0.05) !important;
            padding: 16px 18px !important; border-radius: 12px !important;
            transition: transform 0.16s ease, border-color 0.16s ease, box-shadow 0.16s ease;
        }}
        div[data-testid="stMetric"]:hover {{
            transform: translateY(-2px); border-color: #3b82f6 !important;
            box-shadow: 0 0 24px rgba(59, 130, 246, 0.42) !important;
        }}
        div[data-testid="stMetric"] [data-testid="stMetricLabel"] {{ color: {text_secondary} !important; font-size: 12.5px; font-weight: 500; }}
        div[data-testid="stMetric"] [data-testid="stMetricValue"] {{ color: {text_primary} !important; font-size: 28px; font-weight: 700; }}
        div[data-baseweb="input"] > div, div[data-baseweb="select"] > div,
        [data-testid="stNumberInput"] > div, [data-testid="stNumberInput"] input,
        [data-testid="stTextInput"] input, textarea {{
            background-color: {input_bg} !important; border-color: {border_col} !important;
            border-radius: 9px !important; color: {text_primary} !important;
            -webkit-text-fill-color: {text_primary} !important; align-items: center !important;
        }}
        [data-testid="stNumberInput"] {{ width: 100% !important; }}
        [data-testid="stNumberInput"] input {{ min-height: 38px !important; padding-top: 6px !important; padding-bottom: 6px !important; }}
        [data-testid="stNumberInput"] button {{
            background-color: {input_bg} !important; color: {text_primary} !important;
            border-color: {border_col} !important; min-height: 38px !important;
        }}
        [data-baseweb="select"] span, [data-baseweb="select"] div {{ color: {text_primary} !important; }}
        [data-baseweb="popover"] ul, [data-baseweb="popover"] li {{ background-color: {input_bg} !important; color: {text_primary} !important; }}
        input::placeholder, textarea::placeholder {{
            color: {placeholder_col} !important; -webkit-text-fill-color: {placeholder_col} !important; opacity: 1 !important;
        }}
        div[data-baseweb="input"] > div:focus-within, textarea:focus {{
            border-color: #3b82f6 !important; box-shadow: 0 0 0 2px rgba(59, 130, 246, 0.25) !important;
        }}
        [data-testid="stProgressBar"] > div > div > div {{ background: linear-gradient(90deg, #2563eb 0%, #06b6d4 100%) !important; }}
        [data-testid="stSlider"] [data-testid="stTickBarMin"], [data-testid="stSlider"] [data-testid="stTickBarMax"],
        [data-testid="stSlider"] div[data-testid="stThumbValue"] {{ color: {text_primary} !important; }}
        div.stButton > button[kind="primary"] {{
            background: linear-gradient(95deg, #2563eb 0%, #0ea5e9 52%, #4f46e5 100%) !important;
            border: 1px solid rgba(125, 211, 252, 0.55) !important; border-radius: 10px !important;
            color: #ffffff !important; -webkit-text-fill-color: #ffffff !important;
            font-weight: 600 !important; letter-spacing: 0.01em; padding: 0.64rem 1.25rem !important;
            box-shadow: 0 5px 20px rgba(14, 165, 233, 0.36) !important; transition: all 0.18s ease;
        }}
        div.stButton > button[kind="primary"]:hover {{
            background: linear-gradient(95deg, #1d4ed8 0%, #0284c7 52%, #4338ca 100%) !important;
            box-shadow: 0 7px 26px rgba(56, 189, 248, 0.58) !important; transform: translateY(-1px);
        }}
        [data-testid="stMain"] div.stButton > button, .main div.stButton > button {{
            background: linear-gradient(135deg, #334b70 0%, #263d60 100%) !important;
            border: 1px solid #58769f !important; border-radius: 9px !important;
            color: #eaf2ff !important; -webkit-text-fill-color: #eaf2ff !important;
            font-weight: 600 !important; box-shadow: 0 3px 12px rgba(37, 99, 235, 0.20) !important;
            transition: all 0.16s ease;
        }}
        [data-testid="stMain"] div.stButton > button:hover, .main div.stButton > button:hover {{
            background: linear-gradient(95deg, #2563eb 0%, #0891b2 100%) !important;
            border-color: #7dd3fc !important; color: #ffffff !important;
            -webkit-text-fill-color: #ffffff !important; transform: translateY(-1px);
            box-shadow: 0 5px 16px rgba(56, 189, 248, 0.35) !important;
        }}
        .main div.stButton > button[kind="secondary"] {{
            background: {sec_btn_bg} !important; border: 1px solid {sec_btn_border} !important;
            border-radius: 9px !important; color: {sec_btn_text} !important;
            -webkit-text-fill-color: {sec_btn_text} !important; font-weight: 600 !important;
            box-shadow: 0 3px 12px rgba(2, 132, 199, 0.14) !important; transition: all 0.16s ease;
        }}
        .main div.stButton > button[kind="secondary"]:hover {{
            background: linear-gradient(95deg, rgba(14, 165, 233, 0.22), rgba(99, 102, 241, 0.24)) !important;
            border-color: #38bdf8 !important; transform: translateY(-1px);
            box-shadow: 0 5px 16px rgba(56, 189, 248, 0.28) !important;
        }}
        {download_css}
        .export-box-extracted {{
            border-left: 4px solid #10b981;
            background: rgba(16, 185, 129, 0.07);
            padding: 12px 16px;
            border-radius: 10px;
            margin-top: 10px;
            margin-bottom: 14px;
        }}
        .export-box-verified {{
            border-left: 4px solid #8b5cf6;
            background: rgba(139, 92, 246, 0.08);
            padding: 12px 16px;
            border-radius: 10px;
            margin-top: 10px;
            margin-bottom: 14px;
        }}
        .export-box-outreach {{
            border-left: 4px solid #f59e0b;
            background: rgba(245, 158, 11, 0.08);
            padding: 12px 16px;
            border-radius: 10px;
            margin-top: 10px;
            margin-bottom: 14px;
        }}
        [data-testid="stSidebar"] div.stButton > button {{
            text-align: left !important; justify-content: flex-start !important;
            border-radius: 9px !important; padding: 0.54rem 0.82rem !important;
            font-size: 13.5px !important; font-weight: 500 !important;
            border: 1px solid transparent !important; transition: all 0.15s ease;
        }}
        [data-testid="stSidebar"] div.stButton > button[kind="secondary"] {{
            background: rgba(30, 58, 138, 0.18) !important; color: {text_secondary} !important;
            -webkit-text-fill-color: {text_secondary} !important; border-color: rgba(59, 130, 246, 0.20) !important;
        }}
        [data-testid="stSidebar"] div.stButton > button[kind="secondary"]:hover {{
            background: linear-gradient(90deg, rgba(37, 99, 235, 0.25), rgba(6, 182, 212, 0.18)) !important;
            color: {text_primary} !important; -webkit-text-fill-color: {text_primary} !important;
            border-color: rgba(56, 189, 248, 0.42) !important; transform: translateX(2px);
        }}
        [data-testid="stSidebar"] div.stButton > button[kind="primary"] {{
            background: linear-gradient(90deg, #2563eb 0%, #0891b2 100%) !important;
            color: #ffffff !important; -webkit-text-fill-color: #ffffff !important;
            border: 1px solid rgba(125, 211, 252, 0.65) !important;
            box-shadow: 0 4px 16px rgba(37, 99, 235, 0.38) !important;
        }}
        .sidebar-section-label {{
            font-size: 11px; font-weight: 700; letter-spacing: 0.07em; text-transform: uppercase;
            color: {text_secondary} !important; margin-bottom: 8px;
        }}
        </style>
        """,
        unsafe_allow_html=True,
    )

def apply_pro_theme_extras(is_light: bool):
    accent = "#2563eb" if is_light else "#38bdf8"
    st.markdown(
        f"""
        <link rel="preconnect" href="https://fonts.googleapis.com">
        <link href="https://fonts.googleapis.com/css2?family=Plus+Jakarta+Sans:wght@400;500;600;700;800&family=JetBrains+Mono:wght@400;600&display=swap" rel="stylesheet">
        <style>
        html, body, .stApp, .stMarkdown, button, input, textarea, select {{
            font-family: 'Plus Jakarta Sans', 'Segoe UI', sans-serif !important;
        }}
        code, pre, .stCode {{ font-family: 'JetBrains Mono', monospace !important; }}
        .hero-card {{
            position: relative; overflow: hidden; border-radius: 18px; padding: 22px 26px; margin-bottom: 22px;
            background: linear-gradient(120deg, rgba(37,99,235,0.18) 0%, rgba(6,182,212,0.12) 45%, rgba(16,185,129,0.10) 100%);
            border: 1px solid rgba(56,189,248,0.30);
            box-shadow: 0 20px 50px -20px rgba(14,165,233,0.45);
        }}
        .hero-card::after {{
            content: ""; position: absolute; right: -80px; top: -80px; width: 260px; height: 260px; border-radius: 50%;
            background: radial-gradient(circle, rgba(56,189,248,0.35), transparent 70%); filter: blur(10px);
        }}
        .hero-title {{ font-size: 24px; font-weight: 800; letter-spacing: -0.5px; margin: 4px 0; }}
        .hero-sub {{ opacity: .8; font-size: 13.5px; }}
        .hero-chips {{ display:flex; gap:8px; flex-wrap:wrap; margin-top:12px; }}
        .hero-chip {{ font-size: 11.5px; font-weight: 600; padding: 4px 10px; border-radius: 999px;
            border: 1px solid rgba(56,189,248,0.35); background: rgba(56,189,248,0.10); color: {accent} !important; }}
        .eyebrow {{ font-size: 11px; font-weight: 700; letter-spacing: .16em; color: {accent} !important; margin-bottom: 2px; }}
        .empty-state {{ text-align:center; padding: 48px 20px; border: 1px dashed rgba(56,189,248,0.35); border-radius: 16px; }}
        [data-testid="stTabs"] button[role="tab"] {{ font-weight: 600 !important; }}
        [data-testid="stTabs"] button[aria-selected="true"] {{ color: {accent} !important; }}
        [data-testid="stDataFrame"] {{ border-radius: 12px; overflow: hidden; border: 1px solid rgba(56,189,248,0.22); }}
        div[data-testid="stMetric"] [data-testid="stMetricValue"] {{
            background: linear-gradient(90deg, {accent}, #10b981); -webkit-background-clip: text; -webkit-text-fill-color: transparent !important;
        }}
        </style>
        """,
        unsafe_allow_html=True,
    )

def render_hero(version: str, plan_name: str):
    apply_pro_theme_extras(st.session_state.get("theme_mode") == "Light")
    st.markdown(
        f"""
        <div class="hero-card">
            <div class="eyebrow">SEO SMART CRAWLER • V{version}</div>
            <div class="hero-title">Agency SEO, Backlink, Toxicity &amp; Outreach Suite</div>
            <div class="hero-sub">Backlinks dhoondo, DA/PA &amp; Spam Score audit karo, competitors ka gap check karo aur deep email extraction karo.</div>
            <div class="hero-chips">
                <span class="hero-chip">∞ Unlimited</span><span class="hero-chip">🛡️ DA / PA &amp; Spam Audit</span>
                <span class="hero-chip">🐢 Slow &amp; Deep Email Scan</span><span class="hero-chip">📧 Same Domain • Gmail • Other Domain</span>
            </div>
        </div>
        """,
        unsafe_allow_html=True,
    )

# =========================================================
# 4. HTTP SESSION & RETRIES
# =========================================================
def create_session() -> requests.Session:
    session = requests.Session()
    session.headers.update(
        {
            "User-Agent": (
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                "AppleWebKit/537.36 (KHTML, like Gecko) "
                "Chrome/124.0.0.0 Safari/537.36"
            ),
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "en-US,en;q=0.9",
        }
    )
    retry = Retry(
        total=2,
        connect=2,
        read=2,
        backoff_factor=0.6,
        status_forcelist=[500, 502, 503, 504],
        allowed_methods=frozenset(["GET", "HEAD"]),
        respect_retry_after_header=True,
        raise_on_status=False,
    )
    adapter = HTTPAdapter(max_retries=retry, pool_connections=32, pool_maxsize=32)
    session.mount("http://", adapter)
    session.mount("https://", adapter)
    return session

SESSION = create_session()

# =========================================================
# 5. URL & ROOT DOMAIN UTILITIES
# =========================================================
def normalize_url(url):
    if not url:
        return None
    try:
        cleaned = urldefrag(str(url).strip())[0]
        parsed = urlparse(cleaned)
        if parsed.scheme.lower() not in ("http", "https"):
            return None
        if not parsed.netloc:
            return None
        host = parsed.netloc.lower()
        path = re.sub(r"/{2,}", "/", parsed.path or "/")
        query_items = []
        for key, values in parse_qs(parsed.query, keep_blank_values=True).items():
            if key.lower() not in TRACKING_PARAMS:
                for value in values:
                    query_items.append((key, value))
        return urlunparse(
            (parsed.scheme.lower(), host, path.rstrip("/") or "/", "", urlencode(query_items), "")
        )
    except Exception:
        return None

def ensure_url(url):
    raw = str(url or "").strip()
    if not raw:
        return None
    if not re.match(r"^https?://", raw, re.IGNORECASE):
        raw = "https://" + raw
    return normalize_url(raw)

def get_host(url) -> str:
    if not url:
        return ""
    target = str(url).strip()
    if "://" not in target:
        target = "https://" + target
    try:
        hostname = urlparse(target).hostname or ""
    except Exception:
        hostname = ""
    return hostname.lower().removeprefix("www.")

def get_root_domain(url_or_host) -> str:
    host = get_host(url_or_host)
    if not host:
        return ""
    if re.fullmatch(r"\d{1,3}(?:\.\d{1,3}){3}", host):
        return host
    parts = [p for p in host.split(".") if p]
    if len(parts) <= 2:
        return host
    last_two = ".".join(parts[-2:])
    if last_two in MULTI_LEVEL_TLDS and len(parts) >= 3:
        return ".".join(parts[-3:])
    return last_two

def same_domain(url, base_url) -> bool:
    host = get_host(url)
    base = get_host(base_url)
    return bool(host and base and (host == base or host.endswith("." + base)))

def is_asset(url) -> bool:
    try:
        return urlparse(str(url)).path.lower().endswith(ASSET_EXTENSIONS)
    except Exception:
        return False

def clean_text(value) -> str:
    return " ".join(str(value or "").split())

# =========================================================
# 6. REQUEST HANDLER & BROWSER FALLBACK
# =========================================================
def _looks_like_challenge(html_or_text: str) -> bool:
    sample = (html_or_text or "")[:12000].lower()
    return any(marker in sample for marker in CHALLENGE_MARKERS)

def fetch_response(url, delay=DEFAULT_DELAY, timeout=DEFAULT_TIMEOUT):
    if delay > 0:
        time.sleep(float(delay))
    try:
        response = SESSION.get(url, timeout=timeout, allow_redirects=True)
        if response.status_code in (403, 429):
            time.sleep(3.0)
            retry_resp = SESSION.get(url, timeout=timeout, allow_redirects=True)
            if retry_resp.status_code < 400:
                response = retry_resp
            else:
                return None, f"HTTP {response.status_code} (Challenge/Rate-limit)"
        if response.status_code >= 400:
            return None, f"HTTP {response.status_code}"
        content_type = response.headers.get("Content-Type", "").lower()
        if content_type and not any(t in content_type for t in ("html", "xml", "text", "json")):
            return None, "Unsupported content type"
        if "html" in content_type and _looks_like_challenge(response.text):
            return None, "Bot/Cloudflare challenge page detected"
        return response, None
    except requests.RequestException as exc:
        return None, str(exc)[:250]

def fetch_soup(url, delay=DEFAULT_DELAY, timeout=DEFAULT_TIMEOUT):
    response, error = fetch_response(url, delay=delay, timeout=timeout)
    if not response:
        return None, None, error
    return BeautifulSoup(response.content, "html.parser"), response, None

def browser_fetch_soup(url, timeout_ms=30000):
    try:
        from playwright.sync_api import sync_playwright
        with sync_playwright() as p:
            launch_options = {"headless": True}
            # Honour the same optional proxy for the Playwright fallback too.
            active_proxy = (SESSION.proxies or {}).get("https") or (SESSION.proxies or {}).get("http")
            if active_proxy:
                proxy_parts = urlparse(active_proxy)
                proxy_server = f"{proxy_parts.scheme}://{proxy_parts.hostname}:{proxy_parts.port}"
                proxy_config = {"server": proxy_server}
                if proxy_parts.username:
                    proxy_config["username"] = unquote(proxy_parts.username)
                if proxy_parts.password:
                    proxy_config["password"] = unquote(proxy_parts.password)
                launch_options["proxy"] = proxy_config
            browser = p.chromium.launch(**launch_options)
            page = browser.new_page()
            page.goto(url, wait_until="domcontentloaded", timeout=timeout_ms)
            page.wait_for_timeout(1500)
            html = page.content()
            if _looks_like_challenge(html):
                for _ in range(5):
                    page.wait_for_timeout(2000)
                    html = page.content()
                    if not _looks_like_challenge(html):
                        break
            try:
                page.evaluate("window.scrollTo(0, document.body.scrollHeight * 0.6)")
                page.wait_for_timeout(800)
                html = page.content()
            except Exception:
                pass
            browser.close()
        if _looks_like_challenge(html):
            return None
        return BeautifulSoup(html, "html.parser")
    except Exception:
        return None

def smart_fetch_soup(url, delay, use_browser, timeout=DEFAULT_TIMEOUT):
    soup, response, error = fetch_soup(url, delay=delay, timeout=timeout)
    if not soup and use_browser:
        browser_soup = browser_fetch_soup(url)
        if browser_soup:
            return browser_soup, response, None
        if error and "challenge" in error.lower():
            return None, response, f"{error} (Browser fallback could not pass challenge)"
    return soup, response, error

# =========================================================
# 7. "CHROME" DETECTION (menu / header / sidebar / footer / related / share)
# =========================================================
_SAFE_PREFIXES = (
    "has-", "with-", "no-", "without-", "elementor-", "et_pb", "page-template",
    "layout-", "is-", "type-", "format-", "status-", "category-", "tag-",
    "wp-singular", "single-", "archive", "woocommerce", "theme-",
)
CHROME_TOKEN_RE = re.compile(
    r"sidebar|side-bar|widget|menu|navbar|navigation|(?:^|[-_])nav(?:$|[-_])|footer|masthead|"
    r"site-header|page-header|breadcrumb|related|popular|trending|recent-post|recommended|"
    r"newsletter|subscribe|share|sharing|social|comment|respond|pagination|pager|cookie|"
    r"advert|promo|tagcloud|topbar|top-bar|offcanvas|latest-posts|wp-block-latest|yarpp|"
    r"author-box|author-bio|about-author|post-navigation|post-nav|nav-previous|nav-next|"
    r"entry-meta|entry-footer|post-meta|post-tags|tags-links|cat-links|byline|sharedaddy|"
    r"addtoany|a2a_|heateor|essb|swp_|disqus|wpd-|jp-relatedposts|td-post-sharing|"
    r"td-post-next-prev|modal|popup|sticky-bar|ad-slot|adsbygoogle"
)
ELEMENTOR_CHROME_RE = re.compile(
    r"elementor-location-(?:header|footer)|elementor-widget-(?:nav-menu|sidebar|wp-widget|"
    r"breadcrumbs|share-buttons|post-navigation|search-form|social-icons|author-box|post-comments)"
)
RELAXED_CHROME_RE = re.compile(
    r"sidebar|widget-area|widget|secondary|menu|main-menu|site-footer|site-header|footer|masthead"
)

def _node_tokens(node):
    try:
        classes = node.get("class") or []
        if isinstance(classes, str):
            classes = classes.split()
        node_id = node.get("id") or ""
    except Exception:
        return []
    tokens = [str(c).lower() for c in classes]
    if node_id:
        tokens.append(str(node_id).lower())
    return tokens

def _chrome_tokens(node, strict=True) -> bool:
    for token in _node_tokens(node):
        if strict:
            if ELEMENTOR_CHROME_RE.search(token):
                return True
            if token.startswith(_SAFE_PREFIXES):
                continue
            if CHROME_TOKEN_RE.search(token):
                return True
        else:
            if token.startswith(_SAFE_PREFIXES):
                continue
            if RELAXED_CHROME_RE.fullmatch(token):
                return True
    return False

def in_chrome(tag, strict=True) -> bool:
    try:
        in_article = tag.find_parent("article") is not None
        for parent in tag.parents:
            name = (getattr(parent, "name", None) or "").lower()
            if name in ("[document]", "html", "body"):
                break
            if name in ("nav", "aside", "footer"):
                return True
            if name == "header" and not in_article:
                return True
            if _chrome_tokens(parent, strict):
                return True
    except Exception:
        return False
    return False

# =========================================================
# 8. PAGINATION DETECTION
# =========================================================
PAGE_PATH_RE = re.compile(r"^(.*?)/(page|pages)/(\d+)/?$", re.IGNORECASE)
PAGE_QUERY_KEYS = ("paged", "page", "pg", "pagenum", "page_num", "pageno", "pagenumber")

def _page_key(netloc, path, query_items):
    return (
        netloc.lower().removeprefix("www.")
        + path.rstrip("/")
        + "?"
        + urlencode(sorted(query_items))
    )

def _split_page_url(url):
    p = urlparse(url)
    q = parse_qs(p.query, keep_blank_values=True)
    items = [(k, v) for k, vals in q.items() for v in vals]
    m = PAGE_PATH_RE.match(p.path)
    if m:
        return _page_key(p.netloc, m.group(1) or "", items), int(m.group(3)), ("path", m.group(2).lower())
    for key in PAGE_QUERY_KEYS:
        vals = q.get(key)
        if vals and vals[0].isdigit():
            rest = [(k, v) for k, v in items if k != key]
            return _page_key(p.netloc, p.path, rest), int(vals[0]), ("query", key)
    return _page_key(p.netloc, p.path, items), None, None

def _page_one_url(url):
    p = urlparse(url)
    m = PAGE_PATH_RE.match(p.path)
    if m:
        return normalize_url(urlunparse((p.scheme, p.netloc, m.group(1) or "/", "", p.query, "")))
    q = parse_qs(p.query, keep_blank_values=True)
    for key in PAGE_QUERY_KEYS:
        if key in q:
            q.pop(key)
            return normalize_url(
                urlunparse((p.scheme, p.netloc, p.path, "", urlencode(q, doseq=True), ""))
            )
    return url

def make_page_url(first_url, pattern, n):
    if n <= 1 or not pattern:
        return first_url
    p = urlparse(first_url)
    kind, token = pattern
    if kind == "path":
        path = p.path.rstrip("/") + f"/{token}/{n}/"
        return urlunparse((p.scheme, p.netloc, path, "", p.query, ""))
    q = parse_qs(p.query, keep_blank_values=True)
    q[token] = [str(n)]
    return urlunparse((p.scheme, p.netloc, p.path, "", urlencode(q, doseq=True), ""))

PAGINATION_RE = re.compile(r"pagina|pager|page-numbers|nav-links|pagenavi|paging|page-nav")

def _in_pagination_zone(tag) -> bool:
    for parent in tag.parents:
        if _node_tokens_match(parent) or PAGINATION_RE.search(
            (str(parent.get("aria-label", "")) + " " + str(parent.get("role", ""))).lower()
        ):
            return True
    return False

def _node_tokens_match(node) -> bool:
    return any(PAGINATION_RE.search(t) for t in _node_tokens(node))

def detect_pagination(soup, page_url):
    cur_key, _, _ = _split_page_url(page_url)
    max_n, pattern = 1, None
    for a in soup.find_all("a", href=True):
        href = normalize_url(urljoin(page_url, a["href"]))
        if not href or not same_domain(href, page_url):
            continue
        key, n, pat = _split_page_url(href)
        if n is None or key != cur_key:
            continue
        if in_chrome(a, True) and not _in_pagination_zone(a):
            continue
        max_n = max(max_n, n)
        pattern = pattern or pat
    return max_n, pattern

def _page_text_next(tag):
    return clean_text(tag.get_text(" ", strip=True)).lower()

def find_next_page(soup, current_url, page_number):
    ranked = []
    for tag in soup.find_all("a", href=True):
        href = normalize_url(urljoin(current_url, tag["href"]))
        if not href or href == normalize_url(current_url) or not same_domain(href, current_url):
            continue
        rel = tag.get("rel", [])
        rel_text = " ".join(rel).lower() if isinstance(rel, list) else str(rel).lower()
        text = _page_text_next(tag)
        classes = " ".join(tag.get("class", [])).lower()
        aria = str(tag.get("aria-label", "")).lower()
        combined = " ".join((text, rel_text, aria, classes))
        if "next" in rel_text or re.search(r"\b(next|older posts|older entries|load more)\b", combined):
            ranked.append((10, href))
        elif text in ("›", "»", "→"):
            ranked.append((8, href))
    if ranked:
        ranked.sort(key=lambda item: item[0], reverse=True)
        return ranked[0][1]
    return None

def detect_total_pages(category_url, delay=DEFAULT_DELAY, use_browser=False,
                       hard_cap=1000, chain_cap=200, progress_cb=None):
    say = progress_cb or (lambda msg: None)
    start = ensure_url(category_url)
    if not start:
        return None, "Invalid URL"
    first_url = _page_one_url(start) or start
    say(f"Loading first page: {first_url}")
    soup, resp, err = smart_fetch_soup(first_url, delay, use_browser)
    if not soup:
        return None, err or "Could not load the page"
    real = normalize_url(resp.url) if resp else first_url
    if real and _split_page_url(real)[1] is None:
        first_url = real
    max_n, pattern = detect_pagination(soup, first_url)
    load_more = bool(
        soup.find(attrs={"class": re.compile(r"load-?more|infinite|ajax-?pag", re.I)})
        or soup.find(string=re.compile(r"^\s*load more\s*$", re.I))
    )
    info = {
        "first_url": first_url,
        "pattern": pattern,
        "total": max(1, max_n),
        "mode": "pattern" if pattern else "single",
        "chain": None,
        "exact": True,
        "load_more": load_more,
    }
    if pattern:
        total, tries, fails = max(1, max_n), 0, 0
        while tries < 30 and total < hard_cap:
            tries += 1
            say(f"Verifying page {total}...")
            url = make_page_url(first_url, pattern, total)
            s, r, _ = smart_fetch_soup(url, delay, use_browser)
            if not s:
                fails += 1
                if fails > 3 or total <= 1:
                    break
                total -= 1
                continue
            real_url = normalize_url(r.url) if r else url
            m, _ = detect_pagination(s, real_url)
            if m > total:
                total = m
                continue
            break
        info["total"] = min(max(1, total), hard_cap)
        return info, None
    nxt = find_next_page(soup, first_url, 1)
    if nxt:
        chain, seen, cur, exact = [first_url], {first_url}, nxt, True
        while cur and cur not in seen:
            if len(chain) >= chain_cap:
                exact = False
                break
            say(f"Counting pages by following 'Next'... {len(chain) + 1}")
            s, r, _ = smart_fetch_soup(cur, delay, use_browser)
            if not s:
                break
            real_url = normalize_url(r.url) if r else cur
            seen.add(cur)
            chain.append(real_url)
            cur = find_next_page(s, real_url, len(chain))
        info.update(mode="chain", chain=chain, total=len(chain), exact=exact)
    return info, None

def get_page_url(info, n):
    if info.get("pattern"):
        return make_page_url(info["first_url"], info["pattern"], n)
    chain = info.get("chain")
    if chain and 1 <= n <= len(chain):
        return chain[n - 1]
    return info["first_url"]

# =========================================================
# 9. ARTICLE LINKS FROM CATEGORY PAGES
# =========================================================
QUERY_REJECT_KEYS = {"paged", "page", "pg", "s", "cat", "tag", "author", "orderby", "order", "filter", "sort"}

def is_article_url(url, category_url) -> bool:
    if not url or is_asset(url) or not same_domain(url, category_url):
        return False
    p = urlparse(url)
    path = p.path.lower().strip("/")
    query = parse_qs(p.query)
    if not path:
        return bool(query.get("p") or query.get("post"))
    if QUERY_REJECT_KEYS.intersection(k.lower() for k in query):
        return False
    cat_path = re.sub(r"(^|/)(page|pages)/\d+$", "", urlparse(category_url).path.lower().strip("/"))
    if path == cat_path or cat_path.startswith(path + "/"):
        return False
    check_path = path[len(cat_path) + 1:] if cat_path and path.startswith(cat_path + "/") else path
    if any(seg in SKIP_SEGMENTS for seg in check_path.split("/")):
        return False
    return True

def _looks_like_post_url(url) -> bool:
    path = urlparse(url).path.lower().strip("/")
    last = path.split("/")[-1] if path else ""
    return bool(
        re.search(r"/\d{4}/\d{1,2}/", "/" + path + "/")
        or last.count("-") >= 2
        or last.endswith((".html", ".htm"))
    )

_TITLE_SELECTORS = (
    "h1 a[href]", "h2 a[href]", "h3 a[href]", "h4 a[href]",
    ".entry-title a[href]", ".post-title a[href]", "a[rel~=bookmark]",
)

def _card_link(card):
    for selector in _TITLE_SELECTORS:
        for a in card.select(selector):
            if a.get("href"):
                return a
    for a in card.find_all("a", href=True):
        if len(clean_text(a.get_text(" ", strip=True))) >= 20:
            return a
    return card.find("a", href=True)

def _anchor_title(a, url):
    title = clean_text(a.get_text(" ", strip=True))
    if not title:
        title = clean_text(a.get("title", ""))
    if not title:
        img = a.find("img")
        title = clean_text(img.get("alt", "")) if img else ""
    if not title:
        slug = urlparse(url).path.strip("/").split("/")[-1]
        title = slug.replace("-", " ").replace("_", " ").title()
    return title

def _extract_from_root(root, page_url, category_url, strict):
    results, seen = [], set()
    def add(a, require_post_like=False):
        url = normalize_url(urljoin(page_url, a.get("href", "")))
        if not url or url in seen or not is_article_url(url, category_url):
            return
        if require_post_like and not _looks_like_post_url(url):
            return
        if in_chrome(a, strict):
            return
        seen.add(url)
        results.append({"Article URL": url, "Title": _anchor_title(a, url)})
    for card in root.find_all("article"):
        if in_chrome(card, strict):
            continue
        link = _card_link(card)
        if link:
            add(link)
    if not results:
        for a in root.select("h1 a[href], h2 a[href], h3 a[href], h4 a[href]"):
            add(a)
    if not results:
        for a in root.find_all("a", href=True):
            if len(clean_text(a.get_text(" ", strip=True))) >= 20:
                add(a, require_post_like=True)
    return results

def extract_listing_articles(soup, page_url, category_url):
    main = (
        soup.find("main")
        or soup.find(attrs={"role": "main"})
        or soup.find(id=re.compile(r"^(content|primary|main)$", re.I))
    )
    roots = [r for r in (main, soup.body or soup) if r is not None]
    for strict in (True, False):
        for root in roots:
            found = _extract_from_root(root, page_url, category_url, strict)
            if found:
                return found
    return []

def collect_articles(info, page_from, page_to, article_limit, delay, use_browser, progress_cb=None):
    category_url = info["first_url"]
    rows, errors = [], []
    seen, counts = set(), {}
    scanned = 0
    total_steps = max(1, page_to - page_from + 1)
    for step, n in enumerate(range(page_from, page_to + 1), start=1):
        url = get_page_url(info, n)
        soup, resp, err = smart_fetch_soup(url, delay, use_browser)
        if not soup:
            errors.append(f"Page {n} ({url}): {err or 'could not load'}")
            if err and "404" in err:
                break
            continue
        real_url = normalize_url(resp.url) if resp else url
        if n > 1 and info.get("pattern"):
            landed = _split_page_url(real_url)[1] or 1
            if landed != n:
                errors.append(f"Page {n} redirected to page {landed}; stopped.")
                break
        scanned += 1
        for item in extract_listing_articles(soup, real_url, category_url):
            u = item["Article URL"]
            counts[u] = counts.get(u, 0) + 1
            if u in seen:
                continue
            seen.add(u)
            rows.append({"Page": n, "Title": item["Title"], "Article URL": u})
        if progress_cb:
            progress_cb(int(100 * step / total_steps), f"Page {n} done: {len(rows)} articles found so far")
        if len(rows) >= article_limit:
            rows = rows[:article_limit]
            break
    if scanned >= 3:
        threshold = max(3, int(round(scanned * 0.7)))
        sitewide = {u for u, c in counts.items() if c >= threshold}
        rows = [r for r in rows if r["Article URL"] not in sitewide]
    return rows, errors, scanned

# =========================================================
# 10. BACKLINK EXTRACTION
# =========================================================
BODY_SELECTORS = (
    "[itemprop='articleBody']", ".wp-block-post-content", ".entry-content", ".post-content",
    ".td-post-content", ".article-content", ".article-body", ".post-body",
    ".single-post-content", ".elementor-widget-theme-post-content", ".blog-content",
    ".story-body", ".content__body", ".post__content", ".post-entry", ".blog-post-content",
    ".single-content", ".prose", ".rich-text", ".markdown-body", ".entry",
)

def find_article_body(soup):
    for selector in BODY_SELECTORS:
        best, best_len = None, 0
        try:
            nodes = soup.select(selector)
        except Exception:
            continue
        for node in nodes:
            if in_chrome(node, True):
                continue
            length = len(node.get_text(" ", strip=True))
            if length > best_len:
                best, best_len = node, length
        if best is not None and best_len >= 200:
            return best
    best, best_score = None, 0
    for node in soup.find_all(["article", "main", "div", "section"]):
        if in_chrome(node, True):
            continue
        score = sum(len(p.get_text(" ", strip=True)) for p in node.find_all("p", recursive=False))
        if score > best_score:
            best, best_score = node, score
    if best is not None and best_score >= 300:
        return best
    return soup.find("article") or soup.find("main") or soup.body or soup

def clean_body(content):
    for tag in list(content.find_all(["script", "style", "noscript", "svg", "iframe", "nav",
                                      "aside", "footer", "header", "button", "template"])):
        tag.extract()
    for form in list(content.find_all("form")):
        if form.find(["input", "textarea", "select"]):
            form.extract()
    marked = [n for n in content.find_all(True) if n is not content and _chrome_tokens(n, True)]
    for node in marked:
        node.extract()

def _is_share_or_ui_link(href: str, anchor: str) -> bool:
    href_l = (href or "").lower()
    anchor_l = (anchor or "").strip().lower()
    if any(p in href_l for p in SHARE_URL_PATTERNS):
        return True
    return any(m in anchor_l for m in SHARE_TEXT_MARKERS)

def extract_backlinks(article_url, delay=DEFAULT_DELAY, use_browser=False):
    soup, resp, error = smart_fetch_soup(article_url, delay, use_browser)
    if not soup:
        return [], error or "Page could not load"
    base_url = normalize_url(resp.url) if resp else article_url
    article_root = get_root_domain(base_url) or get_root_domain(article_url)
    h1 = soup.find("h1")
    title = clean_text(h1.get_text(" ", strip=True)) if h1 else clean_text(
        soup.title.get_text(" ", strip=True) if soup.title else ""
    )
    content = find_article_body(soup)
    if content is None:
        return [], "Article content container not found"
    clean_body(content)
    records = {}
    for tag in content.find_all("a", href=True):
        href = str(tag.get("href") or "").strip()
        if not href or href.lower().startswith(("#", "mailto:", "tel:", "javascript:", "data:")):
            continue
        anchor = clean_text(tag.get_text(" ", strip=True))
        if not anchor:
            img = tag.find("img")
            anchor = f"[Image] {clean_text(img.get('alt', ''))}".strip() if img else "[No Text]"
        if _is_share_or_ui_link(href, anchor):
            continue
        full_url = normalize_url(urljoin(base_url, href))
        if not full_url or is_asset(full_url):
            continue
        root = get_root_domain(full_url)
        if not root or root == article_root:
            continue
        host = get_host(full_url)
        if any(host == s or host.endswith("." + s) for s in SOCIAL_DOMAINS):
            continue
        rel = tag.get("rel") or []
        rel_tokens = {str(t).lower() for t in rel} if isinstance(rel, list) else set(str(rel).lower().split())
        link_type = "NoFollow" if rel_tokens & {"nofollow", "sponsored", "ugc"} else "DoFollow"
        holder = tag.find_parent(["p", "li", "td", "blockquote", "h2", "h3", "h4"])
        context = clean_text(holder.get_text(" ", strip=True))[:180] if holder else ""
        key = (full_url, anchor, link_type)
        records[key] = {
            "Backlink URL": full_url,
            "Anchor Text": anchor,
            "Source Article URL": article_url,
            "Type": link_type,
            "Target Domain": host,
            "Root Domain": root,
            "Article Title": title,
            "Context": context,
        }
    return list(records.values()), None

# =========================================================
# 10B. LIVE BACKLINK VERIFICATION ENGINE
# =========================================================
VERIFY_TIMEOUT = 10
VERIFY_MAX_REDIRECTS = 5
VERIFY_WORKERS_DEFAULT = 8

def _verification_url_is_public(url):
    try:
        parsed = urlparse(str(url or ""))
        if parsed.scheme.lower() not in ("http", "https") or not parsed.hostname:
            return False, "Invalid URL or unsupported scheme"
        if parsed.username or parsed.password:
            return False, "URLs containing credentials are not allowed"
        host = parsed.hostname.rstrip(".").lower()
        if host in {"localhost", "localhost.localdomain"} or host.endswith(".localhost") or host.endswith(".local"):
            return False, "Local host is not allowed"
        try:
            ip = ipaddress.ip_address(host)
            addresses = [ip]
        except ValueError:
            try:
                addresses = [ipaddress.ip_address(item[4][0]) for item in socket.getaddrinfo(host, parsed.port or (443 if parsed.scheme == "https" else 80), type=socket.SOCK_STREAM)]
            except Exception:
                return False, "Hostname could not be resolved"
        if not addresses or any(not (a.is_global and not a.is_private and not a.is_loopback and not a.is_link_local and not a.is_reserved and not a.is_multicast and not a.is_unspecified) for a in addresses):
            return False, "Private or non-public IP address is not allowed"
        return True, ""
    except Exception:
        return False, "Invalid URL"

def verify_single_backlink(url, timeout=VERIFY_TIMEOUT, max_redirects=VERIFY_MAX_REDIRECTS):
    started = time.perf_counter()
    checked_at = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    current = normalize_url(url)
    result = {
        "Backlink Status": "Unknown", "HTTP Status Code": "", "Final URL": "",
        "Last Checked": checked_at, "Response Time (ms)": "", "Verification Note": "",
    }
    if not current:
        result["Verification Note"] = "Invalid URL"
        return result
    try:
        redirects = 0
        method = "HEAD"
        while True:
            allowed, reason = _verification_url_is_public(current)
            if not allowed:
                result["Backlink Status"] = "Blocked"
                result["Verification Note"] = reason
                break
            try:
                response = SESSION.request(method, current, timeout=timeout, allow_redirects=False, stream=True)
            except requests.RequestException as exc:
                if method == "HEAD":
                    method = "GET"
                    continue
                result["Backlink Status"] = "Unknown"
                result["Verification Note"] = f"Request failed: {str(exc)[:160]}"
                break
            code = int(response.status_code)
            result["HTTP Status Code"] = code
            location = response.headers.get("Location", "")
            if code in (301, 302, 303, 307, 308) and location:
                response.close()
                if redirects >= max_redirects:
                    result["Backlink Status"] = "Redirect Limit"
                    result["Verification Note"] = f"More than {max_redirects} redirects"
                    break
                next_url = normalize_url(urljoin(current, location))
                if not next_url:
                    result["Backlink Status"] = "Unknown"
                    result["Verification Note"] = "Invalid redirect destination"
                    break
                current = next_url
                redirects += 1
                result["Backlink Status"] = "Redirect"
                continue
            if method == "HEAD" and code in (400, 403, 405, 501):
                response.close()
                if code in (405, 501):
                    method = "GET"
                    continue
                if code == 403:
                    result["Backlink Status"] = "Blocked / Uncertain"
                    result["Verification Note"] = "HTTP 403; server denied verification"
                    break
                result["Backlink Status"] = "Uncertain"
                result["Verification Note"] = f"HTTP {code}; target restricts automated checks"
                break
            response.close()
            if 200 <= code < 300:
                result["Backlink Status"] = "Redirect" if redirects else "Live"
                if redirects:
                    result["Verification Note"] = f"Resolved after {redirects} redirect(s)"
            elif code == 429:
                result["Backlink Status"] = "Blocked / Uncertain"
                result["Verification Note"] = "HTTP 429 rate limited"
            elif 400 <= code < 500:
                result["Backlink Status"] = "Broken"
                result["Verification Note"] = f"HTTP {code}"
            elif code >= 500:
                result["Backlink Status"] = "Server Error / Uncertain"
                result["Verification Note"] = f"HTTP {code}"
            else:
                result["Backlink Status"] = "Unknown"
                result["Verification Note"] = f"Unexpected HTTP {code}"
            break
        result["Final URL"] = current
    except Exception as exc:
        result["Backlink Status"] = "Unknown"
        result["Verification Note"] = str(exc)[:180]
        result["Final URL"] = current or ""
    finally:
        result["Response Time (ms)"] = round((time.perf_counter() - started) * 1000, 1)
    return result

def verify_backlink_dataframe(df, workers=VERIFY_WORKERS_DEFAULT):
    if df is None or df.empty or "Backlink URL" not in df.columns:
        return df.copy() if isinstance(df, pd.DataFrame) else pd.DataFrame()
    urls = list(dict.fromkeys(str(u).strip() for u in df["Backlink URL"].fillna("") if str(u).strip()))
    verified = {}
    with ThreadPoolExecutor(max_workers=max(1, min(int(workers), 16))) as pool:
        futures = {pool.submit(verify_single_backlink, u): u for u in urls}
        for future in as_completed(futures):
            url = futures[future]
            try:
                verified[url] = future.result()
            except Exception as exc:
                verified[url] = {
                    "Backlink Status": "Unknown", "HTTP Status Code": "", "Final URL": "",
                    "Last Checked": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                    "Response Time (ms)": "", "Verification Note": str(exc)[:180],
                }
    out = df.copy()
    for col in ["Backlink Status", "HTTP Status Code", "Final URL", "Last Checked", "Response Time (ms)", "Verification Note"]:
        out[col] = out["Backlink URL"].map(lambda u: verified.get(str(u).strip(), {}).get(col, ""))
    return out

BACKLINK_COLUMNS = [
    "Backlink URL", "Anchor Text", "Source Article URL", "Type",
    "Target Domain", "Root Domain", "Article Title", "Context",
]

# =========================================================
# 11. UNIQUE BACKLINK DOMAIN FINDER ENGINE
# =========================================================
def parse_raw_url_list(raw_lines):
    urls = []
    for line in raw_lines:
        cleaned = str(line or "").strip().strip('"').strip("'")
        if not cleaned:
            continue
        if cleaned.lower() in ("url", "backlink url", "website", "website url"):
            continue
        normalized = ensure_url(cleaned)
        if normalized:
            urls.append(normalized)
    return list(dict.fromkeys(urls))

def group_urls_by_root_domain(url_items):
    normalized_items = []
    for item in url_items:
        if isinstance(item, dict):
            raw_url = item.get("Backlink URL") or item.get("URL") or ""
            anchor = item.get("Anchor Text", "")
            source = item.get("Source Article URL", "")
            link_type = item.get("Type", "")
        else:
            raw_url, anchor, source, link_type = str(item), "", "", ""
        norm = ensure_url(raw_url)
        if not norm:
            continue
        host = get_host(norm)
        root_domain = get_root_domain(norm)
        if not root_domain:
            continue
        normalized_items.append(
            {
                "Original URL": norm, "Host": host, "Root Domain": root_domain,
                "Anchor Text": anchor, "Source Article URL": source, "Type": link_type,
            }
        )
    grouped_map = {}
    for entry in normalized_items:
        grouped_map.setdefault(entry["Root Domain"], []).append(entry)
    unique_rows, duplicate_rows, all_grouped_rows = [], [], []
    for rd, entries in grouped_map.items():
        first = entries[0]
        hosts_seen = list(dict.fromkeys(e["Host"] for e in entries if e["Host"]))
        pages_seen = list(dict.fromkeys(e["Original URL"] for e in entries))
        unique_rows.append(
            {
                "Root Domain": rd,
                "Representative URL": first["Original URL"],
                "Matched URLs Count": len(entries),
                "Distinct Page URLs": len(pages_seen),
                "Subdomains / Hosts": ", ".join(hosts_seen),
                "All Matched URLs": " | ".join(pages_seen),
                "Status": "Unique (Kept)",
            }
        )
        for idx, entry in enumerate(entries, start=1):
            is_first = idx == 1
            all_grouped_rows.append(
                {
                    "Root Domain": rd, "Group Order": idx,
                    "Backlink URL": entry["Original URL"], "Host": entry["Host"],
                    "Grouping Status": "Primary Kept" if is_first else "Same Root Domain (Grouped)",
                    "Anchor Text": entry["Anchor Text"],
                    "Source Article URL": entry["Source Article URL"], "Type": entry["Type"],
                }
            )
            if not is_first:
                duplicate_rows.append(
                    {
                        "Root Domain": rd, "Primary Kept URL": first["Original URL"],
                        "Duplicate / Same-Domain URL": entry["Original URL"], "Host": entry["Host"],
                        "Anchor Text": entry["Anchor Text"],
                        "Source Article URL": entry["Source Article URL"], "Type": entry["Type"],
                    }
                )
    summary = {
        "total_urls": len(normalized_items),
        "unique_domains": len(unique_rows),
        "duplicate_domain_urls": len(duplicate_rows),
    }
    return pd.DataFrame(unique_rows), pd.DataFrame(duplicate_rows), pd.DataFrame(all_grouped_rows), summary

# =========================================================
# 11B. KEYWORD RESEARCH ENGINE
# =========================================================
def classify_keyword_intent(kw: str) -> str:
    low = (kw or "").lower().strip()
    if any(w in low for w in ("buy", "price", "pricing", "cheap", "discount", "coupon", "deal", "order", "hire", "service", "agency")):
        return "Transactional"
    if any(w in low for w in ("best", "top", "vs", "versus", "review", "reviews", "comparison", "compare", "alternative", "alternatives")):
        return "Commercial"
    if any(w in low for w in ("login", "sign in", "dashboard", "official", "website", "portal")):
        return "Navigational"
    if any(w in low for w in ("how", "what", "why", "guide", "tutorial", "tips", "examples", "meaning", "checklist")):
        return "Informational"
    return "Informational"

def fetch_autocomplete_keywords(seed: str, delay=0.2) -> list:
    seed_clean = clean_text(seed)
    if not seed_clean:
        return []
    ideas = []
    seen = {seed_clean.lower()}
    prefixes = ["", "how to ", "best ", "what is ", "vs "]
    suffixes = ["", " for seo", " tools", " guide", " checklist"]
    queries = []
    for p in prefixes:
        q = f"{p}{seed_clean}".strip()
        if q not in queries:
            queries.append(q)
    for s in suffixes:
        q = f"{seed_clean}{s}".strip()
        if q not in queries:
            queries.append(q)
    for q in queries[:8]:
        time.sleep(max(0.05, float(delay)))
        try:
            resp = SESSION.get(
                "https://suggestqueries.google.com/complete/search",
                params={"client": "firefox", "q": q},
                timeout=10,
            )
            if resp.status_code == 200:
                data = resp.json()
                suggestions = data[1] if isinstance(data, list) and len(data) > 1 else []
                for item in suggestions:
                    s_text = clean_text(item).lower()
                    if s_text and s_text not in seen and len(s_text) <= 90:
                        seen.add(s_text)
                        ideas.append((s_text, q))
        except Exception:
            continue
    return ideas

def extract_onpage_keywords(url: str, delay=DEFAULT_DELAY, use_browser=False, top_n=25):
    norm = ensure_url(url)
    if not norm:
        return [], "Invalid URL", {}
    soup, resp, err = smart_fetch_soup(norm, delay, use_browser)
    if not soup:
        return [], err or "Could not load URL", {}
    title = clean_text(soup.title.get_text(" ", strip=True)) if soup.title else ""
    meta_desc_tag = soup.find("meta", attrs={"name": re.compile(r"^description$", re.I)})
    meta_desc = clean_text(meta_desc_tag.get("content", "")) if meta_desc_tag else ""
    meta_kw_tag = soup.find("meta", attrs={"name": re.compile(r"^keywords$", re.I)})
    meta_kw = clean_text(meta_kw_tag.get("content", "")) if meta_kw_tag else ""
    h1_list = [clean_text(h.get_text(" ", strip=True)) for h in soup.find_all("h1")]
    h2_list = [clean_text(h.get_text(" ", strip=True)) for h in soup.find_all("h2")]
    body = find_article_body(soup)
    body_copy = BeautifulSoup(str(body), "html.parser") if body else soup
    clean_body(body_copy)
    body_text = clean_text(body_copy.get_text(" ", strip=True))
    tokens = [
        w.lower() for w in re.findall(r"[a-zA-Z]{2,}", body_text)
        if w.lower() not in STOP_WORDS and len(w) > 2
    ]
    total_words = max(1, len(tokens))
    unigrams = Counter(tokens)
    bigrams = Counter()
    trigrams = Counter()
    for i in range(len(tokens) - 1):
        bg = f"{tokens[i]} {tokens[i+1]}"
        bigrams[bg] += 1
        if i + 2 < len(tokens):
            tg = f"{tokens[i]} {tokens[i+1]} {tokens[i+2]}"
            trigrams[tg] += 1
    combined_scores = {}
    for phrase, cnt in unigrams.items():
        if cnt >= 2:
            combined_scores[phrase] = ("1-Word", cnt)
    for phrase, cnt in bigrams.items():
        if cnt >= 2:
            combined_scores[phrase] = ("2-Word (Long-Tail)", cnt * 1.6)
    for phrase, cnt in trigrams.items():
        if cnt >= 2:
            combined_scores[phrase] = ("3-Word (Long-Tail)", cnt * 2.2)
    ranked = sorted(combined_scores.items(), key=lambda x: x[1][1], reverse=True)[:top_n]
    title_low = title.lower()
    h1_low = " | ".join(h1_list).lower()
    rows = []
    for kw, (ngram_type, score) in ranked:
        raw_count = unigrams.get(kw, bigrams.get(kw, trigrams.get(kw, 1)))
        density = round((raw_count / total_words) * 100, 2)
        rows.append({
            "Keyword / Phrase": kw,
            "Type": ngram_type,
            "Count": raw_count,
            "Density %": density,
            "In Title": "Yes" if kw in title_low else "No",
            "In H1": "Yes" if kw in h1_low else "No",
            "Intent": classify_keyword_intent(kw),
            "Opportunity Score": round(min(100.0, score * 6.5), 1),
            "Source URL": norm,
        })
    meta_summary = {
        "url": norm,
        "title": title,
        "meta_description": meta_desc,
        "meta_keywords": meta_kw,
        "h1_count": len(h1_list),
        "h2_count": len(h2_list),
        "word_count": len(re.findall(r"\b\w+\b", body_text)),
    }
    return rows, None, meta_summary

# =========================================================
# 11C. COMPETITOR ANALYSIS ENGINE
# =========================================================
def audit_single_site_seo(url: str, delay=DEFAULT_DELAY, use_browser=False) -> dict:
    norm = ensure_url(url)
    root_dom = get_root_domain(norm) if norm else ""
    record = {
        "URL": norm or str(url),
        "Root Domain": root_dom,
        "HTTP Status": "Error",
        "Load Time (ms)": 0.0,
        "Title": "",
        "Title Length": 0,
        "Meta Description": "Missing",
        "H1 Count": 0,
        "H2 Count": 0,
        "Word Count": 0,
        "Internal Links": 0,
        "External Outbound Links": 0,
        "Schema / JSON-LD": "No",
        "Canonical Tag": "No",
        "Robots.txt": "No",
        "Sitemap.xml": "No",
        "Top Keywords": "",
        "SEO Health Score": 0,
        "Error": "",
    }
    if not norm:
        record["Error"] = "Invalid URL"
        return record
    started = time.perf_counter()
    soup, resp, err = smart_fetch_soup(norm, delay, use_browser)
    elapsed_ms = round((time.perf_counter() - started) * 1000, 1)
    record["Load Time (ms)"] = elapsed_ms
    if not soup:
        record["Error"] = err or "Failed to fetch"
        return record
    status_code = resp.status_code if resp else 200
    record["HTTP Status"] = str(status_code)
    title = clean_text(soup.title.get_text(" ", strip=True)) if soup.title else ""
    record["Title"] = title[:120]
    record["Title Length"] = len(title)
    meta_desc = soup.find("meta", attrs={"name": re.compile(r"^description$", re.I)})
    desc_text = clean_text(meta_desc.get("content", "")) if meta_desc else ""
    record["Meta Description"] = f"Present ({len(desc_text)} chars)" if desc_text else "Missing"
    h1s = soup.find_all("h1")
    h2s = soup.find_all("h2")
    record["H1 Count"] = len(h1s)
    record["H2 Count"] = len(h2s)
    canonical = soup.find("link", attrs={"rel": lambda v: v and "canonical" in [x.lower() for x in (v if isinstance(v, list) else [v])]})
    record["Canonical Tag"] = "Yes" if canonical and canonical.get("href") else "No"
    schemas = soup.find_all("script", attrs={"type": re.compile(r"ld\+json", re.I)})
    record["Schema / JSON-LD"] = f"Yes ({len(schemas)})" if schemas else "No"
    body = find_article_body(soup)
    body_copy = BeautifulSoup(str(body), "html.parser") if body else soup
    clean_body(body_copy)
    body_text = clean_text(body_copy.get_text(" ", strip=True))
    words = re.findall(r"\b\w+\b", body_text)
    record["Word Count"] = len(words)
    tokens = [w.lower() for w in re.findall(r"[a-zA-Z]{3,}", body_text) if w.lower() not in STOP_WORDS]
    top_kws = [w for w, _ in Counter(tokens).most_common(6)]
    record["Top Keywords"] = ", ".join(top_kws)
    int_links, ext_links = 0, 0
    for a in soup.find_all("a", href=True):
        full = normalize_url(urljoin(norm, a["href"]))
        if not full or is_asset(full):
            continue
        if same_domain(full, norm):
            int_links += 1
        else:
            ext_links += 1
    record["Internal Links"] = int_links
    record["External Outbound Links"] = ext_links
    parsed = urlparse(norm)
    base_root = f"{parsed.scheme}://{parsed.netloc}"
    try:
        r_rob = _fast_session().get(base_root + "/robots.txt", timeout=(4, 5))
        if r_rob.status_code == 200 and len(r_rob.text.strip()) > 10:
            record["Robots.txt"] = "Yes"
    except Exception:
        pass
    try:
        r_map = _fast_session().get(base_root + "/sitemap.xml", timeout=(4, 5))
        if r_map.status_code == 200 and ("urlset" in r_map.text.lower() or "sitemapindex" in r_map.text.lower()):
            record["Sitemap.xml"] = "Yes"
    except Exception:
        pass
    score = 0
    if 200 <= status_code < 300:
        score += 15
    if 20 <= len(title) <= 65:
        score += 15
    elif title:
        score += 8
    if 70 <= len(desc_text) <= 165:
        score += 15
    elif desc_text:
        score += 8
    if len(h1s) == 1:
        score += 10
    elif len(h1s) > 1:
        score += 5
    if len(words) >= 800:
        score += 15
    elif len(words) >= 300:
        score += 8
    if record["Canonical Tag"] == "Yes":
        score += 10
    if schemas:
        score += 10
    if record["Robots.txt"] == "Yes":
        score += 5
    if record["Sitemap.xml"] == "Yes":
        score += 5
    record["SEO Health Score"] = min(100, score)
    return record

def analyze_competitor_backlink_gap(your_domain: str, competitor_domains: list, backlink_df: pd.DataFrame):
    your_root = get_root_domain(your_domain)
    comp_roots = [get_root_domain(c) for c in competitor_domains if get_root_domain(c)]
    if backlink_df is None or backlink_df.empty:
        return pd.DataFrame(), pd.DataFrame(), {"gap_domains": 0, "shared_domains": 0, "total_scanned_links": 0}
    df = backlink_df.copy()
    df["Source Root"] = df["Source Article URL"].map(get_root_domain)
    df["Target Root"] = df["Root Domain"].map(get_root_domain)
    your_referrers = set(df.loc[df["Target Root"] == your_root, "Source Root"].dropna())
    comp_referrers_map = {}
    for cr in comp_roots:
        sub = df[df["Target Root"] == cr]
        for _, row in sub.iterrows():
            sr = row["Source Root"]
            if not sr:
                continue
            comp_referrers_map.setdefault(sr, []).append({
                "Competitor": cr,
                "Source Article URL": row["Source Article URL"],
                "Anchor Text": row.get("Anchor Text", ""),
                "Type": row.get("Type", ""),
            })
    gap_rows = []
    shared_count = 0
    for sr, hits in comp_referrers_map.items():
        if sr in your_referrers:
            shared_count += 1
            continue
        comps_linked = sorted({h["Competitor"] for h in hits})
        sample_urls = list(dict.fromkeys(h["Source Article URL"] for h in hits))[:5]
        anchors = list(dict.fromkeys(h["Anchor Text"] for h in hits if h["Anchor Text"]))[:5]
        dofollow_cnt = sum(1 for h in hits if h["Type"] == "DoFollow")
        gap_rows.append({
            "Referring Domain (Opportunity)": sr,
            "Competitors Linked Count": len(comps_linked),
            "Competitors Linked": ", ".join(comps_linked),
            "Total Links Found": len(hits),
            "DoFollow Links": dofollow_cnt,
            "Sample Anchors": " | ".join(anchors),
            "Outreach Target URLs": " | ".join(sample_urls),
            "Gap Status": "Missing on Your Site",
        })
    gap_df = pd.DataFrame(gap_rows)
    if not gap_df.empty:
        gap_df = gap_df.sort_values(["Competitors Linked Count", "DoFollow Links"], ascending=False).reset_index(drop=True)
    anchor_rows = []
    for tr in [your_root] + comp_roots:
        if not tr:
            continue
        sub = df[df["Target Root"] == tr]
        if sub.empty:
            continue
        top_anchors = sub["Anchor Text"].fillna("").value_counts().head(5).to_dict()
        anchor_rows.append({
            "Domain": tr,
            "Role": "Your Site" if tr == your_root else "Competitor",
            "Total Backlinks in Dataset": len(sub),
            "Unique Referring Domains": sub["Source Root"].nunique(),
            "DoFollow %": f"{round(100 * (sub['Type'] == 'DoFollow').mean(), 1)}%",
            "Top Anchors": " | ".join(f"{k} ({v})" for k, v in top_anchors.items() if k),
        })
    anchor_df = pd.DataFrame(anchor_rows)
    summary = {
        "gap_domains": len(gap_df),
        "shared_domains": shared_count,
        "total_scanned_links": len(df),
    }
    return gap_df, anchor_df, summary

# =========================================================
# 11D. PROFESSIONAL TOXIC BACKLINK AUDIT & DA/PA ENGINE (V18.0)
# =========================================================
TOXIC_SPAM_KEYWORDS = {
    "casino", "viagra", "cialis", "poker", "gambling", "betting", "payday",
    "loan", "crypto-pump", "porn", "xxx", "escort", "hack", "warez", "crack",
    "replica", "cheap-watches", "buy-followers", "adult", "slots", "roulette",
    "torrent", "mp3-download", "free-download", "search-news", "search-images",
}
TOXIC_SUSPICIOUS_TLDS = {
    ".xyz", ".top", ".click", ".loan", ".work", ".gq", ".ml", ".tk", ".cf",
    ".buzz", ".pw", ".icu", ".info", ".cyou", ".monster", ".rest",
}
SPAM_QUERY_PATTERNS = re.compile(
    r"/(?:info|news|images|search|web|find|query)/search\?q=|[?&](?:q|query|s|search|keyword)=.*(?:download|free|apk|pdf|form|news|images)",
    re.IGNORECASE,
)
AUTHORITY_DOMAINS_V17 = {
    "wikipedia.org", "forbes.com", "amazon.com", "youtube.com", "reddit.com",
    "medium.com", "nytimes.com", "hubspot.com", "ahrefs.com", "semrush.com",
    "moz.com", "searchengineland.com", "searchenginejournal.com", "backlinko.com",
    "linkedin.com", "quora.com", "github.com", "microsoft.com", "apple.com",
}

def _audit_single_toxic_link_v18(entry: dict, domain_counts: Counter, target_domain: str = "") -> dict:
    url = entry["url"]
    parsed = urlparse(url)
    host = get_host(url)
    root_dom = get_root_domain(url)
    anchor_in = clean_text(entry.get("anchor", ""))
    link_type_in = clean_text(entry.get("link_type", ""))
    title_in = clean_text(entry.get("title", ""))

    soup, err = fast_fetch_soup(url, use_browser=False)
    live_status = "Live" if soup else f"Unreachable ({err or 'Dead'})"
    page_title = title_in
    detected_anchor = anchor_in
    detected_link_type = link_type_in or "Unknown"
    ext_links_count = 0
    int_links_count = 0
    has_schema = False
    has_canonical = False
    has_meta_desc = False
    word_count = 0

    if soup:
        if soup.title and soup.title.string:
            page_title = clean_text(soup.title.get_text(" ", strip=True))[:140]
        elif soup.find("h1"):
            page_title = clean_text(soup.find("h1").get_text(" ", strip=True))[:140]

        has_schema = bool(soup.find("script", attrs={"type": re.compile(r"ld\+json", re.I)}))
        has_canonical = bool(soup.find("link", attrs={"rel": lambda v: v and "canonical" in str(v).lower()}))
        has_meta_desc = bool(soup.find("meta", attrs={"name": re.compile(r"^description$", re.I)}))

        body_txt = clean_text(soup.get_text(" ", strip=True))
        word_count = len(re.findall(r"\b\w+\b", body_txt))

        target_root = get_root_domain(target_domain) if target_domain else ""
        matched_target_anchor = None

        for a in soup.find_all("a", href=True):
            href_raw = str(a.get("href") or "").strip()
            full_href = normalize_url(urljoin(url, href_raw))
            if not full_href:
                continue
            if same_domain(full_href, url):
                int_links_count += 1
            else:
                ext_links_count += 1
                a_root = get_root_domain(full_href)
                if target_root and a_root == target_root and matched_target_anchor is None:
                    txt = clean_text(a.get_text(" ", strip=True))
                    rel = a.get("rel") or []
                    rel_tokens = {str(t).lower() for t in rel} if isinstance(rel, list) else set(str(rel).lower().split())
                    ltype = "NoFollow" if rel_tokens & {"nofollow", "sponsored", "ugc"} else "DoFollow"
                    matched_target_anchor = (txt if txt else "[no anchor text]", ltype)

        if matched_target_anchor:
            detected_anchor = matched_target_anchor[0]
            detected_link_type = matched_target_anchor[1]
        elif not detected_anchor:
            detected_anchor = "[no anchor text]"

        if detected_link_type == "Unknown":
            detected_link_type = "NoFollow" if ext_links_count > 60 else "DoFollow"
    else:
        if not detected_anchor:
            detected_anchor = "[no anchor text]"
        if detected_link_type == "Unknown":
            detected_link_type = "NoFollow"

    spam_score = 0
    reasons = []
    combined_check = f"{url} {page_title} {detected_anchor}".lower()

    if SPAM_QUERY_PATTERNS.search(url):
        spam_score += 55
        reasons.append("Search-query scraper/spam URL pattern")

    domain_base = root_dom.split(".")[0] if root_dom else ""
    digit_ratio = (sum(c.isdigit() for c in domain_base) / max(1, len(domain_base)))
    if domain_base.isdigit() or digit_ratio >= 0.6:
        spam_score += 45
        reasons.append("Numeric/auto-generated spam domain")
    elif sum(c.isdigit() for c in root_dom) >= 4:
        spam_score += 20
        reasons.append("Heavy digits in domain")

    if any(root_dom.endswith(tld) for tld in TOXIC_SUSPICIOUS_TLDS):
        spam_score += 25
        reasons.append("High-risk TLD")

    matched_spam = [kw for kw in TOXIC_SPAM_KEYWORDS if kw in combined_check]
    if matched_spam:
        spam_score += 35
        reasons.append(f"Spam terms ({', '.join(matched_spam[:3])})")

    if detected_anchor == "[no anchor text]":
        spam_score += 12
        reasons.append("No anchor text")

    if soup:
        if ext_links_count > 100 and ext_links_count > int_links_count * 2:
            spam_score += 25
            reasons.append(f"Link farm ratio ({ext_links_count} ext links)")
        if word_count < 120:
            spam_score += 15
            reasons.append("Thin/empty page content")
        if not has_meta_desc and not has_schema and not has_canonical:
            spam_score += 10
            reasons.append("Missing basic SEO tags")
    else:
        spam_score += 20
        reasons.append("Dead / unreachable link")

    if domain_counts[root_dom] >= 4:
        spam_score += 15
        reasons.append(f"Sitewide flood ({domain_counts[root_dom]} links)")
    if root_dom.count("-") >= 3:
        spam_score += 15
        reasons.append("Excessive hyphens")
    if len(host.split(".")) >= 4:
        spam_score += 12
        reasons.append("Deep subdomain")
    if parsed.scheme == "http":
        spam_score += 8
        reasons.append("Insecure HTTP")

    spam_score = min(100, max(1, spam_score))

    if root_dom in AUTHORITY_DOMAINS_V17:
        da = 88
        pa = 68
    else:
        da_base = 12
        if parsed.scheme == "https":
            da_base += 6
        if root_dom.endswith((".com", ".org", ".net", ".edu", ".gov", ".co.uk", ".io")):
            da_base += 8
        if has_schema:
            da_base += 7
        if has_canonical:
            da_base += 5
        if has_meta_desc:
            da_base += 4
        if int_links_count >= 25:
            da_base += 8
        elif int_links_count >= 10:
            da_base += 4
        da_penalty = int(spam_score * 0.28)
        da = max(1, min(95, da_base - da_penalty))

        pa_base = max(1, da - 3)
        if word_count >= 1000:
            pa_base += 6
        elif word_count >= 400:
            pa_base += 3
        if parsed.path in ("", "/"):
            pa_base += 4
        if parsed.query:
            pa_base -= 4
        pa = max(1, min(95, pa_base))

    if spam_score >= 60:
        risk_status = "🔴 High Risk (Toxic)"
    elif spam_score >= 30:
        risk_status = "🟡 Medium Risk (Review)"
    else:
        risk_status = "🟢 Safe"

    return {
        "URL": url,
        "Title": page_title or "(No Title)",
        "Anchor Text": detected_anchor,
        "Spam Score": f"{spam_score}%",
        "Spam Score Num": spam_score,
        "DA": da,
        "PA": pa,
        "Link Type": detected_link_type,
        "Root Domain": root_dom,
        "Live Status": live_status,
        "Risk Status": risk_status,
        "Flags": ", ".join(reasons) if reasons else "Clean profile",
    }

def analyze_toxic_backlinks_v18(url_items: list, target_domain: str = "", workers: int = 12) -> pd.DataFrame:
    normalized = []
    for item in url_items:
        if isinstance(item, dict):
            raw = item.get("Backlink URL") or item.get("URL") or ""
            anchor = item.get("Anchor Text", "")
            src = item.get("Source Article URL", "")
            ltype = item.get("Type") or item.get("Link Type") or ""
            title = item.get("Title") or item.get("Article Title") or ""
        else:
            raw, anchor, src, ltype, title = str(item), "", "", "", ""
        norm = ensure_url(raw)
        if not norm:
            continue
        normalized.append({"url": norm, "anchor": anchor, "source": src, "link_type": ltype, "title": title})

    if not normalized:
        return pd.DataFrame()

    domain_counts = Counter(get_root_domain(x["url"]) for x in normalized if get_root_domain(x["url"]))
    records = []
    with ThreadPoolExecutor(max_workers=max(1, min(int(workers), 16))) as pool:
        futures = [pool.submit(_audit_single_toxic_link_v18, entry, domain_counts, target_domain) for entry in normalized]
        for fut in as_completed(futures):
            try:
                records.append(fut.result())
            except Exception:
                pass

    if not records:
        return pd.DataFrame()
    df = pd.DataFrame(records).sort_values(by="Spam Score Num", ascending=False).reset_index(drop=True)
    return df

def build_disavow_file_v17(df_toxic: pd.DataFrame, threshold: int = 60) -> str:
    if df_toxic is None or df_toxic.empty:
        return "# No toxic domains flagged."
    score_col = "Spam Score Num" if "Spam Score Num" in df_toxic.columns else "Spam Score"
    toxic_domains = sorted(df_toxic.loc[df_toxic[score_col] >= threshold, "Root Domain"].dropna().unique())
    lines = [
        f"# Google Disavow File generated by SEO Smart Crawler V{VERSION}",
        f"# Date: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}",
        f"# Threshold Spam Score >= {threshold} ({len(toxic_domains)} domains)",
        "",
    ]
    for d in toxic_domains:
        lines.append(f"domain:{d}")
    return "\n".join(lines)

# =========================================================
# 11E. CONTENT GAP ANALYSIS ENGINE
# =========================================================
def _extract_topic_tokens_v17(soup: BeautifulSoup) -> tuple[Counter, list]:
    headings = []
    chunks = []
    if soup.title and soup.title.string:
        chunks.append(soup.title.string)
    for tag in soup.find_all(["h1", "h2", "h3"]):
        txt = clean_text(tag.get_text(" ", strip=True))
        if txt:
            headings.append(txt)
            chunks.append(txt)
    body = find_article_body(soup)
    body_copy = BeautifulSoup(str(body), "html.parser") if body else soup
    clean_body(body_copy)
    chunks.append(clean_text(body_copy.get_text(" ", strip=True)))
    text = " ".join(chunks).lower()
    words = [w for w in re.findall(r"\b[a-z]{4,}\b", text) if w not in STOP_WORDS]
    bigrams = [f"{words[i]} {words[i+1]}" for i in range(len(words) - 1)]
    counts = Counter(words)
    for bg, cnt in Counter(bigrams).items():
        if cnt >= 2:
            counts[bg] = cnt
    return counts, headings

def run_content_gap_v17(your_url: str, comp_urls: list, delay=DEFAULT_DELAY, use_browser=False):
    norm_your = ensure_url(your_url)
    if not norm_your:
        return None, None, "Invalid URL for your page."
    your_soup, _, err = smart_fetch_soup(norm_your, delay, use_browser)
    if not your_soup:
        return None, None, f"Could not load your URL: {err}"
    your_counts, your_headings = _extract_topic_tokens_v17(your_soup)
    comp_total = Counter()
    comp_coverage = Counter()
    comp_headings_rows = []
    valid_comps = 0
    for c_raw in comp_urls:
        c_norm = ensure_url(c_raw)
        if not c_norm:
            continue
        c_soup, _, c_err = smart_fetch_soup(c_norm, delay, use_browser)
        if not c_soup:
            continue
        valid_comps += 1
        c_counts, c_heads = _extract_topic_tokens_v17(c_soup)
        comp_total.update(c_counts)
        for tok in c_counts:
            comp_coverage[tok] += 1
        for h in c_heads[:25]:
            comp_headings_rows.append({"Competitor URL": c_norm, "Heading / Subtopic": h})
    if valid_comps == 0:
        return None, None, "Could not fetch any competitor URLs."
    gap_rows = []
    for topic, total_freq in comp_total.most_common(220):
        your_freq = your_counts.get(topic, 0)
        if your_freq == 0 and total_freq >= 2:
            priority = "🔥 High Priority Gap" if comp_coverage[topic] > 1 else "⚡ Topic Opportunity"
            gap_rows.append({
                "Missing Topic / Keyword": topic,
                "Type": "2-Word Phrase" if " " in topic else "Topic Keyword",
                "Competitor Mentions": total_freq,
                "Competitors Covering": f"{comp_coverage[topic]}/{valid_comps}",
                "Your Mentions": your_freq,
                "Priority": priority,
            })
    gap_df = pd.DataFrame(gap_rows)
    headings_df = pd.DataFrame(comp_headings_rows)
    return gap_df, headings_df, None

# =========================================================
# 11F. SERP HISTORY TRACKER & KEYWORD DIFFICULTY
# =========================================================
def _fetch_ddg_serp_v17(keyword: str, delay=DEFAULT_DELAY):
    time.sleep(max(0.2, float(delay)))
    query = requests.utils.quote(clean_text(keyword))
    url = f"https://html.duckduckgo.com/html/?q={query}"
    soup, _, err = fetch_soup(url, delay=0.1, timeout=14)
    if not soup:
        return [], err or "Could not fetch SERP results."
    items = []
    for body in soup.find_all("div", class_="result__body")[:30]:
        a_title = body.find("a", class_="result__a")
        a_url = body.find("a", class_="result__url")
        title = clean_text(a_title.get_text(" ", strip=True)) if a_title else ""
        raw_u = clean_text(a_url.get_text(" ", strip=True)) if a_url else ""
        if not raw_u and a_title and a_title.get("href"):
            raw_u = a_title["href"]
        if title or raw_u:
            items.append({"title": title, "url": raw_u})
    return items, None

def track_serp_position_v17(keyword: str, target_domain: str, delay=DEFAULT_DELAY):
    target_root = get_root_domain(target_domain)
    if not target_root:
        return None, "Please enter a valid target domain."
    results, err = _fetch_ddg_serp_v17(keyword, delay=delay)
    if err:
        return None, err
    if not results:
        return None, "No organic SERP results returned (rate limit or empty query)."
    rank = None
    matched_url = "Not in Top 30"
    matched_title = ""
    for idx, res in enumerate(results, start=1):
        res_root = get_root_domain(res["url"])
        if res_root == target_root or target_root in res["url"].lower():
            rank = idx
            matched_url = res["url"]
            matched_title = res["title"]
            break
    entry = {
        "Timestamp": datetime.now().strftime("%Y-%m-%d %H:%M"),
        "Keyword": clean_text(keyword),
        "Target Domain": target_root,
        "Position": rank if rank is not None else 100,
        "Rank Label": f"#{rank}" if rank is not None else "Not in Top 30",
        "Matched URL": matched_url,
        "SERP Title": matched_title[:100],
    }
    return entry, None

def score_keyword_difficulty_v17(keyword: str, delay=DEFAULT_DELAY):
    clean_kw = clean_text(keyword)
    results, err = _fetch_ddg_serp_v17(clean_kw, delay=delay)
    if err:
        return None, err
    top10 = results[:10]
    if not top10:
        return None, "Could not parse Top 10 SERP competitors."
    kw_tokens = [t for t in re.findall(r"[a-z0-9]+", clean_kw.lower()) if t not in STOP_WORDS]
    exact_title_matches = 0
    root_home_count = 0
    high_auth_hits = 0
    comp_rows = []
    for idx, item in enumerate(top10, start=1):
        title = item["title"]
        raw_u = item["url"]
        root_dom = get_root_domain(raw_u) or raw_u.split("/")[0].lower()
        title_low = title.lower()
        exact_match = bool(kw_tokens) and all(t in title_low for t in kw_tokens)
        if exact_match:
            exact_title_matches += 1
        stripped_path = raw_u.split("://")[-1].strip("/")
        if "/" not in stripped_path:
            root_home_count += 1
        if root_dom in AUTHORITY_DOMAINS_V17:
            high_auth_hits += 1
        comp_rows.append({
            "Rank": idx,
            "Root Domain": root_dom,
            "SERP URL": raw_u,
            "Page Title": title[:85],
            "Exact Kw in Title": "Yes" if exact_match else "No",
            "Authority Domain": "Yes" if root_dom in AUTHORITY_DOMAINS_V17 else "No",
        })
    short_kw_penalty = max(0, (4 - max(1, len(kw_tokens))) * 7)
    kd_score = min(100, (exact_title_matches * 5) + (high_auth_hits * 11) + (root_home_count * 6) + short_kw_penalty)
    if kd_score >= 70:
        verdict = "🔴 Very Hard (High Authority & Links Needed)"
    elif kd_score >= 40:
        verdict = "🟡 Medium (Strong Content + Targeted Backlinks)"
    else:
        verdict = "🟢 Easy (Low Competition / Quick Win)"
    return {
        "keyword": clean_kw,
        "kd_score": kd_score,
        "verdict": verdict,
        "exact_matches": exact_title_matches,
        "high_auth_hits": high_auth_hits,
        "comp_df": pd.DataFrame(comp_rows),
    }, None

# =========================================================
# 12. FILE PARSER & DISTINCT EXPORT HELPERS
# =========================================================
ILLEGAL_XL = re.compile(r"[\000-\010\013\014\016-\037]")

def parse_uploaded_urls(uploaded_file):
    raw = uploaded_file.getvalue()
    file_name = (uploaded_file.name or "").lower()
    if file_name.endswith(".csv"):
        try:
            df = pd.read_csv(io.BytesIO(raw), dtype=str, encoding="utf-8-sig")
            url_col = next((c for c in df.columns if "url" in c.lower()), df.columns[0])
            values = df[url_col].dropna().astype(str).tolist()
        except Exception:
            values = raw.decode("utf-8", errors="ignore").splitlines()
    else:
        values = raw.decode("utf-8", errors="ignore").splitlines()
    return parse_raw_url_list(values)

def dataframe_to_excel(df: pd.DataFrame, sheet_name="Results") -> bytes:
    df = df.copy()
    for col in df.select_dtypes(include="object").columns:
        df[col] = df[col].map(lambda v: ILLEGAL_XL.sub("", v) if isinstance(v, str) else v)
    output = io.BytesIO()
    clean_sheet = (sheet_name or "Results")[:31]
    with pd.ExcelWriter(output, engine="openpyxl") as writer:
        df.to_excel(writer, index=False, sheet_name=clean_sheet)
        ws = writer.sheets[clean_sheet]
        ws.freeze_panes = "A2"
        if not df.empty and len(df.columns) > 0:
            ws.auto_filter.ref = ws.dimensions
        for col_cells in ws.columns:
            max_len = max((len(str(cell.value or "")) for cell in col_cells), default=12)
            ws.column_dimensions[col_cells[0].column_letter].width = min(max(max_len + 3, 14), 55)
    return output.getvalue()

def dataframe_to_txt(df: pd.DataFrame, title: str) -> bytes:
    lines = [title, "=" * len(title), "Generated: " + datetime.now().strftime("%Y-%m-%d %H:%M:%S"), ""]
    if df.empty:
        lines.append("No results.")
    else:
        lines.extend(df.fillna("").astype(str).to_string(index=False).splitlines())
    return "\n".join(lines).encode("utf-8")

def render_export_buttons(
    df: pd.DataFrame,
    filename: str,
    title: str,
    key_prefix: str = "exp",
    section_label: str = "Export / Copy Results",
    box_class: str = "",
    btn_labels: tuple = ("⬇️ Download Excel (.xlsx)", "⬇️ Download Notepad (.txt)", "⬇️ Download CSV (.csv)"),
    show_copy_box: bool = True,
):
    if df is None:
        return
    if box_class:
        st.markdown(f'<div class="{box_class}"><strong>{section_label}</strong></div>', unsafe_allow_html=True)
    else:
        st.markdown(f"#### {section_label}")
    excel_data = dataframe_to_excel(df, title)
    txt_data = dataframe_to_txt(df, title)
    csv_data = df.to_csv(index=False).encode("utf-8-sig")
    col1, col2, col3 = st.columns(3)
    col1.download_button(
        btn_labels[0], excel_data, f"{filename}.xlsx",
        "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
        use_container_width=True, key=f"{key_prefix}_xlsx_{filename}",
    )
    col2.download_button(
        btn_labels[1], txt_data, f"{filename}.txt", "text/plain",
        use_container_width=True, key=f"{key_prefix}_txt_{filename}",
    )
    col3.download_button(
        btn_labels[2], csv_data, f"{filename}.csv", "text/csv",
        use_container_width=True, key=f"{key_prefix}_csv_{filename}",
    )
    if show_copy_box:
        with st.expander("📋 Quick Copy Results (CSV Preview)", expanded=False):
            st.code(df.head(200).to_csv(index=False), language=None)
            if len(df) > 200:
                st.caption(f"Preview: first 200 of {len(df)} rows. Download the file for the full data.")

# =========================================================
# 13. SIMPLIFIED 1-CLICK EMAIL REPORT SENDER
# =========================================================
def send_report_email(recipient, subject, body, attachment_bytes, attachment_filename,
                      smtp_host, smtp_port, smtp_user, smtp_password):
    message = EmailMessage()
    message["Subject"] = subject
    message["From"] = smtp_user
    message["To"] = recipient
    message.set_content(body)
    message.add_attachment(
        attachment_bytes,
        maintype="application",
        subtype="vnd.openxmlformats-officedocument.spreadsheetml.sheet",
        filename=attachment_filename,
    )
    with smtplib.SMTP(smtp_host, int(smtp_port), timeout=30) as server:
        server.starttls()
        server.login(smtp_user, smtp_password)
        server.send_message(message)

def email_report_panel(df: pd.DataFrame, key_prefix: str, default_filename="seo_crawler_report.xlsx"):
    cfg = st.session_state.get("smtp_cfg") or load_smtp_config()
    with st.expander("✉️ Email this report to Customer", expanded=False):
        recipient = st.text_input(
            "Customer / Recipient Email",
            placeholder="client@example.com",
            key=f"{key_prefix}_recipient",
        )
        subject = st.text_input(
            "Email Subject",
            value=f"SEO Smart Crawler Report — {datetime.now().strftime('%Y-%m-%d')}",
            key=f"{key_prefix}_subject",
        )
        has_saved_smtp = bool(cfg.get("smtp_user") and cfg.get("smtp_password"))
        if has_saved_smtp:
            st.caption(f"✅ Sender configured: **{cfg.get('smtp_user')}** (Change anytime in ⚙️ Settings)")
            override = st.checkbox("Override sender SMTP settings for this email", value=False, key=f"{key_prefix}_override")
        else:
            st.warning("⚠️ Sender email not saved yet. Enter once below (or save permanently in ⚙️ Settings):")
            override = True

        if override:
            c1, c2 = st.columns([3, 1])
            smtp_host = c1.text_input("SMTP Host", value=cfg.get("smtp_host", "smtp.gmail.com"), key=f"{key_prefix}_host")
            smtp_port = c2.number_input("Port", min_value=1, max_value=65535, value=int(cfg.get("smtp_port", 587)), key=f"{key_prefix}_port")
            smtp_user = st.text_input("Sender Email", value=cfg.get("smtp_user", ""), key=f"{key_prefix}_user")
            smtp_password = st.text_input("SMTP App Password", value=cfg.get("smtp_password", ""), type="password", key=f"{key_prefix}_password")
        else:
            smtp_host = cfg.get("smtp_host", "smtp.gmail.com")
            smtp_port = int(cfg.get("smtp_port", 587))
            smtp_user = cfg.get("smtp_user", "")
            smtp_password = cfg.get("smtp_password", "")

        if st.button("📨 Send Report Now", key=f"{key_prefix}_send", type="primary"):
            if not recipient.strip():
                st.error("Please enter the customer's email address.")
            elif not EMAIL_FORMAT_REGEX.fullmatch(recipient.strip()):
                st.error("Please enter a valid customer email address.")
            elif not all([smtp_user, smtp_password]):
                st.error("Please configure your Sender Email & App Password in Settings (or check Override above).")
            else:
                try:
                    send_report_email(
                        recipient.strip(),
                        subject,
                        "Hello,\n\nPlease find your attached SEO Smart Crawler report.\n\nBest regards,",
                        dataframe_to_excel(df, "Report"),
                        default_filename,
                        smtp_host.strip(),
                        int(smtp_port),
                        smtp_user.strip(),
                        smtp_password,
                    )
                    st.success(f"✅ Report successfully sent to {recipient.strip()}!")
                except Exception as exc:
                    st.error(f"Email sending failed: {str(exc)[:300]}")

# =========================================================
# 14. EMAIL ENGINE V21 (slow, deep, multi-page)
# =========================================================
# Ye engine har site ke Homepage, Contact, Terms, Privacy, About, Support
# aur Advertise pages ko ek ek karke (delay ke saath) scan karta hai.
# Emails teen groups mein jaati hain:
#   1. Same Domain   -> website ke apne domain ki emails (info@site.com)
#   2. Gmail / Free  -> gmail, yahoo, outlook, hotmail etc.
#   3. Other Domain  -> kisi aur domain ki emails
# =========================================================
V21_TIMEOUT = (10, 25)
V21_MAX_SITEMAP_URLS = 40
V21_CORE_KINDS = ["Contact Us", "Terms of Service", "Privacy Policy", "About", "Support", "Advertise / Partner"]
V21_KIND_PRIORITY = {
    "Contact Us": 0, "Terms of Service": 1, "Privacy Policy": 2,
    "About": 3, "Support": 4, "Advertise / Partner": 5, "Other": 9,
}
V21_KIND_PATTERNS = [
    ("Contact Us", r"contact|get-in-touch|get in touch|reach-us|reach us"),
    ("Terms of Service", r"terms|conditions|\btos\b|legal|impressum|imprint|disclaimer"),
    ("Privacy Policy", r"privacy|gdpr|cookie"),
    ("About", r"about|who-we-are|who we are|our-story|our story|our-team|\bteam\b|company"),
    ("Support", r"support|help"),
    ("Advertise / Partner", r"advertis|write-for-us|write for us|guest|partner|press|media|contribute|sponsor"),
]
V21_FALLBACK_PATHS = {
    "Contact Us": ["/contact-us", "/contact", "/contactus", "/get-in-touch", "/reach-us"],
    "Terms of Service": ["/terms-of-service", "/terms-and-conditions", "/terms", "/terms-conditions", "/legal", "/impressum"],
    "Privacy Policy": ["/privacy-policy", "/privacy", "/privacy-notice"],
    "About": ["/about-us", "/about", "/aboutus"],
    "Support": ["/support", "/help"],
    "Advertise / Partner": ["/advertise", "/write-for-us", "/partners", "/contribute"],
}

V21_ROLE_CAT = {}

def _v21_reg(cat, words):
    for w in words:
        V21_ROLE_CAT[w] = cat

_v21_reg("Info", ["info", "information", "hello", "hi", "hey", "contact", "contactus", "enquiry",
                  "enquiries", "inquiry", "inquiries", "office", "general", "reach", "connect",
                  "newsroom", "mail", "team"])
_v21_reg("Admin", ["admin", "administrator", "administration", "webadmin", "sysadmin", "webmaster",
                   "management", "manager", "owner", "ceo", "founder", "director"])
_v21_reg("Sales", ["sales", "sale", "business", "bizdev", "biz", "deals", "pricing", "orders",
                   "quotes", "shop", "store"])
_v21_reg("Marketing", ["marketing", "mktg", "ads", "advertising", "advertise", "partnerships", "partner",
                       "partners", "collab", "collaborations", "media", "press", "pr", "brand", "promo",
                       "promotions", "sponsor", "sponsorship", "writeforus", "guestpost", "guest",
                       "editorial", "editor", "content", "blog", "news", "writers", "contributors",
                       "submissions"])
_v21_reg("Support", ["support", "help", "helpdesk", "customercare", "customerservice", "care", "service"])

V21_CAT_RANK = {"Info": 0, "Admin": 1, "Sales": 2, "Names": 3, "Marketing": 4, "Other": 5, "Support": 6}

V21_BLOCKED_LOCAL = {
    "noreply", "no-reply", "donotreply", "do-not-reply", "mailer-daemon", "postmaster", "bounce",
    "unsubscribe", "privacy", "terms", "tos", "legal", "gdpr", "dmca", "copyright", "abuse",
    "security", "billing", "invoice", "invoices", "cookie", "cookies", "password", "reset",
    "subscribe", "subscription", "membership", "donations", "donate", "giving", "moderation",
    "example", "test", "user", "username", "your", "email", "name",
}
V21_BAD_DOMAINS = {
    "example.com", "example.org", "example.net", "domain.com", "email.com", "test.com",
    "yourdomain.com", "yoursite.com", "sentry.io", "wixpress.com", "godaddy.com",
    "cloudflare.com", "w3.org", "schema.org", "localhost", "mysite.com", "sampledomain.com",
    "jquery.com", "bootstrapcdn.com", "fontawesome.com",
}
V21_BAD_TLDS = {
    "png", "jpg", "jpeg", "gif", "webp", "svg", "css", "js", "woff", "woff2", "ttf",
    "ico", "pdf", "php", "html", "htm", "xml", "json", "map",
}

_V21_OBF_AT = re.compile(r"\s*[\[\(\{<]\s*(?:at|@)\s*[\]\)\}>]\s*", re.I)
_V21_OBF_DOT = re.compile(r"\s*[\[\(\{<]\s*(?:dot|\.)\s*[\]\)\}>]\s*", re.I)
_V21_WORD_AT = re.compile(r"(?<=[a-z0-9._-])\s+at\s+(?=[a-z0-9-]+(?:\s+dot\s+|\.)[a-z]{2,})", re.I)
_V21_WORD_DOT = re.compile(r"(?<=[a-z0-9-])\s+dot\s+(?=[a-z]{2,12}\b)", re.I)
_V21_AT_SPACES = re.compile(r"(?<=[a-z0-9])\s*@\s*(?=[a-z0-9])", re.I)

def v21_normalize(text):
    t = unicodedata.normalize("NFKC", str(text or ""))
    t = unescape(t)
    t = re.sub(r"\\u0040|%40", "@", t, flags=re.I)
    t = re.sub(r"\\u002e|%2e", ".", t, flags=re.I)
    t = re.sub(r"[\"']\s*\+\s*[\"']", "", t)
    t = _V21_OBF_AT.sub("@", t)
    t = _V21_OBF_DOT.sub(".", t)
    t = _V21_WORD_AT.sub("@", t)
    t = _V21_WORD_DOT.sub(".", t)
    t = _V21_AT_SPACES.sub("@", t)
    return t

def v21_kind(text):
    s = (text or "").lower()
    for kind, pat in V21_KIND_PATTERNS:
        if re.search(pat, s):
            return kind
    return "Other"

def v21_is_valid(email):
    if not email or len(email) > 254 or email.count("@") != 1:
        return False
    if not EMAIL_FORMAT_REGEX.fullmatch(email):
        return False
    local, domain = email.split("@")
    if len(local) < 2 or len(local) > 64:
        return False
    base = re.split(r"[._+\-]", local)[0]
    if local in V21_BLOCKED_LOCAL or base in V21_BLOCKED_LOCAL:
        return False
    tld = domain.rsplit(".", 1)[-1]
    if not tld.isalpha() or not (2 <= len(tld) <= 12) or tld in V21_BAD_TLDS:
        return False
    if get_root_domain(domain) in V21_BAD_DOMAINS:
        return False
    if re.fullmatch(r"[0-9a-f]{20,}", local):
        return False
    return True

_V21_MX_CACHE = {}

def v21_domain_deliverable(domain):
    """Free-mail aur same-site domains ko check nahi karte. Baaki domains ka MX check (dnspython ho to)."""
    root = get_root_domain(domain)
    if root in FREE_MAIL_DOMAINS or _dns_resolver is None:
        return True
    if root in _V21_MX_CACHE:
        return _V21_MX_CACHE[root]
    ok = True
    try:
        _dns_resolver.resolve(root, "MX", lifetime=4)
    except Exception:
        try:
            _dns_resolver.resolve(root, "A", lifetime=4)
        except Exception as exc:
            if type(exc).__name__ == "NXDOMAIN":
                ok = False
    _V21_MX_CACHE[root] = ok
    return ok

def _v21_find(text):
    out = {}
    if not text:
        return out
    text = str(text)
    plain = {m.strip(".,;:()[]{}<>\"'").lower() for m in EMAIL_REGEX.findall(text)}
    for m in EMAIL_REGEX.findall(v21_normalize(text)):
        em = m.strip(".,;:()[]{}<>\"'").lower()
        if v21_is_valid(em):
            out[em] = em not in plain
    return out

def v21_extract(soup, raw_html=""):
    """Returns {email: method}."""
    found = {}
    if soup is None:
        return found

    def add(text, method):
        for em, obf in _v21_find(text).items():
            found.setdefault(em, method + (" (obfuscated)" if obf else ""))

    add(soup.get_text(" ", strip=True), "Visible text")
    add(soup.get_text("", strip=False), "Split-tag text")
    for a in soup.find_all(["a", "area"], href=True):
        href = a["href"].strip()
        low = href.lower()
        if low.startswith("mailto:"):
            add(unquote(href[7:].split("?", 1)[0]), "mailto link")
        elif "/cdn-cgi/l/email-protection" in low and "#" in href:
            em = decode_cfemail(href.split("#", 1)[1]).lower()
            if v21_is_valid(em):
                found.setdefault(em, "Cloudflare encoded")
        elif "@" in href or "%40" in low:
            add(unquote(href), "link href")
    for tag in soup.find_all(attrs={"data-cfemail": True}):
        em = decode_cfemail(tag["data-cfemail"]).lower()
        if v21_is_valid(em):
            found.setdefault(em, "Cloudflare encoded")
    for tag in soup.find_all(True):
        for attr, val in tag.attrs.items():
            for v in (val if isinstance(val, list) else [val]):
                if isinstance(v, str) and ("@" in v or re.search(r"\[at\]|\(at\)| at | dot |%40|&#|&commat", v, re.I)):
                    add(v, f"Attribute ({attr})")
    for s in soup.find_all("script"):
        txt = s.string or s.get_text("")
        if txt and ("@" in txt or "\\u0040" in txt or "%40" in txt or re.search(r"\b(at|dot)\b", txt, re.I)):
            add(txt, "Script / JSON-LD")
    for c in soup.find_all(string=lambda t: isinstance(t, Comment)):
        add(str(c), "HTML comment")
    if raw_html:
        add(raw_html, "Raw HTML")
    return found

def v21_confidence(method):
    base = method.replace(" (obfuscated)", "")
    if base in ("Visible text", "mailto link", "Cloudflare encoded"):
        level = 0
    elif base in ("Split-tag text", "Script / JSON-LD", "link href") or base.startswith("Attribute"):
        level = 1
    else:
        level = 2
    if "(obfuscated)" in method:
        level = min(2, level + 1)
    return ["High", "Medium", "Low"][level]

def v21_classify(email, site_root):
    """Returns (role_category, group). group = Same Domain / Gmail / Free Mail / Other Domain."""
    local, domain = email.split("@", 1)
    dom_root = get_root_domain(domain)
    token = local.split("+", 1)[0]
    parts = [p for p in re.split(r"[._\-]", token) if p]
    first = re.sub(r"[^a-z]", "", parts[0]) if parts else ""
    joined = re.sub(r"[^a-z]", "", token)
    cat = V21_ROLE_CAT.get(first) or V21_ROLE_CAT.get(joined)
    if not cat and re.fullmatch(r"[a-z]{2,20}(?:[._\-][a-z]{1,20})?\d{0,3}", token):
        cat = "Names"
    if not cat:
        cat = "Other"
    if dom_root == site_root:
        group = "Same Domain"
    elif dom_root in FREE_MAIL_DOMAINS:
        group = "Gmail / Free Mail"
    else:
        group = "Other Domain"
    return cat, group

def _v21_fetch(url, delay, use_browser=False):
    """Returns (soup, final_url, error). Har request se pehle delay, aur 403/429/503 par ek retry."""
    last_err = "Unknown error"
    for attempt in (1, 2):
        if delay and delay > 0:
            time.sleep(float(delay))
        try:
            r = SESSION.get(url, timeout=V21_TIMEOUT, allow_redirects=True)
            code = r.status_code
            if code in (403, 429, 503) and attempt == 1:
                time.sleep(4.0)
                continue
            if code >= 400:
                return None, None, f"HTTP {code}"
            ct = r.headers.get("Content-Type", "").lower()
            if ct and not any(t in ct for t in ("html", "xml", "text")):
                return None, None, "Non-HTML content"
            if _looks_like_challenge(r.text):
                if use_browser:
                    bs = browser_fetch_soup(url)
                    if bs is not None:
                        return bs, r.url, None
                return None, None, "Bot/Cloudflare challenge"
            return BeautifulSoup(r.content, "html.parser"), r.url, None
        except requests.RequestException as exc:
            last_err = str(exc)[:160]
            time.sleep(2.0)
    return None, None, last_err

def _v21_sitemap_urls(root, delay, use_browser):
    soup, _, _ = _v21_fetch(root + "/sitemap.xml", delay, use_browser)
    if soup is None:
        return []
    out = []
    for loc in soup.find_all("loc"):
        u = normalize_url(clean_text(loc.get_text()))
        if u and same_domain(u, root) and not is_asset(u) and v21_kind(urlparse(u).path) != "Other":
            if u not in out:
                out.append(u)
        if len(out) >= V21_MAX_SITEMAP_URLS:
            break
    return out

def v21_scan_site(website, delay=1.0, use_browser=False, max_pages=25, use_contact_pages=True):
    scan = {
        "emails": {}, "pages": [], "page_log": [], "errors": [], "title": "",
        "is_live": False, "socials": set(), "phones": set(),
        "is_vendor": False, "vendor_reason": "", "kinds": set(), "root_domain": "",
    }
    norm = ensure_url(website)
    if not norm:
        scan["errors"].append("Invalid URL")
        return scan
    host = get_host(norm)

    # 1) Homepage: https -> https www -> http (pehla jo kaam kare)
    home_soup, final_url, err = None, None, "Not tried"
    for cand in (f"https://{host}/", f"https://www.{host}/", f"http://{host}/"):
        home_soup, final_url, err = _v21_fetch(cand, delay, use_browser)
        if home_soup is not None:
            break
    if home_soup is None:
        scan["errors"].append(f"Homepage: {err}")
        scan["page_log"].append(f"Homepage | {norm} | FAILED ({err})")
        return scan

    parsed = urlparse(final_url)
    root = f"{parsed.scheme}://{parsed.netloc}"
    scan["root_domain"] = get_root_domain(final_url)
    scan["is_live"] = True
    visited = set()
    queued = set()
    queue = []  # (priority, depth, kind, url)

    def add_queue(u, kind, depth):
        if u in visited or u in queued:
            return
        queued.add(u)
        queue.append((V21_KIND_PRIORITY.get(kind, 9), depth, kind, u))

    def absorb(url, soup, kind):
        found = v21_extract(soup, str(soup)[:800000])
        new_count = 0
        for em, method in found.items():
            if em not in scan["emails"]:
                scan["emails"][em] = {"page": url, "kind": kind, "method": method}
                new_count += 1
        scan["pages"].append(f"{kind}: {url}")
        scan["kinds"].add(kind)
        scan["page_log"].append(f"{kind} | {url} | {len(found)} email(s) ({new_count} new) | OK")
        if not scan["title"] and soup.title:
            scan["title"] = clean_text(soup.title.get_text())[:150]
        scan["socials"].update(_extract_socials(soup))
        scan["phones"].update(_extract_phones(soup))
        is_v, reason = detect_vendor_site(soup, "")
        if is_v:
            scan["is_vendor"] = True
            if reason and reason not in scan["vendor_reason"]:
                scan["vendor_reason"] = (scan["vendor_reason"] + "; " + reason).strip("; ")

    def collect_links(page_url, soup, depth):
        if depth >= 2:
            return
        for a in soup.find_all("a", href=True):
            u = normalize_url(urljoin(page_url, a["href"]))
            if not u or is_asset(u) or not same_domain(u, root):
                continue
            kind = v21_kind(clean_text(a.get_text(" ", strip=True)) + " " + urlparse(u).path)
            if kind != "Other":
                add_queue(u, kind, depth + 1)

    home_key = normalize_url(final_url) or final_url
    visited.add(home_key)
    absorb(final_url, home_soup, "Homepage")

    if not use_contact_pages:
        return scan

    collect_links(final_url, home_soup, 0)

    # 2) Sitemap se Contact / Terms / Privacy / About URLs
    for u in _v21_sitemap_urls(root, delay, use_browser):
        add_queue(u, v21_kind(urlparse(u).path), 1)

    # 3) Queue ko priority ke hisaab se scan karo
    while queue and len(visited) < max_pages:
        queue.sort(key=lambda x: (x[0], x[1]))
        _, depth, kind, u = queue.pop(0)
        key = normalize_url(u) or u
        if key in visited:
            continue
        visited.add(key)
        s, fu, e = _v21_fetch(u, delay, use_browser)
        if s is None:
            scan["page_log"].append(f"{kind} | {u} | - | FAILED ({e})")
            continue
        final_key = normalize_url(fu) or u
        if final_key != key:
            if final_key in visited:
                continue
            visited.add(final_key)
        absorb(fu or u, s, kind)
        collect_links(fu or u, s, depth)

    # 4) Jo core pages abhi tak nahi mile, unke fallback paths try karo
    for kind in V21_CORE_KINDS:
        if kind in scan["kinds"] or len(visited) >= max_pages:
            continue
        for p in V21_FALLBACK_PATHS.get(kind, []):
            u = normalize_url(root + p)
            if not u or u in visited:
                continue
            visited.add(u)
            s, fu, e = _v21_fetch(u, delay, use_browser)
            if s is None:
                scan["page_log"].append(f"{kind} (fallback) | {u} | - | FAILED ({e})")
                continue
            absorb(fu or u, s, kind)
            break

    return scan



# =========================================================
# 14A. EMAIL ENGINE V22 — isolated sessions, smart discovery, parallel pages
# =========================================================
VERSION = "22.0"
V22_TIMEOUT = (8, 22)
V22_PAGE_WORKERS = 5
V22_MAX_SITEMAP_URLS = 120
V22_CORE_KINDS = [
    "Contact Us", "Terms of Service", "Privacy Policy", "About",
    "Advertise / Partner",
]
V22_KIND_PRIORITY = {
    "Contact Us": 0, "Terms of Service": 1, "Privacy Policy": 2,
    "About": 3, "Advertise / Partner": 4, "Our Team": 5, "Careers": 6,
    "Advertiser Information": 7, "Business Inquiries": 8, "Editorial": 9,
}
V22_KIND_PATTERNS = [
    ("Contact Us", r"contact|get-in-touch|get in touch|reach-us|reach us"),
    ("Terms of Service", r"terms|conditions|\btos\b|legal|impressum|imprint|disclaimer"),
    ("Privacy Policy", r"privacy|gdpr"),
    ("Advertiser Information", r"advertiser information|advertising information|media kit|media-kit"),
    ("Business Inquiries", r"business inquiries|business enquiry|business inquiry|business contact|partnership inquiry"),
    ("Advertise / Partner", r"advertis|write-for-us|write for us|guest post|guest-post|partner|contribute|sponsor"),
    ("Our Team", r"our-team|our team|team|staff|leadership"),
    ("Careers", r"career|careers|jobs|join-our-team|work-with-us"),
    ("Editorial", r"editorial|editor|contributors|submissions"),
]
V22_FALLBACK_PATHS = {
    "Contact Us": ["/contact-us", "/contact", "/contactus", "/get-in-touch", "/reach-us"],
    "Terms of Service": ["/terms-and-conditions", "/terms-of-service", "/terms", "/legal"],
    "Privacy Policy": ["/privacy-policy", "/privacy", "/privacy-notice"],
    "About": ["/about-us", "/about", "/aboutus"],
    "Advertise / Partner": ["/advertise", "/advertise-with-us", "/write-for-us", "/partners"],
}
V22_SKIP_WORDS = (
    "login", "log-in", "register", "sign-up", "signup", "cart", "checkout",
    "search", "our-services", "services", "media", "press",
    "support", "help", "helpdesk", "pagination",
)

def v22_kind(text):
    value = (text or "").lower()
    if any(re.search(rf"(?<![a-z]){re.escape(word)}(?![a-z])", value) for word in V22_SKIP_WORDS):
        return "Other"
    for kind, pattern in V22_KIND_PATTERNS:
        if re.search(pattern, value):
            return kind
    return "Other"

def _v22_new_session(proxy_url=""):
    sess = requests.Session()
    sess.headers.update({
        "User-Agent": SESSION.headers.get("User-Agent", "Mozilla/5.0"),
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
    })
    if proxy_url:
        sess.proxies.update({"http": proxy_url, "https": proxy_url})
    # Retry policy is controlled explicitly in _v22_fetch: at most one retry.
    adapter = HTTPAdapter(max_retries=0, pool_connections=8, pool_maxsize=8)
    sess.mount("http://", adapter)
    sess.mount("https://", adapter)
    return sess

def _v22_browser_soup(url, proxy_url="", timeout_ms=25000):
    try:
        from playwright.sync_api import sync_playwright
        with sync_playwright() as p:
            opts = {"headless": True}
            if proxy_url:
                pp = urlparse(proxy_url)
                cfg = {"server": f"{pp.scheme}://{pp.hostname}:{pp.port}"}
                if pp.username:
                    cfg["username"] = unquote(pp.username)
                if pp.password:
                    cfg["password"] = unquote(pp.password)
                opts["proxy"] = cfg
            browser = p.chromium.launch(**opts)
            page = browser.new_page()
            page.goto(url, wait_until="domcontentloaded", timeout=timeout_ms)
            try:
                page.wait_for_load_state("networkidle", timeout=min(5000, timeout_ms))
            except Exception:
                pass
            html = page.content()
            browser.close()
        if _looks_like_challenge(html):
            return None
        return BeautifulSoup(html, "html.parser")
    except Exception:
        return None

def _v22_fetch(url, delay=0, proxy_url="", use_browser=False):
    """One isolated HTTP session per request; maximum one explicit retry."""
    last_error = "Unknown error"
    for attempt in range(2):
        if delay and delay > 0:
            time.sleep(float(delay))
        try:
            with _v22_new_session(proxy_url) as sess:
                response = sess.get(url, timeout=V22_TIMEOUT, allow_redirects=True)
                code = response.status_code
                if code >= 400:
                    # Keep rate-limit and server responses in the failed-page log;
                    # do not rotate/retry automatically (one manual retry is safer).
                    last_error = f"HTTP {code}"
                    break
                content_type = response.headers.get("Content-Type", "").lower()
                if content_type and not any(x in content_type for x in ("html", "xml", "text")):
                    return None, response.url, "Unsupported content type"
                html = response.text
                final_url = response.url
                if _looks_like_challenge(html):
                    last_error = "Bot/Cloudflare challenge"
                    break
                return BeautifulSoup(response.content, "html.parser"), final_url, None
        except requests.RequestException as exc:
            last_error = str(exc)[:180]
            if attempt == 0:
                continue
            break
    if use_browser:
        browser_soup = _v22_browser_soup(url, proxy_url=proxy_url)
        if browser_soup is not None:
            return browser_soup, url, None
    return None, None, last_error

def _v22_sitemap_candidates(root, delay, proxy_url, use_browser):
    """Read robots.txt sitemap declarations, then standard sitemap.xml; follow index files."""
    candidates, seen_maps, page_urls = [], set(), set()
    robots_url = urljoin(root + "/", "robots.txt")
    robots_soup, robots_final, _ = _v22_fetch(robots_url, 0, proxy_url, False)
    if robots_soup:
        robots_text = robots_soup.get_text("\n", strip=True)
        for line in robots_text.splitlines():
            if line.lower().startswith("sitemap:"):
                sm = normalize_url(line.split(":", 1)[1].strip())
                if sm and same_domain(sm, root):
                    candidates.append(sm)
    standard = normalize_url(root.rstrip("/") + "/sitemap.xml")
    if standard:
        candidates.append(standard)

    # A bounded sitemap index walk prevents crawling arbitrary sitemap archives.
    while candidates and len(seen_maps) < 12 and len(page_urls) < V22_MAX_SITEMAP_URLS:
        sitemap_url = candidates.pop(0)
        if sitemap_url in seen_maps:
            continue
        seen_maps.add(sitemap_url)
        soup, _, err = _v22_fetch(sitemap_url, 0, proxy_url, use_browser)
        if not soup:
            continue
        for loc in soup.find_all("loc"):
            value = normalize_url(clean_text(loc.get_text()))
            if not value or not same_domain(value, root) or is_asset(value):
                continue
            path = urlparse(value).path.lower()
            if "sitemap" in path and len(seen_maps) < 12:
                if value not in seen_maps:
                    candidates.append(value)
                continue
            kind = v22_kind(path)
            if kind != "Other":
                page_urls.add(value)
            if len(page_urls) >= V22_MAX_SITEMAP_URLS:
                break
    return list(page_urls)

def v22_scan_site(website, delay=1.0, use_browser=False, max_pages=25,
                  use_contact_pages=True, proxy_url="", progress_cb=None,
                  cancel_event=None):
    scan = {
        "emails": {}, "pages": [], "page_log": [], "errors": [], "title": "",
        "is_live": False, "socials": set(), "phones": set(),
        "is_vendor": False, "vendor_reason": "", "kinds": set(), "root_domain": "",
    }
    say = progress_cb or (lambda *args, **kwargs: None)
    is_cancelled = lambda: bool(cancel_event and cancel_event.is_set())
    norm = ensure_url(website)
    if not norm:
        scan["errors"].append("Invalid URL")
        return scan

    host = get_host(norm)
    home_soup, final_url, err = None, None, "Not tried"
    # Try normalized host variants until the homepage succeeds; successful homepage is parsed once.
    for candidate in (f"https://{host}/", f"https://www.{host}/", f"http://{host}/"):
        if is_cancelled():
            scan["errors"].append("Skipped by user")
            return scan
        home_soup, final_url, err = _v22_fetch(candidate, delay, proxy_url, use_browser)
        if home_soup is not None:
            break
    if home_soup is None:
        scan["errors"].append(f"Homepage: {err}")
        scan["page_log"].append(f"Homepage | {norm} | FAILED ({err})")
        return scan

    parsed = urlparse(final_url or norm)
    root = f"{parsed.scheme}://{parsed.netloc}"
    scan["root_domain"] = get_root_domain(final_url or norm)
    scan["is_live"] = True
    visited = {normalize_url(final_url or norm) or (final_url or norm)}

    def absorb(page_url, soup, kind):
        found = v21_extract(soup, str(soup)[:800000])
        new_count = 0
        for email, method in found.items():
            if email not in scan["emails"]:
                scan["emails"][email] = {"page": page_url, "kind": kind, "method": method}
                new_count += 1
        scan["pages"].append(f"{kind}: {page_url}")
        scan["kinds"].add(kind)
        scan["page_log"].append(f"{kind} | {page_url} | {len(found)} email(s) ({new_count} new) | OK")
        if not scan["title"] and soup.title:
            scan["title"] = clean_text(soup.title.get_text())[:150]
        scan["socials"].update(_extract_socials(soup))
        scan["phones"].update(_extract_phones(soup))
        vendor, reason = detect_vendor_site(soup, "")
        if vendor:
            scan["is_vendor"] = True
            if reason and reason not in scan["vendor_reason"]:
                scan["vendor_reason"] = (scan["vendor_reason"] + "; " + reason).strip("; ")

    absorb(final_url or norm, home_soup, "Homepage")
    if not use_contact_pages or is_cancelled():
        return scan

    discovered = {}
    def add_candidate(url, anchor_text=""):
        clean = normalize_url(url)
        if not clean or not same_domain(clean, root) or is_asset(clean):
            return
        combined = f"{anchor_text} {urlparse(clean).path}"
        kind = v22_kind(combined)
        if kind != "Other" and clean not in visited:
            discovered.setdefault(clean, kind)

    # One pass over homepage anchors; anchor text and URL are both considered.
    for anchor in home_soup.find_all("a", href=True):
        label = clean_text(anchor.get_text(" ", strip=True)) + " " + clean_text(anchor.get("aria-label", ""))
        add_candidate(urljoin(final_url or norm, anchor["href"]), label)

    # Sitemap discovery is bounded and filtered to approved categories only.
    for sitemap_url in _v22_sitemap_candidates(root, delay, proxy_url, use_browser):
        add_candidate(sitemap_url)

    # Add only the agreed core fallback paths when a category has no discovered URL.
    found_kinds = set(discovered.values())
    for kind in V22_CORE_KINDS:
        if kind in found_kinds:
            continue
        for path in V22_FALLBACK_PATHS.get(kind, []):
            candidate = normalize_url(root.rstrip("/") + path)
            if candidate and candidate not in visited and candidate not in discovered:
                discovered[candidate] = kind
                break

    ordered = sorted(discovered.items(), key=lambda item: (V22_KIND_PRIORITY.get(item[1], 99), item[0]))
    ordered = ordered[:max(0, int(max_pages) - len(visited))]
    say("queue", {"pending": len(ordered), "completed": 1, "current_url": final_url or norm})

    # Parallel page fetches; extraction is absorbed as soon as each response arrives.
    max_workers = max(1, min(V22_PAGE_WORKERS, len(ordered) or 1))
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        futures = {}
        for url, kind in ordered:
            if is_cancelled():
                break
            futures[pool.submit(_v22_fetch, url, delay, proxy_url, use_browser)] = (url, kind)
        completed = 1
        for future in as_completed(futures):
            url, kind = futures[future]
            if is_cancelled():
                scan["page_log"].append(f"{kind} | {url} | - | SKIPPED")
                continue
            try:
                soup, final_page_url, page_error = future.result()
            except Exception as exc:
                soup, final_page_url, page_error = None, None, str(exc)[:180]
            completed += 1
            if soup is None:
                scan["page_log"].append(f"{kind} | {url} | - | FAILED ({page_error})")
                scan["errors"].append(f"{kind}: {url} — {page_error}")
            else:
                final_page_url = final_page_url or url
                final_key = normalize_url(final_page_url) or final_page_url
                if final_key not in visited:
                    visited.add(final_key)
                    absorb(final_page_url, soup, kind)
            say("page", {
                "completed": completed, "pending": max(0, len(ordered) + 1 - completed),
                "current_url": url, "emails_found": len(scan["emails"]),
            })
    if is_cancelled():
        scan["errors"].append("Skipped by user; partial results preserved")
    return scan

# V22 keeps the public scanner name used by the existing UI and other tools.
def v21_scan_site(website, delay=1.0, use_browser=False, max_pages=25,
                  use_contact_pages=True, proxy_url="", progress_cb=None,
                  cancel_event=None):
    return v22_scan_site(
        website, delay=delay, use_browser=use_browser, max_pages=max_pages,
        use_contact_pages=use_contact_pages, proxy_url=proxy_url,
        progress_cb=progress_cb, cancel_event=cancel_event,
    )


def v21_build_record(website, scan, extra=None):
    site_root = scan.get("root_domain") or get_root_domain(website)
    is_live = bool(scan.get("is_live"))
    is_vendor = bool(scan.get("is_vendor"))

    rows = []
    for em, meta in scan["emails"].items():
        if not v21_domain_deliverable(em.split("@", 1)[1]):
            continue
        cat, group = v21_classify(em, site_root)
        rows.append({
            "email": em, "cat": cat, "group": group, "rank": V21_CAT_RANK.get(cat, 5),
            "meta": meta, "conf": v21_confidence(meta["method"]),
        })

    group_order = {"Same Domain": 0, "Gmail / Free Mail": 1, "Other Domain": 2}
    conf_rank = {"High": 0, "Medium": 1, "Low": 2}
    rows.sort(key=lambda r: (group_order[r["group"]], r["rank"], conf_rank[r["conf"]], r["email"]))

    def bucket(group=None, cat=None):
        return [
            r["email"] for r in rows
            if (group is None or r["group"] == group) and (cat is None or r["cat"] == cat)
        ]

    same_all = bucket("Same Domain")
    free_all = bucket("Gmail / Free Mail")
    other_all = bucket("Other Domain")
    best = rows[0] if rows else None
    hidden_count = sum(1 for r in rows if "(obfuscated)" in r["meta"]["method"])

    same_cats = {r["cat"] for r in rows if r["group"] == "Same Domain"}
    if is_vendor:
        quality = "Vendor Site"
    elif same_cats & {"Info", "Admin", "Sales", "Names", "Marketing"}:
        quality = "A • Same Domain Priority"
    elif "Other" in same_cats:
        quality = "B • Same Domain Outreach Role"
    elif "Support" in same_cats:
        quality = "C • Same Domain Support"
    elif free_all:
        quality = "D • Gmail / Free Mail"
    elif other_all:
        quality = "E • Other Domain"
    else:
        quality = "—"

    if not is_live:
        status_label = "Dead Site"
    elif rows:
        status_label = "Found (Vendor Site)" if is_vendor else "Found"
    else:
        status_label = "No public email found"

    kinds = sorted(scan.get("kinds", set()))
    rec = {
        "Website": website,
        "Root Domain": site_root,
        "Site Status": "Live" if is_live else "Dead",
        "Site Type": "Vendor / Guest-Post Site" if is_vendor else "Genuine Site",
        "Quality": quality,
        "Status": status_label,
        "Best Email": best["email"] if best else "",
        "Best Email Group": best["group"] if best else "",
        "Best Email Type": best["cat"] if best else "",
        "Best Email Found On": best["meta"]["page"] if best else "",
        "Best Email Method": best["meta"]["method"] if best else "",
        "Best Email Confidence": best["conf"] if best else "",
        "Info Emails (Same Domain)": ", ".join(bucket("Same Domain", "Info")),
        "Admin Emails (Same Domain)": ", ".join(bucket("Same Domain", "Admin")),
        "Sales Emails (Same Domain)": ", ".join(bucket("Same Domain", "Sales")),
        "Names Emails (Same Domain)": ", ".join(bucket("Same Domain", "Names")),
        "Marketing Emails (Same Domain)": ", ".join(bucket("Same Domain", "Marketing")),
        "Other Role Emails (Same Domain)": ", ".join(bucket("Same Domain", "Other")),
        "Support Emails (Same Domain)": ", ".join(bucket("Same Domain", "Support")),
        "Same Domain Emails (All)": ", ".join(same_all),
        # Preserve the exact page where each same-domain email was first discovered.
        "Same Domain Email Sources": json.dumps({
            r["email"]: r["meta"].get("page", "")
            for r in rows if r["group"] == "Same Domain"
        }, ensure_ascii=False),
        "Gmail / Free Mail Emails": ", ".join(free_all),
        "Other Domain Emails": ", ".join(other_all),
        "Email Count": len(rows),
        "Same Domain Count": len(same_all),
        "Free Mail Count": len(free_all),
        "Other Domain Count": len(other_all),
        "Hidden / Obfuscated Count": hidden_count,
        "Pages Scanned": len(scan.get("pages", [])),
        "Pages Covered": ", ".join(kinds),
        "Page Log": " || ".join(scan.get("page_log", [])),
        "Vendor Signals": scan.get("vendor_reason", ""),
        "Site Title": scan.get("title", ""),
        "Phones": ", ".join(sorted(scan.get("phones", [])))[:300],
        "Social Profiles": " | ".join(sorted(scan.get("socials", [])))[:800],
        "Errors": " | ".join(scan.get("errors", [])[:5]),
        "Scanned At": datetime.now().strftime("%Y-%m-%d %H:%M"),
    }
    if extra:
        rec.update(extra)
    return rec

def v21_self_test():
    """Offline check: python mein is function ko call karke output dekhein."""
    html = """<footer>Write: info [at] acme-shop.com</footer>
    <a href="mailto:Sales@acme-shop.com?subject=hi">x</a>
    <script>var m = "support" + "@" + "acme-shop.com";</script>
    <a href="mailto:contact@gmail.com">g</a>
    <!-- marketing(at)acme-shop(dot)com -->"""
    soup = BeautifulSoup(html, "html.parser")
    print(v21_extract(soup, html))

def decode_cfemail(encoded):
    try:
        key = int(encoded[:2], 16)
        return "".join(chr(int(encoded[i:i + 2], 16) ^ key) for i in range(2, len(encoded), 2))
    except Exception:
        return ""

def _extract_socials(soup):
    socials = set()
    for a in soup.find_all("a", href=True):
        h = a["href"]
        host = get_host(h) if h.startswith("http") else ""
        if host and any(host == d or host.endswith("." + d) for d in SOCIAL_DOMAINS):
            if not any(s in h.lower() for s in SHARE_URL_PATTERNS):
                socials.add(h.split("?")[0])
    return socials

def _extract_phones(soup):
    phones = set()
    for a in soup.find_all("a", href=True):
        if a["href"].lower().startswith("tel:"):
            phones.add(a["href"][4:].strip())
    return phones

def detect_vendor_site(soup, raw_html: str = "") -> tuple[bool, str]:
    if not soup:
        return False, ""
    signals = []
    nav_and_links_text = []
    for a in soup.find_all("a", href=True):
        txt = clean_text(a.get_text(" ", strip=True)).lower()
        href = str(a.get("href") or "").lower()
        if txt:
            nav_and_links_text.append(txt)
        combined = f"{txt} {href}"
        for phrase in VENDOR_GUEST_POST_PHRASES:
            if phrase in combined and phrase not in signals:
                signals.append(phrase)

    body_sample = clean_text(soup.get_text(" ", strip=True))[:15000].lower()
    for phrase in ("guest post", "sponsored post", "write for us", "link insertion", "buy backlinks", "paid post"):
        if phrase in body_sample and phrase not in signals:
            signals.append(phrase)

    nav_blob = " | ".join(nav_and_links_text[:120])
    matched_niches = []
    for niche_name, keywords in MULTI_NICHE_CLUSTERS.items():
        if any(re.search(rf"\b{re.escape(kw)}\b", nav_blob) for kw in keywords):
            matched_niches.append(niche_name)

    if len(matched_niches) >= 4:
        signals.append(f"Multi-niche mix ({len(matched_niches)} niches: {', '.join(matched_niches[:5])})")

    is_vendor = bool(signals)
    return is_vendor, "; ".join(signals[:4])

# =========================================================
# 15. FAST (TOXIC AUDIT) HELPERS — ye purane tools use karte hain
# =========================================================
FAST_TIMEOUT = (4, 7)
FAST_MAX_BYTES = 1_500_000

def _create_fast_session():
    s = requests.Session()
    s.headers.update(SESSION.headers)
    ad = HTTPAdapter(max_retries=Retry(total=1, connect=1, backoff_factor=0.2), pool_connections=80, pool_maxsize=80)
    s.mount("http://", ad)
    s.mount("https://", ad)
    return s

_FAST_LOCAL = threading.local()

def _fast_session():
    if not hasattr(_FAST_LOCAL, "s"):
        _FAST_LOCAL.s = _create_fast_session()
    return _FAST_LOCAL.s

def fast_fetch_soup(url, use_browser=False):
    try:
        r = _fast_session().get(url, timeout=FAST_TIMEOUT, allow_redirects=True, stream=True)
        if r.status_code >= 400:
            r.close()
            if use_browser and r.status_code in (403, 429, 503):
                bs = browser_fetch_soup(url)
                return (bs, None) if bs else (None, f"HTTP {r.status_code}")
            return None, f"HTTP {r.status_code}"
        ct = r.headers.get("Content-Type", "").lower()
        if ct and not any(t in ct for t in ("html", "xml", "text")):
            r.close()
            return None, "Unsupported content type"
        buf, size = [], 0
        for chunk in r.iter_content(65536):
            buf.append(chunk)
            size += len(chunk)
            if size >= FAST_MAX_BYTES:
                break
        r.close()
        html = b"".join(buf).decode(r.encoding or "utf-8", errors="replace")
        if _looks_like_challenge(html):
            if use_browser:
                bs = browser_fetch_soup(url)
                if bs:
                    return bs, None
            return None, "Bot/Cloudflare challenge page detected"
        try:
            return BeautifulSoup(html, "lxml"), None
        except Exception:
            return BeautifulSoup(html, "html.parser"), None
    except requests.exceptions.Timeout:
        return None, "Timeout"
    except Exception as exc:
        return None, str(exc)[:120]

# =========================================================
# 16. SESSION STATE & SCAN HISTORY
# =========================================================
STATE_DEFAULTS = {
    "active_page": "🔗 Backlink Finder",
    "theme_mode": "Dark",
    "plan_tier": "Unlimited",
    "smtp_cfg": load_smtp_config(),
    "backlink_df": None,
    "backlink_verification_df": None,
    "article_df": None,
    "email_df": None,
    "unique_domain_df": None,
    "duplicate_domain_df": None,
    "all_grouped_domain_df": None,
    "domain_summary": None,
    "keyword_df": None,
    "keyword_meta": None,
    "comp_audit_df": None,
    "comp_gap_df": None,
    "comp_anchor_df": None,
    "comp_gap_summary": None,
    "toxic_df": None,
    "disavow_text": "",
    "content_gap_df": None,
    "content_gap_headings_df": None,
    "serp_history_list": [],
    "kd_result": None,
    "backlink_errors": [],
    "scan_history": [],
    "bf_info": None,
    "bf_articles_df": None,
    "bf_fetch_errors": [],
    "bf_editor_ver": 0,
    "email_worker_status": {},
    "email_scan_running": False,
    "email_filter_selected": [],
    "domain_filter_df": None,
    "domain_blacklist": load_domain_blacklist(),
    "domain_filter_label": "",
}
for key, default_val in STATE_DEFAULTS.items():
    if key not in st.session_state:
        st.session_state[key] = default_val

def init_history_db():
    with sqlite3.connect(HISTORY_DB) as conn:
        conn.execute("""CREATE TABLE IF NOT EXISTS scan_history (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            timestamp TEXT NOT NULL,
            tool TEXT NOT NULL,
            target TEXT NOT NULL,
            primary_count INTEGER DEFAULT 0,
            secondary_count INTEGER DEFAULT 0,
            status TEXT DEFAULT 'Completed',
            details TEXT DEFAULT '{}'
        )""")
        conn.commit()

def load_persistent_history(limit=1000):
    try:
        with sqlite3.connect(HISTORY_DB) as conn:
            rows = conn.execute(
                "SELECT timestamp, tool, target, primary_count, secondary_count, status, id "
                "FROM scan_history ORDER BY id DESC LIMIT ?", (limit,)
            ).fetchall()
        return [
            {"Timestamp": r[0], "Tool": r[1], "Target / Input": r[2],
             "Primary Metric": r[3], "Secondary Metric": r[4], "Status": r[5], "ID": r[6]}
            for r in rows
        ]
    except Exception:
        return []

init_history_db()
if not st.session_state.scan_history:
    st.session_state.scan_history = load_persistent_history()

def record_scan_history(tool_name: str, target_summary: str, primary_count: int, secondary_count: int, status="Completed", details=None):
    st.session_state.scan_history.insert(
        0,
        {
            "Timestamp": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "Tool": tool_name,
            "Target / Input": target_summary[:100],
            "Primary Metric": primary_count,
            "Secondary Metric": secondary_count,
            "Status": status,
        },
    )
    st.session_state.scan_history = st.session_state.scan_history[:1000]
    try:
        with sqlite3.connect(HISTORY_DB) as conn:
            conn.execute(
                "INSERT INTO scan_history(timestamp, tool, target, primary_count, secondary_count, status, details) "
                "VALUES(?,?,?,?,?,?,?)",
                (st.session_state.scan_history[0]["Timestamp"], tool_name, target_summary[:500],
                 int(primary_count), int(secondary_count), status, json.dumps(details or {})),
            )
            conn.commit()
    except Exception:
        pass

# =========================================================
# 16B. DOMAIN FILTER ENGINE (Include / Exclude • TLD • Junk)
# =========================================================
COMMON_TLD_CHOICES = [
    ".com", ".net", ".org", ".edu", ".gov", ".pk", ".co.uk", ".in",
    ".io", ".info", ".biz", ".co", ".us", ".ae",
]
SHARE_LINK_DOMAINS = {
    "bit.ly", "goo.gl", "t.co", "ow.ly", "tinyurl.com", "buff.ly", "lnkd.in",
    "wa.me", "addthis.com", "sharethis.com", "addtoany.com", "is.gd", "rebrand.ly",
}
PLATFORM_DOMAINS = {
    "google.com", "apple.com", "microsoft.com", "amazon.com", "wordpress.com",
    "wordpress.org", "wp.com", "blogspot.com", "wixsite.com", "medium.com",
    "github.com", "cloudflare.com", "w3.org", "schema.org", "gravatar.com",
    "wikipedia.org", "archive.org",
}
WA_DOCS_DOMAINS = {
    "whatsapp.com", "api.whatsapp.com", "chat.whatsapp.com", "web.whatsapp.com", "wa.me", "wa.link",
    "docs.google.com", "drive.google.com", "sheets.google.com", "slides.google.com", "forms.gle",
    "forms.google.com", "dropbox.com", "1drv.ms", "onedrive.live.com", "docdroid.net", "scribd.com",
    "slideshare.net", "notion.so", "notion.site", "docs.microsoft.com", "office.com",
}
WA_DOCS_GROUP = "WhatsApp & Docs / file-sharing links"
JUNK_DOMAIN_GROUPS = {
    WA_DOCS_GROUP: WA_DOCS_DOMAINS,
    "Social media": SOCIAL_DOMAINS,
    "Free mail (gmail, yahoo, outlook...)": FREE_MAIL_DOMAINS,
    "Share links & URL shorteners": SHARE_LINK_DOMAINS,
    "Big platforms / infra": PLATFORM_DOMAINS,
}

def _df_host(value) -> str:
    """Host from a URL, bare domain or email address ('' if not found)."""
    text = str(value or "").strip().lower()
    if not text or text in ("nan", "none"):
        return ""
    if "@" in text and "://" not in text:
        text = text.rsplit("@", 1)[1]
    return get_host(text)

def _host_in_set(host: str, domain_set) -> bool:
    """True if host or any parent domain of it is in domain_set (subdomains included)."""
    if not host or not domain_set:
        return False
    parts = host.split(".")
    return any(".".join(parts[i:]) in domain_set for i in range(len(parts) - 1))

def parse_domain_list(raw) -> set:
    """'example.com, https://www.foo.com/x, *.bar.com' -> {'example.com','foo.com','bar.com'}"""
    out = set()
    for tok in re.split(r"[\s,;|]+", str(raw or "")):
        tok = tok.strip().strip("'\"").lstrip("*.")
        if not tok:
            continue
        host = _df_host(tok)
        if host and "." in host:
            out.add(host)
    return out

def parse_tld_list(items) -> set:
    """['.com', 'pk', '*.co.uk'] -> {'com','pk','co.uk'}"""
    out = set()
    for item in items:
        for tok in re.split(r"[\s,;|]+", str(item or "")):
            tok = tok.strip().lower().lstrip("*.").strip(".")
            if tok and re.fullmatch(r"[a-z0-9-]+(?:\.[a-z0-9-]+)*", tok):
                out.add(tok)
    return out

def domain_filter_check(value, cfg):
    """Return (keep: bool, reason: str).
    Priority: My blacklist > Exclude list > Junk groups > TLD rule > Include list."""
    if not cfg or not cfg.get("active"):
        return True, ""
    raw = str(value or "")
    host = _df_host(raw)
    if not host:
        # A domain we cannot read can never satisfy a whitelist.
        return (False, "No readable domain") if cfg.get("include") else (True, "")
    if cfg.get("blacklist") and _host_in_set(host, cfg["blacklist"]):
        return False, "My blacklist"
    if cfg.get("exclude") and _host_in_set(host, cfg["exclude"]):
        return False, "Excluded domain"
    for group in cfg.get("junk", []):
        if _host_in_set(host, JUNK_DOMAIN_GROUPS.get(group, set())):
            return False, f"Junk: {group}"
        if group.startswith("Share links") and "://" in raw:
            low = raw.lower()
            if any(p in low for p in SHARE_URL_PATTERNS):
                return False, f"Junk: {group}"
    tlds, mode = cfg.get("tlds", set()), cfg.get("tld_mode", "off")
    if mode == "exclude":
        # Protected TLDs (.com / .pk by default) are never removed by the TLD rule.
        tlds = tlds - cfg.get("protect_tlds", set())
    if tlds and mode != "off":
        matched = any(host.endswith("." + t) for t in tlds)
        if mode == "only" and not matched:
            return False, "TLD not allowed"
        if mode == "exclude" and matched:
            return False, "TLD blocked"
    if cfg.get("include") and not _host_in_set(host, cfg["include"]):
        return False, "Not in include list"
    return True, ""

def filter_urls_by_domain(urls, cfg):
    """Filter a list of URLs. Returns (kept_urls, skipped=[(url, reason), ...])."""
    kept, skipped = [], []
    for u in urls:
        ok, why = domain_filter_check(u, cfg)
        if ok:
            kept.append(u)
        else:
            skipped.append((u, why))
    return kept, skipped

def apply_domain_filter_df(df, cfg, columns):
    """Filter a DataFrame row-wise using the first non-empty column from `columns`.
    Returns (filtered_df, Counter_of_removal_reasons)."""
    reasons = Counter()
    if df is None or df.empty or not cfg or not cfg.get("active"):
        return df, reasons
    cols = [c for c in columns if c in df.columns]
    if not cols:
        return df, reasons
    keep = []
    for row in df[cols].astype(str).itertuples(index=False):
        value = next((v for v in row if v.strip() not in ("", "nan", "None")), "")
        ok, why = domain_filter_check(value, cfg)
        keep.append(ok)
        if not ok:
            reasons[why] += 1
    return df[keep], reasons

def format_filter_reasons(reasons) -> str:
    return " • ".join(f"{k}: {v}" for k, v in reasons.most_common())

def render_filtered_list_block(df, key_prefix, filename, title):
    """Visible copy box + plain-list download + full table export for a URL result table."""
    if df is None or df.empty:
        st.info("Is list mein abhi koi entry nahi hai.")
        return
    fmt = st.radio("📋 Copy format", ["URLs", "Root domains (unique)"], horizontal=True, key=f"{key_prefix}_copy_fmt")
    if fmt == "URLs":
        values = df["URL"].astype(str).tolist()
    else:
        values = list(dict.fromkeys(df["Root Domain"].astype(str)))
    values = [v for v in values if v.strip()]
    text = "\n".join(values)
    st.markdown(f"**📋 Copy list ({len(values)})** — box ke top-right corner mein copy icon dabayein")
    try:
        st.code(text, language=None, height=220)
    except TypeError:
        st.code(text, language=None)
    st.download_button(
        f"⬇️ Download {fmt} list (.txt)", text.encode("utf-8"), f"{filename}_list.txt", "text/plain",
        use_container_width=True, key=f"{key_prefix}_plain_txt",
    )
    render_export_buttons(df, filename, title, key_prefix=key_prefix, show_copy_box=False)

def add_to_blacklist(domains) -> int:
    cur = set(st.session_state.domain_blacklist)
    new = {d for d in domains if d} - cur
    if new:
        merged = sorted(cur | new)
        st.session_state.domain_blacklist = merged
        save_domain_blacklist(merged)
    return len(new)

def remove_from_blacklist(domains) -> int:
    cur = set(st.session_state.domain_blacklist)
    gone = cur & set(domains)
    if gone:
        merged = sorted(cur - gone)
        st.session_state.domain_blacklist = merged
        save_domain_blacklist(merged)
    return len(gone)

def bl_cb_add_text(text_key):
    new = parse_domain_list(st.session_state.get(text_key, ""))
    n = add_to_blacklist(new)
    st.session_state["bl_msg"] = (
        f"✅ {n} naye domain(s) blacklist mein add hue." if new else "Koi valid domain nahi mila."
    )
    st.session_state[text_key] = ""

def bl_cb_add_picked(pick_key):
    n = add_to_blacklist(set(st.session_state.get(pick_key, [])))
    st.session_state["bl_msg"] = f"✅ {n} domain(s) blacklist mein add hue. Naye result ke liye filter dobara Apply karein."
    st.session_state[pick_key] = []

def bl_cb_remove_picked(pick_key):
    n = remove_from_blacklist(set(st.session_state.get(pick_key, [])))
    st.session_state["bl_msg"] = f"✅ {n} domain(s) blacklist se hata diye."
    st.session_state[pick_key] = []

def bl_cb_clear():
    n = remove_from_blacklist(set(st.session_state.domain_blacklist))
    st.session_state["bl_msg"] = f"✅ Poori blacklist clear ho gayi ({n} domains)."

def render_domain_filter_panel(key_prefix, title="🌐 Domain Filter (Include / Exclude • TLD • Junk)", expanded=False, help_text=""):
    """Renders the filter UI inside an expander and returns the cfg dict."""
    with st.expander(title, expanded=expanded):
        st.caption(help_text or "Priority: My blacklist → Exclude list → Junk domains → TLD rule → Include list. Subdomains automatically cover hote hain (example.com = blog.example.com).")
        c1, c2 = st.columns(2)
        with c1:
            inc_raw = st.text_area(
                "✅ Include list (sirf yehi domains rakho)", height=110, key=f"{key_prefix}_dom_inc",
                placeholder="example.com\nanother.com\n(khali = sab allowed)",
            )
        with c2:
            exc_raw = st.text_area(
                "⛔ Exclude list (ye domains hata do)", height=110, key=f"{key_prefix}_dom_exc",
                placeholder="spam-site.com\nbadblog.net",
            )
        t1, t2 = st.columns([1, 2])
        with t1:
            tld_label = st.radio(
                "TLD rule", ["Off", "Sirf ye TLDs rakho", "Ye TLDs hata do"],
                key=f"{key_prefix}_tld_mode",
            )
        with t2:
            tld_pick = st.multiselect("Common TLDs", COMMON_TLD_CHOICES, key=f"{key_prefix}_tld_pick")
            tld_custom = st.text_input(
                "Custom TLDs (comma separated)", placeholder=".org.pk, .ac.uk", key=f"{key_prefix}_tld_custom",
            )
        junk_pick = st.multiselect(
            "🗑️ Junk domains hatao", list(JUNK_DOMAIN_GROUPS), default=[WA_DOCS_GROUP], key=f"{key_prefix}_junk_pick",
            help="Social, free-mail, share/short links ya big platforms wali entries remove ho jayengi.",
        )
        b1, b2 = st.columns(2)
        with b1:
            use_bl = st.checkbox(
                f"🚫 Meri saved blacklist use karo ({len(st.session_state.domain_blacklist)} domains)",
                value=True, key=f"{key_prefix}_use_bl",
                help="Blacklist '🧹 Domain Filter' tab mein manage hoti hai (add / remove / import).",
            )
        with b2:
            protect_on = st.checkbox(
                "🛡️ .com aur .pk ko TLD rule se kabhi mat hatao", value=True, key=f"{key_prefix}_protect_tld",
                help="'Ye TLDs hata do' mode mein bhi .com aur .pk sites safe rahengi. Sirf aapki blacklist / exclude list se hi hatengi.",
            )
    include, exclude = parse_domain_list(inc_raw), parse_domain_list(exc_raw)
    blacklist = set(st.session_state.domain_blacklist) if use_bl else set()
    protect_tlds = {"com", "pk"} if protect_on else set()
    tlds = parse_tld_list(list(tld_pick) + [tld_custom])
    tld_mode = {"Off": "off", "Sirf ye TLDs rakho": "only", "Ye TLDs hata do": "exclude"}[tld_label]
    return {
        "include": include, "exclude": exclude, "tlds": tlds, "tld_mode": tld_mode,
        "junk": list(junk_pick), "blacklist": blacklist, "protect_tlds": protect_tlds,
        "active": bool(blacklist or include or exclude or junk_pick or (tlds and tld_mode != "off")),
    }

# =========================================================
# 17. SIDEBAR NAVIGATION & SETTINGS
# =========================================================
with st.sidebar:
    st.markdown(
        f"""
        <div class="brand-box">
            <span style="font-size:21px;">🚀</span>
            <span class="brand-title">SEO Smart Crawler <span class="ver-badge">V{VERSION}</span></span>
        </div>
        <div class="plan-pill">∞ Unlimited • Pro Suite</div>
        """,
        unsafe_allow_html=True,
    )
    nav_items = [
        ("🔗 Backlink Finder", "🔗  Backlink Finder"),
        ("🌐 Unique Domain Finder", "🌐  Unique Domain Finder"),
        ("🧹 Domain Filter", "🧹  Domain Filter"),
        ("🔑 Keyword Research", "🔑  Keyword Research"),
        ("⚔️ Competitor Analysis", "⚔️  Competitor Analysis"),
        ("🛡️ Toxic Backlink Audit", "🛡️  Toxic Backlink Audit"),
        ("🧠 Content Gap Analysis", "🧠  Content Gap Analysis"),
        ("📈 SERP History Tracker", "📈  SERP History Tracker"),
        ("🎯 Keyword Difficulty", "🎯  Keyword Difficulty"),
        ("📧 Email Extraction", "📧  Email Extraction"),
        ("🧰 Email Filters", "🧰  Email Filters"),
        ("📊 Reports Center", "📊  Reports Center"),
        ("🕒 Scan History", "🕒  Scan History"),
        ("⚙️ Settings", "⚙️  Settings"),
    ]
    for page_key, btn_label in nav_items:
        is_active = st.session_state.active_page == page_key
        if st.button(
            btn_label, key=f"nav_btn_{page_key}",
            type="primary" if is_active else "secondary", use_container_width=True,
        ):
            st.session_state.active_page = page_key
            st.rerun()
    st.divider()
    st.markdown('<div class="sidebar-section-label">Appearance</div>', unsafe_allow_html=True)
    ap_col1, ap_col2 = st.columns(2)
    with ap_col1:
        theme_choice = st.radio("Theme", ["Dark", "Light"], index=0 if st.session_state.theme_mode == "Dark" else 1)
        st.session_state.theme_mode = theme_choice
    with ap_col2:
        st.markdown('<div class="plan-pill">∞ Unlimited Scans</div>', unsafe_allow_html=True)
    st.session_state.plan_tier = "Unlimited"
    st.divider()
    st.markdown('<div class="sidebar-section-label">Crawler Settings</div>', unsafe_allow_html=True)
    delay = st.slider("Request delay (seconds)", min_value=0.1, max_value=5.0, value=DEFAULT_DELAY, step=0.1)
    use_browser = st.toggle("JavaScript fallback (Playwright)", value=False)
    st.divider()
    st.caption("Respect website terms, robots rules, and request limits.")

apply_theme(st.session_state.theme_mode)
render_hero(VERSION, st.session_state.plan_tier)
plan_limits = TIER_LIMITS[st.session_state.plan_tier]
page = st.session_state.active_page

# =========================================================
# 18. PAGE 1: BACKLINK FINDER
# =========================================================
if page == "🔗 Backlink Finder":
    st.markdown(
        """
        <div class="page-header-wrap">
            <h2 class="page-main-title">🔗 Backlink Discovery &amp; Extraction</h2>
            <p class="page-sub-desc">Category URL do → tool total pages batayega → pages select karo → sirf asal articles se external backlinks extract karo.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    with st.container(border=True):
        st.markdown("### 1. Category URL & Total Pages")
        target_url = st.text_input(
            "Enter Category / Archive URL",
            placeholder="https://example.com/category/technology/",
            key="bf_category_url",
        )
        if st.button("🔎 Detect Total Pages", type="primary", use_container_width=True, key="bf_detect_btn"):
            normalized = ensure_url(target_url)
            if not normalized:
                st.error("Please enter a valid category URL.")
            else:
                status = st.status("Detecting pagination...", expanded=True)
                info, err = detect_total_pages(
                    normalized, delay, use_browser,
                    hard_cap=1000, chain_cap=1000,
                    progress_cb=status.write,
                )
                if not info:
                    status.update(label="Detection failed", state="error", expanded=True)
                    st.error(f"Could not load this URL: {err}")
                else:
                    status.update(label=f"Detected {info['total']} page(s)", state="complete", expanded=False)
                    st.session_state.bf_info = info
                    st.session_state.bf_articles_df = None
                    st.session_state.bf_fetch_errors = []
                    st.session_state.bf_editor_ver += 1
        info = st.session_state.bf_info
        if info:
            m1, m2 = st.columns(2)
            total_label = f"{info['total']}" if info["exact"] else f"{info['total']}+"
            m1.metric("Total Pages Detected", total_label)
            m2.metric("Scan Limit", "Unlimited")
            if info["mode"] == "single":
                st.info("Is category me sirf 1 page mila (koi pagination nahi).")
            if not info["exact"]:
                st.warning("Pages 'Next' button follow kar ke gine gaye aur limit tak pohonch gaye.")
            if info.get("load_more") and info["mode"] == "single":
                st.warning("Ye site 'Load More' / infinite scroll use karti hai. Sidebar me 'JavaScript fallback' on karein.")

    info = st.session_state.bf_info
    if info:
        max_scan = max(1, min(info["total"], plan_limits["max_pages"]))
        sig = abs(hash((info["first_url"], info["total"])))
        with st.container(border=True):
            st.markdown("### 2. Kitne Pages Scan Karne Hain?")
            c1, c2 = st.columns(2)
            with c1:
                p_from = st.number_input("From Page #", min_value=1, max_value=max_scan, value=1, key=f"bf_from_{sig}")
            with c2:
                p_to = st.number_input("To Page #", min_value=1, max_value=max_scan, value=min(3, max_scan), key=f"bf_to_{sig}")
            st.write(f"**Selected: Page {int(p_from)} to {int(p_to)} ({max(0, int(p_to) - int(p_from) + 1)} pages)**")
            if st.button("📥 Fetch Articles from These Pages", type="primary", use_container_width=True, key="bf_fetch_btn"):
                if p_to < p_from:
                    st.error("'To Page' 'From Page' se chota nahi ho sakta.")
                else:
                    prog = st.progress(1, text="Starting...")
                    status = st.status("Reading category pages and collecting article links...", expanded=True)
                    def _cb(pct, msg):
                        prog.progress(max(1, min(100, pct)), text=msg)
                        status.write(msg)
                    rows, fetch_errors, scanned = collect_articles(
                        info, int(p_from), int(p_to), plan_limits["max_articles"], delay, use_browser, _cb
                    )
                    prog.empty()
                    status.update(label=f"Done: {len(rows)} articles from {scanned} page(s)", state="complete", expanded=False)
                    df = pd.DataFrame(rows, columns=["Page", "Title", "Article URL"])
                    df.insert(0, "Select", True)
                    st.session_state.bf_articles_df = df
                    st.session_state.bf_fetch_errors = fetch_errors
                    st.session_state.bf_editor_ver += 1
                    if df.empty:
                        st.warning("Koi article nahi mila. Check karein ke ye category page public hai, ya 'JavaScript fallback' on karein.")
            for msg in st.session_state.bf_fetch_errors:
                st.caption(f"⚠️ {msg}")

    articles_df = st.session_state.bf_articles_df
    if articles_df is not None and not articles_df.empty:
        with st.container(border=True):
            st.markdown("### 3. Articles Select Karein")
            st.info(f"**{len(articles_df)} articles** mile (sirf asal article cards).")
            b1, b2, _ = st.columns([1, 1, 2])
            if b1.button("✅ Select All", key="bf_select_all", use_container_width=True):
                st.session_state.bf_articles_df["Select"] = True
                st.session_state.bf_editor_ver += 1
                st.rerun()
            if b2.button("⬜ Deselect All", key="bf_deselect_all", use_container_width=True):
                st.session_state.bf_articles_df["Select"] = False
                st.session_state.bf_editor_ver += 1
                st.rerun()
            edited = st.data_editor(
                articles_df,
                key=f"bf_editor_{st.session_state.bf_editor_ver}",
                hide_index=True,
                use_container_width=True,
                disabled=["Page", "Title", "Article URL"],
                height=min(560, 40 + 35 * len(articles_df)),
                column_config={
                    "Select": st.column_config.CheckboxColumn("Select", width="small"),
                    "Page": st.column_config.NumberColumn("Page", width="small"),
                    "Title": st.column_config.TextColumn("Title", width="large"),
                    "Article URL": st.column_config.LinkColumn("Article URL", width="large"),
                },
            )
            selected_urls = edited.loc[edited["Select"].fillna(False).astype(bool), "Article URL"].tolist()
            st.write(f"**Selected Articles: {len(selected_urls)} / {len(articles_df)}**")
            st.markdown("### 4. Backlinks Extract Karein")
            workers = st.slider(
                "Parallel workers",
                1, 12, 1 if use_browser else 6, disabled=use_browser, key="bf_workers",
            )
            if st.button("🔥 Extract Backlinks from Selected Articles", type="primary", use_container_width=True, key="bf_extract_btn"):
                if not selected_urls:
                    st.error("Please select at least one article.")
                else:
                    chosen = selected_urls
                    status_box = st.status("Extracting backlinks from article bodies...", expanded=True)
                    progress = st.progress(1, text="Starting crawl...")
                    backlink_rows, error_rows = [], []
                    n_workers = 1 if use_browser else int(workers)
                    with ThreadPoolExecutor(max_workers=n_workers) as pool:
                        futures = {pool.submit(extract_backlinks, a, delay, use_browser): a for a in chosen}
                        for index, fut in enumerate(as_completed(futures), start=1):
                            article = futures[fut]
                            try:
                                links, error = fut.result()
                            except Exception as exc:
                                links, error = [], str(exc)[:200]
                            backlink_rows.extend(links)
                            if error:
                                error_rows.append({"URL": article, "Error": error})
                            msg = f"Scanned {index}/{len(chosen)} articles; {len(backlink_rows)} backlinks found."
                            progress.progress(max(1, int(100 * index / len(chosen))), text=msg)
                            status_box.write(msg)
                    st.session_state.article_df = pd.DataFrame({"Article URL": chosen})
                    st.session_state.backlink_df = pd.DataFrame(backlink_rows, columns=BACKLINK_COLUMNS)
                    st.session_state.backlink_verification_df = None
                    st.session_state.backlink_errors = error_rows
                    status_box.update(label=f"Extraction Complete: {len(backlink_rows)} backlinks found.", state="complete", expanded=False)
                    progress.empty()
                    record_scan_history("Backlink Finder", f"{len(chosen)} articles", len(chosen), len(backlink_rows))
                    st.success(f"Successfully extracted {len(backlink_rows)} backlinks from {len(chosen)} articles.")

    if st.session_state.article_df is not None and st.session_state.backlink_df is not None:
        article_df = st.session_state.article_df
        backlink_df = st.session_state.backlink_df
        st.markdown("### Latest Crawl Results")
        m1, m2, m3 = st.columns(3)
        m1.metric("Articles Scanned", len(article_df))
        m2.metric("Backlinks Extracted", len(backlink_df))
        m3.metric("Unique Domains", backlink_df["Root Domain"].nunique() if not backlink_df.empty else 0)

        if backlink_df.empty:
            st.info("No external backlinks were found in the article bodies.")
        else:
            with st.container(border=True):
                st.markdown("### 📦 Extracted Backlink URLs")
                f1, f2, f3 = st.columns([1.2, 1.2, 1.6])
                with f1:
                    filter_type = st.multiselect("Filter backlink type", ["DoFollow", "NoFollow"],
                                                 default=["DoFollow", "NoFollow"], key="v13_filter_type")
                with f2:
                    dedup_mode = st.selectbox("Duplicate handling",
                                              ["All Backlink Records", "Unique Backlink URLs Only", "One per Root Domain"],
                                              key="v13_dedup_mode")
                with f3:
                    domain_query = st.text_input("Filter by domain or anchor text",
                                                 placeholder="e.g. example.com or seo guide",
                                                 key="v13_domain_filter").strip().lower()
                base_cols = [c for c in BACKLINK_COLUMNS if c in backlink_df.columns]
                filtered_df = backlink_df[base_cols].copy()
                filtered_df = filtered_df[filtered_df["Type"].isin(filter_type)]
                if domain_query:
                    filtered_df = filtered_df[
                        filtered_df["Backlink URL"].str.lower().str.contains(domain_query, na=False)
                        | filtered_df["Anchor Text"].str.lower().str.contains(domain_query, na=False)
                        | filtered_df["Root Domain"].str.lower().str.contains(domain_query, na=False)
                    ]
                if dedup_mode == "Unique Backlink URLs Only":
                    filtered_df = filtered_df.drop_duplicates(subset=["Backlink URL"])
                elif dedup_mode == "One per Root Domain":
                    filtered_df = filtered_df.drop_duplicates(subset=["Root Domain"])

                st.dataframe(filtered_df, use_container_width=True, hide_index=True)

                render_export_buttons(
                    filtered_df,
                    "extracted_backlink_urls",
                    "Extracted Backlinks",
                    key_prefix="bl_extracted_only",
                    section_label="📦 Export Extracted Backlink URLs (Raw Crawl Data)",
                    box_class="export-box-extracted",
                    btn_labels=(
                        "📊 Export Extracted Excel (.xlsx)",
                        "📝 Export Extracted Notepad (.txt)",
                        "📄 Export Extracted CSV (.csv)",
                    ),
                )
                email_report_panel(filtered_df, "backlink_report", default_filename="extracted_backlinks.xlsx")

                nav_c1, nav_c2 = st.columns(2)
                if nav_c1.button("➡️ Send Extracted URLs to Unique Domain Finder", use_container_width=True):
                    st.session_state.active_page = "🌐 Unique Domain Finder"
                    st.rerun()
                if nav_c2.button("🛡️ Audit These Backlinks in Toxic & DA/PA Checker", use_container_width=True):
                    st.session_state.active_page = "🛡️ Toxic Backlink Audit"
                    st.rerun()

            with st.container(border=True):
                st.markdown("### 🛡️ Live Backlink Verification (Live / Broken / Redirect)")
                st.caption("Unique backlink URLs ki HTTP availability verify karein.")
                verify_workers = st.slider("Verification workers", 1, 16, VERIFY_WORKERS_DEFAULT, key="v9_verify_workers")
                if st.button("🛡️ Verify Live Backlinks", type="primary", use_container_width=True, key="v9_verify_btn"):
                    verify_source = backlink_df[base_cols].copy()
                    if verify_source.empty:
                        st.warning("Verify karne ke liye backlinks available nahi hain.")
                    else:
                        verify_status = st.status("Verifying unique backlink URLs...", expanded=True)
                        verify_progress = st.progress(1, text="Starting verification...")
                        verified_df = verify_backlink_dataframe(verify_source, verify_workers)
                        st.session_state.backlink_verification_df = verified_df
                        verify_progress.progress(100, text="Verification completed")
                        verify_status.update(label=f"Verified {verified_df['Backlink URL'].nunique()} unique backlink URLs", state="complete", expanded=False)
                        verify_progress.empty()
                        st.rerun()

                if st.session_state.backlink_verification_df is not None:
                    verified_view = st.session_state.backlink_verification_df.copy()
                    counts = verified_view["Backlink Status"].value_counts()
                    v1, v2, v3, v4 = st.columns(4)
                    v1.metric("Live", int(counts.get("Live", 0)))
                    v2.metric("Broken", int(counts.get("Broken", 0)))
                    v3.metric("Redirect", int(counts.get("Redirect", 0)))
                    v4.metric("Uncertain", int(sum(v for k, v in counts.items() if k not in {"Live", "Broken", "Redirect"})))
                    st.dataframe(verified_view, use_container_width=True, hide_index=True)

                    render_export_buttons(
                        verified_view,
                        "live_verification_results",
                        "Live Verification Report",
                        key_prefix="v9_verified_only",
                        section_label="🛡️ Export Live Verification Status Report (Live / Broken / Redirect)",
                        box_class="export-box-verified",
                        btn_labels=(
                            "🛡️ Verification Excel (.xlsx)",
                            "📋 Verification Notepad (.txt)",
                            "✅ Verification CSV (.csv)",
                        ),
                    )
                    email_report_panel(verified_view, "verified_backlink_report", default_filename="live_verification_report.xlsx")

        if st.session_state.backlink_errors:
            with st.expander(f"Article Scan Warnings ({len(st.session_state.backlink_errors)})"):
                st.dataframe(pd.DataFrame(st.session_state.backlink_errors), use_container_width=True)

# =========================================================
# 19. PAGE 2: UNIQUE BACKLINK DOMAIN FINDER
# =========================================================
elif page == "🌐 Unique Domain Finder":
    st.markdown(
        """
        <div class="page-header-wrap">
            <h2 class="page-main-title">🌐 Unique Backlink Domain Finder</h2>
            <p class="page-sub-desc">Multiple URLs ko root domain ke hisab se group karein aur unique domains ya duplicate URLs export karein.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    with st.container(border=True):
        in_tab1, in_tab2, in_tab3 = st.tabs(["✍️ Paste URLs", "📂 Upload CSV / TXT", "🔗 Import from Backlink Finder"])
        candidate_url_items = []
        input_source_label = "Manual Input"
        with in_tab1:
            pasted_urls = st.text_area(
                "Enter backlink URLs (one per line)", height=180,
                placeholder="https://example.com/article-1\nhttps://example.com/category/seo\nhttps://another.com/post",
            )
            if pasted_urls.strip():
                parsed_lines = parse_raw_url_list(pasted_urls.splitlines())
                candidate_url_items = parsed_lines
                input_source_label = f"Pasted ({len(parsed_lines)} URLs)"
        with in_tab2:
            uploaded_domain_file = st.file_uploader(
                "Upload CSV or TXT file containing backlink URLs", type=["csv", "txt"], key="domain_finder_upload",
            )
            if uploaded_domain_file:
                parsed_file_urls = parse_uploaded_urls(uploaded_domain_file)
                candidate_url_items = parsed_file_urls
                input_source_label = f"File: {uploaded_domain_file.name}"
        with in_tab3:
            if st.session_state.backlink_df is not None and not st.session_state.backlink_df.empty:
                bl_df = st.session_state.backlink_df
                st.info(f"{len(bl_df)} extracted backlinks available from the current Backlink Finder session.")
                if st.checkbox("Use backlinks from current Backlink Finder session", value=True):
                    candidate_url_items = bl_df.to_dict(orient="records")
                    input_source_label = f"Session Backlinks ({len(bl_df)})"
            else:
                st.caption("No backlinks extracted yet in Backlink Finder.")
        run_domain_grouping = st.button("🧭 Analyze & Group Unique Domains", type="primary", use_container_width=True)

    if run_domain_grouping:
        if not candidate_url_items:
            st.error("Please provide URLs via paste, file upload, or Backlink Finder session.")
        else:
            unique_df, dup_df, all_df, summary = group_urls_by_root_domain(candidate_url_items)
            st.session_state.unique_domain_df = unique_df
            st.session_state.duplicate_domain_df = dup_df
            st.session_state.all_grouped_domain_df = all_df
            st.session_state.domain_summary = summary
            record_scan_history("Unique Domain Finder", input_source_label, summary["unique_domains"], summary["total_urls"])
            st.success(f"Processed {summary['total_urls']} URLs into {summary['unique_domains']} unique root domains.")

    if st.session_state.unique_domain_df is not None:
        unique_df = st.session_state.unique_domain_df
        dup_df = st.session_state.duplicate_domain_df
        all_df = st.session_state.all_grouped_domain_df
        summary = st.session_state.domain_summary
        k1, k2, k3 = st.columns(3)
        k1.metric("Total URLs Analyzed", summary["total_urls"])
        k2.metric("Unique Root Domains", summary["unique_domains"])
        k3.metric("Same-Domain / Duplicate URLs", summary["duplicate_domain_urls"])
        with st.container(border=True):
            output_mode = st.radio(
                "Select which URL list to display and export:",
                ["Unique Domains Only (1 per Root Domain)", "All Original URLs (Grouped by Root Domain)"],
                horizontal=True,
            )
            search_root = st.text_input("Filter by Root Domain or URL", placeholder="e.g. example.com", key="ud_filter_input").strip().lower()
            if output_mode.startswith("Unique Domains Only"):
                active_view_df = unique_df.copy()
                if search_root and not active_view_df.empty:
                    active_view_df = active_view_df[
                        active_view_df["Root Domain"].str.lower().str.contains(search_root, na=False)
                        | active_view_df["All Matched URLs"].str.lower().str.contains(search_root, na=False)
                    ]
                st.dataframe(active_view_df, use_container_width=True, hide_index=True)
                render_export_buttons(active_view_df, "unique_backlink_domains", "Unique Backlink Domains", key_prefix="ud_unique")
                email_report_panel(active_view_df, "unique_domain_email", default_filename="unique_backlink_domains.xlsx")
            else:
                active_view_df = all_df.copy()
                if search_root and not active_view_df.empty:
                    active_view_df = active_view_df[
                        active_view_df["Root Domain"].str.lower().str.contains(search_root, na=False)
                        | active_view_df["Backlink URL"].str.lower().str.contains(search_root, na=False)
                    ]
                st.dataframe(active_view_df, use_container_width=True, hide_index=True)
                render_export_buttons(active_view_df, "all_grouped_backlink_urls", "All Grouped Backlink URLs", key_prefix="ud_all")
                email_report_panel(active_view_df, "all_grouped_domain_email", default_filename="all_grouped_backlink_urls.xlsx")

# =========================================================
# 19A-2. PAGE: DOMAIN FILTER (Include / Exclude • TLD • Junk)
# =========================================================
elif page == "🧹 Domain Filter":
    st.markdown(
        """
        <div class="page-header-wrap">
            <div class="eyebrow">DOMAIN CLEANER • WHITELIST • BLACKLIST</div>
            <h2 class="page-main-title">🧹 Domain Filter</h2>
            <p class="page-sub-desc">URLs / domains ki list par <b>Include • Exclude • TLD • Junk</b> rules lagayein.
            Kept aur Removed (wajah ke saath) dono lists alag export hoti hain.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    with st.container(border=True):
        dfp_tab1, dfp_tab2, dfp_tab3 = st.tabs(["✍️ Paste URLs / Domains", "📂 Upload CSV / TXT", "🔗 Import from Session"])
        dfp_items = []
        dfp_label = "Manual Input"
        with dfp_tab1:
            dfp_pasted = st.text_area(
                "Enter URLs or domains (one per line)", height=180, key="dfp_paste",
                placeholder="https://example.com/post-1\nanother.com\nhttps://blog.facebook.com/page",
            )
            if dfp_pasted.strip():
                dfp_items = parse_raw_url_list(dfp_pasted.splitlines())
                dfp_label = f"Pasted ({len(dfp_items)} URLs)"
        with dfp_tab2:
            dfp_file = st.file_uploader("Upload CSV or TXT file", type=["csv", "txt"], key="dfp_upload")
            if dfp_file:
                dfp_items = parse_uploaded_urls(dfp_file)
                dfp_label = f"File: {dfp_file.name}"
        with dfp_tab3:
            dfp_sources = {}
            _bl = st.session_state.backlink_df
            if _bl is not None and not _bl.empty and "Backlink URL" in _bl.columns:
                dfp_sources["Backlink Finder URLs"] = _bl["Backlink URL"].dropna().astype(str).tolist()
            _ud = st.session_state.unique_domain_df
            if _ud is not None and not _ud.empty and "Representative URL" in _ud.columns:
                dfp_sources["Unique Domain Finder"] = _ud["Representative URL"].dropna().astype(str).tolist()
            _em = st.session_state.email_df
            if _em is not None and not _em.empty and "Website" in _em.columns:
                dfp_sources["Email Extraction websites"] = _em["Website"].dropna().astype(str).tolist()
            if dfp_sources:
                dfp_picked = st.multiselect(
                    "Kaunsi session lists import karni hain?", list(dfp_sources), key="dfp_sources_pick",
                )
                if dfp_picked:
                    merged = []
                    for name in dfp_picked:
                        merged.extend(dfp_sources[name])
                    dfp_items = parse_raw_url_list(merged)
                    dfp_label = "Session: " + ", ".join(dfp_picked)
                    st.info(f"{len(dfp_items)} unique URLs import hongi.")
            else:
                st.caption("Abhi session mein koi list nahi hai — pehle Backlink Finder / Unique Domain Finder / Email Extraction chalayein.")

    _bl_msg = st.session_state.pop("bl_msg", "")
    if _bl_msg:
        st.success(_bl_msg)
    with st.expander(f"🚫 My Blacklist ({len(st.session_state.domain_blacklist)} domains) — apni sites khud blacklist karein", expanded=False):
        st.caption("Yahan add ki gayi sites save rehti hain aur har tool ke Domain Filter panel mein (checkbox on ho to) apply hoti hain. Subdomains bhi cover hoti hain.")
        st.text_area(
            "Blacklist mein add karein (ek line mein ek domain ya URL)", height=100, key="dfp_bl_add",
            placeholder="spam-site.com\nhttps://badblog.net/post",
        )
        st.button("➕ Add to Blacklist", use_container_width=True, key="dfp_bl_add_btn",
                  on_click=bl_cb_add_text, args=("dfp_bl_add",))
        bl_file = st.file_uploader("📥 Ya blacklist file import karein (.txt / .csv)", type=["txt", "csv"], key="dfp_bl_file")
        if bl_file is not None and st.button("📥 Import file to Blacklist", use_container_width=True, key="dfp_bl_import_btn"):
            _imp = parse_domain_list(" ".join(parse_uploaded_urls(bl_file)))
            _n = add_to_blacklist(_imp)
            st.session_state["bl_msg"] = f"✅ File se {_n} naye domain(s) add hue." if _imp else "File mein koi valid domain nahi mila."
            st.rerun()
        _cur_bl = st.session_state.domain_blacklist
        if _cur_bl:
            st.dataframe(pd.DataFrame({"Blacklisted Domain": _cur_bl}), use_container_width=True, hide_index=True, height=220)
            st.multiselect("Hatane ke liye domains select karein", _cur_bl, key="dfp_bl_remove_pick")
            r1, r2, r3 = st.columns(3)
            r1.button("➖ Remove selected", use_container_width=True, key="dfp_bl_remove_btn",
                      on_click=bl_cb_remove_picked, args=("dfp_bl_remove_pick",))
            r2.button("🗑️ Clear entire blacklist", use_container_width=True, key="dfp_bl_clear_btn", on_click=bl_cb_clear)
            r3.download_button("⬇️ Download blacklist (.txt)", "\n".join(_cur_bl).encode("utf-8"),
                               "my_domain_blacklist.txt", "text/plain", use_container_width=True, key="dfp_bl_dl")
        else:
            st.caption("Blacklist abhi khali hai.")

    dfp_cfg = render_domain_filter_panel("dfp", title="🌐 Filter Rules", expanded=True)
    dfp_unique = st.checkbox("Kept list mein ek root domain sirf ek dafa rakho", value=False, key="dfp_unique")

    if st.button("🧹 Apply Domain Filter", type="primary", use_container_width=True, key="dfp_run"):
        if not dfp_items:
            st.error("Pehle URLs paste karein, file upload karein ya session list import karein.")
        elif not dfp_cfg["active"]:
            st.warning("Koi filter rule set nahi hai — Include / Exclude / TLD / Junk mein se kam az kam ek select karein.")
        else:
            dfp_rows, dfp_seen = [], set()
            for u in dfp_items:
                ok, why = domain_filter_check(u, dfp_cfg)
                rd = get_root_domain(u)
                if ok and dfp_unique:
                    if rd in dfp_seen:
                        ok, why = False, "Duplicate root domain"
                    else:
                        dfp_seen.add(rd)
                dfp_rows.append({
                    "URL": u, "Root Domain": rd, "Host": get_host(u),
                    "TLD": rd.split(".", 1)[1] if "." in rd else "",
                    "Status": "Kept" if ok else "Removed",
                    "Reason": "Passed all rules" if ok else why,
                })
            st.session_state.domain_filter_df = pd.DataFrame(dfp_rows)
            st.session_state.domain_filter_label = dfp_label
            _n_kept = sum(1 for r in dfp_rows if r["Status"] == "Kept")
            record_scan_history("Domain Filter", dfp_label, _n_kept, len(dfp_rows) - _n_kept)
            st.success(f"{len(dfp_rows)} URLs process hue — {_n_kept} kept, {len(dfp_rows) - _n_kept} removed.")

    if st.session_state.domain_filter_df is not None:
        dfp_res = st.session_state.domain_filter_df
        dfp_kept = dfp_res[dfp_res["Status"] == "Kept"].drop(columns=["Status", "Reason"]).reset_index(drop=True)
        dfp_removed = dfp_res[dfp_res["Status"] == "Removed"].drop(columns=["Status"]).reset_index(drop=True)
        m1, m2, m3, m4 = st.columns(4)
        m1.metric("Total Processed", len(dfp_res))
        m2.metric("✅ Kept", len(dfp_kept))
        m3.metric("🗑️ Removed", len(dfp_removed))
        m4.metric("Kept %", f"{(len(dfp_kept) / len(dfp_res) * 100):.0f}%" if len(dfp_res) else "0%")
        with st.container(border=True):
            with st.expander("🚫 Result se domains seedha My Blacklist mein daalein"):
                st.multiselect(
                    "Root domains select karein (kept list se)", sorted(dfp_kept["Root Domain"].dropna().unique()),
                    key="dfp_quick_pick",
                )
                st.button("🚫 Add selected to My Blacklist", use_container_width=True, key="dfp_quick_btn",
                          on_click=bl_cb_add_picked, args=("dfp_quick_pick",))
            dfp_blk = dfp_removed[dfp_removed["Reason"] == "My blacklist"].reset_index(drop=True)
            tab_kept, tab_rem, tab_blk = st.tabs([
                f"✅ Kept ({len(dfp_kept)})", f"🗑️ Removed ({len(dfp_removed)})", f"🚫 Blacklisted ({len(dfp_blk)})",
            ])
            with tab_kept:
                st.dataframe(dfp_kept, use_container_width=True, hide_index=True)
                render_filtered_list_block(dfp_kept, "dfp_kept", "domain_filter_kept", "Domain Filter - Kept")
                email_report_panel(dfp_kept, "dfp_kept_email", default_filename="domain_filter_kept.xlsx")
            with tab_rem:
                st.caption("Saari hatai gayi sites — WhatsApp / Docs links, junk, TLD, exclude aur blacklist sab, wajah ke saath.")
                if not dfp_removed.empty:
                    with st.expander("Removal reasons summary", expanded=True):
                        _rs = dfp_removed["Reason"].value_counts().rename_axis("Reason").reset_index(name="Count")
                        st.dataframe(_rs, use_container_width=True, hide_index=True)
                st.dataframe(dfp_removed, use_container_width=True, hide_index=True)
                render_filtered_list_block(dfp_removed, "dfp_removed", "domain_filter_removed", "Domain Filter - Removed")
            with tab_blk:
                st.caption("Ye woh sites hain jo aapki saved blacklist ki wajah se nikali gayin.")
                st.dataframe(dfp_blk, use_container_width=True, hide_index=True)
                render_filtered_list_block(dfp_blk, "dfp_blk", "domain_filter_blacklisted", "Domain Filter - Blacklisted")

# =========================================================
# 19B. PAGE: KEYWORD RESEARCH
# =========================================================
elif page == "🔑 Keyword Research":
    st.markdown(
        """
        <div class="page-header-wrap">
            <div class="eyebrow">KEYWORD &amp; INTENT INTELLIGENCE</div>
            <h2 class="page-main-title">🔑 Keyword Research &amp; On-Page Analyzer</h2>
            <p class="page-sub-desc">Seed keyword se long-tail ideas nikaalein ya kisi page URL se keyword density aur intent analyze karein.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    with st.container(border=True):
        kw_tab1, kw_tab2 = st.tabs(["💡 Seed Keyword & Autocomplete", "📄 On-Page URL Keyword Extractor"])
        with kw_tab1:
            seed_kw = st.text_input("Enter Seed Keyword", placeholder="e.g. guest post outreach, technical seo audit", key="kw_seed_input")
            max_ideas = st.slider("Max keyword ideas", 10, 80, 35, key="kw_max_ideas")
            if st.button("🚀 Generate Keyword Ideas", type="primary", use_container_width=True, key="kw_seed_btn"):
                if not clean_text(seed_kw):
                    st.error("Please enter a seed keyword.")
                else:
                    with st.spinner("Fetching autocomplete keyword ideas..."):
                        raw_ideas = fetch_autocomplete_keywords(seed_kw, delay=min(0.4, delay))
                    base_seed = clean_text(seed_kw).lower()
                    rows = [{
                        "Keyword / Phrase": base_seed,
                        "Type": "Seed Keyword",
                        "Words": len(base_seed.split()),
                        "Intent": classify_keyword_intent(base_seed),
                        "Trigger Query": base_seed,
                        "Opportunity Score": 90.0,
                    }]
                    for idx, (idea, trig) in enumerate(raw_ideas[: int(max_ideas) - 1], start=2):
                        wc = len(idea.split())
                        rows.append({
                            "Keyword / Phrase": idea,
                            "Type": "Long-Tail (3+ words)" if wc >= 3 else "Short / Mid-Tail",
                            "Words": wc,
                            "Intent": classify_keyword_intent(idea),
                            "Trigger Query": trig,
                            "Opportunity Score": round(max(25.0, min(95.0, 82.0 - idx * 0.8 + (5.0 if wc >= 3 else 0.0))), 1),
                        })
                    kw_df = pd.DataFrame(rows)
                    st.session_state.keyword_df = kw_df
                    st.session_state.keyword_meta = {"mode": "seed", "seed": base_seed}
                    record_scan_history("Keyword Research", base_seed, len(kw_df), len(raw_ideas))
                    st.success(f"Generated {len(kw_df)} keywords for '{base_seed}'.")
        with kw_tab2:
            kw_url = st.text_input("Enter Page / Article URL", placeholder="https://example.com/blog/seo-guide/", key="kw_url_input")
            top_n_kw = st.slider("Top keywords to extract", 10, 60, 25, key="kw_top_n")
            if st.button("🔍 Analyze Page Keywords", type="primary", use_container_width=True, key="kw_url_btn"):
                if not ensure_url(kw_url):
                    st.error("Please enter a valid URL.")
                else:
                    with st.spinner("Analyzing page content..."):
                        rows, err, meta = extract_onpage_keywords(kw_url, delay=delay, use_browser=use_browser, top_n=int(top_n_kw))
                    if err:
                        st.error(f"Could not analyze URL: {err}")
                    else:
                        kw_df = pd.DataFrame(rows)
                        st.session_state.keyword_df = kw_df
                        st.session_state.keyword_meta = {"mode": "onpage", **meta}
                        record_scan_history("Keyword Research", meta.get("url", kw_url), len(kw_df), meta.get("word_count", 0))
                        st.success(f"Extracted {len(kw_df)} on-page keywords.")

    if st.session_state.keyword_df is not None:
        kw_df = st.session_state.keyword_df
        st.dataframe(kw_df, use_container_width=True, hide_index=True)
        render_export_buttons(kw_df, "keyword_research", "Keyword Research Report", key_prefix="kw_exp")
        email_report_panel(kw_df, "kw_report_email", default_filename="keyword_research_report.xlsx")

# =========================================================
# 19C. PAGE: COMPETITOR ANALYSIS
# =========================================================
elif page == "⚔️ Competitor Analysis":
    st.markdown(
        """
        <div class="page-header-wrap">
            <div class="eyebrow">COMPETITIVE INTELLIGENCE</div>
            <h2 class="page-main-title">⚔️ Competitor SEO &amp; Backlink Gap Analysis</h2>
            <p class="page-sub-desc">Apni website ko competitors ke saath compare karein: On-Page SEO Health Score, content length aur missing backlinks.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    with st.container(border=True):
        c_tab1, c_tab2 = st.tabs(["📊 Side-by-Side On-Page & Technical Audit", "🔗 Backlink & Anchor Gap"])
        with c_tab1:
            your_site_input = st.text_input("Your Website / Page URL", placeholder="https://yourwebsite.com", key="comp_your_url")
            comp_urls_input = st.text_area("Competitor URLs (one per line, up to 5)", height=120, placeholder="https://competitor1.com\nhttps://competitor2.com", key="comp_list_urls")
            if st.button("🚀 Run Competitor SEO Audit", type="primary", use_container_width=True, key="comp_audit_btn"):
                your_norm = ensure_url(your_site_input)
                comp_list = parse_raw_url_list(comp_urls_input.splitlines())[:5]
                if not your_norm and not comp_list:
                    st.error("Please enter at least one valid website URL.")
                else:
                    targets = ([("Your Site", your_norm)] if your_norm else []) + [("Competitor", cu) for cu in comp_list]
                    audit_rows = []
                    for role, t_url in targets:
                        res = audit_single_site_seo(t_url, delay=delay, use_browser=use_browser)
                        res["Site Role"] = role
                        cols = ["Site Role"] + [k for k in res.keys() if k != "Site Role"]
                        audit_rows.append({k: res[k] for k in cols})
                    audit_df = pd.DataFrame(audit_rows)
                    st.session_state.comp_audit_df = audit_df
                    record_scan_history("Competitor Analysis", f"{len(audit_rows)} sites audited", len(audit_rows), 0)
                    st.success(f"Completed SEO audit for {len(audit_rows)} site(s).")
        with c_tab2:
            gap_your_dom = st.text_input("Your Root Domain", placeholder="yourwebsite.com", key="gap_your_domain")
            gap_comp_doms = st.text_area("Competitor Root Domains (one per line)", height=110, placeholder="competitor1.com\ncompetitor2.com", key="gap_comp_domains")
            has_bl_data = st.session_state.backlink_df is not None and not st.session_state.backlink_df.empty
            if st.button("🧭 Find Missing Backlink Opportunities", type="primary", use_container_width=True, key="comp_gap_btn"):
                if not has_bl_data:
                    st.error("No backlink dataset found. Run Backlink Finder first.")
                elif not get_root_domain(gap_your_dom) or not gap_comp_doms.strip():
                    st.error("Please enter your domain and at least one competitor domain.")
                else:
                    comp_dom_list = [line.strip() for line in gap_comp_doms.splitlines() if line.strip()]
                    gap_df, anchor_df, gap_sum = analyze_competitor_backlink_gap(gap_your_dom, comp_dom_list, st.session_state.backlink_df)
                    st.session_state.comp_gap_df = gap_df
                    st.session_state.comp_anchor_df = anchor_df
                    st.session_state.comp_gap_summary = gap_sum
                    record_scan_history("Competitor Gap", f"{gap_your_dom} vs {len(comp_dom_list)}", gap_sum["gap_domains"], gap_sum["shared_domains"])
                    st.success(f"Found {gap_sum['gap_domains']} missing referring domain opportunities.")

    if st.session_state.comp_audit_df is not None:
        st.dataframe(st.session_state.comp_audit_df, use_container_width=True, hide_index=True)
        render_export_buttons(st.session_state.comp_audit_df, "competitor_seo_audit", "Competitor SEO Audit", key_prefix="comp_aud")
        email_report_panel(st.session_state.comp_audit_df, "comp_aud_email", default_filename="competitor_seo_audit.xlsx")
    if st.session_state.comp_gap_df is not None and not st.session_state.comp_gap_df.empty:
        st.dataframe(st.session_state.comp_gap_df, use_container_width=True, hide_index=True)
        render_export_buttons(st.session_state.comp_gap_df, "competitor_backlink_gap", "Competitor Backlink Gap", key_prefix="comp_gap")

# =========================================================
# 19D. PAGE: EMAIL EXTRACTION (V21 — slow & deep)
# =========================================================
elif page == "📧 Email Extraction":
    st.markdown(
        """
        <div class="page-header-wrap">
            <div class="eyebrow">DEEP OUTREACH EMAIL INTELLIGENCE</div>
            <h2 class="page-main-title">📧 Deep Email Extraction (Slow & Thorough)</h2>
            <p class="page-sub-desc">Har site ke <b>Homepage • Contact • Terms • Privacy • About • Advertise • Business Inquiries</b> pages
            ek ek karke scan hote hain (sitemap + footer links + fallback paths).
            Emails teen columns mein: <b>Same Domain</b> (site@ ki emails) • <b>Gmail / Free Mail</b> •
            <b>Other Domain</b>. Hidden / obfuscated emails bhi pakde jaate hain.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    with st.container(border=True):
        tab1, tab2, tab3 = st.tabs(["🔗 From Backlinks (Session)", "📂 Upload URL File", "✍️ Manual URL Input"])
        urls, backlink_map = [], {}
        with tab1:
            if st.session_state.backlink_df is not None and not st.session_state.backlink_df.empty:
                bl = st.session_state.backlink_df
                st.caption(f"Backlink Finder se {bl['Root Domain'].nunique()} unique domains mile.")
                if st.checkbox("Use Backlink Finder results", value=True, key="em_use_bl"):
                    for rd, grp in bl.groupby("Root Domain"):
                        site = grp["Backlink URL"].iloc[0]
                        urls.append(site)
                        backlink_map[site] = {
                            "Backlink URL(s)": " | ".join(grp["Backlink URL"].unique()[:20]),
                            "Backlink Count": len(grp),
                            "Source Article URL": " | ".join(grp["Source Article URL"].unique()[:5]),
                        }
            elif st.session_state.unique_domain_df is not None and not st.session_state.unique_domain_df.empty:
                src_df = st.session_state.unique_domain_df
                st.caption(f"Unique Domain Finder se {len(src_df)} domains mile.")
                if st.checkbox("Use Unique Domains list", value=True, key="em_use_ud"):
                    for _, r in src_df.iterrows():
                        site = r["Representative URL"]
                        urls.append(site)
                        backlink_map[site] = {
                            "Backlink URL(s)": r.get("All Matched URLs", site),
                            "Backlink Count": r.get("Matched URLs Count", 1),
                            "Source Article URL": "",
                        }
            else:
                st.info("Pehle Backlink Finder ya Unique Domain Finder chalayein, ya file/manual input use karein.")
        with tab2:
            uploaded_file = st.file_uploader("Upload CSV or TXT file", type=["csv", "txt"], key="email_upload")
            if uploaded_file:
                urls = parse_uploaded_urls(uploaded_file)
                backlink_map = {}
                st.info(f"{len(urls)} valid unique URLs loaded.")
        with tab3:
            manual_urls = st.text_area("Enter one website URL per line", height=160, placeholder="https://example.com\nhttps://example.org")
            if manual_urls.strip():
                urls = parse_raw_url_list(manual_urls.splitlines())
                backlink_map = {}

        o1, o2, o3 = st.columns(3)
        with o1:
            scan_contacts = st.checkbox("Deep scan (Contact / Terms / Privacy / About / Advertise)", value=True)
        with o2:
            max_pages_site = st.number_input("Max pages per website", 5, 80, 25)
        with o3:
            workers = st.number_input("Sites ek saath (slow & safe = 2 se 3)", 1, 10, 3, disabled=use_browser)
        dedupe_root = st.checkbox("Ek root domain ko sirf ek dafa scan karo", value=True)
        pre_domain_cfg = render_domain_filter_panel(
            "em_pre",
            title="🌐 Domain Filter — scan se pehle (junk / unwanted sites skip karo)",
            help_text="Yahan ki settings scan shuru hone se pehle URL list par lagti hain, is se time bachta hai. "
                      "Priority: My blacklist → Exclude list → Junk domains → TLD rule → Include list.",
        )

        # Optional proxy is applied only while Email Extraction is running.
        proxy_input = st.text_input(
            "Optional Proxy (blank = direct connection)",
            value="",
            placeholder="http://username:password@proxy-host:port",
            type="password",
            key="email_optional_proxy",
            help="HTTP/HTTPS proxy URL. Leave blank to scan without a proxy.",
        ).strip()

        email_delay = max(float(delay), 1.0)
        st.caption(
            f"⏱️ Har request ke beech {email_delay:.1f} second ka delay hai (sidebar se badhayein to aur slow hoga). "
            "Ek site mein 10 se 40 second lag sakte hain."
        )

        if st.button("🐢 Start Deep Email Extraction", type="primary", use_container_width=True):
            if pre_domain_cfg["active"] and urls:
                urls, skipped_by_domain = filter_urls_by_domain(urls, pre_domain_cfg)
                if skipped_by_domain:
                    st.warning(
                        f"🌐 Domain filter ne {len(skipped_by_domain)} site(s) scan se hata di. "
                        "Agar saari sites hat gayi hain to filter dheela karein."
                    )
                    with st.expander(f"Skipped sites ({len(skipped_by_domain)})"):
                        st.dataframe(
                            pd.DataFrame(skipped_by_domain, columns=["Website", "Reason"]),
                            use_container_width=True, hide_index=True,
                        )
            if dedupe_root:
                seen, uniq = set(), []
                for u in urls:
                    rd = get_root_domain(u)
                    if rd and rd not in seen:
                        seen.add(rd)
                        uniq.append(u)
                urls = uniq
            if not urls:
                st.error("Please upload a URL file or enter valid URLs.")
            else:
                # Validate the optional proxy before starting; never save credentials to disk.
                proxy_url = ""
                if proxy_input:
                    parsed_proxy = urlparse(proxy_input if "://" in proxy_input else "http://" + proxy_input)
                    if parsed_proxy.scheme.lower() not in ("http", "https") or not parsed_proxy.hostname or not parsed_proxy.port:
                        st.error("Invalid proxy. Format: http://username:password@host:port")
                        st.stop()
                    proxy_url = proxy_input if "://" in proxy_input else "http://" + proxy_input

                progress = st.progress(0, text="Scan shuru ho raha hai...")
                monitor = st.empty()
                records, t0 = [], time.time()
                worker_lock = threading.Lock()
                worker_status = {site: {"status": "Queued", "current_url": "", "pages": 0, "emails": 0, "error": ""} for site in urls}
                st.session_state.email_worker_status = worker_status

                def _job(site):
                    def _progress(event, payload):
                        with worker_lock:
                            state = worker_status.setdefault(site, {})
                            state["status"] = "Running"
                            state["current_url"] = payload.get("current_url", state.get("current_url", ""))
                            state["pages"] = payload.get("completed", state.get("pages", 0))
                            state["emails"] = payload.get("emails_found", state.get("emails", 0))
                    with worker_lock:
                        worker_status[site]["status"] = "Running"
                    scan = v21_scan_site(
                        site, delay=email_delay, use_browser=use_browser,
                        max_pages=int(max_pages_site), use_contact_pages=scan_contacts,
                        proxy_url=proxy_url, progress_cb=_progress,
                    )
                    rec = v21_build_record(site, scan, backlink_map.get(site))
                    with worker_lock:
                        worker_status[site]["status"] = "Completed" if not scan.get("errors") else "Completed with errors"
                        worker_status[site]["emails"] = len(scan.get("emails", {}))
                        worker_status[site]["pages"] = len(scan.get("pages", []))
                        worker_status[site]["error"] = " | ".join(scan.get("errors", [])[:2])
                    return rec

                try:
                    n_workers = 1 if use_browser else int(workers)
                    with ThreadPoolExecutor(max_workers=n_workers) as ex:
                        futs = {ex.submit(_job, site): site for site in urls}
                        for i, f in enumerate(as_completed(futs), start=1):
                            site = futs[f]
                            try:
                                records.append(f.result())
                            except Exception as exc:
                                with worker_lock:
                                    worker_status[site].update({"status": "Failed", "error": str(exc)[:180]})
                                records.append(v21_build_record(
                                    site, {"emails": {}, "errors": [str(exc)[:150]], "pages": [], "page_log": [],
                                     "socials": set(), "phones": set(), "title": "", "is_live": False, "kinds": set()},
                                ))
                            progress.progress(i / len(urls), text=f"Done {i}/{len(urls)} • {round(time.time() - t0, 1)}s • last: {site}")
                            with worker_lock:
                                snapshot = [{"Website": k, **v} for k, v in worker_status.items()]
                            monitor.dataframe(pd.DataFrame(snapshot), use_container_width=True, hide_index=True)
                finally:
                    st.session_state.email_scan_running = False
                progress.empty()

                result_df = pd.DataFrame(records)
                quality_order = {
                    "A • Same Domain Priority": 0,
                    "B • Same Domain Outreach Role": 1,
                    "C • Same Domain Support": 2,
                    "D • Gmail / Free Mail": 3,
                    "E • Other Domain": 4,
                    "Vendor Site": 5,
                    "—": 6,
                }
                result_df = result_df.sort_values("Quality", key=lambda s: s.map(quality_order)).reset_index(drop=True)
                st.session_state.email_df = result_df
                total_emails_found = int(result_df["Email Count"].sum()) if not result_df.empty else 0
                record_scan_history("Email Extraction", f"{len(records)} websites", total_emails_found, len(records))
                st.success(f"Completed {len(records)} websites in {round(time.time() - t0, 1)}s — {total_emails_found} emails found.")

    if st.session_state.email_df is not None:
        email_df = st.session_state.email_df
        c1, c2, c3, c4, c5, c6 = st.columns(6)
        c1.metric("Websites Scanned", len(email_df))
        c2.metric("Live / Dead", f"{int((email_df['Site Status'] == 'Live').sum())} / {int((email_df['Site Status'] == 'Dead').sum())}")
        c3.metric("Total Emails", int(email_df["Email Count"].sum()))
        c4.metric("Same Domain Emails", int(email_df["Same Domain Count"].sum()))
        c5.metric("Gmail / Free Mail", int(email_df["Free Mail Count"].sum()))
        c6.metric("Other Domain", int(email_df["Other Domain Count"].sum()))

        with st.container(border=True):
            st.markdown("#### 🔍 Filter & Sort")
            fc1, fc2, fc3, fc4 = st.columns([1.2, 1.3, 1.3, 1.5])
            with fc1:
                only_with_emails = st.checkbox("Sirf wo sites jahan email mili", value=False, key="em_only_with")
                only_same = st.checkbox("Sirf Same Domain emails wali sites", value=False, key="em_only_same")
                only_gmail = st.checkbox("Sirf Gmail / Free Mail wali sites", value=False, key="em_only_gmail")
                hide_vendor_sites = st.checkbox("🚫 Vendor / Multi-Niche sites hide karo", value=False, key="em_hide_vendor")
            with fc2:
                site_type_filter = st.multiselect(
                    "Site Type",
                    sorted(email_df["Site Type"].unique()),
                    key="em_site_type_f",
                )
            with fc3:
                live_status_filter = st.multiselect(
                    "Live / Dead Status",
                    sorted(email_df["Site Status"].unique()),
                    key="em_live_f",
                )
            with fc4:
                search_q = st.text_input("Search domain / email / page", "", key="em_search_q")

            sc1, sc2 = st.columns([2, 1])
            with sc1:
                sort_col = st.selectbox(
                    "Sort Results By Column",
                    [
                        "Quality",
                        "Same Domain Count",
                        "Free Mail Count",
                        "Other Domain Count",
                        "Email Count",
                        "Hidden / Obfuscated Count",
                        "Site Status",
                        "Site Type",
                        "Root Domain",
                    ],
                    key="em_sort_col",
                )
            with sc2:
                sort_dir = st.radio("Sort Order", ["Top to Bottom", "Bottom to Top"], horizontal=True, key="em_sort_dir")

            post_domain_cfg = render_domain_filter_panel("em_post")

            display_email_df = email_df.copy()
            if only_with_emails:
                display_email_df = display_email_df[display_email_df["Email Count"] > 0]
            if only_same:
                display_email_df = display_email_df[display_email_df["Same Domain Count"] > 0]
            if only_gmail:
                display_email_df = display_email_df[display_email_df["Free Mail Count"] > 0]
            if hide_vendor_sites:
                display_email_df = display_email_df[display_email_df["Site Type"] != "Vendor / Guest-Post Site"]
            if site_type_filter:
                display_email_df = display_email_df[display_email_df["Site Type"].isin(site_type_filter)]
            if live_status_filter:
                display_email_df = display_email_df[display_email_df["Site Status"].isin(live_status_filter)]
            display_email_df, _dom_removed = apply_domain_filter_df(
                display_email_df, post_domain_cfg, ["Root Domain", "Website"]
            )
            if _dom_removed:
                st.caption(f"🌐 Domain filter ne {sum(_dom_removed.values())} site(s) hide ki — {format_filter_reasons(_dom_removed)}")
            if search_q.strip():
                ql = search_q.strip().lower()
                display_email_df = display_email_df[display_email_df.astype(str).apply(lambda r: ql in " ".join(r).lower(), axis=1)]

            if not display_email_df.empty and sort_col in display_email_df.columns:
                asc = sort_dir == "Top to Bottom"
                display_email_df = display_email_df.sort_values(by=sort_col, ascending=asc).reset_index(drop=True)

            st.markdown("### 📊 Complete Results (Same Domain • Gmail / Free Mail • Other Domain)")
            st.dataframe(display_email_df, use_container_width=True, hide_index=True)

            render_export_buttons(
                display_email_df,
                "email_deep_report",
                "Deep Email Extraction Report",
                key_prefix="em_std",
                section_label="📊 Export Complete Report (Excel filter ke saath)",
                box_class="export-box-extracted",
            )

            outreach_cols = [
                "Website", "Root Domain", "Site Status", "Site Type", "Quality",
                "Best Email", "Best Email Group", "Best Email Method", "Best Email Confidence",
                "Info Emails (Same Domain)", "Admin Emails (Same Domain)", "Sales Emails (Same Domain)",
                "Names Emails (Same Domain)", "Marketing Emails (Same Domain)",
                "Other Role Emails (Same Domain)", "Support Emails (Same Domain)",
                "Gmail / Free Mail Emails", "Other Domain Emails",
                "Email Count", "Hidden / Obfuscated Count", "Pages Covered", "Status",
            ]
            outreach_df = display_email_df[[c for c in outreach_cols if c in display_email_df.columns]].copy()

            st.markdown("### 🎯 Outreach Export (Category-wise columns)")
            st.dataframe(outreach_df, use_container_width=True, hide_index=True)
            render_export_buttons(
                outreach_df,
                "outreach_emails_categorized",
                "Outreach Emails (Categorized)",
                key_prefix="em_outreach",
                section_label="🎯 Export Outreach File (Category columns + Gmail + Other Domain)",
                box_class="export-box-outreach",
                btn_labels=(
                    "🎯 Outreach Excel (.xlsx)",
                    "📝 Outreach Notepad (.txt)",
                    "🚀 Outreach CSV (.csv)",
                ),
            )
            email_report_panel(outreach_df, "email_report", default_filename="outreach_emails_report.xlsx")

            with st.expander("🔎 Page-by-page scan log (kaunsa page scan hua aur kya mila)"):
                log_df = display_email_df[["Website", "Pages Scanned", "Page Log", "Errors"]].copy()
                st.dataframe(log_df, use_container_width=True, hide_index=True)

# =========================================================
# 19D-1. PAGE: EMAIL FILTERS & MULTI-SELECT ORGANIZER
# =========================================================
elif page == "🧰 Email Filters":
    st.markdown(
        """
        <div class="page-header-wrap">
            <div class="eyebrow">EMAIL FILTER • MANUAL SELECTION • SORTING</div>
            <h2 class="page-main-title">🧰 Email Filters &amp; Selection</h2>
            <p class="page-sub-desc">Website-wise email table: kisi bhi category ki email manually select karein, selected emails ko row-wise organize karein, sort karein, aur sirf selected emails export/download karein.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )

    # Blue Import control — existing import logic remains unchanged.
    st.markdown("""<style>
    div[data-testid="stExpander"] > details > summary {
        background: linear-gradient(90deg,#075b96,#0879c9) !important;
        color: #fff !important;
        border-radius: 7px !important;
        border: 1px solid rgba(90,180,255,.55) !important;
    }
    div[data-testid="stDownloadButton"] button, div[data-testid="stButton"] button[kind="primary"] {
        background: linear-gradient(90deg,#075b96,#0879c9) !important;
        border-color: #1587d8 !important;
        color: #fff !important;
    }
    </style>""", unsafe_allow_html=True)

    # Optional import: the same table can be brought back into Email Filters later.
    with st.expander("📥 Import Email Filter Excel / CSV", expanded=False):
        imported_file = st.file_uploader(
            "Previously exported Email Filter file upload karein",
            type=["xlsx", "csv"],
            key="email_filter_import_file",
        )
        if imported_file is not None:
            try:
                if imported_file.name.lower().endswith(".csv"):
                    imported_df = pd.read_csv(imported_file)
                else:
                    imported_df = pd.read_excel(imported_file)
                st.session_state["email_filter_imported_df"] = imported_df
                st.success(f"Imported {len(imported_df)} rows from {imported_file.name}")
            except Exception as exc:
                st.error(f"Import failed: {exc}")

    source_email_df = st.session_state.get("email_filter_imported_df")
    if source_email_df is None or source_email_df.empty:
        source_email_df = st.session_state.get("email_df")

    if source_email_df is None or source_email_df.empty:
        st.info("Pehle 📧 Email Extraction page par scan complete karein, ya upar se previously exported Excel/CSV import karein.")
    else:
        # Keep the category order stable. Marketing is intentionally included in
        # the same selectable/high-priority flow as the other outreach roles.
        category_order = ["Info", "Admin", "Sales", "Marketing", "Names", "Support", "Other"]
        category_priority = {cat: i for i, cat in enumerate(category_order)}

        def _split_emails(value):
            if value is None or (isinstance(value, float) and pd.isna(value)):
                return []
            text = str(value).strip()
            if not text:
                return []
            # Extraction reports use comma-separated cells; tolerate semicolon/newline exports too.
            parts = re.split(r"[,;\n]+", text)
            return list(dict.fromkeys(x.strip().lower() for x in parts if "@" in x and x.strip()))

        def _email_filter_category(email_address, site_root):
            try:
                local, email_domain = str(email_address).strip().lower().split("@", 1)
            except ValueError:
                return None
            if site_root and get_root_domain(email_domain) != site_root:
                return None
            local_base = local.split("+", 1)[0]
            tokens = [x for x in re.split(r"[._-]+", local_base) if x]
            first = tokens[0] if tokens else local_base
            joined = re.sub(r"[^a-z]", "", local_base)

            excluded_aliases = {
                "billing", "billings", "invoice", "invoices", "payment", "payments",
                "privacy", "dpo", "dataprotection", "dataprotectionofficer",
            }
            if first in excluded_aliases or joined in excluded_aliases:
                return None

            role_patterns = [
                ("Info", ("info", "information")),
                ("Admin", ("admin", "administrator")),
                ("Sales", ("sales", "sale")),
                ("Marketing", ("marketing", "mktg", "ads", "advertising", "advertise", "partnerships", "partner")),
                ("Support", ("support", "help", "helpdesk", "service")),
                ("Other", ("contact", "contacts", "enquiry", "enquiries", "inquiry", "inquiries", "editorial", "editor", "editors")),
            ]
            for role, aliases in role_patterns:
                if first in aliases or joined in aliases:
                    return role
            if v21_classify(email_address, site_root)[0] == "Names":
                return "Names"
            return None

        def _social_values(row):
            value = row.get("Social Profiles", "")
            if isinstance(value, str):
                return [x.strip() for x in value.split("|") if x.strip()]
            return []

        # Build one record per website. This keeps all categories from the same URL
        # on the same row, instead of flattening every email into separate rows.
        site_records = []
        for _, source_row in source_email_df.iterrows():
            website = str(source_row.get("Website", source_row.get("Website URL", ""))).strip()
            root_domain = str(source_row.get("Root Domain", "")).strip().lower() or get_root_domain(website)
            if not website:
                continue

            categories = {cat: [] for cat in category_order}
            raw_source_map = source_row.get("Same Domain Email Sources", "")
            source_map = {}
            if isinstance(raw_source_map, str) and raw_source_map.strip():
                try:
                    parsed_map = json.loads(raw_source_map)
                    if isinstance(parsed_map, dict):
                        source_map = {str(k).lower(): str(v) for k, v in parsed_map.items()}
                except (ValueError, TypeError):
                    source_map = {}

            # Prefer the explicit category columns generated by Email Extraction.
            col_map = {
                "Info": "Info Emails (Same Domain)",
                "Admin": "Admin Emails (Same Domain)",
                "Sales": "Sales Emails (Same Domain)",
                "Marketing": "Marketing Emails (Same Domain)",
                "Names": "Names Emails (Same Domain)",
                "Other": "Other Role Emails (Same Domain)",
                "Support": "Support Emails (Same Domain)",
            }
            for cat, col in col_map.items():
                for email_address in _split_emails(source_row.get(col, "")):
                    if email_address not in categories[cat]:
                        categories[cat].append(email_address)

            # Fallback for imported/custom files that only have an all-emails column.
            if not any(categories.values()):
                for email_address in _split_emails(source_row.get("Same Domain Emails (All)", "")):
                    cat = _email_filter_category(email_address, root_domain)
                    if cat and email_address not in categories[cat]:
                        categories[cat].append(email_address)

            # Best Email may not exist in the category columns in an older export.
            best_email = str(source_row.get("Best Email", "")).strip().lower()
            if best_email and "@" in best_email and not any(best_email in vals for vals in categories.values()):
                cat = _email_filter_category(best_email, root_domain)
                if cat:
                    categories[cat].insert(0, best_email)

            if not any(categories.values()):
                continue

            # Keep only unique emails across categories.
            seen = set()
            for cat in category_order:
                clean = []
                for email_address in categories[cat]:
                    if email_address not in seen:
                        clean.append(email_address)
                        seen.add(email_address)
                categories[cat] = clean

            site_records.append({
                "Website URL": website,
                "Site Type": str(source_row.get("Site Type", "Genuine Site")),
                "Best Email": best_email,
                "Best Email Source": str(source_row.get("Best Email Found On", "")),
                "Social Media Accounts": _social_values(source_row),
                "categories": categories,
                "source_map": source_map,
            })

        if not site_records:
            st.warning("Current/imported results mein selectable same-domain emails nahi milin. Billing, Privacy aur DPO addresses intentionally excluded hain.")
        else:
            # Selection is persisted per website, so sorting/filtering never loses manual choices.
            selection_state = st.session_state.setdefault("email_filter_site_selected", {})
            if not isinstance(selection_state, dict):
                selection_state = {}
                st.session_state["email_filter_site_selected"] = selection_state

            def _site_key(rec):
                return rec["Website URL"].strip().lower()

            def _selected_for_site(rec):
                vals = selection_state.get(_site_key(rec), [])
                valid = {e for cat in category_order for e in rec["categories"].get(cat, [])}
                return [e for e in vals if e in valid]

            def _toggle_site_email(rec, email_address):
                key = _site_key(rec)
                current = _selected_for_site(rec)
                if email_address in current:
                    current = [x for x in current if x != email_address]
                else:
                    current.append(email_address)
                selection_state[key] = current
                st.session_state["email_filter_site_selected"] = selection_state

            # Sorting: selected category rows first; all other row information moves with the row.
            sort_options = ["Default Order", "Info", "Admin", "Sales", "Marketing", "Names", "Support", "Other", "Best Email"]
            sort_choice = st.selectbox(
                "🔃 Sort / Priority Order",
                sort_options,
                help="Category select karne par us category wali websites complete row ke saath top par aa jayengi.",
                key="email_filter_sort_choice",
            )
            sort_desc = st.checkbox("Descending order", value=False, key="email_filter_sort_desc")
            search_text = st.text_input("🔎 Search website / email", key="email_filter_search_text")
            ef_domain_cfg = render_domain_filter_panel("ef")

            def _sort_key(rec):
                if sort_choice == "Default Order":
                    return (0,)
                if sort_choice == "Best Email":
                    return (0 if rec["Best Email"] else 1, rec["Best Email"] or "")
                count = len(rec["categories"].get(sort_choice, []))
                return (-count if not sort_desc else count, rec["Website URL"].lower())

            visible_records = site_records[:]
            if search_text.strip():
                q = search_text.strip().lower()
                visible_records = [
                    rec for rec in visible_records
                    if q in rec["Website URL"].lower()
                    or q in rec["Best Email"].lower()
                    or any(q in e for cat in category_order for e in rec["categories"].get(cat, []))
                ]
            if ef_domain_cfg["active"]:
                _kept_records, _ef_reasons = [], Counter()
                for rec in visible_records:
                    _ok, _why = domain_filter_check(rec["Website URL"], ef_domain_cfg)
                    if _ok:
                        _kept_records.append(rec)
                    else:
                        _ef_reasons[_why] += 1
                visible_records = _kept_records
                if _ef_reasons:
                    st.caption(f"🌐 Domain filter ne {sum(_ef_reasons.values())} website(s) hide ki — {format_filter_reasons(_ef_reasons)}")
            if sort_choice != "Default Order":
                visible_records.sort(key=_sort_key)

            total_selected = sum(len(_selected_for_site(rec)) for rec in site_records)
            st.caption(
                f"{len(visible_records)} websites • {total_selected} selected emails • "
                "Marketing included • each website stays as one complete row."
            )

            # -------------------------------------------------------------
            # MINI SPREADSHEET POPUP — TRUE GRID / DIRECT CELL SELECTION
            # -------------------------------------------------------------
            # Use Streamlit's native dataframe grid here.  It gives us the
            # Excel-like variable column widths + horizontal/vertical scroll,
            # while on_select lets the user click the actual EMAIL CELL itself.
            # The selected cell is then persisted in session state and painted
            # blue on the next render.
            st.markdown(
                """
                <style>
                /* Compact launch card */
                .ef-open-card {
                    border: 1px solid rgba(83,178,235,.34);
                    border-radius: 10px;
                    padding: 10px 12px;
                    background: linear-gradient(135deg,rgba(7,35,60,.96),rgba(5,22,41,.96));
                    margin-top: 6px;
                    margin-bottom: 6px;
                }
                div[data-testid="stDownloadButton"] button,
                div[data-testid="stButton"] button[kind="primary"] {
                    background: linear-gradient(90deg,#075b96,#0879c9) !important;
                    border-color: #1587d8 !important;
                    color: #fff !important;
                }
                div[data-testid="stExpander"] > details > summary {
                    background: linear-gradient(90deg,#075b96,#0879c9) !important;
                    color: #fff !important;
                    border-radius: 7px !important;
                }
                </style>
                <div class="ef-open-card">
                    <div style="font-size:14px;font-weight:750;">📊 Email Filter Spreadsheet</div>
                    <div style="font-size:11px;opacity:.72;margin-top:2px;">
                        True spreadsheet grid — har column ki width uske data ke mutabiq, left/right + up/down scrolling, aur EMAIL CELL par direct click se selection.
                    </div>
                </div>
                """,
                unsafe_allow_html=True,
            )

            @st.dialog("📊 Email Filter Spreadsheet", width="large")
            def _open_email_filter_spreadsheet():
                """Excel-style compact grid.

                The email itself is the selection target.  A click on an email
                cell toggles that exact email for that exact website row.
                Selected email cells are rendered green after the rerun.
                """
                import html as _html

                st.markdown(
                    """
                    <style>
                    div[role="dialog"] {
                        width: min(1240px, 96vw) !important;
                        max-width: 1240px !important;
                    }
                    div[role="dialog"] > div {
                        max-height: 90vh !important;
                        overflow: hidden !important;
                    }
                    /* Make the native dataframe look like a compact sheet. */
                    div[role="dialog"] [data-testid="stDataFrame"] {
                        border: 1px solid rgba(60,160,225,.42) !important;
                        border-radius: 8px !important;
                        overflow: hidden !important;
                    }
                    div[role="dialog"] [data-testid="stDataFrame"] iframe {
                        border-radius: 8px !important;
                    }
                    </style>
                    """,
                    unsafe_allow_html=True,
                )

                # Build each row from ONLY that row's emails.  Empty category
                # gaps are removed; row 2 emails can never move into row 1.
                row_email_lists = []
                max_email_slots = 0
                for rec in visible_records:
                    row_emails = []
                    seen_row = set()
                    for cat in category_order:
                        for email_address in rec["categories"].get(cat, []):
                            if email_address not in seen_row:
                                seen_row.add(email_address)
                                row_emails.append((email_address, cat))
                    row_email_lists.append(row_emails)
                    max_email_slots = max(max_email_slots, len(row_emails))

                st.caption(
                    f"{len(visible_records)} websites • {total_selected} selected emails • "
                    "Email ke exact cell par click karein. Green = selected • dobara click = unselect."
                )

                if not max_email_slots:
                    st.info("Is spreadsheet mein koi email available nahi hai.")
                else:
                    # Dataframe columns are deliberately semantic so Streamlit
                    # sizes them according to content instead of forcing every
                    # column to the same width.
                    sheet_rows = []
                    cell_lookup = {}
                    for row_idx, (rec, row_emails) in enumerate(zip(visible_records, row_email_lists)):
                        selected_now = _selected_for_site(rec)
                        row_data = {
                            "#": row_idx + 1,
                            "Website": rec["Website URL"],
                            "Best Email": rec["Best Email"] or "",
                            "Type": "",
                            "Group": "",
                        }
                        if rec["Best Email"]:
                            for cat in category_order:
                                if rec["Best Email"] in rec["categories"].get(cat, []):
                                    row_data["Type"] = cat
                                    row_data["Group"] = "Same Domain"
                                    break
                            # Best Email is also a real selectable email cell.
                            cell_lookup[f"{row_idx}:Best Email"] = {
                                "email": rec["Best Email"],
                                "rec": rec,
                            }

                        for slot in range(max_email_slots):
                            col_name = f"Email {slot + 1}"
                            row_data[col_name] = row_emails[slot][0] if slot < len(row_emails) else ""
                            if slot < len(row_emails):
                                cell_lookup[f"{row_idx}:{col_name}"] = {
                                    "email": row_emails[slot][0],
                                    "rec": rec,
                                }

                        # Keep Selected Emails in ONE column, but each selected
                        # address gets its own line so selections remain distinct.
                        row_data["Selected Emails"] = "\n".join(selected_now) if selected_now else ""
                        sheet_rows.append(row_data)

                    sheet_df = pd.DataFrame(sheet_rows)

                    # Highlight selected email cells blue.  This is persistent
                    # because the selection is stored in session_state.
                    def _style_selected_cells(styler):
                        for row_idx, row_emails in enumerate(row_email_lists):
                            selected_set = set(_selected_for_site(visible_records[row_idx]))
                            for slot, (email_address, _cat) in enumerate(row_emails, start=1):
                                col_name = f"Email {slot}"
                                if email_address in selected_set and col_name in sheet_df.columns:
                                    try:
                                        styler.set_properties(
                                            subset=pd.IndexSlice[[row_idx], [col_name]],
                                            **{
                                                "background-color": "#16a34a",
                                                "color": "white",
                                                "font-weight": "700",
                                            },
                                        )
                                    except Exception:
                                        pass
                            # Give Selected Emails a very light blue visual cue.
                            if selected_set and "Selected Emails" in sheet_df.columns:
                                try:
                                    styler.set_properties(
                                        subset=pd.IndexSlice[[row_idx], ["Selected Emails"]],
                                        **{
                                            "background-color": "#e9f8ed",
                                            "font-weight": "700",
                                        },
                                    )
                                except Exception:
                                    pass
                        return styler

                    styled_sheet = sheet_df.style.pipe(_style_selected_cells)

                    # Variable-width, spreadsheet-like column configuration.
                    column_config = {
                        "#": st.column_config.NumberColumn("#", width="small", format="%d"),
                        "Website": st.column_config.TextColumn("Website", width="large"),
                        "Best Email": st.column_config.TextColumn("Best Email", width="large"),
                        "Type": st.column_config.TextColumn("Type", width="small"),
                        "Group": st.column_config.TextColumn("Group", width="small"),
                        "Selected Emails": st.column_config.TextColumn("Selected Emails", width="large"),
                    }
                    for slot in range(max_email_slots):
                        column_config[f"Email {slot + 1}"] = st.column_config.TextColumn(
                            f"Email {slot + 1}", width="medium"
                        )

                    # Native dataframe selection = direct click on the actual
                    # email cell.  IMPORTANT: give every render a fresh widget key
                    # after a click.  This prevents Streamlit from keeping the old
                    # cell selection and allows continuous clicking, including
                    # clicking the same email again to unselect it.
                    grid_nonce = int(st.session_state.get("email_filter_grid_nonce", 0))
                    grid_key = f"email_filter_native_spreadsheet_{grid_nonce}"
                    event = st.dataframe(
                        styled_sheet,
                        column_config=column_config,
                        hide_index=True,
                        use_container_width=True,
                        height=560,
                        on_select="rerun",
                        selection_mode="single-cell",
                        key=grid_key,
                    )

                    def _get_selected_cells(_event):
                        """Read dataframe selection across Streamlit API variants."""
                        try:
                            selection = getattr(_event, "selection", None)
                        except Exception:
                            selection = None
                        if selection is None and isinstance(_event, dict):
                            selection = _event.get("selection", _event)

                        cells = None
                        if selection is not None:
                            try:
                                cells = getattr(selection, "cells", None)
                            except Exception:
                                cells = None
                            if cells is None and isinstance(selection, dict):
                                cells = selection.get("cells", [])
                        return list(cells or [])

                    def _cell_to_hit(cell):
                        # Newer Streamlit versions may return a dict/object with
                        # row + column_name/column; older versions may return
                        # a string such as "3:Email 2".
                        row_i = None
                        col_name = None
                        if isinstance(cell, dict):
                            row_i = cell.get("row")
                            col_name = cell.get("column_name") or cell.get("columnName")
                            if col_name is None and cell.get("column") is not None:
                                # Streamlit versions differ: `column` may be the
                                # actual column name ("Email 1") or a numeric index.
                                raw_col = cell.get("column")
                                if isinstance(raw_col, str) and raw_col in sheet_df.columns:
                                    col_name = raw_col
                                else:
                                    try:
                                        c_i = int(raw_col)
                                        all_cols = list(sheet_df.columns)
                                        if 0 <= c_i < len(all_cols):
                                            col_name = all_cols[c_i]
                                    except Exception:
                                        pass
                        else:
                            try:
                                row_i = getattr(cell, "row", None)
                                col_name = (
                                    getattr(cell, "column_name", None)
                                    or getattr(cell, "columnName", None)
                                    or getattr(cell, "column", None)
                                )
                                if isinstance(col_name, int):
                                    all_cols = list(sheet_df.columns)
                                    if 0 <= col_name < len(all_cols):
                                        col_name = all_cols[col_name]
                            except Exception:
                                pass
                            if row_i is None or col_name is None:
                                coord = str(cell)
                                if ":" in coord:
                                    left, right = coord.split(":", 1)
                                    try:
                                        row_i = int(left)
                                    except Exception:
                                        row_i = None
                                    try:
                                        col_i = int(right)
                                        all_cols = list(sheet_df.columns)
                                        if 0 <= col_i < len(all_cols):
                                            col_name = all_cols[col_i]
                                    except Exception:
                                        col_name = right.strip()

                        if row_i is None or col_name is None:
                            return None
                        try:
                            row_i = int(row_i)
                        except Exception:
                            return None
                        return cell_lookup.get(f"{row_i}:{col_name}")

                    selected_cells = _get_selected_cells(event)
                    if selected_cells:
                        hit = _cell_to_hit(selected_cells[0])
                        if hit and hit.get("email"):
                            _toggle_site_email(hit["rec"], hit["email"])
                            # Fresh widget key on the next rerun = no stale pink
                            # selection overlay and the user can immediately click
                            # another email (or the same one to unselect).
                            st.session_state["email_filter_grid_nonce"] = grid_nonce + 1
                            st.rerun()

                st.caption(
                    "↔ Left/right scroll • ↕ Up/down scroll • har column ki width data ke mutabiq • "
                    "email ke exact cell par click = select/unselect. Green = selected."
                )

            # Keep the spreadsheet dialog open across every selection rerun.
            # A dataframe cell click causes Streamlit to rerun; without this
            # persistent flag the dialog can disappear after the first click.
            if st.button("📊 Open Spreadsheet", type="primary", use_container_width=True, key="email_filter_open_spreadsheet"):
                st.session_state["email_filter_spreadsheet_open"] = True
                st.rerun()

            if st.session_state.get("email_filter_spreadsheet_open", False):
                _open_email_filter_spreadsheet()

            # Browser clipboard helper for the row-level Copy button.
            copy_payload = st.session_state.pop("email_filter_copy_payload", "")
            if copy_payload:
                import streamlit.components.v1 as components
                safe_payload = json.dumps(copy_payload)
                components.html(
                    f"""
                    <script>
                    const text = {safe_payload};
                    navigator.clipboard.writeText(text);
                    </script>
                    """,
                    height=1,
                )
                st.success("Selected emails copied — only that row's selected emails were copied.")

            # Selected output: one row per website, with Selected Email 1/2/3... in adjacent columns.
            selected_export_rows = []
            max_selected = 0
            for rec in site_records:
                selected = _selected_for_site(rec)
                if not selected:
                    continue
                max_selected = max(max_selected, len(selected))
                out = {
                    "Website URL": rec["Website URL"],
                    "Site Type": rec["Site Type"],
                    "Best Email": rec["Best Email"],
                    "Best Email Source": rec["Best Email Source"],
                    "Social Media Accounts": " | ".join(rec["Social Media Accounts"]),
                }
                for n, email_address in enumerate(selected, start=1):
                    out[f"Selected Email {n}"] = email_address
                    cat = next((c for c in category_order if email_address in rec["categories"].get(c, [])), "")
                    out[f"Selected Email {n} Type"] = cat
                selected_export_rows.append(out)

            st.markdown("### 🎯 Selected Emails — Final Output")
            if selected_export_rows:
                selected_export_df = pd.DataFrame(selected_export_rows)
                # Ensure all Selected Email N columns exist for a consistent Excel layout.
                for n in range(1, max_selected + 1):
                    if f"Selected Email {n}" not in selected_export_df.columns:
                        selected_export_df[f"Selected Email {n}"] = ""
                    if f"Selected Email {n} Type" not in selected_export_df.columns:
                        selected_export_df[f"Selected Email {n} Type"] = ""

                base_cols = ["Website URL", "Site Type", "Best Email", "Best Email Source", "Social Media Accounts"]
                dynamic_cols = []
                for n in range(1, max_selected + 1):
                    dynamic_cols.extend([f"Selected Email {n}", f"Selected Email {n} Type"])
                selected_export_df = selected_export_df[base_cols + dynamic_cols]
                st.dataframe(selected_export_df, use_container_width=True, hide_index=True)

                selected_only = []
                for rec in site_records:
                    selected_only.extend(_selected_for_site(rec))
                selected_only = list(dict.fromkeys(selected_only))
                selected_text = "\n".join(selected_only)

                exp1, exp2, exp3, exp4 = st.columns(4)
                with exp1:
                    st.download_button(
                        "📊 Download Selected Excel",
                        data=dataframe_to_excel(selected_export_df, "Selected Emails"),
                        file_name="selected_email_filter.xlsx",
                        mime="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
                        use_container_width=True,
                        type="primary",
                        key="email_filter_selected_xlsx_v2",
                    )
                with exp2:
                    st.download_button(
                        "📝 Download Selected Emails (.txt)",
                        data=selected_text.encode("utf-8"),
                        file_name="selected_emails.txt",
                        mime="text/plain",
                        use_container_width=True,
                        type="primary",
                        key="email_filter_selected_txt_v2",
                    )
                with exp3:
                    st.download_button(
                        "📋 Download Selected CSV",
                        data=selected_export_df.to_csv(index=False).encode("utf-8-sig"),
                        file_name="selected_email_filter.csv",
                        mime="text/csv",
                        use_container_width=True,
                        type="primary",
                        key="email_filter_selected_csv_v2",
                    )
                with exp4:
                    if st.button("🗑️ Clear All Selections", use_container_width=True, key="email_filter_clear_all_v2"):
                        st.session_state["email_filter_site_selected"] = {}
                        st.rerun()

                st.caption("TXT download mein sirf selected email addresses hain — URL, Site Type, Best Email ya koi aur material شامل نہیں ہے۔")
            else:
                st.info("Abhi koi email select nahi ki gayi. Upar kisi bhi category mein email par click karein.")

# =========================================================
# 19E. PAGE: PROFESSIONAL TOXIC BACKLINK AUDIT & DA/PA (V18.0)
# =========================================================
elif page == "🛡️ Toxic Backlink Audit":
    st.markdown(
        """
        <div class="page-header-wrap">
            <div class="eyebrow">MOZ / AHREFS / SEMRUSH GRADE AUDIT</div>
            <h2 class="page-main-title">🛡️ Toxic Backlink Risk, DA/PA &amp; Spam Score Audit</h2>
            <p class="page-sub-desc">Live crawl + multi-signal toxicity calibration: <b>URL, Title, Anchor Text, Spam Score %, DA, PA, Link Type (DoFollow/NoFollow)</b> aur Google Disavow file.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    with st.container(border=True):
        tox_tab1, tox_tab2, tox_tab3 = st.tabs(["✍️ Paste Backlink URLs", "📂 Upload CSV / TXT", "🔗 Import from Backlink Finder"])
        tox_candidates = []
        tox_label = "Manual List"
        with tox_tab1:
            tox_paste = st.text_area(
                "Paste backlink URLs (one per line)",
                height=170,
                placeholder="https://example.com/seo-guide\nhttp://free-casino-bonuses.xyz/win",
                key="tox_paste_area",
            )
            if tox_paste.strip():
                tox_candidates = parse_raw_url_list(tox_paste.splitlines())
                tox_label = f"Pasted ({len(tox_candidates)} URLs)"
        with tox_tab2:
            tox_file = st.file_uploader("Upload CSV or TXT file with backlink URLs", type=["csv", "txt"], key="tox_file_up")
            if tox_file:
                tox_candidates = parse_uploaded_urls(tox_file)
                tox_label = f"File: {tox_file.name}"
        with tox_tab3:
            if st.session_state.backlink_df is not None and not st.session_state.backlink_df.empty:
                st.info(f"{len(st.session_state.backlink_df)} backlinks available from Backlink Finder session.")
                if st.checkbox("Use Backlink Finder results", value=True, key="tox_use_session"):
                    tox_candidates = st.session_state.backlink_df.to_dict(orient="records")
                    tox_label = f"Session Backlinks ({len(tox_candidates)})"
            else:
                st.caption("No backlinks extracted yet in Backlink Finder.")

        c_t1, c_t2, c_t3 = st.columns([2, 1, 1])
        with c_t1:
            target_dom_audit = st.text_input(
                "Your Target Domain (Optional — helps detect exact Anchor Text & DoFollow/NoFollow on referring page)",
                placeholder="e.g. techbullion.com or alphadigitalcrew.com",
                key="tox_target_domain",
            )
        with c_t2:
            disavow_threshold = st.slider("Disavow Threshold %", 25, 90, 60, key="tox_thresh_slider")
        with c_t3:
            tox_workers = st.number_input("Parallel Audit Workers", 1, 16, 10, key="tox_workers_num")

        if st.button("🚀 Run Full DA/PA & Toxic Spam Audit", type="primary", use_container_width=True, key="tox_run_btn"):
            if not tox_candidates:
                st.error("Please provide backlink URLs via paste, upload, or Backlink Finder session.")
            else:
                with st.spinner(f"Auditing {len(tox_candidates)} URLs (checking live titles, anchors, DA, PA, Spam Score & Link Type)..."):
                    df_tox = analyze_toxic_backlinks_v18(tox_candidates, target_domain=target_dom_audit, workers=int(tox_workers))
                    disavow_txt = build_disavow_file_v17(df_tox, threshold=int(disavow_threshold))
                st.session_state.toxic_df = df_tox
                st.session_state.disavow_text = disavow_txt
                flagged = int((df_tox["Spam Score Num"] >= int(disavow_threshold)).sum()) if not df_tox.empty else 0
                record_scan_history("Toxic Backlink Audit", tox_label, len(df_tox), flagged)
                st.success(f"Audited {len(df_tox)} backlinks — {flagged} high-risk link(s) flagged.")

    if st.session_state.toxic_df is not None and not st.session_state.toxic_df.empty:
        df_tox = st.session_state.toxic_df
        t1, t2, t3, t4, t5 = st.columns(5)
        t1.metric("Backlinks Audited", len(df_tox))
        t2.metric("🔴 High Risk", int((df_tox["Spam Score Num"] >= 60).sum()))
        t3.metric("🟡 Medium Risk", int(((df_tox["Spam Score Num"] >= 30) & (df_tox["Spam Score Num"] < 60)).sum()))
        t4.metric("Avg Spam Score", f"{round(df_tox['Spam Score Num'].mean(), 1)}%")
        t5.metric("Avg DA / PA", f"{round(df_tox['DA'].mean(), 1)} / {round(df_tox['PA'].mean(), 1)}")

        moz_cols = ["URL", "Title", "Anchor Text", "Spam Score", "DA", "PA", "Link Type", "Root Domain", "Live Status", "Risk Status", "Flags"]
        display_tox = df_tox[[c for c in moz_cols if c in df_tox.columns]].copy()

        with st.container(border=True):
            st.markdown("### 🛡️ Backlink Audit Results (URL • Title • Anchor Text • Spam Score • DA • PA • Link Type)")
            st.dataframe(display_tox, use_container_width=True, hide_index=True)

            moz_export_df = display_tox[["URL", "Title", "Anchor Text", "Spam Score", "DA", "PA", "Link Type"]].copy()
            render_export_buttons(
                moz_export_df,
                "backlink_audit_moz_format",
                "Backlink Audit (DA PA Spam Score)",
                key_prefix="tox_moz_exp",
                section_label="📊 Export Professional Audit Report (URL • Title • Anchor Text • Spam Score • DA • PA • Link Type)",
                box_class="export-box-extracted",
                btn_labels=(
                    "📊 Audit Excel (.xlsx)",
                    "📝 Audit Notepad (.txt)",
                    "📄 Audit CSV (.csv)",
                ),
            )
            email_report_panel(moz_export_df, "tox_email_panel", default_filename="backlink_audit_report.xlsx")

        with st.container(border=True):
            st.markdown("### 📄 Auto-Generated Google Disavow File (`disavow.txt`)")
            st.code(st.session_state.disavow_text, language="text")
            st.download_button(
                "⬇️ Download Google Disavow (.txt)",
                st.session_state.disavow_text.encode("utf-8"),
                f"google_disavow_{datetime.now().strftime('%Y%m%d')}.txt",
                "text/plain",
                use_container_width=True,
                type="primary",
                key="tox_dl_disavow",
            )

# =========================================================
# 19F. PAGE: CONTENT GAP ANALYSIS
# =========================================================
elif page == "🧠 Content Gap Analysis":
    st.markdown(
        """
        <div class="page-header-wrap">
            <div class="eyebrow">TOPICAL AUTHORITY ENGINE</div>
            <h2 class="page-main-title">🧠 Content &amp; Topic Gap Analysis</h2>
            <p class="page-sub-desc">Apne page ko competitors ke saath compare karein aur missing topics/subtopics nikaalein.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    with st.container(border=True):
        cg_your_url = st.text_input("Your Page / Article URL", placeholder="https://yourwebsite.com/blog/seo-guide", key="cg_your_url")
        cg_comp_urls = st.text_area("Competitor Page URLs (one per line, up to 5)", height=130, placeholder="https://competitor1.com/seo-guide", key="cg_comp_urls")
        if st.button("🚀 Analyze Content & Topic Gaps", type="primary", use_container_width=True, key="cg_run_btn"):
            comps = parse_raw_url_list(cg_comp_urls.splitlines())[:5]
            if not ensure_url(cg_your_url) or not comps:
                st.error("Please enter your page URL and at least one valid competitor URL.")
            else:
                with st.spinner("Scanning headings and body topics..."):
                    gap_df, heads_df, err = run_content_gap_v17(cg_your_url, comps, delay=delay, use_browser=use_browser)
                if err:
                    st.error(err)
                else:
                    st.session_state.content_gap_df = gap_df
                    st.session_state.content_gap_headings_df = heads_df
                    record_scan_history("Content Gap Analysis", f"{get_host(cg_your_url)} vs {len(comps)}", len(gap_df), len(heads_df))
                    st.success(f"Found {len(gap_df)} missing topic opportunities.")

    if st.session_state.content_gap_df is not None:
        st.dataframe(st.session_state.content_gap_df, use_container_width=True, hide_index=True)
        render_export_buttons(st.session_state.content_gap_df, "content_gap_report", "Content Gap Report", key_prefix="cg_exp")
        email_report_panel(st.session_state.content_gap_df, "cg_email_panel", default_filename="content_gap_report.xlsx")

# =========================================================
# 19G. PAGE: SERP HISTORY TRACKER
# =========================================================
elif page == "📈 SERP History Tracker":
    st.markdown(
        """
        <div class="page-header-wrap">
            <div class="eyebrow">RANKING MONITOR</div>
            <h2 class="page-main-title">📈 Live SERP Position &amp; History Tracker</h2>
            <p class="page-sub-desc">Target keyword ke liye apni domain ki live Top-30 SERP position check karein.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    with st.container(border=True):
        s1, s2 = st.columns(2)
        with s1:
            serp_kw = st.text_input("Target Keyword", placeholder="e.g. guest posting service", key="serp_kw_input")
        with s2:
            serp_dom = st.text_input("Target Domain", placeholder="e.g. alphadigitalcrew.com", key="serp_dom_input")
        if st.button("📡 Check & Log Live SERP Position", type="primary", use_container_width=True, key="serp_check_btn"):
            if not clean_text(serp_kw) or not clean_text(serp_dom):
                st.error("Please enter both a target keyword and a target domain.")
            else:
                with st.spinner("Querying live SERP positions (Top 30)..."):
                    entry, err = track_serp_position_v17(serp_kw, serp_dom, delay=delay)
                if err:
                    st.error(err)
                else:
                    st.session_state.serp_history_list.insert(0, entry)
                    record_scan_history("SERP Tracker", f"{entry['Keyword']} ({entry['Target Domain']})", entry["Position"], 30)
                    st.success(f"Logged: **{entry['Keyword']}** → **{entry['Rank Label']}**")

    if st.session_state.serp_history_list:
        df_serp = pd.DataFrame(st.session_state.serp_history_list)
        st.dataframe(df_serp, use_container_width=True, hide_index=True)
        render_export_buttons(df_serp, "serp_ranking_history", "SERP Ranking History", key_prefix="serp_exp")
        email_report_panel(df_serp, "serp_email_panel", default_filename="serp_ranking_history.xlsx")

# =========================================================
# 19H. PAGE: KEYWORD DIFFICULTY
# =========================================================
elif page == "🎯 Keyword Difficulty":
    st.markdown(
        """
        <div class="page-header-wrap">
            <div class="eyebrow">SERP COMPETITION INTELLIGENCE</div>
            <h2 class="page-main-title">🎯 Keyword Difficulty (KD) Scoring</h2>
            <p class="page-sub-desc">Top-10 SERP competitors aur competition difficulty score (0-100) calculate karein.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    with st.container(border=True):
        kd_kw_input = st.text_input("Enter Target Keyword", placeholder="e.g. buy high da backlinks", key="kd_kw_box")
        if st.button("🎯 Calculate Keyword Difficulty Score", type="primary", use_container_width=True, key="kd_calc_btn"):
            if not clean_text(kd_kw_input):
                st.error("Please enter a keyword to analyze.")
            else:
                with st.spinner("Analyzing Top 10 SERP competitors..."):
                    kd_res, err = score_keyword_difficulty_v17(kd_kw_input, delay=delay)
                if err:
                    st.error(err)
                else:
                    st.session_state.kd_result = kd_res
                    record_scan_history("Keyword Difficulty", kd_res["keyword"], kd_res["kd_score"], kd_res["high_auth_hits"])
                    st.success(f"KD Score for '{kd_res['keyword']}': {kd_res['kd_score']}/100")

    if st.session_state.kd_result is not None:
        kd_res = st.session_state.kd_result
        st.markdown(f"### Verdict: {kd_res['verdict']}")
        st.dataframe(kd_res["comp_df"], use_container_width=True, hide_index=True)
        render_export_buttons(kd_res["comp_df"], "keyword_difficulty", "Keyword Difficulty SERP Breakdown", key_prefix="kd_exp")
        email_report_panel(kd_res["comp_df"], "kd_email_panel", default_filename="keyword_difficulty_report.xlsx")

# =========================================================
# 20. PAGE: REPORTS CENTER
# =========================================================
elif page == "📊 Reports Center":
    st.markdown(
        """
        <div class="page-header-wrap">
            <h2 class="page-main-title">📊 Reports Center</h2>
            <p class="page-sub-desc">Access, download, or email all reports generated during this session.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    with st.container(border=True):
        has_any = False
        if st.session_state.backlink_df is not None:
            has_any = True
            st.markdown("### 🔗 Extracted Backlinks Report")
            st.dataframe(st.session_state.backlink_df, use_container_width=True, hide_index=True)
            render_export_buttons(st.session_state.backlink_df, "complete_backlinks", "Complete Backlink Report", key_prefix="rc_bl")
            email_report_panel(st.session_state.backlink_df, "rc_bl_email", default_filename="complete_backlinks.xlsx")
        if st.session_state.backlink_verification_df is not None:
            has_any = True
            st.divider()
            st.markdown("### 🛡️ Live Backlink Verification Report")
            st.dataframe(st.session_state.backlink_verification_df, use_container_width=True, hide_index=True)
            render_export_buttons(st.session_state.backlink_verification_df, "rc_verified_backlinks", "Verified Backlinks", key_prefix="rc_vbl")
        if st.session_state.toxic_df is not None:
            has_any = True
            st.divider()
            st.markdown("### 🛡️ Toxic Backlink & DA/PA Audit Report")
            st.dataframe(st.session_state.toxic_df, use_container_width=True, hide_index=True)
            render_export_buttons(st.session_state.toxic_df, "rc_toxic_audit", "Toxic Backlink Audit", key_prefix="rc_tox")
        if st.session_state.email_df is not None:
            has_any = True
            st.divider()
            st.markdown("### 📧 Email Extraction Report")
            st.dataframe(st.session_state.email_df, use_container_width=True, hide_index=True)
            render_export_buttons(st.session_state.email_df, "rc_emails", "Email Report", key_prefix="rc_em")
        if st.session_state.unique_domain_df is not None:
            has_any = True
            st.divider()
            st.markdown("### 🌐 Unique Domains Report")
            st.dataframe(st.session_state.unique_domain_df, use_container_width=True, hide_index=True)
            render_export_buttons(st.session_state.unique_domain_df, "rc_unique_domains", "Unique Domains", key_prefix="rc_ud")
        if st.session_state.keyword_df is not None:
            has_any = True
            st.divider()
            st.markdown("### 🔑 Keyword Research Report")
            st.dataframe(st.session_state.keyword_df, use_container_width=True, hide_index=True)
            render_export_buttons(st.session_state.keyword_df, "rc_keywords", "Keyword Research", key_prefix="rc_kw")
        if st.session_state.comp_audit_df is not None:
            has_any = True
            st.divider()
            st.markdown("### ⚔️ Competitor SEO Audit Report")
            st.dataframe(st.session_state.comp_audit_df, use_container_width=True, hide_index=True)
            render_export_buttons(st.session_state.comp_audit_df, "rc_comp_audit", "Competitor SEO Audit", key_prefix="rc_ca")
        if st.session_state.domain_filter_df is not None:
            has_any = True
            st.divider()
            st.markdown("### 🧹 Domain Filter Report")
            st.dataframe(st.session_state.domain_filter_df, use_container_width=True, hide_index=True)
            render_export_buttons(st.session_state.domain_filter_df, "rc_domain_filter", "Domain Filter", key_prefix="rc_df")
        if not has_any:
            st.info("No reports generated yet. Start a scan from any tool to see reports here.")

# =========================================================
# 21. PAGE: SCAN HISTORY
# =========================================================
elif page == "🕒 Scan History":
    st.markdown(
        """
        <div class="page-header-wrap">
            <div class="eyebrow">ACTIVITY LOG</div>
            <h2 class="page-main-title">🕒 Scan History &amp; Analytics</h2>
            <p class="page-sub-desc">Har scan ka record — filter, search, analytics aur export.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    hist = pd.DataFrame(st.session_state.scan_history)
    if hist.empty:
        st.markdown('<div class="empty-state"><div style="font-size:42px">🗂️</div><h3>Abhi koi scan nahi hua</h3><p>Kisi bhi tool se scan shuru karein — yahan record aa jayega.</p></div>', unsafe_allow_html=True)
    else:
        hist["Timestamp"] = pd.to_datetime(hist["Timestamp"], errors="coerce")
        k1, k2, k3, k4 = st.columns(4)
        k1.metric("Total Scans", len(hist))
        k2.metric("Today", int((hist["Timestamp"].dt.date == datetime.now().date()).sum()))
        k3.metric("Emails Found (all time)", int(hist.loc[hist["Tool"] == "Email Extraction", "Primary Metric"].sum()))
        k4.metric("Backlinks Found (all time)", int(hist.loc[hist["Tool"] == "Backlink Finder", "Secondary Metric"].sum()))
        with st.container(border=True):
            st.dataframe(
                hist.drop(columns=["ID"], errors="ignore").sort_values("Timestamp", ascending=False),
                use_container_width=True, hide_index=True,
            )
            exp = hist.copy()
            exp["Timestamp"] = exp["Timestamp"].astype(str)
            render_export_buttons(exp.drop(columns=["ID"], errors="ignore"), "scan_history", "Scan History", key_prefix="hist")
            if st.button("🗑️ Clear ALL History", use_container_width=True):
                st.session_state.scan_history = []
                with sqlite3.connect(HISTORY_DB) as conn:
                    conn.execute("DELETE FROM scan_history")
                    conn.commit()
                st.rerun()

# =========================================================
# 22. PAGE: SETTINGS & 1-CLICK EMAIL CONFIGURATION
# =========================================================
elif page == "⚙️ Settings":
    st.markdown(
        """
        <div class="page-header-wrap">
            <h2 class="page-main-title">⚙️ Settings &amp; Default Sender Email Setup</h2>
            <p class="page-sub-desc">Ek dafa apni Sender Email aur App Password save karein — phir har report mein sirf Customer ki Email daal kar send karein.</p>
        </div>
        """,
        unsafe_allow_html=True,
    )
    with st.container(border=True):
        st.markdown("### ✉️ Default Sender SMTP Configuration (1-Click Customer Reporting)")
        cfg = st.session_state.get("smtp_cfg") or load_smtp_config()
        c1, c2 = st.columns([3, 1])
        s_host = c1.text_input("SMTP Host", value=cfg.get("smtp_host", "smtp.gmail.com"), key="set_smtp_host")
        s_port = c2.number_input("SMTP TLS Port", min_value=1, max_value=65535, value=int(cfg.get("smtp_port", 587)), key="set_smtp_port")
        s_user = st.text_input("Your Sender Email (Gmail / Business Email)", value=cfg.get("smtp_user", ""), placeholder="you@gmail.com", key="set_smtp_user")
        s_pass = st.text_input("SMTP App Password", value=cfg.get("smtp_password", ""), type="password", placeholder="16-character Gmail App Password", key="set_smtp_pass")
        if st.button("💾 Save Sender Email Settings", type="primary", use_container_width=True, key="save_smtp_btn"):
            new_cfg = {
                "smtp_host": s_host.strip(),
                "smtp_port": int(s_port),
                "smtp_user": s_user.strip(),
                "smtp_password": s_pass,
            }
            save_smtp_config(new_cfg)
            st.session_state.smtp_cfg = new_cfg
            st.success("✅ Sender SMTP settings saved! Ab har report mein sirf customer ki email daal kar send karein.")

    with st.container(border=True):
        st.markdown("### ∞ Unlimited Access & Playwright Browser")
        st.success("Koi plan limit nahi — pages, articles aur bulk URLs sab unlimited hain.")
        st.code("pip install playwright\nplaywright install chromium", language="bash")
