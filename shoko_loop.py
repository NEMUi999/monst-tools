# -*- coding: utf-8 -*-
"""
書庫周回ツール (第3段階: ブラウザUI + スマホ操作)
  モンスト「追憶の書庫」のマルチ周回を、LDPlayerの複数インスタンスで自動化する。
  - ホスト: クエスト選択(1周目のみ) → マルチ募集(みんなと) → 出撃 → 全員揃ったらスタート
  - ゲスト: マルチ参加 → 募集リストの募集に参加(見つからなければ再検索) → 出撃
  - 共通  : クエスト中はランダムドラッグ連打 → リザルトを進めてホームへ → ループ
  - クエスト一覧: GameWithから取得(quests.json に保存) → 属性/難易度/名前で絞り込み → プルダウンで選択
  - 画面は内蔵Webサーバ(ポート8767)のページ。PCでは専用ウィンドウ、スマホ(Tailscale)からも同じ画面で操作できる

必要なもの: Python 3.9+, pip install opencv-python numpy, adb(ミニ表示にtkinter使用・なくても動きます)
画像認識は templates/ フォルダのPNGを使用(基準解像度 432x768)。
exe化は build_exe.bat を実行(PyInstaller)。
"""
import os
import re
import sys
import csv
import json
import time
import math
import random
import base64
import queue
import threading
import subprocess
import traceback
import datetime
import socket
import struct
import secrets
import hashlib
import shutil
import hmac
import ipaddress
import collections
import webbrowser
import urllib.request
import urllib.parse
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from http.cookies import SimpleCookie

import numpy as np
import cv2

# ---------------------------------------------------------------- 基本設定
FROZEN = bool(getattr(sys, "frozen", False))
if FROZEN:
    BASE_DIR = os.path.dirname(sys.executable)          # exeと同じ場所(設定/キャッシュ/debug)
    BUNDLE_DIR = getattr(sys, "_MEIPASS", BASE_DIR)     # exeに同梱されたファイルの展開先
else:
    BASE_DIR = os.path.dirname(os.path.abspath(__file__))
    BUNDLE_DIR = BASE_DIR


def _template_dir():
    ext = os.path.join(BASE_DIR, "templates")           # exeの隣に templates があれば優先
    if os.path.isdir(ext):
        return ext
    return os.path.join(BUNDLE_DIR, "templates")


TEMPLATE_DIR = _template_dir()
CONFIG_PATH = os.path.join(BASE_DIR, "shoko_loop_config.json")
QUESTS_JSON = os.path.join(BASE_DIR, "quests.json")     # 取得したクエスト一覧のキャッシュ
QUESTS_CSV = os.path.join(BASE_DIR, "quests.csv")       # 手動で足したい分(モンスター名,属性,難易度)
DEBUG_DIR = os.path.join(BASE_DIR, "debug")

GW_URL = "https://xn--eckwa2aa3a9c8j8bve9d.gamewith.jp/article/show/36025"  # GameWith 追憶の書庫の一覧

WEB_PORT = 8767                                          # スマホ操作/画面用のポート(固定)
DEFAULT_ADB = r"C:\LDPlayer\LDPlayer9\adb.exe"
APP_VERSION = "7.6"

REF_W, REF_H = 432, 768  # 画像認識・座標の基準解像度(スクショと同じ)

ROLE_HOST = "ホスト"
ROLE_GUEST = "ゲスト"
ROLE_OFF = "停止"
ROLES = [ROLE_HOST, ROLE_GUEST, ROLE_OFF]

ADBKB_PKG = "com.android.adbkeyboard"
ADBKB_IME = "com.android.adbkeyboard/.AdbIME"

ATTRS = ["火", "水", "木", "光", "闇"]
DIFF_ORDER = ["黎絶", "轟絶", "爆絶", "超絶", "超究極", "激究極", "星5制限", "究極", "極", "イベント"]

# テンプレート名: (検索範囲 x0,y0,x1,y1 , しきい値)
TEMPLATE_SPECS = {
    "home_multi":       ((260, 610, 432, 700), 0.80),
    "home_shortcut":    ((150, 550, 290, 600), 0.80),
    "quest_select":     ((0, 80, 80, 145),     0.80),
    "lib_header":       ((60, 90, 200, 145),   0.80),
    "playtype_header":  ((60, 90, 200, 145),   0.80),
    "method_header":    ((60, 90, 200, 145),   0.80),
    "deck_header":      ((60, 90, 200, 145),   0.80),
    "wait_header":      ((60, 90, 250, 145),   0.80),
    "list_header":      ((60, 90, 200, 145),   0.80),
    "notfound_title":   ((60, 290, 380, 360),  0.80),   # 「募集が見つかりません」
    "notfound_refresh": ((100, 470, 340, 610), 0.70),   # そのダイアログの「再検索」
    "slot_waiting":     ((100, 260, 400, 480), 0.80),
    "start_btn":        ((100, 560, 340, 690), 0.60),
    "sortie_btn":       ((100, 460, 340, 690), 0.80),
    "ok_small":         ((60, 200, 380, 650),  0.74),
    "ok_wide":          ((60, 690, 380, 768),  0.74),
    "special_header":   ((60, 0, 380, 75),     0.80),
    "battle_label":     ((0, 670, 90, 730),    0.80),
    "disc_text":        ((60, 320, 380, 420),  0.80),   # 「参加していた募集リストとの接続が切れました」
    "disc_refresh":     ((100, 430, 340, 540), 0.70),   # そのダイアログの「再検索」
    "ok_news":          ((60, 560, 380, 740),  0.75),   # アカウント入れ替え後に出る「お知らせ」のOK
    "diff_btn":         ((330, 325, 405, 400), 0.80),   # 書庫: クエストを選んだ後に出る、一番上の難易度の「詳細」ボタン
    "waku_keep":        ((140, 665, 300, 735), 0.80),   # わくわくの実の抽選画面: 青い「そのままにする」
    "waku_power":       ((140, 665, 300, 735), 0.80),   # そのあとの選択画面: 緑の「この力にする」
    "waku_confirm":     ((60, 240, 372, 310), 0.80),    # 「この力で決定しますか？」の確認ダイアログの文字
    "waku_ok":          ((200, 440, 420, 560), 0.80),   # そのダイアログの右側のオレンジ「OK」(左は「戻る」)
}

EMBEDDED_TEMPLATES = {
    "waku_confirm": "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",
    "waku_ok": "iVBORw0KGgoAAAANSUhEUgAAAE4AAAAcCAAAAADqh9Y9AAAC00lEQVRIDa3BfWiUBQDH8e/vuefunLel2+lcrNjWzr05ck5RR9Zm5AbTE9NS8RU3X/IFmS8zSTdxRetlKUR/BEFEgn8WBCH7R8RQUbDCFKFgCjM0RzDnC7rtdt3O3fk83vM4Qz8ffQUIFyKViBHO9CVWwoVIEu50mCSRJJ5EuFEHKQQIO/FU9JlwIlwIEG70KYgYkUqMStjoE+KEE092es8tQCT4+rESdmonQTzGF6oKaqjrzHUgc5n4qdsofPvGlT97sBDDxEP6GAthtaB04FJWvu4d/0MKNhhsuTdldQ4DX/8TMLASSfqIBJEkwJxXcXvLj8H2pebdb3vNrEaTikmfv0r3+tPF1RNxoQ+xEkmF75j7vyibGlg5m7/aiiY2+Hi5sdW4vvx0yVtBDy7Uhp0QcYum9JWzeIImrB5LS29po5+izvyL9T2TazMlXOggKcSw7eOuzcyr8+Bblcuxw/M3pkV+qYlsOjL99XRGCISdDpBKxOwz/55dPsuA8DQuLF+7LUBM5675ARJECrUiHLUavZVlMwTVNVys3dyUMXTyNW9/M1k8JGKEnVpIEgkCmgPUDVUZUFXHifode8bdfOnQZk/ftnyDOGEl4rQfK5G0JsQP7bUmzJtDW8eOpszuV2o2hv3fXMgSMcKJ9mEjEHHTw0Z0ZU46xqpQX5l33dZgV1l9ScWSf5fO8gPCkT7ARiQEVuTx61G/Jr9rthx6480N2Zcr60sjpYtPHckTCOFAexkhEFbe93LoOze20t+5LC1c0JDze9WCYiJFa1r6x+BGe3lE2KTNmJMBPd933K8uzliXe3buwkI0WJj7XYEXF3qfYcJB9NalmhfPHx18oTpkEPnthD9cAESjP1fmgnCiPaQSI+5cvXbblx0KemDoRpdZMp6YgasPynGhZlIJRFw0Mmh4hV00YuJCuxkmRiVGJbSLR8Sz0k6eRPw/aiJOPBf/AVF4o2mjF3aHAAAAAElFTkSuQmCC",
    "waku_keep": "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",
    "waku_power": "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",
    "diff_btn": "iVBORw0KGgoAAAANSUhEUgAAACoAAAAoCAIAAAAHaf8HAAAO9klEQVRYCY3BCWBU1bkA4P8/9965y0xmSyYrKMgSQEAUkcW6ooVU5alkXBGhiFKLgtbnvvsstbYiagWpSrWIfYrLU5SHWBUsyFYISIAkZE8meyYzk9nuPef8DVb6bO1Tvw+LDsTAzmSPHoSsI0gCSfhhVJfqAILtIPwwjCmKwkLF+pCRic1vT3Jil51xKpbs6XD2bmXJuN3XZ6fTkguCH0R1GxlHKI6DBN+LMaZoqsttgelWx01WBg2LffzWNMzgoBf+ZDqp4cNOrPp8e09Hl2PbUhJ8GyJTmKKqLrdlWBYqTDFNTlKm0sJ2ssmkyNqCC5IS/h1FVXXTGD3t9I727jS6aPxUNmxc3/uv4vhVfxx56mjdsPa/9U57Q3OqPymEgH9AYIy5c4PuvKBL11FVGGNwDJGm2bajIwCgJCIupOD9vbFkV7eTzQLBPzDGNMPl9fsnzylnLqN2594uG/iYSTikFMM79lg+P5CofOe9xuraZLxfCAFfYZrqyQ3mhHJdpuFkbTudysaTdjotbIdzrpiG4ByE1DRNNXUjx2OYpua2pBSp3r54R5edTMNXGEPdNAO5gWkL52ouMxWPHdld0ZbmytSZOHvnbk0iaMqRjz5prjySTqaEEIRoej0FI4YypgjOoy1tyd6o4ALhaxJBs0zJuXAcJmEAAQCC4XYHTyzRLTcqGG1u62trB0mMMd008ooKpi2Yw1SVZ3lrY0Pl3sMw5cdY/PM7fL4cIor39PZHY45tc6Dc4uJ0fzInFMzEE8meqOQC/plE0CxTci4ch0n4JmSou63AoBLD68kmU521DSKbVVXN4/eWlA5nALHuXgdYVIJ27iz0zbkJuINEQgjOBarMX1Ica+9w0hn4ChJ8m0TQLFNyLhyHSfg2QgiUFFlBfyqWyPbFs/39mqYhOwYZc5gifEFzxuVoll8PggMRSQKk4JATu+obGcF3kwiaZUrOheMwCf8WIRAcEywqTMcTTioFeAwBgG5CINcoC6Mxey45DhABQ19JUX9Xt8jY8H0kgmaZknPhOEzC92DMV5ifisWcZBoGIKJpYjBklIXRmD2XHAeAvEWF6WS/3Z9GIjiGABAQAQgIjkEERBhAJElqlik5F5wzQAAEIiACIiCCbyGFBQYVxyJt5AhARNPEYMgoC6Mxey5xrns9xaec3NfWFe/sAilJSABCZMAQBkgawFQFFRWISHDuOKrukkIQgsI0VBgJSdwhzkkIIgICIIK/Q0Bkiq7l5Ob2tkaQAA0DgyGjLIxG+fUAVDB2jLuosK+717EdEoIcTlKiqqCmARE5DhAxXbcdW3PpwLmTTCIQSYm6DorKdE1FVaTTIp2W2QxxTlyQ4CAJGENVQVUFhp5gIB5p4/1JdOkYyDPKwmiE51kBf9Hk09vbm3uOHgFVM3x+V07Q8Pq4Y/ceqgCVvCeOcueXRGsPZ7qaAMAVLPIWDFJVXdH1ZKy37+h+IMl0rzuUb3iCiqrJrE22A5JIcFRU0DQCScLxF+bLRLJz3wEhgQK5VlkYzatvKJ4wzhw65PDH7wuegr+TDAbgAIkMpSBUNBLC7zZJ8lgmA6QwTQlMPLt396ckxOSTRu2sPwIDCJnLBZIAgHm9geIR8ZZGJ9VDXJKQyKBkzMRUfUsqGidfwCoLo2fB4sGTJ9lus/6TjSML87bc/WBnLNrY3dvY01nf0/3R/v1rFv5sR33Ny1u2VjTVz//ROb+ff8NnVVWv7dj28pZPJSCAXPLjmU9fNaclFvvVxvdf2vLptJOGawocae9s7O4CJCAs8vgnjxwecLvXbN1aOHq8kha9tY2Q4zdmlmP+fz4UHDOyevsm6YjS4qJP7ryfc6c3mdxeV7f54P6PK/cvnl62rPwKAli76y+KUK6ZOrWqo/0nT/2mrrPDY7m8urXjvodN3bV2x46731wb8nqbn3wWAH618YM/7dx26SkTL5k46bQTTkCArdVHzln2eOHYCW7VE9m3H9w+Y2Y5Dv31s+j31H3x6dVTJoenTIv0xWtaGrbX1VQ0NTmCXz3pzNLi/BvPm5Hl/OzHH9581/276utvefX38WSGAC4+7ZRV192wo77+3jf++MFtd7cl4k9seHfDkjsAYG9Li6Xro0IhOG5r9ZFzlj0eKj05FCxq2rNXaJYxsxxHrnrZFqJxz9abp1/w3LVz4Ru21NQE3e5xxcVwnJCyqqOjpaerpqvz7jdfZ8Balj+nKcpHBw/MmnAaAHxaVXVeaSkA/PZ/N1562kSPaa7ZvvW26TN0VX13/77Lnn4qMGREcfGJ7QcPpzgaM8vx5NVrYslUy4EdN5xz7i8vL084fMvhLz+s+PKzqoOJbOZX4fJF58xI27bbMFyKAgC/27rlzR3btlRVwgDC1QsWXTJ2nM+ydEX5771773h9TetvfwcAT3+8aekFMwDg1tfXPFF+ram5lm/edPu6tcETR+cXFERrG/vSjjWzHMc8//toItle/Ve37iotLNyw5E5JUkqRsp39LY13vrHOY1jR/sRj4Tnzp0wBgLIVT2yqOEjwtZDfc+kppz4z56cPvP3WmSNGXLNqReqFVwDgnnfWL7usHABmLn/incW3mZpr+eZNt69b6z+htCC/INHW0dOXtGaUY+lzq/szTl+0Mxk5Oqq4+N1bflETiXzRWPdx5cFdddU+03p14U0MWJ4vOGXIEAC46803D0aajna0Vbd1nD1q1FnDS28877ydtXVPb97w0vyb3t7713svugQAko7j1jQAuGr1s2vmLzI1bfnmTbevW+sfXJofKkh29nT1xdxlYRy3Zm1/KmubVuvnG35+wfR7Lp59tL0dAIgo4zjXrn62ZtlTQbcbjoun0/tbWp7ZvGn97p2Lzp++8rp58BVBJAcQ6aoKAJKIIQJAlnNdVQHgkQ3/8/Bb6/NHjC8sGZTs7Y1G+83pF+HoFc/HU3Y80ZOI1P/8wvOfu2Z+eyz21q5dH1RWRKJ9HtP1myuu+7KlYWhByQWlpQAQXHxTNJWEAYThKVNennfDJ1VVs8aPT2SzO+rqjkRabpl+IQA89N76R2aVA8DUZY98ese9hqYtfOWFFz/7S2DoySGvL9ne1RNPmWVhHLNiZdKh5uqd0uHv33pH0OfbVFGxp7H26smTL504+Rdr1354aF/WEbdMn/7ArNlcypybf5rJCvhKwLJeu/nWqkhk6YUXAsC8F1dtrzta/cvfAED5yuXrf3YbAISWLmp68hlTcy18ZfWLn30eHHJyvt8fb+voiaetsjCOWbEyy7T6Lz+XDm9dsbI4Jwe+4emPP1h6wUVwnC3Eut27W3taD7V0bj1a19IboZdeg+MWr/vD6YOHzTvrLAAoX7l8/c9uA4DQ0kVNTz5jaq6Fr6x+8bPP804amx8IdNXUxx2yysI4/NdPs0CwubIiHevY9eB/TRoyZEv1oUWvrvny0SdUxq5Z/fy6G2+G47iU2+rqKpvrdtbWbq+rQxBHHv/tza++vOr6BZJo8bo/LLv8Kp9pAsBj77/7wCWXHmxtPe/Jx5qefMbUXBeveOqDir1Fo0/3W1bkwGFb1Y2yMJbc95h/+EkNDbXJpqqXFyyYf+Z5+5oafvHG6+/fcrsgCj+/4r6LLq3ubO9MJu+d+ZPORGLwHYttWwISEIwpKXlvye0TH7mv77kX07Z90x9fevba+T7DgOMynG+srLxk3DiVsYmP3re3vmHEj8qUeLxh7wHM8RtlYfTduLT49FM74709B/fcc/Flv5w9m4gcKV2K0tTbO/TOJUhMSDlzwtiNS+6qao+MffBuyMnLnzClbeuH548cNbyg8IUtm+ml19K2ffXzz9f0dL5xy9KT8/PhK1/U12/Yvfuhyy93qerER+/bW9806tyfpOobO2rqmC9olIXRuu6mwWdMzBpGw7ZNc848e8mPZ7627fM99bW/vvLa5mj0ypXLFdMSqfTU4aXb733gUKT1lIfuUUMnFEw4o/nP70jHUZgiiNNLr6Vte+Kj9x+ORLbc/eDZI0deueq5jRUHEnbKZ7m33HW/oWmznlle3RYZedbMnooDyZ4o+oJGWRjNqxbkjRjmHT+m8sP1yACISAIAAkoYQBgcPbG3ah+QgOOM3GJ/yXCeSsXaqnkmTYIDEHwNAQiOQUBkui4zGQCCYxAVZcQZ57Zt2+1kHQrkWmVhNK6Yp+r6oLOnRWqOxDsbAV3eE4Zm+qLAuQPgQhYYNjbR3ZRsqwPJAAmQ/Lknyayj6rri8Tgg+poqQcAxKEFVwBEADBD9JaVGKL/70G7uJAFAUd2DT52UbmyN1TYAUymYZ5WF0Si/HgD8J50QGDYs1tOdTWZAEvydkNKxSQimqlJhoKhAEhwu4gknldQMF6gaGoZi6MBUYIwpClMUns0CEUgBXICUqKqoaUxleYOL7WisteIAZWx0uTAYMsrCaMyeS5wzXRs0YRworO1QtXQ4HIMAREICESoMFQWQAQBxLh1bCKGZhpSSAFRFBUVBZEQEAIhAkkgKEIKIgDFkjBgUDBsaa46keqIgJZomBkNGWRiN2XPJcQCAGXpOXqAv0oEE/4cIBiDCAEQgggFEEkizTMm54JwRAiL8EwICIIIBCASoGi4jx5vs6gJJgIimicGQURZGs3wecAeICMEdDABgoqsb4XtIBM0yJefCcZiE76Zahi8/FG1tAykBEBBANyCQZ5SF0XvNQhQciLgQUggrGCAG/V29KAn+fxJBs0zJuXAcJuE7KC7VW1Lc19isqJqiMEVVgMBRNekNGDNmY/6CWwO5PuGI/kQiFYs7nOs5HtUyE5F2gq8hwb+QCJplSs6F4zAJ/wrBZZrZdMbM8Zg+T197l8aYleMpHD4EAeNdPZypMVBc58/C//joz6qpE8HRrV+0Hq5OJ1NcCsObY3lzMsmUryCU6OxOxeLEBXyDRNAsU3IuHIdJ+CaXx+3Nz/PkBRO9UTven+juYYi6rucVFZ5+3RW6bvb3RXtaIocOHoVpM/CKv+6zTA8xeeit9xqravsT/YJzQkCGgZJiX34IGOOCx1si/T1RKSVIAgCJoFmm5Fw4DpMAiMDQ8FiBoiLdlwOSkrF4b0Mzd2wkYIzplunPDUxdOFc3zHQiVbNjV1Nfhp1x/t8AF8/EAXrXGCIAAAAASUVORK5CYII=",
    "ok_news": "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",
}

# 参加者受付中の判定行(2P,3P,4P)
SLOT_ROWS = [(110, 262, 400, 322), (110, 336, 400, 396), (110, 410, 400, 470)]

# 操作座標(基準解像度432x768上)。shoko_loop_config.json の "coords" で上書き可能
DEFAULT_COORDS = {
    "home_quest_btn":      (215, 610),   # ホームの「クエスト」(ショートカット)ボタン
    "home_multi_join":     (347, 656),   # ホームの「マルチ参加」
    "shoko_icon":          (167, 380),   # クエスト選択: 追憶の書庫
    "search_box":          (180, 290),   # 書庫: モンスター名で検索
    "first_result":        (56, 415),    # 書庫: 検索後の先頭アイコン
    "diff_top_row":        (150, 358),   # 難易度: 一番上の行
    "playtype_multi":      (316, 410),   # プレイタイプ: マルチ募集
    "method_minna":        (118, 410),   # 募集方法: みんなと
    "host_sortie_default": (215, 622),
    "guest_sortie_default": (215, 508),
    "host_start_default":  (215, 616),
    "recruit_first_card":  (215, 205),   # 募集リスト: 先頭の募集
    "recruit_refresh":     (215, 678),   # 募集リスト: 再検索
    "notfound_refresh":    (215, 533),
    "disc_refresh":        (216, 478),   # 「接続が切れました」の再検索(募集が見つかりませんとは位置が違う)
    "deck_item":           (62, 548),    # デッキ選択: 左の宝箱(お助けアイテム)
    "home_tab":            (38, 735),    # 下部タブの「ホーム」   # 「募集が見つかりません」の再検索
    "special_tap":         (216, 690),   # スペシャル報酬: 下部タップ
    "unknown_tap":         (216, 195),   # 不明画面(演出など)のタップ。デッキ画面の「一括編成」(y≈450)などに当たらない上の方
    "drag_area":           (30, 100, 402, 540),  # ランダムドラッグの範囲 x0,y0,x1,y1
}

# 座標タップのばらつき(±x, ±y)。ボタンの大きさに合わせてある
DEFAULT_JITTER = {
    "home_quest_btn": (20, 10), "home_multi_join": (18, 5), "shoko_icon": (18, 18),
    "search_box": (80, 6), "first_result": (16, 16), "diff_top_row": (90, 9),
    "playtype_multi": (55, 55), "method_minna": (55, 55),
    "host_sortie_default": (40, 10), "guest_sortie_default": (40, 10),
    "host_start_default": (45, 10), "recruit_first_card": (120, 28),
    "recruit_refresh": (45, 9), "notfound_refresh": (40, 9), "disc_refresh": (40, 9), "home_tab": (16, 14), "deck_item": (14, 12),
    "special_tap": (100, 35), "unknown_tap": (80, 25),
}

SCREEN_NAMES = {
    "home": "ホーム", "quest_select": "クエスト選択", "lib": "追憶の書庫",
    "playtype": "プレイタイプ選択", "method": "募集方法選択", "deck": "デッキ選択",
    "wait": "ストライカー受付中", "list": "募集リスト", "list_empty": "募集が見つかりません",
    "disconnected": "募集リストとの接続切れ", "quest": "クエスト中", "hint_ok": "クリア(ヒント)", "special": "スペシャル報酬",
    "reward_ok": "報酬一覧", "unknown": "不明/演出",
    "waku_keep": "わくわくの実(抽選結果)", "waku_power": "わくわくの実(選択)",
    "waku_confirm": "わくわくの実(決定の確認)",
}


# 「その他」タブの周回機能(同時にONにできるのは1つだけ)。id, 名前, 説明, 仮機能か
QO_MODES = [
    ("quest", "クエスト中だけ自動",
     "クエストに入るまでは手で操作します。入ったのを確認したら、ランダム操作・OK・報酬の受け取りを自動で行い、ホームに戻ったら待機に戻ります。停止するまで繰り返します。", False),
    ("temple", "英雄の神殿周回",
     "クエストに入るまでは手で操作します。入ったのを確認したら、ランダム操作・OK・報酬の受け取りに加えて、わくわくの実の画面で「そのままにする」→「この力にする」を押し、その後のOKも押してホームに戻ります。停止するまで繰り返します。", False),
    ("reward", "クリア後のOKだけ自動(仮)",
     "ヒントのOK・スペシャル報酬・報酬一覧のOKだけを押します。動作確認用の仮の機能です。", True),
    ("join", "ホームでマルチ参加だけ(仮)",
     "ホーム画面で「マルチ参加」だけを押します。動作確認用の仮の機能です。", True),
]
QO_IDS = [m[0] for m in QO_MODES]


class AdbError(Exception):
    pass


def now_str():
    return datetime.datetime.now().strftime("%H:%M:%S")


# ---------------------------------------------------------------- ADB操作
class Device:
    def __init__(self, adb_path, serial):
        self.adb = adb_path or "adb"
        self.serial = serial
        self.w, self.h = REF_W, REF_H
        self.raw_ok = True    # 生のscreencap(PNG圧縮なし)が使えるか。失敗したらPNGに自動で切り替え

    def _run(self, args, timeout=20):
        if args and args[0] == "shell":                       # adbutilsで実行できれば、adb.exeを起動せずに済む
            out = FAST.shell(self.serial, args[1:], timeout)
            if out is not None:
                return out
        cmd = [self.adb, "-s", self.serial] + list(args)
        kw = {}
        if os.name == "nt":
            kw["creationflags"] = subprocess.CREATE_NO_WINDOW
        try:
            p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               stdin=subprocess.DEVNULL, timeout=timeout, **kw)
        except FileNotFoundError:
            raise AdbError("adbが見つかりません(ADBパスを確認してください)")
        except subprocess.TimeoutExpired:
            raise AdbError("adbがタイムアウトしました")
        if p.returncode != 0:
            msg = (p.stderr or b"").decode("utf-8", "ignore").strip()
            raise AdbError(msg or "adbエラー(returncode=%d)" % p.returncode)
        return p.stdout

    @staticmethod
    def _decode_raw(data):
        """screencapの生データ(RGBA8888)をBGR画像にする。想定外の形式ならNone"""
        if len(data) < 16:
            return None
        w, h, fmt = struct.unpack("<III", data[:12])
        if not (100 <= w <= 4000 and 100 <= h <= 4000) or fmt != 1:
            return None
        head = len(data) - w * h * 4
        if head not in (12, 16):
            return None
        arr = np.frombuffer(data, np.uint8, count=w * h * 4, offset=head).reshape(h, w, 4)
        return cv2.cvtColor(arr, cv2.COLOR_RGBA2BGR)

    @staticmethod
    def _similar(a, b):
        """2枚の画像が、ほぼ同じ画面か(映像が止まっていないかの答え合わせ用)"""
        try:
            ga = cv2.resize(a, (54, 96), interpolation=cv2.INTER_AREA)
            gb = cv2.resize(b, (54, 96), interpolation=cv2.INTER_AREA)
            return float(cv2.absdiff(ga, gb).mean()) < 25
        except Exception:
            return True

    def screenshot(self):
        st = FAST.get(self.serial)
        if st is not None:
            try:
                img = st.image()
                if img is not None:
                    if time.time() - FAST.checked.get(self.serial, 0) < FAST_CHECK_SEC:
                        return self._fit(img)
                    FAST.checked[self.serial] = time.time()           # たまに本物のスクショと見比べる
                    real = self._adb_shot()
                    if self._similar(self._fit(img), real):
                        return real
                    FAST.bad(self.serial, "映像が実際の画面とずれていました")
                    return real
            except Exception as e:
                FAST.bad(self.serial, "%s" % (e,))
        return self._adb_shot()

    @staticmethod
    def _fit(img):
        if img.shape[1] != REF_W or img.shape[0] != REF_H:
            img = cv2.resize(img, (REF_W, REF_H), interpolation=cv2.INTER_AREA)
        return img

    def _adb_shot(self):
        img = None
        if self.raw_ok:
            data = self._run(["exec-out", "screencap"], timeout=20)
            try:
                img = self._decode_raw(data)
            except Exception:
                img = None
            if img is None:
                self.raw_ok = False
        if img is None:
            data = self._run(["exec-out", "screencap", "-p"], timeout=20)
            img = cv2.imdecode(np.frombuffer(data, np.uint8), cv2.IMREAD_COLOR)
            if img is None:
                img = cv2.imdecode(np.frombuffer(data.replace(b"\r\n", b"\n"), np.uint8),
                                   cv2.IMREAD_COLOR)
        if img is None:
            raise AdbError("スクショの取得に失敗しました")
        self.h, self.w = img.shape[:2]
        if (self.w, self.h) != (REF_W, REF_H):
            img = cv2.resize(img, (REF_W, REF_H), interpolation=cv2.INTER_AREA)
        return img

    def _scale(self, x, y):
        return int(round(x * self.w / REF_W)), int(round(y * self.h / REF_H))

    def tap(self, x, y):
        st = FAST.get(self.serial)
        if st is not None:
            try:
                st.tap(x, y)
                return
            except Exception as e:
                FAST.bad(self.serial, "操作: %s" % (e,))
        X, Y = self._scale(x, y)
        self._run(["shell", "input", "tap", str(X), str(Y)])

    def swipe(self, x1, y1, x2, y2, dur_ms):
        st = FAST.get(self.serial)
        if st is not None:
            try:
                st.swipe(x1, y1, x2, y2, dur_ms)
                return
            except Exception as e:
                FAST.bad(self.serial, "操作: %s" % (e,))
        X1, Y1 = self._scale(x1, y1)
        X2, Y2 = self._scale(x2, y2)
        self._run(["shell", "input", "swipe", str(X1), str(Y1), str(X2), str(Y2), str(int(dur_ms))])

    def keyevent(self, code):
        self._run(["shell", "input", "keyevent", str(code)])

    def input_text(self, text):
        """ADBKeyboard経由の日本語入力"""
        b64 = base64.b64encode(text.encode("utf-8")).decode("ascii")
        self._run(["shell", "am", "broadcast", "-a", "ADB_INPUT_B64", "--es", "msg", b64])

    def clear_text(self):
        self._run(["shell", "am", "broadcast", "-a", "ADB_CLEAR_TEXT"])

    def shell(self, *args):
        return self._run(["shell"] + list(args)).decode("utf-8", "ignore")


def find_search_box(img):
    """書庫の「モンスター名で検索」の入力欄(明るい灰色の横長の枠)を、色と形で探す。(中心x, 中心y, 幅, 高さ)かNone"""
    x0, y0, x1, y1 = 0, 250, 345, 335
    roi = img[y0:y1, x0:x1]
    mn = roi.min(axis=2)
    mx = roi.max(axis=2)
    mask = ((mn > 165) & ((mx.astype(np.int16) - mn) < 28)).astype(np.uint8) * 255
    mask = cv2.morphologyEx(mask, cv2.MORPH_CLOSE, cv2.getStructuringElement(cv2.MORPH_RECT, (25, 9)))
    cnts, _ = cv2.findContours(mask, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
    best = None
    for c in cnts:
        x, y, w, h = cv2.boundingRect(c)
        if w >= 200 and 20 <= h <= 46 and (best is None or w * h > best[2] * best[3]):
            best = (x, y, w, h)
    if best is None:
        return None
    x, y, w, h = best
    return (x0 + x + w / 2.0, y0 + y + h / 2.0, w, h)


# ---------------------------------------------------------------- 画像認識
class Matcher:
    def __init__(self, tdir=None):
        tdir = tdir or TEMPLATE_DIR
        self.t = {}
        for name, (roi, thr) in TEMPLATE_SPECS.items():
            p = os.path.join(tdir, name + ".png")
            im = cv2.imread(p, cv2.IMREAD_GRAYSCALE)
            if im is None and name in EMBEDDED_TEMPLATES:     # フォルダに無くても動くよう、後から足した画像は本体に埋め込み
                im = cv2.imdecode(np.frombuffer(base64.b64decode(EMBEDDED_TEMPLATES[name]), np.uint8), cv2.IMREAD_GRAYSCALE)
            if im is None:
                raise FileNotFoundError("テンプレートが見つかりません: " + p)
            self.t[name] = (im, roi, thr)

    def size(self, name):
        h, w = self.t[name][0].shape
        return w, h

    def best(self, gray, name, roi=None):
        tpl, roi0, _thr = self.t[name]
        x0, y0, x1, y1 = roi or roi0
        sub = gray[y0:y1, x0:x1]
        th, tw = tpl.shape
        if sub.shape[0] < th or sub.shape[1] < tw:
            return 0.0, (0, 0)
        res = cv2.matchTemplate(sub, tpl, cv2.TM_CCOEFF_NORMED)
        res = np.nan_to_num(res, nan=0.0, posinf=0.0, neginf=0.0)
        _mn, mx, _ml, loc = cv2.minMaxLoc(res)
        return float(mx), (x0 + loc[0] + tw // 2, y0 + loc[1] + th // 2)

    def find_orange_ok(self, img, roi=(40, 462, 392, 760)):   # デッキ画面の「一括編成」「育成」(y≈450)は範囲に入れない
        """色と形で「オレンジの横長ボタン(白い文字入り)」を探す。見つかれば ((x, y), (幅, 高さ)) 。
        お知らせの大きさや位置、背景が違っても使える"""
        x0, y0, x1, y1 = roi
        hsv = cv2.cvtColor(img[y0:y1, x0:x1], cv2.COLOR_BGR2HSV)
        m = cv2.inRange(hsv, (5, 140, 170), (24, 255, 255))
        m = cv2.morphologyEx(m, cv2.MORPH_CLOSE, np.ones((5, 5), np.uint8))
        n, _lab, st, _cen = cv2.connectedComponentsWithStats(m)
        white = cv2.inRange(hsv, (0, 0, 215), (179, 60, 255))
        best = None
        for i in range(1, n):
            x, y, w, h, a = [int(v) for v in st[i]]
            if not (70 <= w <= 190 and 26 <= h <= 60 and 1.8 <= w / h <= 4.8):
                continue
            if a / float(w * h) < 0.55:
                continue
            wr = float((white[y:y + h, x:x + w] > 0).mean())
            if wr < 0.015:
                continue
            sc = a / float(w * h) + wr
            if best is None or sc > best[0]:
                best = (sc, (x0 + x + w // 2, y0 + y + h // 2), (w, h))
        return (best[1], best[2]) if best else None

    def has(self, gray, name):
        s, pos = self.best(gray, name)
        return s >= self.t[name][2], pos

    def waiting_slots(self, gray):
        """2P〜4Pのうち「参加者受付中」の枠の真偽リスト"""
        thr = self.t["slot_waiting"][2]
        return [self.best(gray, "slot_waiting", roi)[0] >= thr for roi in SLOT_ROWS]

    def detect(self, gray):
        """現在の画面名を返す(優先順に判定)"""
        if self.has(gray, "special_header")[0]:
            return "special"
        s_wide = self.best(gray, "ok_wide")[0]
        s_small = self.best(gray, "ok_small")[0]
        if s_wide >= self.t["ok_wide"][2] and s_wide >= s_small:
            return "reward_ok"
        if s_small >= self.t["ok_small"][2]:
            return "hint_ok"
        for tname in ("waku_confirm", "waku_keep", "waku_power"):   # わくわくの実の画面(確認ダイアログは、下に緑ボタンが透けるので最初に見る)
            if self.has(gray, tname)[0]:
                return tname
        if self.has(gray, "battle_label")[0]:
            return "quest"
        if self.has(gray, "notfound_title")[0]:
            return "list_empty"
        if self.has(gray, "disc_text")[0]:
            return "disconnected"
        for tname, scr in (("wait_header", "wait"), ("deck_header", "deck"),
                           ("method_header", "method"), ("playtype_header", "playtype"),
                           ("list_header", "list"), ("lib_header", "lib"),
                           ("quest_select", "quest_select"), ("home_multi", "home")):
            if self.has(gray, tname)[0]:
                return scr
        return "unknown"


# ---------------------------------------------------------------- 1インスタンスの動作
KIZUNA_TIMEOUT = 30      # 入れ替えツールの完了を待つ最大秒数


def handoff_dir():
    base = os.environ.get("APPDATA") or os.path.expanduser("~")
    return os.path.join(base, "shoko_loop", "handoff")


class Worker(threading.Thread):
    def __init__(self, serial, role, settings, matcher, log_cb, status_cb, done_cb):
        super().__init__(daemon=True)
        self.serial = serial
        self.role = role
        self.monster = (settings.get("monster") or "").strip()
        self.item_on = bool(settings.get("item_on"))   # 宝箱(お助けアイテム)を使うか
        self.item_tries = 0
        self.kz_on = bool(settings.get("kizuna_on"))   # リザルトOK前に下へスクロールして絆メーター確認の合図を出すか
        self.kz_done = False
        self.hold_until = 0.0     # スマホから手で操作している間は、自動操作を止める(この時刻まで)
        self.stuck_s = int(settings.get("stuck_min", 10) or 0) * 60   # 同じ画面で止まったら停止する秒数(0=無効)
        self.stuck_fired = False
        self.stuck_cb = None      # (serial, 画面名, 秒数, 画像) -> None
        self.rotate_n = int(settings.get("rotate_n", 0) or 0)       # N周ごとにホスト交代(0=しない)
        self.rotate_cb = None     # (serial) -> 交代を開始したらTrue
        self.coords = dict(DEFAULT_COORDS)
        for k, v in (settings.get("coords") or {}).items():
            if k in self.coords:
                self.coords[k] = tuple(v)
        self.dev = Device(settings.get("adb") or "adb", serial)
        self.m = matcher
        self.log_cb, self.status_cb, self.done_cb = log_cb, status_cb, done_cb
        self.stop_ev = threading.Event()
        # 状態
        self.lap = 0
        self.sc_ok = False        # ショートカットを使ってよいか(今のクエストを1回周回した後だけTrue)
        self.quest_seen = False
        self.need_home = (role == ROLE_HOST)   # 新しい周回の開始時、ホストは最初に1度ホームへ戻る
        self.last_scr = None
        self.since = time.time()
        self.warned = False
        self.joined_prev = None
        self.lib_tries = 0
        self.list_phase = 0
        self.last_unknown_tap = 0.0
        self.orange_prev = None   # 不明な画面で見えたオレンジのボタンの位置(前回)
        self.deck_miss = 0        # デッキ画面で出撃ボタンが見つからなかった回数
        self.sc_wait = 0          # 周回後、ショートカット表示を待った回数
        self.pause = 0.35         # 1ループごとの待ち(受付中のホストだけ短くする)
        self.zero_since = None    # 「参加者受付中」が全部消えた時刻
        self.start_delay = 1.4
        self.last_img = None      # 直近のスクショ(スマホ表示用)
        # 「クエスト中だけ自動」モード(その他タブ): クエストに入ったのを確認してから、ホームに戻るまでだけ操作する
        self.quest_only = False
        self.qo_mode = "quest"    # どの周回機能か(QO_MODES)
        self.qo_active = False    # クエストに入ったのを確認済みか
        self.qo_count = 0         # ホームに戻れた回数
        self.last_img_ts = 0.0

    # -- ユーティリティ
    def log(self, msg):
        self.log_cb(self.serial, msg)

    def set_status(self, text):
        self.status_cb(self.serial, "%s | %d周 | %s" % (self.role, self.lap, text))

    def sleep(self, sec):
        """待ち時間。毎回少しだけばらつかせる"""
        if sec > 0:
            sec = sec * random.uniform(0.9, 1.3)
        self.stop_ev.wait(sec)

    def wait_change(self, scr, maxsec):
        """タップのあと、画面が変わるまで小刻みに確認する(変わったらすぐ次へ。最大maxsec秒)"""
        t0 = time.time()
        self.stop_ev.wait(0.22)
        while time.time() - t0 < maxsec and not self.stop_ev.is_set():
            try:
                img = self.dev.screenshot()
            except AdbError:
                return
            self.last_img, self.last_img_ts = img, time.time()
            if self.m.detect(cv2.cvtColor(img, cv2.COLOR_BGR2GRAY)) != scr:
                return
            self.stop_ev.wait(0.12)

    def tap(self, key):
        """登録座標のボタンを、ボタンの範囲内でばらつかせてタップ"""
        x, y = self.coords[key]
        jx, jy = DEFAULT_JITTER.get(key, (3, 3))
        self.dev.tap(x + random.randint(-jx, jx), y + random.randint(-jy, jy))

    def tap_tpl(self, name, pos, frac=0.32):
        """画像認識で見つけたボタンを、ボタンの範囲内でばらつかせてタップ"""
        tw, th = self.m.size(name)
        x = pos[0] + random.uniform(-tw * frac, tw * frac)
        y = pos[1] + random.uniform(-th * frac, th * frac)
        self.dev.tap(x, y)

    def save_debug(self, img, tag):
        try:
            os.makedirs(DEBUG_DIR, exist_ok=True)
            fn = "%s_%s_%s.png" % (datetime.datetime.now().strftime("%H%M%S"),
                                   self.serial.replace(":", "-"), tag)
            cv2.imwrite(os.path.join(DEBUG_DIR, fn), img)
            return fn
        except Exception:
            return None

    # -- メインループ
    def run(self):
        self.log("開始 (%s)" % self.role)
        if self.role == ROLE_HOST and activate_adbkeyboard_if_installed(self.dev):
            self.log("ADBKeyboardを有効化(停止すると通常のキーボードに戻ります)")
        try:
            while not self.stop_ev.is_set():
                if time.time() < self.hold_until:      # 手動操作中は自動操作を休む(止まり検知も進めない)
                    self.since = time.time()
                    self.stop_ev.wait(0.3)
                    continue
                try:
                    self.step()
                except AdbError as e:
                    self.log("ADBエラー: %s (2秒後に再試行)" % e)
                    self.set_status("ADBエラー")
                    self.sleep(2)
                except Exception:
                    self.log("想定外のエラー:\n" + traceback.format_exc())
                    self.sleep(2)
                self.sleep(self.pause)
                self.check_stuck()
        finally:
            if self.role == ROLE_HOST:      # 合言葉などを手で入力できるよう、停止時は通常のキーボードへ戻す
                try:
                    restore_normal_ime(self.dev.adb, self.serial, lambda s, m: self.log(m))
                except Exception:
                    pass
            self.log("停止")
            self.done_cb(self.serial)

    def check_stuck(self):
        if not self.stuck_s or self.stuck_fired or self.stop_ev.is_set():
            return
        idle = time.time() - self.since
        if idle > self.stuck_s:
            self.stuck_fired = True
            name = SCREEN_NAMES.get(self.last_scr, "不明")
            self.log("同じ画面(%s)で%d分以上止まっています → 停止して通知" % (name, int(idle // 60)))
            if self.stuck_cb:
                try:
                    self.stuck_cb(self.serial, name, idle, self.last_img)
                except Exception:
                    pass

    FAST_SCREENS = ("quest_select", "lib", "playtype", "method", "deck")

    def step(self):
        self.pause = 0.35
        img = self.dev.screenshot()
        self.last_img, self.last_img_ts = img, time.time()
        gray = cv2.cvtColor(img, cv2.COLOR_BGR2GRAY)
        scr = self.m.detect(gray)
        now = time.time()
        if scr != self.last_scr:
            self.last_scr = scr
            self.since = now
            if scr != "reward_ok":
                self.kz_done = False
            self.warned = False
            if scr != "quest":
                self.log("画面: " + SCREEN_NAMES[scr])
        elif (now - self.since > 90 and scr not in ("quest", "wait")
              and not self.warned):
            fn = self.save_debug(img, "stuck_" + scr)
            self.log("同じ画面が90秒続いています(%s) debug/%s" % (SCREEN_NAMES[scr], fn))
            self.warned = True

        if self.quest_only:
            return self.step_quest_only(img, gray, scr)
        if self.need_home and self.role == ROLE_HOST:
            if scr == "home":
                self.need_home = False
            elif scr in ("wait", "deck", "method", "playtype", "lib", "quest_select",
                         "list", "list_empty", "disconnected", "unknown"):
                self.need_home = False
                self.set_status("最初にホームへ戻ります")
                self.log("開始前の画面からホームへ戻る")
                self.tap("home_tab")
                self.sleep(1.8)
                return
        if scr in self.FAST_SCREENS and FAST.streams.get(self.serial):
            self.pause = 0.12                  # 画面取得が速いときは、出撃までの準備画面だけ素早く回す
        handler = getattr(self, "on_" + scr)
        handler(img, gray)

    def step_quest_only(self, img, gray, scr):
        """「その他」タブの周回機能。停止ボタンを押すまで続ける"""
        mode = self.qo_mode
        if mode == "reward":                          # クリア後のOKだけ
            if scr in ("hint_ok", "special", "reward_ok"):
                getattr(self, "on_" + scr)(img, gray)
                self.set_status("OKだけ自動: " + SCREEN_NAMES[scr])
            else:
                self.since = time.time()
                self.set_status("OKだけ自動: クリア画面を待っています")
                self.pause = 0.5
            return
        if mode == "join":                            # ホームのマルチ参加だけ
            if scr == "home":
                self.on_home(img, gray)
                self.set_status("マルチ参加だけ自動: 参加を押しました")
            else:
                self.since = time.time()
                self.set_status("マルチ参加だけ自動: ホームを待っています")
                self.pause = 0.5
            return
        # quest / temple: クエスト中のランダム操作 → OK → 報酬 → (神殿はわくわくの実) → ホームに戻る。ホームに戻ったら、次のクエストに入るまで待つ
        temple = (mode == "temple")
        if not self.qo_active:
            self.since = time.time()          # 待っている間は「止まっている」扱いにしない
            if scr in ("quest", "hint_ok", "special", "reward_ok") or (temple and scr in ("waku_keep", "waku_power", "waku_confirm")):
                self.qo_active = True
                self.log("クエストに入ったのを確認 → 自動操作を開始")
            else:
                self.set_status("クエスト突入待ち%s(入るまでは手で操作)" % (("・%d回完了" % self.qo_count) if self.qo_count else ""))
                self.pause = 0.5
                return
        if scr == "home":
            self.qo_active = False
            self.qo_count += 1
            self.log("ホームに戻りました(%d回完了) → 次のクエスト待ち" % self.qo_count)
            self.set_status("%d回完了 → 次のクエスト待ち" % self.qo_count)
            self.sleep(1.0)
            return
        if scr in ("quest", "hint_ok", "special", "reward_ok", "unknown") or (temple and scr in ("waku_keep", "waku_power", "waku_confirm")):
            getattr(self, "on_" + scr)(img, gray)
            self.set_status("自動中: " + SCREEN_NAMES[scr])
        else:
            self.set_status("自動中: %s(何もしません)" % SCREEN_NAMES[scr])
            self.sleep(0.6)

    # -- 共通の画面
    def change_monster(self, name):
        name = (name or "").strip()
        if name != self.monster:
            self.monster = name
            self.sc_ok = False       # クエストが変わったので、次の1周は検索から
            self.need_home = (self.role == ROLE_HOST)   # 受付待ち等で止まっていてもホームへ戻す
            self.log("周回クエスト変更: 次は検索から")

    def on_home(self, img, gray):
        if self.quest_seen:
            self.lap += 1
            self.quest_seen = False
            self.log("%d周完了" % self.lap)
            self.sc_ok = True
        self.lib_tries = 0
        if (self.role == ROLE_HOST and self.rotate_n > 0 and self.lap >= self.rotate_n
                and self.rotate_cb and not self.stop_ev.is_set()):
            self.log("%d周完了 → ホスト交代" % self.lap)
            if self.rotate_cb(self.serial):
                self.stop_ev.set()
                return
        if self.role == ROLE_HOST:
            sc_score, sc_pos = self.m.best(gray, "home_shortcut")
            if not self.sc_ok:
                # 1周目(クエストを切り替えた直後も)は、前のショートカットが残っていても使わず必ず検索から
                self.sc_wait = 0
                self.set_status("ホーム → クエスト選択へ(1周目)")
                self.tap("home_quest_btn")
            elif sc_score >= self.m.t["home_shortcut"][2]:
                # オレンジの「SHORT CUT」部分がショートカットボタン(下の「クエスト」文字はクエスト選択へ行く)
                self.sc_wait = 0
                self.set_status("ホーム → ショートカット")
                self.tap_tpl("home_shortcut", sc_pos, frac=0.3)
            elif self.sc_wait < 6:
                self.sc_wait += 1          # 周回後はショートカット表示が少し遅れることがあるので待つ
                self.set_status("ホーム: ショートカット表示待ち")
                self.sleep(0.6)
                return
            else:
                self.sc_wait = 0
                self.set_status("ホーム → クエスト選択へ")
                self.tap("home_quest_btn")
        else:
            self.set_status("ホーム → マルチ参加")
            sc, pos = self.m.best(gray, "home_multi")      # 「マルチ参加」の文字の位置を画像で探して、その文字を押す
            if sc >= self.m.t["home_multi"][2]:
                tw, th = self.m.size("home_multi")
                self.dev.tap(pos[0] + random.uniform(-tw * 0.22, tw * 0.22), pos[1] + random.uniform(-th * 0.2, th * 0.2))
            else:
                self.tap("home_multi_join")
        self.sleep(1.6)

    @staticmethod
    def item_frame_score(img):
        """宝箱スロットの左右・下辺にあるオレンジ枠(選択中の点滅)のピクセル数"""
        hsv = cv2.cvtColor(img, cv2.COLOR_BGR2HSV)
        tot = 0
        for x0, y0, x1, y1 in ((26, 528, 40, 584), (80, 528, 94, 584), (30, 578, 90, 590)):
            s = hsv[y0:y1, x0:x1]
            m = (s[..., 0] >= 5) & (s[..., 0] <= 20) & (s[..., 1] > 170) & (s[..., 2] > 190)
            tot += int(m.sum())
        return tot

    def item_selected(self, img):
        """点滅しているので、少し間を空けて数回見て、1回でもオレンジ枠が見えれば「選択中」"""
        for i in range(4):
            if self.item_frame_score(img) >= 150:
                return True
            if i < 3:
                self.sleep(0.2)
                img = self.dev.screenshot()
        return False

    def on_deck(self, img, gray):
        if self.role == ROLE_HOST and self.item_tries < 4:
            sel = self.item_selected(img)
            if sel != self.item_on:
                self.item_tries += 1
                self.set_status("宝箱アイテム: " + ("選択する" if self.item_on else "解除する"))
                self.log("宝箱アイテムを%s" % ("選択" if self.item_on else "解除"))
                self.tap("deck_item")
                self.sleep(0.6)
                return
            self.item_tries = 0
        elif self.role == ROLE_HOST:
            self.log("宝箱アイテムの状態が変わりません。そのまま出撃します")
            self.item_tries = 0
        ok, pos = self.m.has(gray, "sortie_btn")
        if not ok:
            # 出撃ボタンが見えない(画面が動いている最中など)。すぐに決め打ちで押さず、数回見直してから初めて決め打ち
            self.deck_miss += 1
            if self.deck_miss < 6:
                self.set_status("出撃ボタンを探しています")
                self.sleep(0.4)
                return
            self.deck_miss = 0
            self.tap("host_sortie_default" if self.role == ROLE_HOST else "guest_sortie_default")
            self.set_status("出撃(位置固定)")
            self.sleep(1.5)
            return
        self.deck_miss = 0
        # 画面の切り替わりの途中で撮った画像だと、位置がずれて「一括編成」を押してしまう。
        # 少し待ってもう一度撮り、位置が動いていなければ押す
        self.stop_ev.wait(0.12 if FAST.streams.get(self.serial) else 0.3)
        try:
            img2 = self.dev.screenshot()
        except AdbError:
            return
        g2 = cv2.cvtColor(img2, cv2.COLOR_BGR2GRAY)
        ok2, pos2 = self.m.has(g2, "sortie_btn")
        if not ok2 or abs(pos2[0] - pos[0]) > 3 or abs(pos2[1] - pos[1]) > 3:
            self.set_status("デッキ画面が動いています。待ちます")
            return
        self.tap_tpl("sortie_btn", pos2, frac=0.22)
        self.set_status("出撃")
        self.wait_change("deck", 1.8)

    def set_item(self, on):
        self.item_on = bool(on)

    def on_wait(self, img, gray):
        slots = self.m.waiting_slots(gray)
        remain = sum(slots)
        joined = 3 - remain
        if joined != self.joined_prev:
            self.log("参加者 %d/3 (残り%d枠)" % (joined, remain))
            self.joined_prev = joined
        if self.role != ROLE_HOST:
            self.set_status("受付中: ホストのスタート待ち")
            self.sleep(0.8)
            return
        self.set_status("受付中: 参加 %d/3" % joined)
        self.pause = 0.05      # 全員揃いを素早く検知するため、このループは待ちを入れない
        # スタートボタンは点滅・伸縮するので画像認識に頼らず、全員揃いの1秒後に固定位置をタップ
        if remain == 0:
            now = time.time()
            if self.zero_since is None:
                self.zero_since = now
                self.start_delay = random.uniform(0.95, 1.15)
                self.log("全員揃い → 約1秒後にスタート")
            elif now - self.zero_since >= self.start_delay:
                self.log("スタート")
                self.tap("host_start_default")
                self.zero_since = None
                self.joined_prev = None
                self.pause = 0.35
                self.sleep(3)
        else:
            self.zero_since = None

    def on_quest(self, img, gray):
        self.quest_seen = True
        self.set_status("クエスト中")
        x0, y0, x1, y1 = self.coords["drag_area"]
        x1s = random.randint(x0, x1)
        y1s = random.randint(y0, y1)
        ang = random.uniform(0, 2 * math.pi)
        length = random.uniform(90, 230)
        x2 = min(max(x1s + math.cos(ang) * length, x0), x1)
        y2 = min(max(y1s + math.sin(ang) * length, y0), y1)
        self.dev.swipe(x1s, y1s, x2, y2, random.randint(120, 280))
        self.sleep(random.uniform(0.25, 0.6))

    def on_hint_ok(self, img, gray):
        self.quest_seen = True
        _s, pos = self.m.best(gray, "ok_small")
        self.set_status("クリア → OK")
        self.tap_tpl("ok_small", pos)
        self.wait_change("hint_ok", 1.2)

    def on_special(self, img, gray):
        self.quest_seen = True
        self.set_status("スペシャル報酬")
        self.tap("special_tap")
        self.wait_change("special", 1.0)

    def on_reward_ok(self, img, gray):
        self.quest_seen = True
        if self.kz_on and not self.kz_done:
            self.kz_done = True
            self.kizuna_handoff()
            return
        _s, pos = self.m.best(gray, "ok_wide")
        self.set_status("報酬一覧 → OK")
        self.tap_tpl("ok_wide", pos)
        self.wait_change("reward_ok", 1.5)

    def on_waku_keep(self, img, gray):
        """わくわくの実の抽選結果: 青い「そのままにする」を押す"""
        _s, pos = self.m.best(gray, "waku_keep")
        self.set_status("わくわくの実 → そのままにする")
        self.tap_tpl("waku_keep", pos, frac=0.3)
        self.wait_change("waku_keep", 2.0)

    def on_waku_power(self, img, gray):
        """そのあとの確認: 緑の「この力にする」を押す(そのあとはオレンジのOKが続く)"""
        _s, pos = self.m.best(gray, "waku_power")
        self.set_status("わくわくの実 → この力にする")
        self.log("わくわくの実を決定")
        self.tap_tpl("waku_power", pos, frac=0.3)
        self.wait_change("waku_power", 2.0)

    def on_waku_confirm(self, img, gray):
        """「この力で決定しますか？」: 右のオレンジ「OK」を押す(左は「戻る」なので押さない)"""
        _s, pos = self.m.best(gray, "waku_ok")
        self.set_status("わくわくの実 → 決定のOK")
        self.tap_tpl("waku_ok", pos, frac=0.3)
        self.wait_change("waku_confirm", 2.0)

    def kizuna_handoff(self):
        """OKを押す前に下までスクロールし、入れ替えツールへ「スクロール済み」の合図を出して、完了を待つ"""
        self.set_status("絆メーター確認: スクロール")
        x = 216 + random.randint(-12, 12)
        self.dev.swipe(x, 680, x, 66, random.randint(350, 500))    # 縦幅の約8割
        self.sleep(1.0)                                            # メーターのアニメーションが落ち着くのを待つ
        if self.stop_ev.is_set():
            return
        d = handoff_dir()
        safe = re.sub(r"[^A-Za-z0-9._-]", "_", self.serial)
        req = os.path.join(d, safe + ".request.json")
        done = os.path.join(d, safe + ".done")
        try:
            os.makedirs(d, exist_ok=True)
            for f in (done, req):
                try:
                    os.remove(f)
                except OSError:
                    pass
            tmp = req + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump({"serial": self.serial, "lap": self.lap + 1, "role": self.role,
                           "state": "scrolled", "time": time.time()}, f, ensure_ascii=False)
            os.replace(tmp, req)
        except OSError as e:
            self.log("絆メーター: 合図を書けませんでした(%s)" % e)
            return
        self.log("絆メーター確認の合図を出しました。完了待ち")
        self.set_status("絆メーター確認待ち")
        t0 = time.time()
        ok = False
        while time.time() - t0 < KIZUNA_TIMEOUT and not self.stop_ev.is_set():
            if os.path.exists(done):
                ok = True
                break
            self.stop_ev.wait(0.3)
        for f in (done, req):
            try:
                os.remove(f)
            except OSError:
                pass
        if ok:
            self.log("絆メーター確認 完了(%.1f秒)" % (time.time() - t0))
        elif not self.stop_ev.is_set():
            self.log("絆メーター確認の完了が%d秒来ないため、そのままOKへ進みます" % KIZUNA_TIMEOUT)

    def set_kizuna(self, on):
        self.kz_on = bool(on)

    def on_unknown(self, img, gray):
        self.set_status("不明な画面(演出/読込中)")
        found = self.m.find_orange_ok(img)       # 認識できないOKボタンでも、色と形で見つけて押す
        prev, self.orange_prev = self.orange_prev, (found[0] if found else None)
        # 画面の切り替わり中に誤って押さないよう、同じ位置に2回続けて見え、かつ不明な画面が1.5秒以上続いたときだけ押す
        if (found and prev and abs(prev[0] - found[0][0]) <= 3 and abs(prev[1] - found[0][1]) <= 3
                and time.time() - self.since > 1.5):
            (fx, fy), (fw, fh) = found
            self.log("OKボタンを色で見つけて押す")
            self.dev.tap(fx + random.uniform(-fw * 0.2, fw * 0.2), fy + random.uniform(-fh * 0.2, fh * 0.2))
            self.wait_change("unknown", 1.2)
            return
        now = time.time()
        # 画面の切り替わり中(出てから1.2秒未満)は何も押さない。ボタンが動いている最中の誤タップを防ぐ
        if now - self.since > 1.2 and now - self.last_unknown_tap > 2.5:
            self.last_unknown_tap = now
            self.tap("unknown_tap")
        self.sleep(0.5)

    # -- ホスト専用の画面
    def on_quest_select(self, img, gray):
        if self.role != ROLE_HOST:
            return self.unexpected(img)
        self.set_status("クエスト選択 → 追憶の書庫")
        self.tap("shoko_icon")
        self.wait_change("quest_select", 2.0)

    def on_lib(self, img, gray):
        if self.role != ROLE_HOST:
            return self.unexpected(img)
        if not self.monster:
            self.set_status("モンスター名が未入力です")
            self.log("モンスター名が未入力のため書庫で待機中(入力して開始し直してください)")
            self.sleep(3)
            return
        box = find_search_box(img)
        if box is None:
            # 入力欄が見えない: 難易度の選択が開いたままなら、そこから進める。それ以外は、何も押さずに待つ(誤タップを防ぐ)
            sc, pos = self.m.best(gray, "diff_btn")
            if sc >= self.m.t["diff_btn"][2]:
                self.set_status("書庫: 難易度の選択が開いているので進めます")
                self.log("書庫: 入力欄は見えないが難易度の選択が開いているので、そこから進めます")
                self.dev.tap(150 + random.randint(-90, 90), pos[1] + random.randint(-8, 8))
                self.sleep(1.8)
                return
            self.lib_miss = getattr(self, "lib_miss", 0) + 1
            self.set_status("書庫: 入力欄が見つかりません(待機)")
            if self.lib_miss in (1, 5):
                fn = self.save_debug(img, "lib_nobox")
                self.log("書庫の検索欄が見つからないため、押さずに待ちます。debug/%s" % fn)
            self.sleep(1.0)
            return
        self.lib_miss = 0
        self.lib_tries += 1
        self.set_status("書庫: 「%s」を検索 (%d回目)" % (self.monster, self.lib_tries))
        bx, by, bw, bh = box
        self.dev.tap(bx + random.uniform(-bw * 0.28, bw * 0.28), by + random.uniform(-bh * 0.22, bh * 0.22))   # 検索欄の中だけを押す
        self.sleep(0.5)
        try:
            self.dev.clear_text()
            self.sleep(0.15)
            self.dev.input_text(self.monster)
        except AdbError as e:
            self.log("文字入力に失敗: %s (ADBKeyboardの設定を確認)" % e)
        self.sleep(0.4)
        self.dev.keyevent(66)  # Enter
        self.sleep(0.9)
        if self.lib_tries <= 1:
            fn = self.save_debug(self.dev.screenshot(), "after_search")
            self.log("検索後の画面を保存: debug/%s" % fn)
        self.tap("first_result")
        # 難易度の「詳細」ボタンの位置を見つけて、その行を押す(見つからなければ、決めた座標)
        row = None
        self.stop_ev.wait(0.35)
        for _ in range(12):
            try:
                im2 = self.dev.screenshot()
                g2 = cv2.cvtColor(im2, cv2.COLOR_BGR2GRAY)
                sc, pos = self.m.best(g2, "diff_btn")
                if sc >= self.m.t["diff_btn"][2]:
                    row = pos[1]
                    break
            except AdbError:
                pass
            self.stop_ev.wait(0.2)
        if row is not None:
            self.dev.tap(150 + random.randint(-90, 90), row + random.randint(-8, 8))
        else:
            self.log("難易度の行を画像で見つけられなかったため、決めた座標を押します")
            self.tap("diff_top_row")
        self.wait_change("lib", 2.0)
        if self.lib_tries >= 4:
            fn = self.save_debug(self.dev.screenshot(), "lib_fail")
            self.log("書庫から進めません。debug/%s を確認してください" % fn)
            self.sleep(5)

    def on_playtype(self, img, gray):
        if self.role != ROLE_HOST:
            return self.unexpected(img)
        self.set_status("マルチ募集")
        self.tap("playtype_multi")
        self.wait_change("playtype", 1.6)      # 画面が変わったらすぐ次へ(固定で待たない)

    def on_method(self, img, gray):
        if self.role != ROLE_HOST:
            return self.unexpected(img)
        self.set_status("みんなと")
        self.tap("method_minna")
        self.wait_change("method", 1.6)

    # -- ゲスト専用の画面
    def on_list(self, img, gray):
        if self.role != ROLE_GUEST:
            return self.unexpected(img)
        if self.list_phase == 0:
            self.set_status("募集リスト: 参加を試行")
            self.tap("recruit_first_card")
            self.list_phase = 1
            self.sleep(1.6)
        else:
            self.set_status("募集リスト: 再検索")
            self.tap("recruit_refresh")
            self.list_phase = 0
            self.sleep(2.0)

    def on_list_empty(self, img, gray):
        """「募集が見つかりません」→ 再検索を押す"""
        if self.role != ROLE_GUEST:
            return self.unexpected(img)
        self.set_status("募集なし → 再検索")
        s, pos = self.m.best(gray, "notfound_refresh")
        if s >= self.m.t["notfound_refresh"][2]:
            self.tap_tpl("notfound_refresh", pos)
        else:
            self.tap("notfound_refresh")
        self.list_phase = 0
        self.sleep(2.2)

    def on_disconnected(self, img, gray):
        """ホストがホームに戻って「接続が切れました」→ 再検索を押す"""
        if self.role != ROLE_GUEST:
            return self.unexpected(img)
        self.set_status("接続切れ → 再検索")
        s, pos = self.m.best(gray, "disc_refresh")
        if s >= self.m.t["disc_refresh"][2]:
            self.tap_tpl("disc_refresh", pos)
        else:
            self.tap("disc_refresh")
        self.list_phase = 0
        self.joined_prev = None
        self.sleep(2.0)

    def unexpected(self, img):
        self.set_status("役割に合わない画面です")
        now = time.time()
        if now - self.since > 20 and not self.warned:
            fn = self.save_debug(img, "unexpected")
            self.log("役割と合わない画面で停止中 debug/%s" % fn)
            self.warned = True
        self.sleep(1.0)


# ---------------------------------------------------------------- クエスト一覧(GameWith)
class _QuestParser(HTMLParser):
    """GameWithの一覧ページ(属性の大見出し → 難易度の小見出し → モンスター名リンク)を読む"""

    BAD_WORDS = ("攻略", "はこちら", "一覧", "評価", "ランキング", "まとめ", "クエスト",
                 "詳細", "最新", "おすすめ", "ページ", "TOP", "トップ")

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out = []
        self.attr = None
        self.diff = None
        self.skip = 0
        self.in_head = False
        self.head_buf = []
        self.in_a = False
        self.a_buf = []

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style", "noscript"):
            self.skip += 1
        elif tag in ("h1", "h2", "h3", "h4", "h5"):
            self.in_head = True
            self.head_buf = []
        elif tag == "a":
            self.in_a = True
            self.a_buf = []

    def handle_endtag(self, tag):
        if tag in ("script", "style", "noscript"):
            self.skip = max(0, self.skip - 1)
        elif tag in ("h1", "h2", "h3", "h4", "h5") and self.in_head:
            self.in_head = False
            self._heading("".join(self.head_buf))
        elif tag == "a" and self.in_a:
            self.in_a = False
            self._anchor("".join(self.a_buf))

    def handle_data(self, data):
        if self.skip:
            return
        if self.in_head:
            self.head_buf.append(data)
        if self.in_a:
            self.a_buf.append(data)

    @staticmethod
    def _norm(t):
        return re.sub(r"\s+", " ", t).strip()

    def _heading(self, text):
        t = self._norm(text)
        if not t or len(t) > 40:
            return
        m = re.search(r"(火|水|木|光|闇)属性", t)
        d = next((x for x in DIFF_ORDER if x in t), None)
        if m:
            self.attr = m.group(1)
        self.diff = d  # 難易度の語が無い見出しでは、いったん難易度をリセット(フッター等の誤取得防止)

    def _anchor(self, text):
        t = self._norm(text)
        if not (self.attr and self.diff):
            return
        if not t or len(t) > 24:
            return
        if any(w in t for w in self.BAD_WORDS):
            return
        if re.search(r"[【】\[\]·|]", t):
            return
        self.out.append({"monster": t, "attr": self.attr, "diff": self.diff})


def parse_gamewith_html(html):
    p = _QuestParser()
    p.feed(html)
    seen, res = set(), []
    for q in p.out:
        key = (q["monster"], q["attr"], q["diff"])
        if key not in seen:
            seen.add(key)
            res.append(q)
    return res


def fetch_gamewith(url=GW_URL):
    req = urllib.request.Request(url, headers={
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                      "(KHTML, like Gecko) Chrome/120.0 Safari/537.36",
        "Accept-Language": "ja,en;q=0.8"})
    with urllib.request.urlopen(req, timeout=40) as r:
        raw = r.read()
    html = raw.decode("utf-8", "replace")
    try:  # 構造確認用に生HTMLを保存しておく
        os.makedirs(DEBUG_DIR, exist_ok=True)
        with open(os.path.join(DEBUG_DIR, "gamewith_page.html"), "w", encoding="utf-8") as f:
            f.write(html)
    except Exception:
        pass
    return parse_gamewith_html(html)


def load_quests():
    """quests.json(取得分) + quests.csv(手動追加分)を合わせて返す"""
    res, seen = [], set()

    def add(m, a, d):
        m, a, d = (m or "").strip(), (a or "").strip(), (d or "").strip()
        if not m:
            return
        key = (m, a, d)
        if key not in seen:
            seen.add(key)
            res.append({"monster": m, "attr": a, "diff": d})

    try:
        with open(QUESTS_JSON, "r", encoding="utf-8") as f:
            for q in json.load(f).get("quests", []):
                add(q.get("monster"), q.get("attr"), q.get("diff"))
    except Exception:
        pass
    try:
        with open(QUESTS_CSV, "r", encoding="utf-8-sig", newline="") as f:
            for i, row in enumerate(csv.reader(f)):
                if not row:
                    continue
                if i == 0 and row[0].strip() in ("モンスター名", "monster"):
                    continue
                row = (row + ["", "", ""])[:3]
                add(row[0], row[1].replace("属性", ""), row[2])
    except Exception:
        pass
    return res


def save_quests(quests):
    data = {"updated": datetime.datetime.now().strftime("%Y-%m-%d %H:%M"), "source": GW_URL,
            "quests": quests}
    with open(QUESTS_JSON, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=1)


def quests_updated_str():
    try:
        with open(QUESTS_JSON, "r", encoding="utf-8") as f:
            return json.load(f).get("updated", "")
    except Exception:
        return ""


def sort_quests(qs):
    def key(q):
        di = DIFF_ORDER.index(q["diff"]) if q["diff"] in DIFF_ORDER else 99
        ai = ATTRS.index(q["attr"]) if q["attr"] in ATTRS else 99
        return (di, ai, q["monster"])
    return sorted(qs, key=key)


# ---------------------------------------------------------------- 設定の保存/読込
def default_config():
    return {
        "adb": DEFAULT_ADB,
        "monster": "",
        "pick": {},
        "instances": [
            {"serial": "emulator-5554", "role": ROLE_HOST},
            {"serial": "emulator-5556", "role": ROLE_GUEST},
            {"serial": "emulator-5558", "role": ROLE_GUEST},
        ],
        "coords": {},
        "key": "",
        "allow_lan": False,
        "last_view": "normal",
        "item_on": False,
        "kizuna_on": False,
        "qo_mode": "quest",
        "auto_update": True,
        "fast_on": True,
        "reduce_motion": False,
        "mini_pos": None,
        "rotate_n": 5,
        "stuck_min": 10,
        "discord_url": "",
        "bot_token": "",
        "bot_channel": "",
        "bot_owner": "",
        "bot_panel": "",
    }


def load_config():
    cfg = default_config()
    try:
        with open(CONFIG_PATH, "r", encoding="utf-8") as f:
            data = json.load(f)
        for k in cfg:
            if k in data:
                cfg[k] = data[k]
    except Exception:
        pass
    if (cfg.get("adb") or "").strip().lower() in ("", "adb"):
        cfg["adb"] = DEFAULT_ADB      # 旧版の既定値(adb)はLDPlayerのadbに置き換え
    return cfg


def save_config(cfg):
    try:
        data = {k: v for k, v in cfg.items() if k not in ("discord_url", "bot_token")}      # Webhook URLは設定ファイルに残さない(ユーザー領域のstate.jsonのみ)
        with open(CONFIG_PATH, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


# ---------------------------------------------------------------- Discord通知
def discord_notify(url, text, images=None):
    """Discord Webhookに送る(images: [(ファイル名, JPEGバイト列)])。成功でTrue"""
    ok_host = ("https://discord.com/api/webhooks/", "https://discordapp.com/api/webhooks/")
    if not url or not url.startswith(ok_host):
        return False
    try:
        payload = json.dumps({"content": text[:1900]}, ensure_ascii=False)
        if images:
            b = "----shoko" + secrets.token_hex(8)
            parts = [("--%s\r\nContent-Disposition: form-data; name=\"payload_json\"\r\n"
                      "Content-Type: application/json\r\n\r\n%s\r\n" % (b, payload)).encode("utf-8")]
            for i, (fn, data) in enumerate(images[:4]):
                parts.append(("--%s\r\nContent-Disposition: form-data; name=\"files[%d]\"; filename=\"%s\"\r\n"
                              "Content-Type: image/jpeg\r\n\r\n" % (b, i, fn)).encode("utf-8") + data + b"\r\n")
            parts.append(("--%s--\r\n" % b).encode("utf-8"))
            body = b"".join(parts)
            ctype = "multipart/form-data; boundary=" + b
        else:
            body = payload.encode("utf-8")
            ctype = "application/json"
        req = urllib.request.Request(url, data=body, headers={"Content-Type": ctype, "User-Agent": "shoko-loop/3"})
        with urllib.request.urlopen(req, timeout=15) as r:
            return 200 <= r.status < 300
    except Exception:
        return False


# ---------------------------------------------------------------- ADBKeyboard設定
def restore_normal_ime(adb, serial, log):
    """ADBKeyboard以外のキーボード(通常入力用)に戻す。合言葉の入力など、手で文字を打つ時用"""
    dev = Device(adb, serial)
    try:
        ids = [x.strip() for x in dev.shell("ime", "list", "-s").splitlines() if x.strip()]
        others = [x for x in ids if "adbkeyboard" not in x.lower()]
        if not others:
            log(serial, "通常のキーボードが見つかりません")
            return False
        pref = [x for x in others if "latin" in x.lower() or "gboard" in x.lower() or "inputmethod" in x.lower()]
        ime = (pref or others)[0]
        dev.shell("ime", "enable", ime)
        dev.shell("ime", "set", ime)
        log(serial, "通常のキーボードに戻しました")
        return True
    except AdbError as e:
        log(serial, "キーボード切替に失敗: %s" % e)
        return False


def activate_adbkeyboard_if_installed(dev):
    try:
        if ADBKB_PKG in dev.shell("pm", "list", "packages", ADBKB_PKG):
            dev.shell("ime", "enable", ADBKB_IME)
            dev.shell("ime", "set", ADBKB_IME)
            return True
    except Exception:
        pass
    return False


def setup_adbkeyboard(adb, serial, log):
    dev = Device(adb, serial)
    cands = []
    for d in (BASE_DIR, BUNDLE_DIR, os.path.dirname(BASE_DIR), os.path.dirname(os.path.dirname(BASE_DIR)), os.getcwd()):
        p = os.path.join(d, "ADBKeyboard.apk")
        if p not in cands:
            cands.append(p)
    apk = next((p for p in cands if os.path.exists(p)), cands[0])
    try:
        have = ADBKB_PKG in dev.shell("pm", "list", "packages", ADBKB_PKG)
        if not have:
            if not os.path.exists(apk):  # 見つからない
                log(serial, "ADBKeyboard.apk が見つかりません。次のどこかに置いて再実行してください: " + " / ".join(os.path.dirname(p) for p in cands[:3]))
                return False
            out = dev._run(["install", "-r", apk], timeout=120).decode("utf-8", "ignore").strip()
            log(serial, "インストール: " + out.replace("\n", " "))
        dev.shell("ime", "enable", ADBKB_IME)
        dev.shell("ime", "set", ADBKB_IME)
        log(serial, "ADBKeyboardを有効化しました")
        return True
    except AdbError as e:
        log(serial, "ADBKeyboard設定に失敗: %s" % e)
        return False


# scrcpy-server v1.24 (Genymobile/scrcpy, Apache-2.0) を同梱: 外部からダウンロードしないため
JAR_SHA256 = "ae74a81ea79c0dc7250e586627c278c0a9a8c5de46c9fb5c38c167fb1a36f056"
JAR_B64 = (
    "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"
    "ymgTRdvOZm2/XZt53NmpzU5Zs9lp19IN0rVXm//Q4TzkKpeHXWX3sCtdD1O0fB9xuX9Cm18DT3J6dLq2kmqPPP5u0254HH5am49o"
    "M8f5uDZzXT2hzRz/T7V5C+w/02auD587bhD+SW3eCjentXk3zF9o8/swn9LmQzB/qc2cJ2e0+VPYf6XNZ2D+Wpu5vv3kxPmLqH0S"
    "zD9ocxWYz2lzbZh/1eagy01bl7mTK5xuLjOPKWe1uR/sv9fmkMvvGJh/1uYpbr8no25mu+wXuMJc8EXUfJPLDc83HPO1rrSvcrmZ"
    "7XJT5jJz+f7HKRdXPB90+X3cZb/DZX+D614vuuyXuOxfc/n9N8wXtPljl/tPYf7RKTuXe54jOWX3k8s9Lywi8Yeb77Q57ktXGbni"
    "0MuVXm4L32hzjS+j+Rn4MloHgjCfd8rdFSaPHZHwXfbcd/3ilDvc/ObUDZebkMtc4or/cFe5T3DZX/llNMxrXeYFLje3wvy7U29x"
    "3z+0eY0rLdw/fOuUqcsv9408Ad6u27KhzdxPmtrM7dfSZm6zHm3mMdfruEE4Pm3eivDjtHk3zPHazPOcBG1+H/aJ2jzmZNTM7TRV"
    "m4/BTZI2czty3Ew5GbU/BTfJ2nzWFSa3BVubL7jsuX6maDPPrxx7XqA6Zq5LThy4/jj2XGfSnLTDvV+bnfF9h87DPdrMdWm3Nlc5"
    "o9w8o92weafL/Kw2s3ue09Q+o/S7KDpGvKjdsP3LFB2/2Oz056+4wnlFxzkRs+SHTZbJVBMT/iSMijw3SsKq4EXUgxRcv2Xy/Nyk"
    "YYaSa/V1mqXkTZBpkK8ZLC06C30t+OtASt4jWJr0AGRtXDclJRfo66WQjaDfKddiJs2AvrmOV3PMxDleLXS8WkD/EtznoGK+aSr5"
    "nZYTLSW3a7kDsg3cTzOVXIbrSxBOI1KymZTbaayUJh0Tyr5c8Lw9iy7jOgf7uVrO03K+lNvpX4a63mKo6y9MJVMtZW9DdkB4/xI8"
    "919Lq0yWK+kui+ftJl1KSnbSsrOUFj0o1PVuLfdq+aqWr2n5upZvaPmmlvu0fEvL/Vq+reW/tWxrKDlCy0VajjaVXK3l01JupyOm"
    "il+5lCE6KaXKf3aXbCl9UMq1dJ1O561aroPsDNmElMzVcpGWa7W8U8u7tLxby8VCyS1aPiLlZhpusNxBf5h8jsukccTyCTnv7oLV"
    "2yiD5XaaKGUezZGyO92v7VdKfxbdIeXzdEzKF+i4lIPpM1O5OyNlT2ps8VrLlGuFPMT6UcFyNs03WF5HC6SsQQulREyl+5m00VL2"
    "m6TsRU9D5iMeN0B21bI75xMpuV7LDVq+peV+LVcIJW+Tcio9JOUoeljKAppksEylO6UcQw8ayv0WKbfSLaa6XqPl3Vo+KWU3qibj"
    "M4zqSLmdZlm8ZlT1swfcvaLlHqHsg1Kvyr2HLveesG9jsFxLU6RU+d9Ll38vXa69dDn20uXYG/YLSEmOb2/dv/TW8WVZxWI5Rrb7"
    "vuj5Bhkslft+6DULpVxLO+C+P2azvP7uz+Wl5WNaPq7lE1ry/PZy9KjxUl4u+weWs7RcreVRoeSfkAPgb6WWu6S8nOZavE42abDB"
    "cjuN03KilA/TVfp6npSqnAbq+LP9Y1Kupa3anstnIMLdaKrrJ7R80lTuv9TyjJaZlpJZWtbXcqyWV2t5s8XrdlP2myy53yxEuXG/"
    "WcjtUMpBdFRK1d4L4e92uBsM/ULB8mE6YfJ6XrkLoVzqQj8Uel53D0U6npJyJy0SLC26RctbhXJ3r5acX0N1/gzV+TBU5wNfvyrl"
    "ZppsKvdPmCqcH6XcSlUt5Y7TOwz5OtdgifFHy3tNlmNoFfTD0aLXQxYhJzZAjtDXxaipd1q8r7CWnhNKPq/lC1JOpaYW7y+YNMVU"
    "8kGL9xg20tcGy+30jZT16BFT2SdZvO+wkXINJVubLJWerwdbvP+wllqRktlattYyR8s2WrbVsp2Wy4SSz2n5vJYvSLmSBhosN1KJ"
    "lCaNlHK8vP9E3U7Y3Q9S1qUbLd4DUfGbDPe3k5J3aLlGyo10rdTb2t1G6mzxHslGutlkqfxPRfg3C5YmfSTleGpnsJxAk6WcRI9I"
    "uZHypfvJNEfKKXRayivoKovllfSQxfsuG6nMYLmdXjTU9cta7tb2e6RU95+GUfsSYqn6zWm635wG90cNJfMs3sPZSO8aSrY3lbxJ"
    "ShUOX19v8d7NfHpZ8H6LkuvR/19pspxD+yDvp/voY8F7qlvkXtBT+G8Jrr3o/58xeQ91DA0wec+0JlWV0qRqUmbQc5AJdA9mICwb"
    "UT9DXT9k8Dxtu7RP1PaJEfvplGbyvE35S9L6JKpD/aV8ngYYSv+QlLXpZyl/oVelv1+pg8V7tUqfosNJjcj7tVT1PZUu0Hw9D3xQ"
    "zv+UOz/SOdtgmUlLtbxFylZ0h5RxtFHK6VTfZLmSGkh5D/kslv+iOEtdT9FyOmS6dp9O6aK/lOdoscnnKjfJ+1ahZHHa4P1iFY9q"
    "dJC6WywPUQ8pj1AfKcupBLI6HZDuqlN9amSwvIemGbyvrPzXiFw/TddJWULCZDmSUqQcRQ1N5W68peQEyJo63AwdTobO3zr6ug5G"
    "kX7y+hD9KmU5/WbyXnWQfpfyF1qOcAJw/43J+9MH6GmDZZx4VF43pZdNtW/9t5QmCYvlPeSRchPlSvk1rZbyXnpU2z9hqfCe1PIp"
    "yCy0kBUIvyH620kWy2q0BrIxasQjkE0oXtxtsJxLT0E2RYnfJaVNT+jrqaaSay1lvxmymU5vM10Pm+H+e+V8XtXf5tq+ua63zbW+"
    "hfbXQutbQNNfSlV/WyCkn6V03Kv8bUG/y/rbUttnU4r4y2DZgu7EdWuM/xxujg4/B+NHC7k+UNdt4ZPztZ2uh5do+/YRmS3zqb3O"
    "r/aUKnaaLNOkzIW7TFIyS8oXtIynxgbLBApK+Rc1kfJvamoofTOtb671LbS+pb5upa+z9XVrQ60vNkmZI99hyEUK35PyHE2Q8YkT"
    "TeQ6ZDotkHIXbZPrERW/DvSAbKcd6CxtMVm+RFdq/UqL1ynHpLuO8F9drlum0BBTrWP2S9mGDkBeqsO7FOE8a7CcT88ZPN9X9p2Q"
    "o0sMJW/W8jYpL6GVUnagVVJ2pNVStqfbpcylddr9ekOtHz7Q8piW32oZr9cfNbTMlPIcNZKyGjWRshc1k1JQK+2urdZ3kXK67I/Z"
    "fpCWIZPXFSodnRHeEnndll7Q8m0t39PyfS0/0PJDLT/S8qCWh6ScToel/EA+aOtMfciQ0qIlUqZJeZm+P8vqFq8/VD3rQq9Ke77m"
    "+WMX1PvPDLW+ucxU9mO0LJPyWwpL+QPNlFKIWVKm0Gwpf6brpPyOzml/teT9vCJbrle2yfvl6X4xjxrIfjEP/eJQk+Wl9JqUbcmS"
    "7l+ngJSH5Tw0n/ZK//m6fXbV1131eFOA/miPyc+qlL67Tmd3rHqypLxctqPumFkHpews21F3rBKbSdlJthv2d7WWu7R8RcrpdErL"
    "Xwy1zqkp79ODGkvZlzpIOZC6S/kHTZfyTy1/pBlS/qTlOVou5Xdy3d+dvqdvpTyv5T2ULtdNuylHSo9oI+Um6iflHgpZyv8QS4U3"
    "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"
    "Y+oEv6DorhPpCM0LHdcJ7wH1Xk+0TnTXdaI0MACjbCg//SI1Y4qrZijz9MCVGHMr1QyPrhn8SBbly2ltdtGy++e60r1CXWmp60pL"
    "WVeao66MqVBX/AeculIlpl5UO6DeheJ60f2/rhd94DcBtlMxRkTrR4MDTv2o4qofVf6v6wdyO3uyrh9OXWh2ILYumLo2tNLlmIWc"
    "KAvMlal26klbneb6abvke5qG1nQ4oN5ZKw3MQpkmiYvrrovonDhcduDifVRXfZ8hGFFTdR3jfz21fYloLN8Xrey+6T+4b/oP7pv8"
    "g/smEfdCu/fIePJbfgnSj6nD6n9AvTc3JNAYZeSnwkAz8p9vYyfDpils4iGbyCfIQdNPQcNvp0q/fJ9B8Gu72oVflGavJAM9XU9Z"
    "31W9TsMQJGQ+DYf7qi73ma39Rmlef8r2lwb6oaTGmfVpeoB35ZPMemaufNbv1KUxB9R46w+EA0NhlyTC9s1SpomK+VKIfvVi+VIk"
    "ghfNx0K0t4u7bybdV+6TUiNtcZKOV6m9QrY/f2Y4MIxriuy3KFJP4mSdbI8y4BM+U6m+7L9UTKYdUO9Jcj1C7/l9kd1M1nWPvvP0"
    "AyTPc7HeZH12M9nmLNy5KDvoMrN9bzZb5Vib+4Xfn4srv41yo5LsxgRbw23TlMoty8q1EGpaSesmuKslWxLmpLhnA86b9KDs5XJg"
    "aqZNQ9IbU67pIX/6ijYIxxxiN0UN8dBx0zRWtBliN3GurBVtSgOXw0dKpC6uqNBmvDKVRKsPkNwTkO3W5rfdwoH5yMdwYCH63nBg"
    "MepHOLAUa9JwYBn63LDNb68lCO5TwjafMgtaYbnS4jCFTMf9CPN2Wd/WyF6oCWokv8fLz4Qx6sAfvyXtpx4eD8y3ICZJnrC9gPsy"
    "tIEOKLOwvUhe5di9ELOpiBm/x5FljELf8hz6K8d1LlVHiGEdYgbNtjLMcVaGVZtK814SRkHQl0wZZjHiniNMV6h14HajcHyNNDNE"
    "2NJaM2yPMLglyBBayxBEiQxB4E6/yZacizIK2zfqOKQijDt1aGF7HtsiPf+BDNphe4m8zvUkUoZnk3SFEmwYtg3IFFnfeazjPY94"
    "5B6v7VJRK00xK16M7ipGj+dyU+3+pQMkzxn68+rTK2j1GUZvoz+qqj8tA2MRm2qLDqiJLQ1un37eajFK7dtku/a37o+mk2WuRg52"
    "R/pK7R6cSqStPWUYtWh69h2GDdc9YZui2xu3gn0H1Lu+WTQDbmvBd00D46/N72irvBmp8yZFttMErm9ikUiU6VHxfveAevc1nTqj"
    "JhcacbKcc+xNGEVLs4cZQc5tO4Q7J6BN3ErpVkfprgDXGZ7rTX+1nCpJxC7rW0m+rRNKA0OhSzKDpq+9b/DWMXwdR0lxpfYgmTL+"
    "m4DRl88CB5tm0JuYNfSXdh24P830tw7Wy6D7zRjbav7MYBW2GezYJPvTgokZdK0V487wi2aCV6hZcUuRK+tQN/nZSYZ4AHEezXmD"
    "v9mIBZ8kTkJ+XYK4NY4L22053ZDtZFyD/rDdCaZE5F5n+IJNfNjuoN10lG6yqCOVZa+lsrg0ebcM2hoJT11Hw+eDKWljPtn/HRb7"
    "N7yRQyVZ73vqk5prch/LbV8uSki9H81rGEfv9LPnDjhzt5Yxc7fzEfsW0j5e98E/H1Br9VJ7sCxT2cPFpSHeDyBX+GRhllD5w/Py"
    "4TJNmYv8pt/ye9o1yKbe3jgr3deccmb6Kd1XAulF7pUYYylYN9ejzGEKxvmrBqvlenz62u8JpnLuoo57w/ad6HWSvNMDtxhjoB9r"
    "tKZDliWCH5TaY+AiIa5zXDJp13HsmuPArhfIt2HUaJx0UI0Tzhy0BRUbLfXahNNZ5aDaIwxTb1mmpYFeRh5klngMYRewnVEWWGdk"
    "4mo939XINRBbe4Nsh1xjSu1uBukalIb51yz0ZSpnDPRPPWSdyUHfsQylmGTxVVfKsLykTKWBkXDHqcBIh1lbLSNfrmecvr3uwdi+"
    "3Yl31kE1flWMtzs2KfT/JzamjkuTg6q+hQLD4WaRvE8os4gy09rYzvjHeq+OY4uD6l3q0EB2P0e69wuVT8ruBhVGIZtn4p4JRjOD"
    "d/iyTBVnE3E7IDhuBTJu9WXc0LcZYbs9xopgizJ7N48xIhgss19Rpvpl9gvKVDeMfshgU80y+3llV6XMflGZUsvsl5Upocx+SZk8"
    "ZfYuaeogfCpegbmIF2aoQq2480jtMfM+eGvd1hq74PGWv4dQQ187edfnoGqP7rzzp7XjfENtVbYzpW3Yfo2U3ChndGmRMAb9P4Sx"
    "WYfhceaLB9VaPJQXDSMd66lIKHmVQwnls90srv0i1FWZuaxCBcrMT9DDefeRnZMk+xDnXmMPknzXKPZeNWLuFbZflTH87+5xf+Qe"
    "kXneQfVMo8zewzNX1HsVdth+QKec27+Q65fwQfXNhVCZOz61ovEpq5R2oez45EeiwWYdX0vZX6fdvi7zqYqH91rbDPRhRr6gS1XP"
    "gi5B7yKC7PnWQOFRPvjsRoJ3lvdBGds0Pa9CO3HyaqCrbEW6EU/tAtH2ouMxMBrP6MyTcwA11+pgsftw3r8ox0qKrHE5r5YdVOuS"
    "/6b+POSqN7zOue2gWsNyCnherKXgPIA0OA+4vPS1xdcss8wQlYWuF2Zmmulef/OY8wn9rdcIUXu+VxXifHxG8DrBq++/4aBqb7H5"
    "4+/qzp1Zrt5kkaw97QypHaT6Glm3oF2FmHC7zkHfuJZCg4tonNVMlIX6GTmC3yF11iH3HVRrbe57DZSphVF1BxUHipA/i2WvW4w8"
    "wwgQuB6jfIqcdXNZbjmonnOV2s+Smls0p1A2x+Fa+FIm3fO1Ru/p34YVW12jSiDBwsypSgpsh9PWPI6hoFBbdj0DeYre3LoW7b8f"
    "5gU1cN3YyrJ4rc87Ee3ltZOPOw/qtazdPbIuZc2ug2r/NIs6IU28M+rPLxL9qMjoEtOm9h501laOO3YV7Yf2HVT7j1F9uogjFVK+"
    "rNOWdPfeQbXH4rqfcO5XZBZQkdWbijzdpBvHz7HKflqzn2KjJ/x0hZ/+8JMXU6+/qpyuNOWnr27/Xunu+4M8T41xl+nEZwTGxiJv"
    "Lyr24D6+vJg4/X1Qrcnd6Y2X6R1h9KFiqy+VeLq78ifhUOX8SaBoTjvllHbImXv1jJmTVdP2hVghudtHrYh9lxj7QMQ+L8a+YcQ+"
    "P8a+acS+a4x9q4h9QYx924h9txj7DhH73jH2l0Xs+8XYd43Y94+x7xnJh76RcuV//bT94EAPmf+O/aCIfR9p78yVhh6qvHfE9iMO"
    "VdzjVPajD6l9hgxaGFm38tqN3WDSLe8x8ZB6Jh62G2JGkISa5cdq3yfnvChlX9Bb336G0OUbPl9oTAn6lauoDPYdfCalGpllfrOd"
    "aVMPy2eGJo7GOudn6m4kyD461ThkmiJ4PhUzC48cn64+pPrYIWVj0H/Y6NfbYIabjvjlxHshP6U28VhVy2+/hcKjye/FYuwO8aB4"
    "5lrvr8Qz4tS46giL82TOIfWsK47TJJ8aJpohMZrijHTE8QfK5FVkagfM7VJTQ8Z46mEYqUWtalPIGCfNpTZ/DT3Bs2hIUcMMpHYy"
    "X4lFaUWZtWRtNjxVaNGQ0myes3NrMDxVI9eDxVhK9+DO1UK+8RSKG0f++KqJGBGTFnTxJ/tT0m0jkI6CNhKqkZFqk2Gn0Sz7Grnz"
    "FDKQLpPzyW8mYATIQF5zelYdUt9ziUM+GKJKNE1wH+epLtNUiHkh0oS1SIbYTDxDFJw6zwTyeKsi72eKib4Ej/+XNhPZxfsi4sI7"
    "Af5niKFYbZQGykQjMowasAnD5Pe3ycT4WB0jrK80MF3MJHbtpKs0e46YGZfgbdPIRx2EH70I1jcpbTJ99KnwxB0Xwhv0dRBe58oj"
    "qpaLmn/lCrnWNNKFEcg1PJSeYgSCnnTDsGGyc+rifglB00ioSZyTF8vDdGSJzEE/anMKcjDV/z/mIq/rDFnHnjik5qXR3Y4UVZcK"
    "eOXGNSpal3LjEJMaqXFDZqM+xkVq3uzRsk7yzuTvFCfYJe+1eWR7ef6QHqcDqO2Bvykb87Zc0wf3U3Qby7Vq0BiL63UNamv5KdQA"
    "Lm1TWHKHIEFep1N1ocK3BM9YWlse+MOMvMEk5HmyCHlTzYs9q5qk17Bq1/H1Q+q8R2R9ugAzBgMt0mhDva04rOvew9ovwdPB04iy"
    "PGrF4aEM7zC5GpqI+lt/0svEK3ZeK/W3vCID8QsHBhgT9Nqpu1yP8KyL65JFQZPb9CHDEMF3U01nVvPOIbUXGZZvGCfJs4u8o+LT"
    "+3Qf6D5GzTP834dtPpXBs4sSjCGDYc9f4SsOTEC+JFB98QIVZ47HXOR52I2j4vqjqbjBKCppOJJKGk2E63cRapbZE/OCRFEA/SS5"
    "B6n2a04f4m9BoI/JnoiyrxqpBx3QI4eykfNocbxz8zvZRjX6SYQDg9H+yux3eH/kT+5HVb94Vsc516yLfiZZzuvb2jVUuduc9ASn"
    "DzNRw81qImimm1UF6/2ZHH62GFJ/JHUw+VkOf2kySdaTUAAlHEgR2Ygz7zdxvl04pL4TGVo1CmEfk3lTavOXOxJEM/E58cz5OEL5"
    "U5oOU2i1ioOQe5kfwPwwqVkt9+1s96ZaJ6Tx+r1k9RjXXkaGMU2WfiZcoC7QK2bQzKDdJtsJZ7dB1+Qm9ABs+CsjvC/Pb6/z/Pdp"
    "2S+VhQ5QzZwmdDtcPCLvXhZ4GzWzCS1HTM/KmC6B6Vtpmg/TOWmaUyH20yOxLwt8DP/BqbF69EH2UzoGj+oY8HdMEsxSe4vyN/AD"
    "xCTYP9ZfDydcuOP37RMtHY631OZvSiX4tP843+0zfR+h1IPNY0No6KQdMfuQY1Y7Vl/VuQNi9piO2TZ9x8d1zN5HzNAS9Nqavy3m"
    "fJuMv9PGZxH4vASf6eBzJ3y2Jo/UmO0htc7kNtb0sNrv8suRqZ1dD+XZBuU5HVq/v8hfB/P8HFyXIRV+s6h+dSqqX5NCBeOpP3ri"
    "UP446o9SRSUTwU9TImGreQPPU9DGEOJlCOENhDjOaCGqmftoeuFdhl2QQtH1QtvD6nlpFnq2Mpt34rJETeROJ4y2pYFL0BrSIm47"
    "HuZ3XrmfvBL59JzMxw78RBzXocypcL9XXzna4Hk1J+WdLYvyDquzIRlU2/KLXLMFWnx13Ks18S5pDu8LU66H12l8oi7JgzYdqGc0"
    "RC+a6ugtX34wLtkKGskoe36HvTEkf6clWDNZmxqjXzus2qaVQtos3L7YjS87y8yjsuyDZAp+vsTlkyKfMpJ8ZlCf1D73JVImwKbZ"
    "vFlZa0SgmTGr8xpxqdOPDz7s9ONXyX7c0jO+YYfVs2L1LCeLOsPE9aTYvhJXvXDFI1yxfTUV+0upOH0aeiVOZa7MhWJ7qswF3ikv"
    "Tr+Cgl4/JPpgmEvt9rw/ZBT7r3LNCycdVu/3htAPl9odI6ZLI6Z20jRNPh9wXEyLuJimXaRQtL8sO6zWVKHA1Shf3DnbFtmC55mW"
    "rGszDqv9vHTqhh5+B2pZM6wrB6LEkjAz6IJR5y20uASMXuHC8Ua71p95vHErhqQbeTTAI4wVE9O9+Wzyfubxsb23q7xaMSPdWyBN"
    "oe5XUTivpqhqpkSezy88rJ7rFosy5OEEIr2GZe2Nh0l+pyeUXUZ1sCItQ+l/yXML1KP7RFfegQucQS4pzVdy1pErEmOupwdOUT5m"
    "tCmUbNVFPTFl2+A8rh+Jw8pIHMKIQ5KMgyXbiKA1h9X+WiibnwJ9rfv9e/S+B+9vsoZjx/pvdBzSnPFExSdH6biUpwdOoo+Q8RGI"
    "j+B5ZS0ZnyaR+Nx7OPbMwm1w7ZPxMeiBw+qbo3W8g8fcKr9s2xrF24HnLBNWUAfeRbW7Gl60VL72e4onrqAR426lut7WyFZ+ShQO"
    "eAU/xwyNvQ0tvJyfDVlH/g7bPswd3LbB95Lhi+dpHKca+NuGnHVOjt7bFrTjsFr31qER4lbcO98gV+qUX9VHxun0CdoV8VMsVvyv"
    "fvR+wGG1/lXtL7IPYt8e3QexV8t8MuU6a99hda40lLcad7jGcEwJwoPRYEVaaWCefM4krzGPzEXq/P6cQC3K8qpx2Iu+4xO57+t1"
    "3Hl4/3eoHIG98plie9gGO6mQ42BOxKxloREwQ91v1/dTeyyleQFjqAg2LrXjBT+NHEeqZbG5Cv3+tynbFsck1BW+AgswB5OmvPlG"
    "obh4aCmyXXPenDjs7D30QMz5y9a893ALjTCWx+xRfFHZnWB3xcbNMWv/c4edNfItMWvk85G+8eaYNfLPh5218PKYtfBvh2PXvJas"
    "NUR/HlZz0UJ7HoWzfyHDTDD4e2qO3jqixtKwbQlDP4XNNXjWe05kov+R52OwohhnXIc8+VlwuyrNPivUOiNLXI8Z1HCMQ1mYQXF9"
    "SkJr4vaUdkTtiRROmEeiTCwUt4sHxDOzvBfkXCPVVwWueB+31hH1fWBnfZeV3Jr8v/kT/InpSUL43rdai9PiF8OHNU9cGs1Mvlrm"
    "EVY/fD4I6UkW6iyGc06g6RGV7+OI4/uLUH3I98J9ZoPT3eqIc+7CmQ8jnf5UQ610wtl/UEBwTjn5dMkRdz7+EclHHt04vZ2P8Hk0"
    "npPwikOExRKxVqdWzYvT+FmZmC6WinVsjzmTL9fnrDRTfV69hulxRK3XVPx/FOpMCI9mqUL3c0auEU/8HLNQPp1iTajrfPKnlwY2"
    "Yt5TGjgmBqL9hPLmE9vYlOqJngEZdEQ9Aw7LrwUmydMpGWIIyr81nzpDmYYDifDDpevUxaIjzv7i0pg6OuqI2ovnfneM4BVeHWor"
    "5CkXflKWdrFzIiG6PuZcXdR+sbT36fFzwhF1lh55wLvckBuFmvXyV4swtwwsxGqdZ6/zsd7mUWpPtL5602B/ty77eaz3FsqeZRLM"
    "PB/lmUqCdbtpYk7zKs9fre0FW3MKzTi58wE38F9Dlt3tXva3l93Qdu/W8VneQZj5TBCNzDRv5TQsIec8HP9zzsAUiyX6rJSqpbOP"
    "qLlBHRGyl1BdjGDo/UVjqVV9sCeyQz73iHPGbE5Mv7HoiNNvLNBlour/siNqz79y/UlD3h0Rqsz5arrdyKDIGRv+d1vkXvY/lNF8"
    "HQfFHUfUfDl6qmMq7pol1MkOQVPFHDknSpRnAIk2HFHnk7mPioevrTDxt06KV6Gm2nloyQlUtGoejRMc95+Emn2ckX1OrjEHdunc"
    "R6H8qrGdVbxmLuy6wF+Sp3jtDXwOgsPwFq1bxM9ytXkhzFXZn69wwyIKD10vei5lv0tgX4XtjaLbF8D8m7xflpWP2J+gNZixVeMn"
    "pPZlHA7uXxvmTmxOyE2oJvMW7mFORIq7ws9nxKPJJ1hPB70ZCTfJ3SaMdhnlwpRPFzOwtlM7UPztEbWGRnux5d5QQsldS6lDAlwl"
    "3EfKZ4qTBwml9pecxoQs0Rd1L0OIhMbC6e92HVHzb1XeF3Sd/12oGblys/uibv6IcfP6Rd38KdRZIFXe+4+o5xzKzW/aDX/1P0Gc"
    "EAL1i38JIMEoNwxxAnTg3RXzc15Rm7ebWZYa6y3K8Fwh19wh+betHOMxHzJ5lY3VTCDVCMizl6V2ddcZVUEHnHaDFnW9axbjbjfO"
    "edPyI+rZaR2rqPsijOhc2rLnwPpvLsb7G6iwYCGFB68XdiFqT3e0Q4vPkda1GvNgLX8/UmAsdO79pevei//h3k7b/PaIM3ZviGmz"
    "P0Ta7JqYfvSXiP3aGPsmBx37dTH2/4m4X6+fv6vnHX8dUWsQNQcoEmsw29hAReZ6KkLeF3nWuvbIk45WnC9YMkz7qEpnOHuJkWkm"
    "YTSoIWx9jpfvX+Oo2k/iJ248h+qM3iYcGIK+IUFss4O/JYtCfxqNMf3UJgc1+3yWNQtto7ZRBeuBFFJzbZ7vC9EoyUlP5lEnPXfF"
    "pPOdyHOCO/VzZnWuruFRdXbXfWLnXeGc2BkZc2KnD2Z3RfXvouIGd8acbf4hUkZ3x5RRq6OO/T0x92xzVO3Vu+/5nnCfEkoXWfJU"
    "i13h7sX178Hd75bnw9QY3Pmocw4rGtazlhNWCWq/DsFIMxw/XS/i57l/8OOM9T2PqvF5HN2LPqWxodZot/MJJVFPrJVjkhN+v4uE"
    "v/N/idOgi/h5/n/xM/Qifl74Bz/qGRDGB/hp4WU//4If/lpJutgdSVG6wacQG/GIYMqTb2a62BfVmt2llvc/pNZKF/+Oaq3eUove"
    "xyO1nnTxYVTrGSC1Hj6VxFpvujgc1XqHSC1mFz6p9aWLT6Na31ip9fEZJdbGpYszUW3cRKmNo6R4qY1PF2ej2vipUhuPPl9qE9LF"
    "D1FtwtVSixEhUWoT08VvUW3iDKlNpKQkqU1KFxdERJt0udQmUVKy1CbDb1SbXCq1yZSUIrUp6WJB3Yg2ZZjUplBSqtSmpouFUW3q"
    "LKlNdfn9weW3qJLfH11+r3P8RmK1J5KisJ3FZRvRvBWjMV2ad2I0lkvzUYzG49IcidF4XZryGE2KS/NZjMbn0nwVo4lzac7FaOJd"
    "mh9jNAkuzX9iNIkuzZ8xGne+eV2lWUCsTXbluS+qTR1P2m+kvDpEtSn9SKc6ou3o0l5ZSVsg3DFKcmm6ufyVOv4idTPkqpuFpP1G"
    "tENc2umVtCNc2sFU8b7FrvteU+m+17n8jqjkd47L75xKfn9y+e1ZKVY/u7STK2njorU+6c1K2niX9stK2myXtm8lbWuXdlol7WUu"
    "bf9K2i4u7VWVtCGXdmDlMnJpyyppF7m0wyrl82KXdlYl7V5XLa/PfUAk1P0xGtOleTdGY7k0H8doPC7N0RiN16X5PEbjc2m+jtHE"
    "uTTfxmji3fUmRpPg0vweo3H33XHCrUl215UYTapLU7tC/awfUyJ1KtTPWG0Dl7ZXJW1Dl3ZKJW1bl7ZPJW07l/aKStqSCm05VjvS"
    "pb2mkvZaEVvH6seMbzNEbB2L1c50aYsqaWe5tNdV0q5y1d4RlWK12qWdU0n7qqvEG8fU7Q+iY7kcrRvH+Pskxp+7Fp+M0bjr6nlX"
    "iKWVQvw5xp+7VgaFW+NuS01iNO46PiVG425LU2M07jr+Yl23xt2aX4rRuFvZhbqx5dY4dk5TN7bcYrWvuVIclLsL6o2JdPF2jMZ0"
    "ad6L0VguzYEYjcelORaj8bo0p2I0PpfmmxhNnEvzXYwm3qX5JUaT4NL8EaNJdGn+ds2fOYdi82F2tN4bRZW0jaK5a/SqpG3s0k6p"
    "pF3i0g6rpF3q0s6qpL3VpR1eSbvCpZ1dSbvepb22gtb9TudlB5yzGw2EOrtxb8w7k+8erXy2jNc1Hx5V71vWJrTZQGu9xrqc0kR0"
    "b5r36OPleozPEWySa8R69KJcZybqtc7Bo+qd7yyEkyGOCr9Rlt1U2MZUepiyEF6GOZb8VdiutTVVPEhZJuw8q8nfiO0Ge6eaD1GW"
    "B3a+P4U/l+1mxE31bKEsH+ziZ5G/D9utT5jq+xf5i+rf+SL1p3ijv4i3+pvx3v6e+Lj+vviEqfEPyPWq2vs+7qQ5Oxu5FX1ueuqo"
    "2kMvtZvJMwDj6DFp5l2WtsI5b5EqnLz96qh6zj6OHkK+PhaTr+cOVNyPUPl67qh6h24cPYhSa6fPmdSRz8HDgeGUDU1T4T7PETDU"
    "eQ7+29o5wWGWBjKNbFd5/aTj4ne98eTRe8+/HVVns8dhvRm9Z5a6Z3YRZVsV75n5P9wz1+KdrCvkiV6KpMs65qTroYuka8RF0pX1"
    "P6bL2at13s918te5X2Lkfg9f5H7FF7lf/f8qH/3HovmYWyEfqx9z8nHLRfKx5CL52OC/zkdnv6Z/5H2mbTH7OFnHnGcWT8TsKTWO"
    "2D8ZY988Yr81xj47Yr89xr5dxP75GPuOEfsXYuy7ROx3xdh3i9i/GGPfO2L/Uoz95RH7l2PsnbMUQ+xXYuwLI+53X3RvMWTvjMm3"
    "ocecvbjHY9yPiNg/HfsMKGL/TIz9uIj9szH2kyL2z8XYX3HMic+OmPj4I+X7VMyZ9auPqTMb6hk19w7FSEkVeJhDRYg7vwH8DPnt"
    "EpRnCcq6BOVXgrpQgnIpQRmUIF9LkOeqLqnnNfOOOe8sPx5jv/iY8074EzH2yyP2T8bYrzzmPPd5KsZ+TcT91hj7hYcd99ti7O+M"
    "xOfpGPuNkXC2x9g/GLnvjhj7RyPhPBNj/1TE/c4Y+x0R98/G2D8fsX8uxv7lSHyej7F/LWL/Qoz9/oj9rhj79yP2seVyIGL/Uoz9"
    "sYj9yzH2n0XsX4mx/yJiv5vUXrSqZd/ovtFvtwnxtzn8ItdTl59I8VMJgyVmdWYO72f763kGUWHXPVQ4eA+1yYmHeS8VDtlLbQrl"
    "cxz4jj43HRppe2/+Q9t7PaauR9vGG/+w3/9azHcHnOcMgwOvynHYo1P6wzH9/QmkJJTzFk23V6m3YzKrkLwOrEBMk4x6RiFSeaV8"
    "BtamK6f8kBAi+KW/SqrlfAvit2NqzhKylb+A9sfvzXj1+Y+/jqn3UMuyZ4kCj3of2JTnS9W95XtXBuYEAX5WXWZfJ0z55nZVzGgK"
    "qSzvCpHvCbXl8G8xEMO2yhefDz5kWX+nWlnW9ZjjfGryKYMQnz/Te/KJ5ersgJ9C+coPz0La2dXUNWIr5CyMUzkNY1OiaG0KTwdT"
    "ppRP/532/8zPxp29aX+5ehfFOVfIO/izOXcEn+DWfn70f89lEK/jUK2c5DfiQmOiafVjrduGQuNic7qH6RM6t62itvw08Sq5Z93D"
    "ihP8ZNpUp++7Z5Cymcw25qI2RQW14JdtStXTypwaqpzeLbOvxaoiNdIn1i9X80jn3Jzz5m4xys59bjFYrs+7BaJxRtr+7kg1KJRZ"
    "Meeu1uc7fVq30pBnJ/8OfqXmF+qdmVbl7vduR2B9W2S+5vq+TLSvef0f+pQ3LtoXl4g3Y8b76LOiPRd9VlRo79XvSKs8aV+uv9ET"
    "qE8vU2Fr3lfuKFPnN/id+sLWe6M2frYJ22sNdVok8n2KY+qMjPuZxTr97Kcwc4985mTDrgY5dnu1XbqYW+GZkDrLo1rwpTF5ViT2"
    "UJGxN/KsjaigXJ2Hc/dLjS7eL2XU84Qo1HU/hQbvx0xsjZEjn1knw+5tCg15W9oVym8XVO6nos/Z9uv3oNT8rU+5Opfrt3MQuj+Q"
    "42lK/uwcD/8SYRZssmgQWtr+yNsifC8+T6He49xPulab23L4xIRthPJZ/zo/0xZl2TcIj0jzRMNRflU4yi+Hsy1ThbrXFerkSqFe"
    "PLS9rtAmR0KLhv3PsYrWqyHlTt68rc+oqnpVVK6eY6l6FWq9n1R9CrV+m/6pHo0sr1yPNuh6FMpEvAKjZD2qTo7d29ru/6YeFYv9"
    "VGy8rb8LwnEfW+6cU1ZnVwJmljEGpt2iq4dTLIzoc2GiyuswvsvUcvUtxgz0MLlmMOYE/SiKmbVXODmfLfh0WR15HjfNDMtfbeP3"
    "7fshBnVEa2osMsx7rbBdV7pwh3tI6HBt/tWdJNfaoGL4aWYtp2zEUhEgtYbnPJ9ZTvIbn+7vGFRBWZUFmvIpbZu/EpUkMtPb5QTQ"
    "7wq0qiZ8ZhnthM+zB8mSZw9vlKcHM7z3WtMDtxoTpd4jx6s8km9/fKb7UVE/7VnYr+b1P8amZ8k5w815uqhcnWnKomqIC7fsDLHd"
    "zDDutUqzs8k2MsQQozS7JdlmhvlvI110Ir7KRv6EjSpiuY/mO9dXmDxCOVcpVnWx+UbkSV4rys7sbMXRooIM63GzNLsF5Zm5nmro"
    "5W+TfcV0e7n+MkcS7G7mN+utelZH9A6rRZ48cR4526PHVnVOpS61tdOlmb9qNA51IEPcL/gMmnC+paG/bJQheD1pybJxf2/rrnLn"
    "PPQR+QbtvXzGDG0jQeaNQRvL1bcos+CrzObS5Hd3Su2bMO4kmP4qHcw+1MHoRdWMv/8uzQtQXE6CUWjGU7lpWrmmRf50/oqOdo/S"
    "iaeOSHFpdgMKCpETbNaRz+8EsiiIchwy8yjleuOdMwzesry1Yv0YPulQRIXwWe7xGB08FpVceyA2lOeT46PXjeNPxBmC34Wqp+te"
    "S9k+uB0NiHwTYWe5OhfIfZtHvke9V55uDQcuM/iU3jh6lzLVW0rpCfyLD2Y77ust+a7gr6mG0yZfcsaxMfVpJzWS9Xsq/MovtSD9"
    "fK6CD/AsgCLPS2pRjkqHKRfy3Sfb9h5dps78IHL+yj5C6bItTdenew9Sif8oFaV/SEVVDlFx1Y+ouNonVFL948gZdw7+YLk6z4F5"
    "ZlrpoNox3yg6Xq76kbDtkf1IqjwnGUenYP8Nj9O7P6TCPYcotPcjCmffgn6Yv2khxDs8Z93Lu9zL5Q5dWP6KXVI8nwNMlmeh7uYd"
    "Tm+pvZklSvwNIb/wY2/ka4uv0WZ9pfYmPqvlKbXPw19CHJ/545rP5/rktwWy7xB5ZjiwTPD3L+ohRUmJvjt8O2Z5b+czSHZD2JRl"
    "rxDNU/i8WSPi7xTdKrjO8Fn23ER+T+datIMmdBUlm8EEEJec4qsVLIXJSDZ9tdznna5zzjthzEZsPfxdH+5RlG2GJxDR91V6fSXP"
    "RVl8NtOiIa99TLlWZ8gD1MHibwPJHID2Rv0uXUv3dzQ8m2XvOVjORApwXZP0tfqiRuS0FYn+aD2xqUN7Xt3B7PQ3l0gdlF5js7GZ"
    "nBLrxqNzoHFKcopy1zhFjTPtSH3X2IcawGMGyk227UTiry7xb11UpX2k3vU/KPubqoSlDFzxtxG+EPNuFFcvFVddATllqZh0WNBh"
    "4axHah1XfXvIj37E5vOtRmTPietb4Lj6RmapvY77bsj1LK1A/k3E3xH05dcTN/G7InKtwD0o2lmTQP7NEe3N/F6HwasF7k/NzGBG"
    "IH9xRLsY2jbabwv2mxjIXwttnNSuJe7JTeEqB9FN5nu6/ItrxEaZ9DwOspWhvuii9I5LHvkLXKWVLUw5pqu31Fsfd74Dx7/oHQ4k"
    "oz8N5yUZgYJwIAE9S1j+YngKJWuT+jaJ+t6PwGrROdecf1ytGTLoQYtzQxgZxhSTTZmmylflrs9x9W2EsPw143EIOUNsM0sDl8t+"
    "nL9VFpa/d1yWfZvIsVLk96/k2vS4Gn9DAw/qdwMKy9DDotDZT010WMFagwcedr1d4aXBZQk0AnYsBxcephcDhbPgx+cTuT74MShv"
    "TyA0DOFlLzR8QpoCC4xlJE32DMMnTdyfz9R1Q31TYsJxZx6USoX5cVi7e6mwwEOF3XxUFqpOdk70Xf3o+ftj+h1T9W3HK46T/Cav"
    "/9M2cRjbemXJN4Jk3y50346+vKywOmWn53q70jFhGer7anfKc8ilgZoYR/n7lm1j5oFj9JwvbN+l3Y3GHC3DW4WUifs19W21u4TT"
    "cwxEq/aTMul5oX5PgmNVZleT7UCedfbo88zecPYGMdGX5MnyDqOy4euEt3ua16v783nH+ffAUUJ55dRGzvK3DjwmS8r55gi//xTK"
    "OyZTo77iciIydw56WMM2WcYw5OtxKhu8ThiD0gyvrkPLj6v3ujBmXyi3rAudsZpp3zYaNup1ftAQreWXEg1R0H5QAt1ump7t6RgN"
    "LfYF26rSXVuYQuxODBZdRVtRP8ujZrTtrDSPU4ZrjztleCJm7/DO42ruzmMEz184jfz2p3LHfzlNapbthLXpuLO+LI/Zg3nguDoD"
    "XYiOh7/5aMkvG/IHCAozy2kbv71qud0/clH37BZremubOIa/fG7e2bd/6rj6fk+0ruiRTDirznrOt8rUyGawfcBZieZ4Kea6TVzs"
    "CUmT39/z6PPmO46rdzacdcQxrCNOYB1fTkXWcYq+R7b7uPMO16eVvh36+nF1jjhkf4p7/JtUz5aCOXnU//6I/88qfaPBr789GrL5"
    "lNUTglz+3ov4+7yCP0Gf6LiH7M9xX/7F7qA3g/rr9YH6np18z0nM8jrhHY2Ed7JSeJ9FwjuJ8JKECm9q5fCMWd7lwhuZ93x5vOL3"
    "u9Q+0dnj6htR7jY/J/KVuVGuEuHnUXxy60lhUUqk7/rluPqWPH+fzXK+A2SlWRnE5T9EjiSYR3Ztk9kI9j0ssvgLdDwv8Kf1QNT4"
    "ikctf1YPg9emHeSOoL9ND1RNvuJSyzJTaWuDraJsUHWqn5dmZtHSmHXeaNc6L58yLJ826bWYxd+vy8NI43wr0HuC5G/eZC7wp7VF"
    "3++nHvytBrOufHslR34poJ+Rhd6rzO6AeZg/PXNJu4KuRg8rzkz3qO8Lhoi/4JAzsZb8uqDlSfId8ngEfyUwJGd7g+TX2fhvgqe5"
    "h3/xpAnVERmeBvJLf8Pk2/4W7NJFurcqf+sVupARq/NAVwVSQDevgu5XSvemQ/6IvvbxCrqvoPNDnobuazNWdxS6NMiD0I2r4O8d"
    "6GzIt6B7qoK/V6BLhdwFXaMKadgGXQrkE9BtreDvAeiSITfx/Sr4WwtdEuRq6LZViMsy6HgWuxi6OyvoroMuAXIGdH9WuN806Pjt"
    "9snQNaxwv5HQxUEWQXeLS4defYB/ZrB/hqcs1rabf1Kwa4bnKzPGtoN/aLB9hudRI8a2pb9HsHmGZ2qsbX3/JcHMDE9prG0Nf6Ng"
    "tQzPPbHhJvurBRMzPJtibQ2/t5mXfzHaPW8/KKLvKVzrmo/ztx+4HMN2A9nG0IJFV9jwyZIO2maAtNnlcjNY2jztshkqbR5x2YyU"
    "NptdNgOlzXpXyCOkzW0uN2OkzdKIGx5dSwPF0naOy91YaRN2ehGknL9+MAy2wUlh+2mhvhEY4utRjq9cq4h7KF4n4T78dzR/ie/y"
    "aKij2X2P6PV4vr4sej2Ory+JXpfwdctoeobwdaOofhBf1w3bG0jFp5Cvq0XdD+frlHGe5iidItkPhO3mOu5F0PHaGS3wz4pf9XzQ"
    "9VXPPFz7IiNn7Pc904yKPt9xnfQP4Nr/Dz7VlzxvFJEveWJmUY3eqjv2pgtjf7hlxpu3PTP49Uf2Prd87lvj3il5v94f737/7Wfe"
    "n4e+Mu7P6+dUp1UvtKR357eib/r19v+xrbDGk8a84G2pQ3IeHJrWpmhl8zavfXxF7siJz+Z+uMXsWn340vnVUFsT9eGSnyH4jWl0"
    "ufQxeAvsIv69IMxdiH/Pin9ji38/TP1mBK/H+MvSPDdvRep5QLreNiD5DRaSa7P3wJvgFfAsz0dI/QYLh7keLCP+rS8VLq+7xhLJ"
    "3zzg31XpocPnZ0PNSH0rsSZF94RuPOHMx+/EODMCufiQyMTfCTJn+Vfqo99PWBnjthiutvyj2w0xbovg6sFKbv/pvVnHfuMJZ/9i"
    "q7i4/bPSPkGOzxY9APvpxOuoOvKdsXi5HujH0vD/6Lf4K0Wldn95nWv0RBv8iedGhnbjyfVUR38z28rwovfO2yUKvTzH7897RFym"
    "/A0G6AfK0yoezBl1WPAXIP+MDO9IM8PH3z0ewfsKcRzCuGVJkXFePp1MFPWD8X4z6Es2MqxBMqQGJDCGXsohYUZRRb6FFy93qXqy"
    "jA8XrabsKvARn4HZB/tYhTTXJbVWv1RKS35P1cKqnL/bkYgVpyVGtxCjC43bxMDRhWLWNGdu9+wJ9Q2MLCpBfj8q94Un8erVfkqu"
    "IErtbkLt6baVuu36PEky8XdhfLQb/s9XmENdpVviOJGqTRlCROzsiJ0nYpcUsavYitVXXrKoO+rKF7Qb9p353CDWVDtZxpXal0Ny"
    "uV7GMr7U7sPSCGcfpdUG7031lvpcUZPfDyT1vupmmbYwfa/LWz7jMJ2nE6V5x6lpelYiv+neV4ZWandkCRfdWaJ8uvLdvaV2Pl/7"
    "fNtm+pbKd3Vz4xuifneR7yUqn71YJpWVvEWiadjewXdO4lm4kF9QfUbuqGWZ/L72/YL3Gf7Cesy3J2j4/KX2EeKzn6XZa0Qi/ExE"
    "fVXv4E3E3C6Xv48FE/r99OSkYPWMpMcEz4STqLJL1LRvchP4+hCptxgruvDosBonJSflJiRol0FPMmI0xUiCvXrWUIx48zdueB9p"
    "m64He2QflSC/HROn94+4dZ6R/QrqHp0W82ftEa8Iwv9nhbMP+/UJ9Vs1gYF95RcIWlI9T1/cuZZcTed6RlPmwM6olxn0geD9NvSI"
    "A9uJ0P9p7l3g2yquhPGZe68kyw9Zlh3bcV7yI8ShduwEqFPsQPyQQZH8wJYDsUONYsv2TWRJSPILtt1ATeNQAoEmEELohpJA2tI2"
    "LeHRNtC0QDftpt/HUtqmW9o6IS2hTUtC2V22S8t3zszcqyvZTth+3//3+zvRPM6ceZ05c+acmbn3kibJZNzNUdj6J818O+1KoC07"
    "lf2ds90Lc6kGyvdC+mJRfhUrvwLKf81QfhloxMnly1r59mVEEmcepaB7ZxAemqXGX/G7DArr54fQz5qUOdJGklYviYqQeLu1Hl5L"
    "Vpschj1EUaNx11Aql/Ft4SKP/qQWEftSMFbT4vnBtd+lxY14orZKspts4n1klIBZyPYYEu89v0XR3nv+Kn8DenGLBdyVLWloteD3"
    "wjItOZYs0NCyiMVcAlLGYUJcC7XELJOj5heBy/mz0/ncHivaTgsZz+CbVuZP828uaecYH7evJL7qt6Dt74rnV/8X96vP0LWmTHam"
    "kc+eIwcuXftbujaA+1Qh+2/wlIlm0dVMOmJM41f86ga+O90nbsCFqo/SRlMms3HMbKfHxN5g3xjgZ0H8vep2xs8K24/Hdesy5pvZ"
    "OsnO3GhvFSkll/P9NxOpmObvWUv0o5z4nLP3o1rJpB+11etFq291fos2iv0AYxuRivmijYtEG0sSbbwMGLpYs6dXTye/S+Uttj7K"
    "bNyvgbTLcdzbZ477f8ip4+6ob7Hi6D9C+B5mYuwRm4+8Zbdx7Av52C/cTosYJ+LYXz/NdZsEzZbNTjMY52rfalKo0Sj3YhTr1ihW"
    "/W0YZ1vKmOJp1jxBr4WCXsUJei0FBcip2fR/+TftHSG4H/k26Wg4S7S9Q+0cHvvWNf0/uZ90C5QDZXW+Le4nnSUdXWeT7idp74b7"
    "k3jmuwQo1LES8Fa9zfbQ8Eb0zGeWzya/O1S/h/F20n2LjdPJ9y3ennHf4uwl71vcMj3znPxp/b7F2/p9i3z9vsXZj3Tfon86+b7F"
    "22SDdJbYhOQE/XWa76kXOz9ejXS+nkjyT8lWkOaZLIxPnT5jX2U3oYXxYfkFfCehphfGpmfXI4tT7ounCd4Ym+b6cxGpAwqUS/w9"
    "DaWOF6D9l7NbVvg+j6C0ipTmvQiwLRK+g6lIKQQb52MgqdHWiUhXgiwMVYclH6SsYeWgFVQ6j5fiY/vEQekqUprPywgQ3Pm1QWvm"
    "AXcVWeJSzyDYuZbrJSw1rpfKyjQXKQfl5NoQXmYqUlplVkd1hQQyUynNgdKrb5XKKN4ZspKFignmCJ4XZNIi5QmtDIJlVLMynLS8"
    "KCtpb6lT21uyq/ppSOopP991w28VI20/RbQ/nEdMJ2dfw+TPWSNv7prW3stbxL6DxPbZlUj1/wbNDzkjnUlWSvZMc3sI36n9Kj6N"
    "QbuifyCOUseVjnkO82qYNY6G0pIXSUuaZEbexf35FrNkarFKcguRlPKs0oakVKVF4am+2DlGmZUSvmFehjpxtqI2ViS/y+iyiq3x"
    "EbyJ5xzGu2ICrwTGKrLhVzR6R46UlVZuhp8CPwgXWTcwTXy7/i2qdUgP5VHaMUnbd9DWe6hX+14HJU9Oa++Ne1vy3fF78gmwjx3F"
    "DofjCofiu+scEdLD5GguHXiBLLTsJi0Ws7LJUk7BlxZaFmOcCjjeKJBMYJn03PV7Ur7ImL/0CshtBiyzrGwyQ26zLC2UILckU5ZL"
    "ziQ9W39PNk7+gfjAzyFc9rBvddEd9HLC91Nx3I5Mc1vRt/aP5BP4vq+1vB42R4pLc14gDmmhDHXJVHI4FsqLWQh0JAVrcoJW2gM5"
    "MXcO231FGh2d1r6Hxb4PZN9o/wPpcZwT7+XkEuKlaX5vMmL/V/5+rvpzxFGCI++QW0yS7JiHo47jaZfKM7JMMCImGBFTkZmPyHrB"
    "oQ7sk/woLZik83aAnq290+bH0/wcDtcjXPdikkPOVRaRq9ZmkVL7i/jVFxlLx1m6xJRGckxciiIcOQv1L1wpk3G0d85R8tNpbl9F"
    "7D9DTZ/4is/DKvU6tcuO3Gw5S4b2srPpIsLbWw39QhmGf1bR5uxJmrWDZuhlvjHN7y9E7L9gZTrorU4FNJFMmZf+y49Quk2UnTdJ"
    "HTuoXX/f25lp/nwAzruf4yk+9a2CMp0nwVrHt7mhlYttQG0MVq90fKehxN5kHLKjBMA5nEWhXgr1gkbB63Xo82KhqLdkkjp3wPqf"
    "pq170/y7ur7In4C/rtXfxeIoceQ6lCLTaukq+3xIPa9zXWkxcDfoIC0SVRZKu9Fnc6EdeQ1KKV9oxHasRB5daAZ8M+ArgK9QeZMM"
    "swL41JgPW5DDbmdgu/4yzb814bvlHWjXxxPtcjjkIqVavgqktu+W1FYlWrMWS4W85YVGLD5jFpoAz5TcCg0f69O+m8D27U9p9Lkw"
    "K306lNnpkzYHfS7MQZ+0S9DnAmtBjn7+4ziVrF+eJzZ2DxfbXHiKv7+Qza1iNregrbkmmF3tmXx2pRFFm2GjpDzHUc3mloCKt/6m"
    "ofbJMRJll/5/ULb2lbAVp/h+XMR+Cm9zkI7HPiSoGzs6YfUBqexY5ihcTVeSImtMWnXHQrLqVpAVfijbSk0tGTStJZNaWrKoUl5V"
    "ulJAJYBmADSTKpBiLi9x+HGFxjSHCXggDTAsgKEAhhkw5PIczBuxT7MbNTAGM8rwfUViLT9MMzOWZCwiORlZGeVp8DPDT4GflJVR"
    "lMnn31GyTHy0FfV+tB3qcR6aHqW3TNJP7qAbt9LubfQmJnc5v609xb/L7bvlr8BvLlirrk3oRDmoEyFvOJQWWQI9ZDnTjkpz9Tc1"
    "Q59kBbWbVQyu8boMnNqioI7SLmfKSIEiU0yC/ivYk1JaWv8CKZI3SIiBOxml9VyLYesHtARbk6Ofw7ZAG/ELlMnfpXJcqGDf4Ssv"
    "xu+VJX1bqtBRXJ5fRJYkQ8V3qG6WZ36HahXTVJJP3A4m36wUz0Ph7nI1rCRF8l0kRy6SJ5n7GfatP1BTyePy28+M9fz3D6uiC/8l"
    "+ZtRXNiDasZsuSKSOGfu+v9l/x6g2LP7mbuT/j390+zPT57id6lvtZ/Gp2qhFYtQjhBsxVK8OVhdT4rlyNpfU8t88VWZtJy0IroX"
    "+rcWv0UIMcP+g8z2H+607NJs0GxtnaN3UtQhMhhvy2TzKb5fXkR6JN9jfwP9az9x3OBoAP2rDLXLIss1jNdB67T4DuF3H9eyd5eX"
    "zn8BNC6rmWteVpPwFeHLCy2L0GfSMs2aael58m9kwxMfkvKI70leCpboGCqdgvlghTzWNLPwTcJXhC8LX1poXYQ+09csaaLMg1Bm"
    "s7FMJrvTIEcaNQvfJHxF+PLCtEXos9ZZwCrogZ5vOAAlFfse4yWh/VdaommckpnrjpKJz10JVgUoQZHYKkIlmJH7oYTHPyQ+8Nk3"
    "gpErgcb4ftblsHLh3nMZQGVpB71qK70KVMpe+OGBnn6/4Y5TyfcbCO2RJNojU9qjyDTxznT8BjC7w1BNqG8lBa0EddjXKD77ins2"
    "yE87oKyljJ/eZHJ7dn4qkoB/qhtIcSZylnUB5E9juxim/5AtsuWA5VnLPyMHyUwvxPtVsuAhvCuQJfbM9kJdEWzPYYVqa2gR/Qvo"
    "vqWlIBsVkI0g6WQT0soOerbvGwpFrRXlYyaT6JrWKjg7MydTlANa02PMDilmdkiInRYUyfsZbCV79jLEvsVUpOQxy7Oe2YIhPIlL"
    "K1J2ySkwa5HysiRgFGGgvaWXgAVSYuH3c5bJFhP9wag5h5pQe8ssIbezt4ceYxRAGcT7r+r2ACVfOiWeV1lr7P9/SQ4J+6/3up73"
    "WuvpEoJPNqKVyWug7P2k+Ddf1MG/l8d1i8MpuoVCbbpd8OyphJ76e7QMqK/BSoH4V7yI6wxxzEtYhTKjdLGM2jm+kbAUbxibsk2z"
    "WQvae0tT9VSz0L2PneJyDL/o8QfcqaI44nxcTXzdY72tl7OlLAXKZ2/pLjJdy8p36eXbRfn5kzRvB+jHmp31o1OanZVGuZ1lpTPt"
    "rCphZ2n6Geg/csLOSqOYO4fJXyzztVP8jG8T7nwCRy8kVbiGs7ISJdTplprKnhtPp8bvSP9bylhYqU3nhelT2jNfEfs7YixAksh8"
    "3PGNdUsopztle0qz2QcaXTQ7rXCS5u+gefr8P6vxW3UG9GGh0H/zyJV2/ELAXewLAdtl38pMXZIBJ5ZwTmSyCvJhXmOf3knpUybV"
    "9EtK/v0Uf+bfd4uDor7D7E0L2JsW7FOE8fJiw3f9cLW8kxSlpYmQ+H5fGq4juHYUgZVYmod6EFjGJoWNVrkCawpqgYQyLXWcZlqW"
    "WJaQHEuWpSSNz5BxfmJNrhbzo9YwB8lp/v0H39psoMlyoEOtrqMV0T/rc7GCzUVHykzEN/T3QR0/hrWypz6bnWYa5yWWynloiai7"
    "jCTe1Zt+WvsOnh3qngfhfqmIrpUi1f9JJZr4BlwJ7YcSf4J1FNspYufoY5pzWnwLrToHysAveg9Au58EXmxg5eRKmTTi/B1Ypz2A"
    "gVg5et8L9L7nsr4vJLj7mC1fvM92aM8gtOdt1udcWp6ZRYAX2V52ct9zRd/Zu8nlHbRskpY8Sp1625162/NE24eg/jOwujQa2v4n"
    "1vY8iliJfl+m550n8m6GvCGlSIoa8v6F5Z1HESuRt0LPmy/yBiHvQcjbbMhrkzBvPkUs/n07pNmq04nns3HWNBm4Za0Mcgzmi0Pm"
    "th+u8hWMaj3tDmqbIbOxLfkGma217+rT/E6dr7oA2pcL/sKE/KIoc4qksKTLKsBCTM3epqRBjGsReUHy+efTT9Bl+PTBJl6KJKwJ"
    "zC/JmVLPpvm0PN+Y6sgtvRLWXxNINZPCtCZJQdthPt3YV0h94Oewu+o2sceVL2wirNur1/1dyXdDkVZ3R1LpuKfGKMT30FgrOopo"
    "eY4Rz9BGoF8R3XjDAuoDn9edK+pewOYTl0XrT6fuhS2gPY6F1KbTlpKbBW0j9r/hzgzxrVzIpJzG4eUZCW4uohuSvhucKeRqziTN"
    "3kGz9D4HTvN7IBH7h3gqSrpuKIQy8Q3+vhug9FxcT3Ftk9gOqiyxmuTyXEz9aDUL+QF14xzaAXNIq3v4ND93jNiJxOtewOq2Gep2"
    "/J21aut38SRdsgP0QKtYv0fEGG/CG4l0u+QoQXmBI8r1tU3KMurIh5BZ02G4DAHZb7rVvhRluQV1YyFTQF4vnlVeXybmxjLC7+9g"
    "3Z8+ze9ao+5gYZreLdDyXHkR9PKqVQ6CM1C3oGVmWUMtsHrB+gm1UNzRTobMvtOG/FQq+r98ki7bQZfq+stnhQzANqSxNjgkoTUp"
    "sqbFKI55XHfF1Rv0JIMesyFFj8kT9RRN0kKcTZrOsfM0t+02ESfIgWWJ/SrpKnseoz7XQBL6x79JCf3DScuzEAf3sIqY5p5IwRIT"
    "us3e03x/eBMphnrm85J1PWnxDD3pWoOWU0wxl/Z8HSVfPM3fnVNErtMlowrlzZR+fF+O0q3UShLnTU+eTn1Ok4/7V05r+hfyXDBF"
    "RzauUbPVJG5GAS/h/XhNTn7zNLepeZmPCbtjobKYJNsdgnv1PXKowazp97cI/b5QlD+fEL3N30lq8yvy/02btbn3fSFreJnXKNrc"
    "W6zPvfKLzL2rU+Ye1Dtj1gm+F7pKlvh6zb9AvZ/Q661XHA1z1btQySaOZRCysNBqCKWltMXK2wL2pRXC5pYMydKSKaXpbbKWpPM2"
    "7SXL0nmbVoo2rTLQ4uentW8KYJsaZtBioXIVmYsWeKp1MRpo+prToCtOn07o6A6J6+hL/x/p6FodZw115MxRh/6c199VByHnT3P7"
    "y7e2BOZ7IfhLE/rFDJvmxwlNA/AxT46BJu+f5mfavrWlUNbi5LKgTe/p67gTV/mGUlqewTWYjxusrVKK+bX3haUb9ApNJyJvajpR"
    "mdCJls7QibYlSgQsxEzofGl6/svmzH9b4pwNsBAzsUefegdkKbXp64H9Te35U7vEz9eWUr4OOeSETSvJs5ywiTOldn2dz00Zs3TC"
    "31Y2/01+dlFEHld8ty5NWGgOh+woK3XhucMKkFEmmZ9SmtioUVOmyTcK/NOEu/YKa42VzTqF6QMBpTyvdDnOGcirWPmulDXT6otA"
    "nuIX2Z4X4qGlmpVWYuWzZDtZhg/nMR2Ef4PHxPYRsO0SzJk10g66HDxN57rsTU3nypO4zrX079W5MgCMxPJAeh25idg21x1U/+El"
    "FJlDqmcNwSOIRrZnekAa2dBWR4KAGAyACWLrJh2Q2MIydlPMybNOANQlssQ2tK3xkDDPY4aEBdgOJzqFzIFfPgby2eJ0A/y6oeQ6"
    "D9kEUE93HVEpWeQhIaxuFbFJt60jH4cUaXSdlFGhqq89OE7wS0W27p7tt91GYpB/gt1MxkLgb43aQh7Gvl+717v5te7ubQ9NXLNt"
    "4sJadVvdtm0esh2S/pXa7d1HyAOAdJo0U1Jxt2fHQ907PJKN1kB9tMD2wANS9melTw7dCYqFjdhF2+/e2CMV0DybNDx0782eiVtV"
    "D0nHltRVsh5te1DdPAErMr7/H2IToODYyBXE9uRmqWS3NEbn2davlzI3SLduWA9/0tIh8kXAe/Yg+TL3BontlYOqqpKHIP6KiqGt"
    "WCuZoixlM52fo5JvssQjt+MdRtuzKvln7KvHs20biWJ8z+ZxHKl45e1kKSRs6VafUwPSbZ8lTyHNu8BRK8koReJuBHe8klSxgQMw"
    "/BGPMfIJjr1WkJcBK0kfygLICMEwL2EfFr0HHWwp2YnOIXT2o3MPOpPoHEbnH+B3AAPYN7ILnSPofAx+f2VwiVR4oDik4cGHVXI/"
    "5W06v4a8yYMVnuOeFZ7xl7atoUXZXvI05Q1c5/1J609a1O4H15yRwKa20UJI3CZhJ6i9EDj7KYk1/YmbT/0W2gfwl1SYcDZSxiuQ"
    "xtZtOeJZiZ2sI2uI7eBXryV7IXsFzc8JeTYTHxQkXblbGt2wzfNMpTROF9loTsYDMJS3b9gGJIYfMAe6820sTqrIBnWFWrnCA2Ug"
    "xUeIbWqcXMVeatOz5dBDdcXblmyZqlsJSrCNLEZWWj1+W6VXnapcQW6EDN3dnrpu8mmkSj970nZbN10wj40iuQln4evbHiKDGNtM"
    "bD+t27Z5D2O9OhCltsUveeuqKjd6bvNI42OkAOYU9MrBPeDRf6hk72mydR+UbAfo/PQHpbHvex70dHeT+XzUHdzDh/PK4FfODiZt"
    "wG5s2n6HnafY7r5bmniavCYGwEb+hZq5DLZ5aL6d/AabdgBH4FnyS57xZyzj0EvkMwj+kvqPMIkeweDURvIcouPN7go+/C1er9fz"
    "OY+HOrLhP7kXrxkew2e6ceaS/wTn0O3k6xguAT4kjSglorVS9ph63AuzZ/NLmyXb91/eLDme/tLNp6XGddvInxH5D+i8g87XoLDN"
    "m/9M87JvJm9RpA2TD4sqsbo3OWA+4M2D31L44fPumaKvdWwyZALkMs4+JA87uOXT46A82Nij1zYoGMgMsQwWmw+xZYzX0VmCTik6"
    "VehcgU4N9ON88t+F1wx/CHjt/Iy/GTiGlPOv4X+ecmEmFqyGMKyUvYbBRq/NAhJiX8oQ4hBtO1iHLLeIeDDpYB0ttDOJDOBy7l2H"
    "qWsSqY9h7vvR2QC/hzGwA50vofMNdL6HzrfQUeHnht9K+PnhVw+/TxB8ls1G7kAEC9B6Ys01VwC5q4DiVyHsIFvcdjP3U+jcjE4A"
    "nUcZ8C7mutBBMUjWoFOJznaW8lXmPsPcV5j7AnOH0RmhYpXDtWvs2UqcEhUgYHESk2pwPvd8sLtHun03yYaOQ0IZ9NOL3X9o+5Tn"
    "wQefwQmGdyNsB7eBhBFLRBmp5VwB4QpebjEFUViWSZdlkgIo+irAuBpHQjDUL6BJ62iBvcez3UN+jBJEfZDmZ28h7/PZ92D3xLbx"
    "qc/d/CHZBYx86iVyLSMK1jFxxPOQlPtZKTrm9dxWt7ntGRDNKPBgnGpJtTZJYbY8KNmGuFzfK0loK38NJyNpZYPZqno83qltHs9z"
    "dWrdGq+UW1vXIwX/RsuzP/cV4OaWuh1SZJ102yLJVlHXs6aqjtRi3rdYCzxezxH2bwt5XNIqXAPr8zbyBSaHK7pJIyPHk9fAzGcd"
    "2rhnm7d7L4g9cjcbjQ1CsMN67fVuppXZN79EGlCzeFidABH5acxEC21gNZFKQP84rBjXkGvEwvMw+Ty4t5MtWNJCRZ+0eLpnI59E"
    "B9dBYDLOMMS2HXiW8xWGX0JJ8wNJzGPyKNLlkGfj+Pi4iuvpY4h6s2d4c53ndtUj/YbQL0s2KUjzbR7pxX/c4JFy4efc4LnFA8uD"
    "R1oHv2MEnGf/cYMqLYFABviD6zxS3TpQo6RxCDXALxd+mfDbDL9C+EXh1we/8LqD0sSYNAqLjnQ7XSiaLWUc4G3GAPbmy6DPosAC"
    "hvWc8jzhfaL12am32zZ73LdBfyDlXu8EWQs+rcruBuEKg6Ruu3Dqvdc9Uy/8Q89GaeKza3rugbb0bFwjbVhHvopZuivV7rpuWpDj"
    "YQFiEtxp1YS+E0hEc20PkXo2iJsPetSN0m1jP7zWo5JlEoOoI69cy1aUOlLIBi3fNkWuFOjdmLiUz4gVwJ5XaAITJgqbMO1EYatQ"
    "xXh39xaPZ6Pq6faOt3jqNnrqblM3b4cA6UJRBbiLvD95d/veg3W3XwDBXTEFTHob6AhVYOPCirTATvKgDddV47U5sUStwNCpl5kq"
    "43mTzfpu8K8FFXTbduA7lEmeIx9O0Hkw70B39RykuXYgBlhsAIfJSRfkkFzWsw2sPzQn+xny8UTwkyzopWvsUuY0zbPXocqrjtOC"
    "bPj/CrmNDUY+2UZFYBefPdvWHJoAgVDxsoc6s6+lxdnqNbQkew1dnL2SVBiY+QCfOZ5t3Wt68I3SNnqZY/NB+Nt2Gtdt7HMGa10J"
    "UgcKs5MrMDROc3JQ9jOqfAx9hx3ZhikPixhpYNXzHrlA7AxYhq06T5dmT5F+mIAPjqsPBcl6mHA7JsiVkP0CDJzNe0r9yRZyPYu2"
    "MbeSuVBPD5Z4BdaTYwc6VvS8S3NhXJaSio00L+dUFaMhjMyNiAJkr0Vb4MK7rLCeV94lN7B5WG4HLXmR54k/nyafxl4cpI4cNGFa"
    "xqH5r6Dp4oEhYUOPOgGphjy5di7zaZEdtRiMM/uBLrWT1ZyStCz7AnEzYLEdWs77Xyf8ywSrgIj2PPfsFtYn7MWVwm+molq8Vl7x"
    "HF2cQ3NzcOVjHeH7CEuEXyL8UuE/IPyY8PcIP0v4K4TfJPxG4e8mifeSo8+uv5DEfXZFxHPEOxhXi/hqkX6LiI+S/Sx+n4jvhn+y"
    "8PeKsr8h0o6IO2+aj7Bvk28xnBdF/B/ZzhIhn4J/6H+B7QLxvVH0s0VbsYQnRRjrWqTXz99bq4i30GD5MuFvkJDFP3Z3XpR3hGh7"
    "hbJ4GoY/Z+ET92pllo6lcjyfjkkA9jSDYzku4X9X+D7h7yfavvkt7CkErd8uYFRZr1dr+2KWRyuT6jTZrYclRuv7hP+i3v/don27"
    "xT9e3oss3yFR1rXCv0747cJ/Qa//BVbeA1DS13V+kET7Zb2/Wn+MbcdU7j/LfKR+umEcjP8UNo636GNhF2U4SL44jxPfj2Xhq0CO"
    "iPehgnKDfiHb6eX7uhLjDV4m+tnsnaUYvortFaHPobyMJYI2xSK+QrRhrajPBaGnRV9cwN2Y1izqaSYTLN4q6HaDgN8AfcG8fTAi"
    "2hiqgndG2T1xXvao4HxMHxd0vA/i9yXxgCR8WYytMU0R/n0srzbWe/X0vcJ/jvkPQxzr2ivagnMpzRDWZATOIzPjOz6rkNsVos3T"
    "x/Tx18bbnBSXxfwp1mnqgJ6iXyXwqwx9WA1lY52fItrc5XUh7DHhP4O+k8xzwl+sL9oXmXBWVvarsUjQP+Ek+UngQKgv3B+IOpcR"
    "yVlO0p3l9aH+aFjtx+zRQHwkGgr0O8fU+JBz1B8cCTgJLSGmss74yCZiKVtf7+1ydRJlafWV44QuI5nL1ixzBsYjgb54oJ/QciKV"
    "Lydy+fL14LjdRCnvBpcuJ8py5xonKVvu7A8HYs5QOO5UQ/FANAb5nP2BUbUvgA0MBELQJPnya0Btr3AOBdTBofgaklUh0jrV2wJr"
    "iFLhnFhD5BUrVhBaRYqr+v1xf1Uw3OcPVsWHI1W8n5WxQHQ0EF2x2R8ltJrQlURZuWLVlYTCfLjaSdLq+oJqSI1fQ8x13JegTvma"
    "WmgpOLDI1re3e92N9T53W2uvu4nk1ffF1VE1PtHiD/kHWcGjfkIbSGFDfaOnt62jt7Oxw+Vq7QV0r6v1Ot/1xNTQUd/aRNIbutze"
    "pl7fhnYXKW0YGRgA0g+MBIMVTmhx0BkKjMfLlzvjYWdfOBQbGQ4Qe8OIGuxvDIcG1EFRTSPJb6z3entbXL7r25p6r3P5eq/ztjXU"
    "e2fCO12NXR2uWeAbOn2ulmR4e9fs5SB8tnIYnJeTZ4R3dbo6ej2uDcTU6K3v7CRW5rXXAxHmN3rd7Q1t9R1AAddNvt6W+ps0+qQ1"
    "tjW5WutbXCS7sa2lva3TzYjdUt9Oshrb2jdgib0YIJmJaJfPkNja1uoiFqB7va+tg1Q3+kPIWP5YLNyn+uMBp9+pTQHgbqBwfCgA"
    "bBcZiTsDo4FQHMoNBvyhrgincgaLqaFB50iE5DQG1cimsD/a71Vj8UAoECXzdFASDzgaYTb1OcORuBoOOWOBOLCXncHaGIhjpTWG"
    "h4f9IZhkmSLE4WY+zkDPMMyHULw9Gh5V+7WycxEaDQdbArEY1MiB85OBHQG/jl8okoLAY0CELYG4sy8YjsHMdBhT4uFIBGDZCRjP"
    "vqAxPBLsZ7PT39cHxWN34kCRGPRpSSKxb8gfGgw4S2JD4bHeeHikbygQKyEfmwUh7p/oDYd6x4bUYKA3EhwZHAz096qhEmNVfYwC"
    "I9EAtBUGAIg/P5E4oMIc8UciMG4DYWjF+kTSIPQOKYrjqbVTiKxR1e9MIWiFcwCm2yZ/3xbkBB0/Eg1jR8ni5HI3wRSMV6ohjYFI"
    "a3L6/3V9hYny1NBmlIJAs6hz5GPk4zNSDCzrVAecxbGRSCQcjcfcCHchOAZCt8CYbzS8JeAcDsSHwv3Gpv8/IZUzUV40ALwUncEJ"
    "FbNhzMkKhoaPhEAqb3Fy2Q08Eg34sW6ntmRtmnCG/MOBq2HtWtUYDUecwyMxxkBxvxqKOa/kfUK2jfijIAH6MUdfOAiS9WpnCUxL"
    "zBMFmgJ7BgOw1JiaXA1d15GcJldzfZfX19vkWu9udKHAL9RA7t7mDhBSve5Wn6sDlj+S3uQCWe9uR5lTKDKgGOttdrtA0AvpZmkK"
    "DPhHgnGS3xSIbYEZB0QOQc26RMhr4stenyZVkNJkkYAO88kNsFC/YcouEMnRcNzP5E00cCt0GHoKc2NeU9JCKlZyksHBQg7xCGA7"
    "eChJtBQmwTpZ3bOl3BhV44kUNebfFMRhYmzg1NlgfZOQvrjmh5bFnUP+0YCz2Vt/XW9nV3t7W4evs7e9o83navS5mnobupqbXR2d"
    "zoGgf7DCOaxGo+EoFtrnDzk3BRgjRVWmZdhFuW4QCUJOCkiSYDa5YMg6iAXGw+vuhPXY1dEBQ5bmugmWNhw8uwvZivEXVgY0yXON"
    "9wW4IIf/8SHgPyAgbSZSs5fMZy1vcnfWN3hdvZ3Xt93Y62vrarwe1KF5LKm97UZYB9uam4UuQBYzcIerE2oDHmnraKn3CqwWWPvI"
    "kkvQgjiaw9E+bKAY0vDAAMnD1Tyxqgp2S0foYDC8yR/kYdCsQKSK8ARwyDChbiK5G+DnJrLbjZF18PNCxAuaGjgI965Dx4tx5rY2"
    "g23ubl0HDYMpgBqAa72r1cc60FvfuaG1kSybK/nGerevtxl0o2Z3K47ApRGBVjDn9AphkUclobe9foO3rV7vbI5INrRhgRGUWu/s"
    "iaKuEpEIY9YGKg1vVUqF+QInVYUp1uDIB7NntbjbODuWuNtC7VF12B+dQEWikS2RunbBcea5O8TEvtEfh0kkwJK7k6x1D4ZQkLLZ"
    "xReDCqcad475Y7AiQQlM3A2Eo0zrQS0TlwtNtQbFmVznTqwjMacfykKRKxYTkRe4JhzqhyZqC18M5t4A1qsZCSurgfxYUNJcu8Id"
    "AtELyX1GZSg+EQEhq2JLQQTDrB4Ihv0QgZm8HGbbfC3TlsDEGr4aRfxqFCV1tpYUB9GC0mqxAGhTv1+fqbwBC0W6i68UKakUGH2d"
    "l9hQaWxyweDUgwRwkVw93ujuaOxqafa6bjIgXddRv95liPtAjwdlVY93tXjrQR/NRwAyRXN7J3BCr6sVebYDSg9MOIdB/CGZQYKF"
    "QOlnQFAAI+GYamiel0hemJjeRviBsIHpKONsVLw4TU3o8oiXmL3udd5mN/peRJFgvmZ7161zs2hzs0Bd5+2GJJjaXpzaDNPk9fI0"
    "SES4F4PgmrzMA0g3WextA2NmvbvJ1QYmjRvYWRhAraCbw9K3ZI70rlZMcDVBnd1QLJ4mzPf6OcdUgfZWVR+JBNU+xtm1ZFFSkjsE"
    "7AB2TygukpfoyX1cL6nC+dIEVl6ZG8RYLSmaE6HWUK2ehv54vJbUzEi66IwsEwt4Lbn6f5gRTeUyUKbGJ2rJlX9H3lpS9T/LVUvK"
    "ZmSIDBuJjktlLSnQsQaj/siQ2her6gCVpJYs1RNACe0fA9lQxZTOKuNMN6INB/pVf1ULuszUKeOGLa+maE60WuCwudJ43rnTsbO1"
    "ZMGs6dGJSDw8RyIsocP+uJGtQoF4lRf3CzqZntnJDCUj6yQQRJJzrqT6/n5QTGK1JFfHCMeqGlRUnIyEQCBa9WXrYVmHGVNLHDPS"
    "UgsZCfUHA7Ukzwh0a0UXJEHduJcy4O8LpJThDYcjiJ0EbPdH+wJBI0F0IArbMqZ1h6OXRKhLbkQCoZYsNCZ0BIbD8YAukWtJoTG1"
    "k+kmjUEgp7FGrrJUuaLRUNiQNTcVoS1mrE0HwqQHgwPWuVoyT08diavBqgZ/LPDxK430Z2BveLCWLNNho2pgrCp1MU5IhMsvgWiU"
    "AGUfAdfY81mxjNzJEXTbzzhnWBKuMDCN/aArR1v8ESOvaOkiY3lyQksYa2RpZe1htj/XGA5H+4GIFZfEhN4Cq8XVQMzI96nYtSQ/"
    "Oa1zRPBtqbcvPFwFmszEcHgTmIhiH6/KsBmGDZ4dSezjlHG8spW15LKPhIl0vyje3O0y7PBcpBS+1XOR5iRt5SCdPwoe3/JB1roo"
    "dhC4C0hRckmsWrJ8DpwZtivKwrlQUdXECi+BsaqWVF8cY8beG66IF82hTZdEhsUXzYBr2cXS9QH52EdB44byR0TmtvPcjGUwbnEm"
    "zY7kbqslK+dKm0tTnpuKcyjPc/NtshY795B7Q2VeMDiCc/fEe5Hpw6dXDDXG2RGY7Jk7vxBNcw+2QIh1AvcE5u5Fu97P+XNgdMxd"
    "Rycz3QVp556NHI2P+lzt4PrKxaaYwFh1SYwrLolx5SUxrpp7lnGMi5XANxXnljwahoEZF86FCtbt3POpM47bSF2wyMfmRroxHN3i"
    "j4ZB5YrNLZ3GQGmGNS5WlXIWNPdU1HOkHh18hEpSNmXnnrx6juRNsFpSeakMydr9JdHbw2OoUQj0SzYHeQDF3kcmEs7CkViD/39S"
    "B1cfxFJWS1ZcKsONoD+Hx/QKSrz9/uCouqWKHR2xJaQKpmoQJnxosDHojzGeuQhOC9tjx4kwE8kNi2ZUFFI8S3pLYHiTQAgwITcT"
    "pVMdDAFRogEUoDOTfUPR8BhkNTEhC9oxbidUqWHgt3AswHXxfB3oams2zCabDm9WEa8wKQ4Lf19UjTA7YJ6e4m4zFGAAIx/BPAv4"
    "h431tY3EDfAEOhiyIR1cxMFBMGir6oEQUaYr4n5srdYfltYQDqNKpreTAVHP7cQd8BAu6fNSUpgGXEtyjGA+GjNAdcAJKaDWcLwZ"
    "BYKhx3YDjis0MjwTUpfUCENWY43NuAtWm1SjG9SwQX+wnp26GbKVzYITHWS7JQas4plYbEUzoCRVxm0jlfFQknFlxIkHBrkETwZG"
    "oyOReGAuqnjDocFkSIs/PpRcSmu4c6RvqFkNBPvn6APH4FNrLpQRnDvctjegOAwobZs2s80NY7fa+RlWMtsJILM0sMt5hrSOkVCI"
    "z6PcZGhcHWaG7gzgHK3hyxBqEKkwvd4kdGbJokqZgPnYeURZV6jPPzI4lOj29X7cKUgpgCMnTwomLnhvlhjA0cBAEChVxYzm6Egf"
    "m/TzZ0FgY4YLxcwk0CDDfKvJ548OBoxjUjQLuiY2xbQIgVTgO0h6gxloIh7QwEUJMJ6UxgJxNsdjuD1TOjMN+B/3sfsFTkwvl1n7"
    "9dGof4JvKDlSwTF9qBnsen9siFnReQagO4777UgmuwHKC0yF1CVVwfaOgP7ZBhgrPgVQl9QIzsopLevs84dChinKgH3hUN9IFPf+"
    "QfoE+kagkTFcR2fF6OwbCvSPBHE2c1SxZKPef/EMzSN8UVoyO54P5kFXSI3r/JuKAMQbVvuq6pmni3aLV2yIZ7bUt3Y11zf6ujpc"
    "HRi7qbe9jR3AdpIcjHW6u129zfVeL96+IfYWV2dn/XWuXi0JsuB+eKersa21qZOY8ODHS/Jb1FiMHSkGVTwcAQ01BhxK8tnpLbvZ"
    "1Otjh3ssTNa1hg2ns8NcZ6hw9oUjE5URP8xP56ZAfAzP5cQxC95GAP0DFr1A1DmGNxdw638MdEuSKWwZ0b92aDY2mF1/cWDM5etl"
    "p4HQ4mb3dWSeEYYHDOwQmuQkTg/FeSKxGUBtzc3E3N7hanbfRNLxjE07EcSwdiLIwvxEMJ0ZQFqbuDEkbrUkmUbi7JjBbh9fQ7La"
    "k84vsrXo7RHEWEPsTFXE40pxcgkNNyiP4nyWbZARS4fL66rvdJF5Ha52V71PHLfDgNVv6O3qJPkd7AoBP1+O+yec/jH/lkAJWZCA"
    "h3AZCDojrNJhsLOIvSMQj05gGrvIVjkMkJQtAkI7iaWzyYMH+8Te6bqhy9WKR/+tMPjuJpLR6epYD3Rlt5iyMYLn/MCXMGwdJK3T"
    "5fO5W6/rJCWdScexQHlXU+oZYBniiPthhtFKwcrobGNDzniikNuDeFQGahI7AhZXABxJBqUYgIT1KO4ydWrX3/B0PFkT58AszcDi"
    "0fwZ9haHW9G40sqE4O1jan98aA2Zl6qscxy7wdriEIVdHMxNVtQFx/HJJm6giZi4d6bF+G0z2Vd/HbnM11Hf2glCAU+c8HgSt0Zn"
    "HoqQRUa8cEgbdy1ZYTfxHOj24tU9fexIPoPNuM9HbAyewMvj8Tavt769E4ex1eXtJIsZ1HUTRJtgbvrczdr1QYZAiozpGvuINN6a"
    "pIN9kstgyQfhpNAINJ5YE7sxBc+pSUESJHFCLWrraPPV+1zixouAJfGyaPGsvEuu8g0FxD0dTY46y/GGpeGG5zAOELt0JwRuORBp"
    "KBANOFVE0C/nDflHkcHxBmqxMV279SPS8eaPcxmghMMojCecESGi2Mm14VycVPiiE3h1aSQWcIZD8BtgrQCeU9kBheFaYOxqsvxS"
    "2KIdgGphNx1BOpi6fM29q0lhV2hLKDymLwDi1g7eJNFS+LUtPAkHaIEGFZTj5+R4YbArZrjnhPeb6HoirW8gFpBBDW0gHTPFyVEv"
    "4wM9xoSFtL4Zfm4ir3c3o+MmpvXsINgMHh7GAsyLEXYCDJFuQF8HgXVukrEeD4/5H0C9APViIXhuvJ6dG6/nB8/gaVEvw8IC8BR5"
    "PZ4xm9azQ2YLel6eF8+W0eWJXlaEV4N2YxO6Ab8bT667iXJjfUcrcSSZ50KkGPZmxHE5dKh7OdCnuxF+0CG8Y6x0s7Pybt7vbt4f"
    "S7foGADYsTmkY4OkbuhBNzazm/WpmxOm28vA3QjuXgdY0MieBvhBPT1usqTnEoeXhQmElJOW5SkpFzlqqbw0qvGsZVnPRzzpKJ4L"
    "MbFH6+iZaSrnGmG6SdUzi2Vj7eFcfTOwsx5k9+uuNkLYLSyAZOsQvGOEF9J0gOD5JCTkDwCYemGaRokZ76dG4iSd31Mtq66uNoRX"
    "6eGVBvhKA3yVAb7KAL/CAL/CAL/SAL/SAL8K4Bk83Bz0D8aI7O/bgq3DMSPZ/uSNQmLyg5odAKR+WKbAmftIn2RBcudIJILHy7Bq"
    "pfmDeMUdMhcL7ljhj0RWpOxEtsJKNxogRbOhcIOQXDZ3Wll9JILny3iTIlGNuFCwoj4O47xpBDvWGR6J9gXI8kuilAnbNtEiDdWt"
    "74iSyhlpF7vrQMo1dO2qwgohzVe4kzdASaGGGY6tcBv1TzLfkJKsHMGwiCScfCtSz2HJguTkJHmVkpis8hALEBzFBPBLJNKrXaY1"
    "475kqJ9Y/Wh7omkBQx3jp/yAGdNP9gEzhjQAporH/X1DiYQc/4yRydUXL/0UKAZ4GlDojjFi2aTGO5Cp0iDQi1fIGIgFMjdxs2w9"
    "Xswi5k3hOBhr4DN7nJjwhnQ/YI8AOBQjCj7MQNLR5bY9yUmE1wtDy4LWORi3ZF7fUDgcA5qPo07ZLG4bQ3Y12jcyPBAMjAMul18i"
    "MBIhJgxEiVU3yaAKLVgP1mtsItRnAOkMY+9L2XwnWTrEFxiPE4ce7fVr5UBloAswLxbAIsDzRf2hmJjamX2J898YFIix3rCI2vrC"
    "waA/Egu0+0OBYIzkJccFgTLxYnK0coDtYZFqEM4rNP5hUj7kD66IMS17kz+6wq0r3IJhoauGHLGhANB/HoISEn4Fl/BAQjBKoeEs"
    "C1qnCXMBusZB69X+QBhHAwisXcjHjOzgF0ZGPwHGStiDKsmKNUnTrmGTDDGR8W4RK4Lxv0MEDJvFJFfAjDvFSEwG5DdssIDIBKyk"
    "UADeOwnU921JyI48DmsA7mmL8l61gbEpoBNsbW4FvZFkc1AiZ4YAIAbJ55GmQF/iUBP5NEvAxUMAIo9rOBKfgLbzCJ9LDRM+UPFg"
    "TBmQ70sCbXksGh7mt2O0PlwXiCdaIgpys8v+0FEsjxQYgdAxYCCmAmhl8gTGvvlJEFSDOaZDgyNpuSzSOiSOorWoxsYiR6exdYU6"
    "jJOXy1FsYr6ewgxH7aAKRAGoJ4T2EzOQFhGt/YKuAQQFAyBccvtx134kwAee7/ERez87dNgUEEdfwEkACURVfxD50taPV8DDE9po"
    "mLnSjXD0NXYk6TzOeNnRzy6nBzqHwmM+fi+dFF3EdrRoz3tY+zXBCeUnLyvpIt6r9pNskP4hvF3bxs8sSI4GwGcd2LVyQqHbXLEn"
    "Nu77wlxnIhlC4WcsmikivWjoEHsAZifwTELOA/KoGg2HcPMfSrx1xA+ixc59fjm40Q8kNgXwzhRRAuPA2Jno4nURrwrSLBtj2ngB"
    "DyYD2kfipCAwHgGR0go654C4OshkFrl8jgQuyxpHYrA4aGK+cCZujJeyeK4UIRJzebreIpZp/ixAgV86Z1JrYExrTgY+Q1QvFl/b"
    "gBqNxZujQOJOpKNpgKltygAwAUlDl0ktE7upTNKZx1dACwwHGyezkNjp3MdnSiCMJVayhdM2APPktgQ/5iXHRdMhR3iYX0Yj8iCM"
    "hRWcei5hHSJoVB3xsaP6i2qMNsQI9cMw8gZbeRyIQ/IwOENLyEfoLIpCnhGu6wrpAG0Q6kIOhvERKXdIm40FM0BaR1kC1xLSMDwR"
    "h0mYBaHGhLKACczgYOiNYsXPHDRKojxjTF/wc41QjVh2I5AJSVafZqnFSLYW1URfAQPMskrbWIJ+MEKKeNx4NO8a56s1G6M50kRp"
    "l18Kw8C3tgQu48l0EcfFlIf5umjBMDIhjicsYUHQifuNTbYb4OwIh42fBjEMk/bI0vxEWIylzsy2RJJ7OBJkdOXXm9jcyNGjeg4c"
    "RJ25OH6C1WyGKE7PnERcG0ucDE0pUhazuQyiE1mdPwhHitnh00WlTL6OkixosPLks2/Gl9ywQwZpnm0iI0NcNwfvl/K0i/NEJkcS"
    "sQIeM8xzkZDHE1LFCECv5/oBo8L17JlpYoIgUBsHkusFifuiImM2S0rc/2A0NepmGSyOJ8VofLBInJFOX5EMdCrQ4NAtQQJfeEsg"
    "xFsQ0xoNmtBtAa3puSxJU9oEEPuAt/zr44wuGGwMj+CCBzHk9nTus+UUmcnrnwhEQTdG8wGjeL7m5mSE8Bam1rZFVe3xAtYtb3iQ"
    "X5iwsAgsxFgtWCPNES6AhGHCw0JXymThuJ8diPAMvMlYCNcxIZCk0CQAgqbITu14csTmZPvQRAz4M8h2dXgaC2VqoUDUzQdKi4FV"
    "OM56oB24iFSDaVuoAdoGBjTastsgrDM8hVOhHbcWUMu3DSbxG+O0mfzHWjWidfoyiOHF7tHAxZnbyvAioCiyIekI4GYxNzZ0CYGN"
    "0SM5g7PyuDhcZ0NusF4SUTZemBkvY2oXLuN+RmgGGhkensC1R4cwJYDhWAUETW4W5DdKWMWatWVPhEWz5jFIQpoJ8MIksK4uG6Z3"
    "52zk5RVzccR4AVTWaJyNjVF5ZR1WQfJyeWthUeg5TqbUIxk2ZACcqMcTM95LrncyOmkPfqHhEuP943fx+QMzrGy2dmJHfUP+sZRh"
    "Yelo9CC/dIXwBn+gP2FGoqjoig+s9kVHQtpDKMi+SNT1QmJhP7mywqCYt7mfNSWZQzI1CCsZc92Ix1AMM3kLRgHITczdACKDn36a"
    "BqP+UaDVkKg1Y4hdmOBWkmXIH2vFXmaIANOUMyEC7A3mLJILcXAXmigQGCJp6KL2AGjsJraY7mb+wgpCVWJXK7lGyObtKDRCAmtB"
    "UkPEgls7420DxIbvnQD9TOzTkkyM65KJxbQzWJLOnwTHywwkg4eFNaimSHeSnwrR9BhVsy85XpaaZG9mqgZLU6uPjb6ojzEgohmW"
    "DJnJLXD4GOZp2xZc2vF5SayqdmtIBPGdH8TMn1EHcsS4OW2FALtp08+DbHEHtFgzPjaXpfKdMLahCmadGhOCXtdTgRQpywyQYvaF"
    "J13VVx3MlbICQdliHiZUz2w15hsJgY4Ahv0YAhQ1BkOWpop7IMS+JRCI6HMdRC+Rt6BqtkWQ1xoElov1+WG2ZIGay6mJWg1JDyYW"
    "MCUYGADSBAOhQWBuU1AdVmE1CIKCr2vhChgkMPWCYpnLC862xuUjtBfFcbg3nAoXc9SInxbU2M4Kod4gC2ZBEFcnoVFkiiifeEqQ"
    "rZro8rEHAGigOcMNeE5jePCM5A67gZPBhDcCLcP8oSCi4BSDqGCoNBCKsSHcSZSH/ePEAU7lQCRWGQ9rb60h5mG+TEMevkZjoBeQ"
    "MPN4L3vS1TQcUG8bIdZhfblWhnHxUJhlbQsFxoyNScM47r6SDAjpKk8mRNqD0Dw2C5wQ61TxrQF8r3zG1RkoHPHSQpoIycFQV2gk"
    "BiaaGC1zCFXSCWIOb8KdMiLj89wSDkw4lGSuaNsROTOPr9PDIW0fkijhCLB5NrrGvUlLONqvoj2SYRx8OQz2fUYE+AxIzRYPUwTv"
    "RpFC5iVvoXEZkclT+D4wsbIYN3dZkN1jJDksfJ3RUnMwUPKGVr4BZtzPyjbA+WpjBCR2s9IEOC7awdS2DBbkNpxoSNLmVYEGSt27"
    "4hnFamhil3nAY9pXVsR4Hge16ZpYTiT1+A1apYnoei20AlmwfLmzzomcCuXjCTWu2IDvjA/5406/k01fPPBWY4lzZr1mfucGy47G"
    "o34V+66peyZ2xwUGxqjy2SJJ+h5QcFb9zxIRyp+DBXqB+XCTiu9wpwkYkjGKb88ItACH8ucHIQOoihojsbtdYA+xkynONb6RaEiX"
    "qLksoSMAPBMLaKOfFtGUzewIv/0LGYFn+7BZCAiGEEfsIFoj8RjIp0GYIvbISGwoacs3ByHJxr0MaxIxg4PsYQGf6/Rc78YRToto"
    "myK5oNpFJ/iE1HfWrFH/mLYHCUEhOfnVG6KwY7M0dJn6yEK4pUssGMIqMzGgq+TmKFMKyLxooC+gjmoHQJodAbn6JvpguAuigUHc"
    "u4mmnjEBBiMeyRWBJKPCGtX1EqgJNXCyKHoxTZyUXjRZLHtQFtPSF3C/EgZsVA2PxIQe4x8AbJIvXufSyi5cJaZTloCjsgksYIqy"
    "JcPM3lICkpT7XCkH+mlaXXY0RbbZo6l3tGRQHkl+rJFfG0w5ysyMGXci0mJCJJM8LZS0IJvFYUh6LGE+pCfeKwbp/H5cTsxgQPAh"
    "s8WSbYqsWJJBwaIJa8KO0V6+Cd2LSxDJ5hDM0LsJc3AAoyzHMPP3vEAnNNvDatj4jiUfUcr4ohioNM6vi6soOzIxOq7GhDYdS+zV"
    "YVjfUIslbajFZttQS4ImDtFiqTtqtljSFhr2KXlLjVWsHX7GxB4VYuH5sj5bsBjjMC5KjoMgxXPEQL8zPobcU5JInuseNOtlYsfJ"
    "EZtpo+UlYIb9g9zYTLONzJ8FOLMUmFSbxfFYTgKqnbqwJqRuYcWSt7Bg5ON8QUW6iev3yAVxL1cHC2Jz7WjEjDsaMW1HI5bY0Ygl"
    "djSw2naDDoDV8l2HwticGwcxw8ZBzLhxEEvZOIjNZtkiWWdcvkSSpC7KSLlU6z02w3qPpVrv2AqjiYwkYH1FPjCYvzHd/EUMxsNY"
    "WLJibwIIavbaW6+gw4aiM43vuYIpODQSx/MeZmxBO0SUi2uicF00FgTTADxQAOLgxf1g1WczL/EALhAfAbM8VCpQUYfWpR4CxDML"
    "0INUo9+qnxmzoOh9Onv/Frs6yyqb9V1c0OR4GKWE0X4zxzjRrLGRTSKYHsMcsXizOg6jO/NtZJCH3y9W2EZCZtyweUAc8ZlbCeb4"
    "kBorqyZWfOUS0DgIAxHHmyPEEg9z3TwtHhanJRnxMBrCHGyOh9nmOCSLwU2Ph7tgpg2GYEEB1C587osfjMXZjiRghoNs30LGzqbF"
    "NW06K57ECTYe7R3QTD68w0fMI8NBPwxuzkiq9CHp/O1lnYHgACan7odAsm7dSCCLzSORfrY6gmUMKlWLGgRDj9BRYhkVVrht1B8s"
    "60swSQbGtTsG6RgRq4ZplJ9QMa8Nljr+GjRiZYpMlX+0D9LE5koGC4izdTpGlDHUMC3oQs9J1hgqIfpgmdh1X2IeY5sskJq02eLA"
    "y9Up2/0KPmoH+fApZ2JlHpu3NhZMzNp0HgfjHsaWhVGTytVCXDPje8gZDKjNXRbxhaEtPCBO1s0sGiV0nNAJMvTpTzetvr0Eb5UA"
    "iUquLukPjJdUlOAxNCjb2NBKvCcOCULFgsQhf6wS5nXfltjIcKzk6gF/MBaoKBlWQ5X+iFpy9aqVFSXipitku2JF9YqaK0o+ReiJ"
    "rfC7A353wu8z8JsiUpTutS6khWVSBANSYWZhuhasLPyYNAzBwtVSWPqmopAjlsXSrZim1PTQgj/UUFpQygGyFmP4n+D41iOWguu1"
    "CsZ4qRQKYznMBVk1flrgqInTGhlzRnmlY4XbpRAEi37Ky3KxssqsZiisIRGueYxqzWwsbOJFmgpsNWO05nqKBZdqLU2F0IJsXnIb"
    "L61wLZRWR0U/alpoTQHiita2imKgaK2hApAlAEu1nEnpLLoAo9iZq5+l3D8i/GeE/w2q0edOLdCrBXZoJHm0cJIHTYVbC3dAdFsy"
    "YBJBvFqpZh0tmMf7l5UYhQEOyeSQdOjwI1TQUoHIs1TrbgZHXMG9Sg1coY1ZjtZLIGgNlTS62wW4rODXvF9P8/4V/Q5f9pt3B/vk"
    "Gw2Cj181Wzyfin8jd2xV3niEQpoyunWrMr2PjtH3HqH0e85D+yilO/dh8OV9VDHlKKXzaRH+WyZR8e/2qa3K1GOUQiGHwJvcqhwH"
    "b8p5/p/QndqP7vv70N35KLr7GeR55h5ikGPMPcnc88yd+gKV0nZCAWknwJEOfIFup/TV/VQh01+glJyBzPToFyFkIhXzd9I7tyq7"
    "HqfU+hQ42+nWA5Smn3wCnBNPUiLJEn7VeTe27/BXqWw9+xVI2XmIPgglQpA+/xX2idq9WMr5r2EBU19H99WvUnt2enaVTqbZ/12r"
    "E2K2f49iqfu+B207+h1wzqAzeRSbis40OrtewFR03kPnwIv0SUo/eBFatuu74DyFzsvovIHOe+gcgGLouWPgnEC8M+jcg9FJqIm+"
    "jqED6Bw9RtOlLLm1EBpayP6hX4ShmxzU8SzS5Ny3qCw9/02g8gfoHHsanKeOgLPzGXCOonPyWQw9B877z1Mp/X0Ipb/8PDhvPE8h"
    "/MHXsZmHaTo98G1kIvoDClx05Hv0n6F936NSRpbUDRyzEWpk/5AwWthxnAL7HPkRY5/XfwS8PHUCnPdOQGW7/hWc89Aj6Y3vg3Po"
    "JWzZD7EVL2NDofT0c4iy/ziF/Mf+BYrd9UMqWWTTIFSnOqjh389xHN57HVq/7zUqWad+Qk8C3X4KWd4AID3+GjLCz8A5+TP2Vvg3"
    "qZgtZzBgzZiXEU0ed6jhdslYgxhxx2+xQ/vOsg6dOIvMfOB36B5l7vQZdCcZ/DiErfv/AM7L6JxF5/Bb4Jx7iyrWrW9BO6d/g840"
    "JpwC5+QpiB46DaF7zlGT9dU3IbrvDL1A6R7IR98/g7Wmvf47aMcxyEmfn6YKnTpNZYDe80fAOH+aYTz/R+ZN/QlwJs9QGf4+y/u1"
    "nXfjLgnIdeg3UNHOX4Pz/K/plER3/gbrgDid/jUlMpXv4T3+nARdnf4FvUeiH/yCFXzPL5l37JcwlJTeh+S6H2l0H2K+90u6U6IH"
    "3qDURE2fp/N3JWh4P6Y/9Q59QKIn/oSMjc4H6Ox6B5wjf2Iz9SFs3Ml3sHHnwTn/Dn6NT3oYC9iLBey6QB+BppzHAs6ztEcw7VFM"
    "m3qXfkGiJy8gLS5QM7GSR7k84//2SzB453dIyC0775Vo+uvvApdN/RmcyX/HaYqhs+jsew+cV9+DIhTyON3rpA9vpam/L7HS7mWl"
    "Te6UYOggbD1xrySTDPIlVmP61xDnxE6GcxY869b7wTmJznssBLSwHv48OPsw9TiG9u8C5+guicyjlz91MemT/O9bSIA9D0vfluj5"
    "h2Bcnt8NzqvobH0YnLMY2o/O1B6EPYgwDO1H5yTLgaFX0dmDqYfROY7ONDrvo7MT8Q6hcwydc1jy5F5w9qFzBJ0T6JxB5wN0dsFg"
    "0afQeRmdN9B5D5179oFzAJ2j6LyOzjl0Jh/F8tA5gs6JRyUYZNP3cJDPYB/feEL6rUTPYNrOg9gcdI6hM/mEREw07aXEhP09Zjh0"
    "QPqDRPf9E2Kg8/oXsCp0jqJz/AB2EZ330THJx+n8H1LHnxm3Pg6FvP44rDL7HoPQEcgunXtM+neJbt2Pzd8vKXT/F6GBkvlHWN9/"
    "Y6aXvyKheDjwFemvwKhPIDmeRJJ/GSmLzgcYPfFl/GYP+YyMC9NXJKKYLG9oM+VBGUX3S8AHO18ENj1xDJ0XwNn6kvSITN9/AYfx"
    "+zh46Bz9Ho4bhl7H0LnvSiCl6Sm603lABlH9+svSQZmef5lBTwP0CYTe84r0pEwPvcKgbwL0EELfeEX6EpT/CjaNfhkhh38gfUWm"
    "x3/APjH6FDZ2+qcSrvnM3fkzid5Njx6Hph2C4HZ64iQEp/4ZnHt+Ac4br2MUUNOPoHP8VxIIFvkMl0ZvUcfz2NGnzkDSq9OYfkb6"
    "jkyPncLuvYk9+62E3zx4EbEOI8Lh3yAzWM4ikY4h9MTb0vdkOvkW0vcs0hedw+i8gbA3fofsdpaVchwbf+j3QNRzb0soaX6EgGMI"
    "OInOgT/CICjS78UKJv0Yyz9+QZKkM38E0LF3wHnvvPS/ZHr0j5JCzl0AdIv8Jw39J4h+z38hJf4L8rz+78gq/4ED9y5m/E9JSp/8"
    "i/RTmT71Z8lE33gPZOfW96QMi1l+1yij2D9Gnr9qaw7/9yscjRN3yVSa/gu26QNs050ykPdvUMnZD6XfyPS9u2QTPX6HDHT4rAwj"
    "KE1Kjt9hu85ul98CMm2HlMltsgJce5fEKpHTp6AhjrcR6b17oPA3PgdFHr5Hlqwf3C2fgzx3y8Dd9HOI9SdGkXsB670d8nmZ7twh"
    "S2mSZQcWdZ+ktVbIowuI/Pwu2SyduVd+V6ZTO7Hy+8E5js7kA+h8Xoa17PMQ+uDzMjEr8kNSQqI5/oIlvP4QNHffbmwZOicflP8b"
    "GPQhyHJiD5b1sGwiWeRRiRMtnabfoYDIPfkFGUXunn+SQbyic3QvOJP7wXkeJlD6gUfBuQeQrGcY7DFE2YfIXwTn5cdlYjKZvpjo"
    "0r0KcuAhWZI+gLkkHX8CnMNPQvT8k/J9Cj1xSFbonoPQmSMHoFGHYQ7Rc1+WYRJJJsh49PPUTA99HpU3dChUQaQ0GM49u6iVnkXY"
    "kV3gbMUPTykS9KUwE4X5Q6AAPLUblNrzu1FReJBm0akHYV3d9yAqYtLNgPPqQ/ST9OhDkPnsQ6zoPGuudAsU/dQe6qcfIGzXHnCO"
    "72FFz4Oi+3FcwDSxnnwYFYy9UP7WR2iAvvwwFH1kLzWnZ8snjOz4mkEJ0t1JGQ2Dp5mkOwFe+rFvgrPvCLD51FMQev/ryPpfA+f5"
    "I0DEs4fBefUI4n0VUA5/C0J7vgPO9HeAmY8dlaZAyByW0ujObwFzTh1lYmkaxNIXke13vSw9LtPDXIRFdjp/gyroiZ8DAj37c/zK"
    "Mr11p/MUAl89CSKOnjtJTTVxqcaiLCmLVBcsVhYrVIG5TQsW2CEEsxcWdkWxKCbFrKQpRJEZNEOxKunpCm1690MEZCmFZRVUWdBE"
    "ANmqUElZW7MQMhCcP8rflA9hqKAcKjX994cyIoE6Zl5c85xS87xS86xS8y2l5tuKVLNEglxUSZdrbpZrlig140pGwWcKJgvuqtlJ"
    "a+6nNQ/QmqVSzV5FT5Z5DbQmJkmLoY6aeohJNS5wzUp6zVPyYrT48G+rFljbtP+z2veOvraGf4P+OeF/fw3/dvSPwX8dfr8W8HfA"
    "x+/J/BV85RoOyxZ+ofCLhV9zDcdtuIaXgWE3hNuvSYQ3ClxV+HHhTwl/7zW8HY+D/2X4PSfgPxD+/xb+tPAvCJ9cy+vIvjZRd4Eh"
    "vMQQXibCmK/qWu6vFn698NcJv0v4A8IfE/V8Bvy7RXg3+Puu5e1G+CH4PSPSXjTgvWLAe1HgnRDl/lT45wTuh4b2WtbysLOVf0lM"
    "+55YHo4BwMpT4EEBr27VIPzv+lZKjBD8ttlagG0UeJKA3w8/H8A+L3ztTwvht8/6DXAt3yNYN8D3CT813/dFefGUdqWW8yOB9+OU"
    "+i3C/7mAnxT+L4T/S+G/IfxfCf/Xwt+aUu89KfE9c7RLg2bS2ftlp8nt1PpRKODzDenUkO9R+B0CeBkA9oP/fMo4Xg6BwwA7Pku7"
    "tO+U4R9+Q2wacIBFyKvgd4B/MqUs/Psh/M4C/HxKeR+kxNPakuN5bRcfr29AshNwnk6hg0n43wJQOaR/W/jfEf5R4b8g/NRyXwVQ"
    "dRt+Bpz72p/4SCl5HUCrAf4zkf5z4Z8U8F+I+C9FPLVdYMGStQCfBv968E8J/DOiPb+do12/F3h/SGmXFnonBS4L/28C/qGWLiXw"
    "jOO5CCLtALeI9DQpuTxF+HYBzxG+Q/h5wr/JUDb+4fxBudCfAk8X8EgK3CHgW1PgvQJ+Twq8T8D3pMA3C7gG0+bxTwjn27sAeAjy"
    "bBf88znke4jvEPF7hb9L+LuF/3wKX76cEs8RPjX43wHiRQStj8FvYy4fn3mQuDGf03YFhG8q5XyyHxCPV3Cew+/6Ha9n30xjvHzI"
    "DXkhHIfwd38KcDshdwJO9ZtQvpPXVXIWyoTwVYSvucTJy7GBTDdBeB6ES1pgTbDjN305ncwAr4Twq9gfu2h/FyX/B1BLAwQAAAAA"
    "CAAhCCECRVhCRMEBAABcBAAAEwAAAEFuZHJvaWRNYW5pZmVzdC54bWyVkrFOG0EURe94DV7AgIlAAoFIiogCCRMQBaJC0EYpQKKi"
    "wNgBLOJltWsi0fEZFHwCBV/AR/ABlPkAqnThzDCLlyWWYFbX8+bOfe/dfetAofbLktGcrkvShHrrIBfPg3WwA36Da3APHsAf8Bd8"
    "MtImuAI34A48ggXqjqqjtiLtqqVT7emnEqUwZ3DSCDXzzDa/LZi3Nz/UoJK9qalLnOiYU7dP3Qk1iTqKYX5x93/VzDtUmaPopX9Z"
    "K6prVWvEJeJV9gq3EboEdZvd+m9QN6Zumy4NnGZdp3zXunuDSBfEZzr0Hup0blKnSe4F6kWdkNvltKFlHnt7gq5DzRT16751X3vZ"
    "dT9lT9Cm7vzaX+gqRJyOnKLr3iKGa5LXcN6kafcG1v0RmQk5Wzp3Tlt95vSRnN43DVGkzscSsF/BrksT6gt7tWTMLJgDMUgGjEmB"
    "TI1uUgD+sUI3d74K/G2Ot6tKPMlT8f9rqzO9vFr8zeeCQedIwaDXlXO6z54bcPN61lX8/Sj7sOeGPTdWyLXxeI6rer/fn/Ne/Na8"
    "31LOr3J5U54LCvUDP5NiLdvjq51ljh/yPbKV5RY1QWHO2TxNn/k/AVBLAwQAAAAAAAAhCCECC1A2EygAAAAoAAAADgADAHJlc291"
    "cmNlcy5hcnNjAAAAAgAMACgAAAAAAAAAAQAcABwAAAAAAAAAAAAAAAABAAAcAAAAAAAAAFBLAQIAAwAAAAAIACEIIQL0N+oQMwAA"
    "ADcAAAA5AAAAAAAAAAAAAAC2gQAAAABNRVRBLUlORi9jb20vYW5kcm9pZC9idWlsZC9ncmFkbGUvYXBwLW1ldGFkYXRhLnByb3Bl"
    "cnRpZXNQSwECAAMAAAAACAAhCCECocUo9picAADQVQEACwAAAAAAAAAAAAAAtoGKAAAAY2xhc3Nlcy5kZXhQSwECAAAAAAAACAAh"
    "CCECRVhCRMEBAABcBAAAEwAAAAAAAAAAAAAAAABLnQAAQW5kcm9pZE1hbmlmZXN0LnhtbFBLAQIAAAAAAAAAACEIIQILUDYTKAAA"
    "ACgAAAAOAAAAAAAAAAAAAAAAAD2fAAByZXNvdXJjZXMuYXJzY1BLBQYAAAAABAAEAB0BAACUnwAAAAA="
)


# ---------------------------------------------------------------- 高速取得(scrcpy + adbutils)
# 入っていれば使い、入っていない・失敗したときは、今までのADB(スクショ/タップ)に自動で戻る。
# - 画面: scrcpyの映像ストリームの最新フレームをそのまま使う(スクショ1枚ごとのADB呼び出しが要らない)
# - 操作: scrcpyの操作ソケットに直接タッチを送る(ADBの input tap はアプリを毎回起動するので遅い)
# - シェル: adbutils(adbサーバーに常時つないだまま)で実行する(adb.exeの起動が要らない)
try:
    import adbutils as _adbutils
except Exception:
    _adbutils = None
try:
    import av as _av
except Exception:
    _av = None

SCRCPY_VER = "1.24"
SCRCPY_JAR = "scrcpy-server-v%s.jar" % SCRCPY_VER
FAST_IDLE_STOP = 90        # 使われなくなってから、ストリームを止めるまでの秒数
FAST_CHECK_SEC = 25        # 映像が実際の画面とずれていないか、本物のスクショで確かめる間隔
FAST_RETRY_SEC = 60        # 失敗したあと、もう一度試すまでの秒数


def fast_libs_ok():
    return _adbutils is not None and _av is not None


def fast_libs_text():
    miss = [n for n, m in (("adbutils", _adbutils), ("av", _av)) if m is None]
    return "未導入: " + ", ".join(miss) if miss else "導入済み"


_JAR_LOCK = threading.Lock()


def _jar_ok(p):
    try:
        with open(p, "rb") as f:
            return hashlib.sha256(f.read()).hexdigest() == JAR_SHA256
    except OSError:
        return False


def _jar_path():
    """同梱のscrcpy-serverを、ユーザー領域に書き出して、そのパスを返す(3台が同時に呼んでも壊れないように、順番に処理する)"""
    with _JAR_LOCK:
        return _jar_path2()


def _jar_path2():
    base = os.environ.get("APPDATA") or os.path.expanduser("~")
    d = os.path.join(base, "shoko_loop")
    os.makedirs(d, exist_ok=True)
    p = os.path.join(d, SCRCPY_JAR)
    if _jar_ok(p):
        return p
    data = base64.b64decode(JAR_B64)
    if hashlib.sha256(data).hexdigest() != JAR_SHA256:
        raise RuntimeError("同梱のscrcpy-serverが壊れています")
    tmp = "%s.%d.tmp" % (p, os.getpid())
    with open(tmp, "wb") as f:
        f.write(data)
    for _ in range(10):                       # 別のソフトが一瞬つかんでいても、少し待ってやり直す
        try:
            os.replace(tmp, p)
            break
        except OSError:
            if _jar_ok(p):                    # すでに正しいファイルがあれば、それで足りる
                break
            time.sleep(0.2)
    try:
        os.remove(tmp)
    except OSError:
        pass
    if not _jar_ok(p):
        raise RuntimeError("scrcpy-serverを書き出せませんでした")
    return p


def _recv_exact(sock, n):
    buf = b""
    while len(buf) < n:
        c = sock.recv(n - len(buf))
        if not c:
            raise ConnectionError("scrcpyとの接続が切れました")
        buf += c
    return buf


class FastStream:
    """1台ぶんのscrcpy接続。映像(最新フレーム)と操作(タッチ)を担当する"""
    ACT_DOWN, ACT_UP, ACT_MOVE = 0, 1, 2
    TYPE_TOUCH = 2

    def __init__(self, serial, max_size=960, bitrate=2500000, max_fps=15):
        self.serial = serial
        self.max_size, self.bitrate, self.max_fps = max_size, bitrate, max_fps
        self.alive = False
        self.ready = threading.Event()
        self.frame = None          # av.VideoFrame(変換は欲しいときだけ行う)
        self.frame_t = 0.0
        self.size = (0, 0)
        self.err = ""
        self._video = None
        self._ctrl = None
        self._srv = None
        self._clock = threading.Lock()
        self._flock = threading.Lock()
        self.last_use = time.time()
        self.n_frames = 0

    # -- 接続
    def start(self):
        dev = _adbutils.adb.device(serial=self.serial)
        self.dev = dev
        remote = "/data/local/tmp/" + SCRCPY_JAR
        dev.sync.push(_jar_path(), remote)
        cmd = [
            "CLASSPATH=" + remote, "app_process", "/", "com.genymobile.scrcpy.Server", SCRCPY_VER,
            "log_level=info", "bit_rate=%d" % self.bitrate, "max_size=%d" % self.max_size,
            "max_fps=%d" % self.max_fps, "lock_video_orientation=-1", "tunnel_forward=true",
            "control=true", "display_id=0", "show_touches=false", "stay_awake=false",
            "clipboard_autosync=false", "send_frame_meta=false", "power_off_on_close=false",
        ]
        self._srv = dev.shell(cmd, stream=True)
        try:
            self._srv.read(10)            # サーバーが起動するのを待つ
        except Exception:
            pass
        last = None
        for _ in range(40):               # 最大4秒、接続を試す
            try:
                self._video = dev.create_connection(_adbutils.Network.LOCAL_ABSTRACT, "scrcpy")
                break
            except Exception as e:
                last = e
                time.sleep(0.1)
        else:
            raise ConnectionError("scrcpyサーバーに接続できません(%s)" % (last,))
        self._video.settimeout(5)
        if _recv_exact(self._video, 1) != b"\x00":
            raise ConnectionError("scrcpyの合図が違います")
        self._ctrl = dev.create_connection(_adbutils.Network.LOCAL_ABSTRACT, "scrcpy")
        name = _recv_exact(self._video, 64)
        w, h = struct.unpack(">HH", _recv_exact(self._video, 4))
        self.size = (w, h)
        self.alive = True
        threading.Thread(target=self._loop, daemon=True).start()
        return name

    def _loop(self):
        try:
            codec = _av.CodecContext.create("h264", "r")
            self._video.settimeout(3)
            while self.alive:
                try:
                    data = self._video.recv(0x10000)
                except socket.timeout:
                    continue
                if not data:
                    raise ConnectionError("映像が途切れました")
                for pk in codec.parse(data):
                    for fr in codec.decode(pk):
                        with self._flock:
                            self.frame = fr
                            self.frame_t = time.time()
                            self.size = (fr.width, fr.height)
                        self.n_frames += 1
                        self.ready.set()
        except Exception as e:
            if self.alive:
                self.err = "%s: %s" % (type(e).__name__, e)
        finally:
            self.alive = False

    def stop(self):
        self.alive = False
        for s in (self._ctrl, self._video):
            try:
                if s is not None:
                    s.close()
            except Exception:
                pass
        try:
            if self._srv is not None:
                self._srv.close()
        except Exception:
            pass

    # -- 画面
    def image(self):
        """最新のフレームをBGR画像にして返す。まだ無ければNone"""
        with self._flock:
            fr = self.frame
        if fr is None:
            return None
        return fr.to_ndarray(format="bgr24")

    # -- 操作(座標は、基準解像度REF_W x REF_Hのもの)
    def _touch(self, action, x, y):
        w, h = self.size
        px = int(max(0, min(w - 1, round(x * w / REF_W))))
        py = int(max(0, min(h - 1, round(y * h / REF_H))))
        pressure = 0 if action == self.ACT_UP else 0xFFFF
        msg = struct.pack(">BBqiiHHHi", self.TYPE_TOUCH, action, -1, px, py, w, h, pressure, 1)
        with self._clock:
            self._ctrl.sendall(msg)

    def tap(self, x, y):
        self._touch(self.ACT_DOWN, x, y)
        time.sleep(random.uniform(0.03, 0.07))
        self._touch(self.ACT_UP, x, y)

    def swipe(self, x1, y1, x2, y2, dur_ms):
        dur = max(0.05, dur_ms / 1000.0)
        steps = max(4, int(dur / 0.016))
        self._touch(self.ACT_DOWN, x1, y1)
        t0 = time.time()
        for i in range(1, steps + 1):
            k = i / float(steps)
            k = k * k * (3 - 2 * k)                 # 加減速(滑らかに)
            wait = t0 + dur * i / steps - time.time()
            if wait > 0:
                time.sleep(wait)
            self._touch(self.ACT_MOVE, x1 + (x2 - x1) * k, y1 + (y2 - y1) * k)
        self._touch(self.ACT_UP, x2, y2)


class FastRegistry:
    """全台のscrcpy接続をまとめて管理する。失敗してもツールは止めず、従来のADBに任せる"""

    def __init__(self):
        self.enabled = False
        self.adb = ""
        self.lock = threading.RLock()
        self.streams = {}          # serial -> FastStream
        self.starting = set()
        self.fail_until = {}       # serial -> 再挑戦してよい時刻
        self.fail_msg = {}
        self.checked = {}          # serial -> 最後に答え合わせした時刻
        self.logger = None
        self.ad_ok = {}            # serial -> adbutilsのシェルが使えるか
        self.reaper = None

    def configure(self, enabled, adb_path=None, logger=None):
        self.logger = logger or self.logger
        if adb_path:
            self.adb = adb_path
            if os.path.isabs(adb_path) and os.path.exists(adb_path):
                os.environ["ADBUTILS_ADB_PATH"] = adb_path      # 別のadbを勝手に起動して競合しないように
        on = bool(enabled) and fast_libs_ok() and not os.environ.get("SHOKO_NO_FAST")
        if on:
            try:
                _jar_path()                         # 先に1回だけ書き出しておく
            except Exception:
                pass
        if self.enabled and not on:
            self.stop_all()
        self.enabled = on
        if on and self.reaper is None:
            self.reaper = threading.Thread(target=self._reap, daemon=True)
            self.reaper.start()

    def _log(self, msg):
        try:
            if self.logger:
                self.logger("全体", msg)
        except Exception:
            pass

    def _reap(self):
        while True:
            time.sleep(10)
            now = time.time()
            with self.lock:
                for s, st in list(self.streams.items()):
                    if not st.alive or now - st.last_use > FAST_IDLE_STOP:
                        self.streams.pop(s, None)
                        st.stop()

    def stop_all(self):
        with self.lock:
            items = list(self.streams.values())
            self.streams.clear()
        for st in items:
            st.stop()

    def stop(self, serial):
        with self.lock:
            st = self.streams.pop(serial, None)
        if st:
            st.stop()

    def _bg_start(self, serial):
        try:
            st = FastStream(serial)
            st.start()
            if not st.ready.wait(6):
                raise TimeoutError("映像が届きません")
            with self.lock:
                old = self.streams.get(serial)
                self.streams[serial] = st
            if old:
                old.stop()
            self.fail_msg.pop(serial, None)
            self._log("%s 高速取得(scrcpy)につながりました %dx%d" % (serial.replace("emulator-", "emu"), st.size[0], st.size[1]))
        except Exception as e:
            msg = "%s: %s" % (type(e).__name__, e)
            self.fail_until[serial] = time.time() + FAST_RETRY_SEC
            if self.fail_msg.get(serial) != msg:
                self._log("%s 高速取得は使えません(従来のADBで動きます): %s" % (serial.replace("emulator-", "emu"), msg))
            self.fail_msg[serial] = msg
        finally:
            with self.lock:
                self.starting.discard(serial)

    def get(self, serial):
        """使えるストリームを返す。無ければ裏で接続を始めて、いまはNone(=従来のADB)を返す"""
        if not self.enabled:
            return None
        with self.lock:
            st = self.streams.get(serial)
            if st is not None:
                if st.alive and st.frame is not None:
                    st.last_use = time.time()
                    return st
                self.streams.pop(serial, None)
                st.stop()
            if serial in self.starting or time.time() < self.fail_until.get(serial, 0):
                return None
            self.starting.add(serial)
        threading.Thread(target=self._bg_start, args=(serial,), daemon=True).start()
        return None

    def bad(self, serial, why):
        """映像や操作がおかしいとき。接続を捨てて、しばらく従来のADBで動かす"""
        self.stop(serial)
        self.fail_until[serial] = time.time() + 15
        self._log("%s 高速取得をやり直します(%s)" % (serial.replace("emulator-", "emu"), why))

    # -- シェル(adbutils)
    def shell(self, serial, args, timeout=20):
        if not self.enabled or _adbutils is None or self.ad_ok.get(serial) is False:
            return None
        try:
            d = _adbutils.adb.device(serial=serial)
            out = d.shell(list(args), timeout=timeout)
            self.ad_ok[serial] = True
            return out.encode("utf-8", "ignore") if isinstance(out, str) else bytes(out)
        except Exception:
            if self.ad_ok.get(serial) is None:
                self.ad_ok[serial] = False
            return None


FAST = FastRegistry()


# ---------------------------------------------------------------- ミニ表示(枠なし・常に手前の小さな窓)
# データ入れ替えツールのミニ表示と同じ作り。tkinterが使えないときは、ブラウザ版のミニ表示にもどる。
try:
    import tkinter as tk
    NATIVE_MINI_OK = True
except Exception:                      # tkinterが入っていない環境
    tk = None
    NATIVE_MINI_OK = False

MINI_FONT = "Yu Gothic UI"
MINI_SIZE = 0.9          # ミニ表示全体の大きさ(1.0で前の大きさ)
MC = {"card": "#e9e9e9", "line": "#c9c9c9", "text": "#111111", "sub": "#6e6e6e", "muted": "#9c9c9c",
      "acc": "#111111", "acc_h": "#333333", "ok": "#111111",
      "gray": "#ffffff", "gray_h": "#f4f4f4", "field": "#ffffff",
      "cellbtn": "#ececec", "cellbtn_h": "#dddddd",
      "inst": ["#111111", "#4a4a4a", "#7a7a7a"]}      # 白・黒・グレー(濃さの違いで使い分ける)

_IMG = {}            # 描いた丸い図形の使い回し(Tkの窓ごとに作り直す)


def _bgr(h):
    return (int(h[5:7], 16), int(h[3:5], 16), int(h[1:3], 16))


def rr_img(w, h, r, fill, bg, border="", bw=0):
    """なめらか(アンチエイリアス)な角丸の図形を画像にして返す。cv2が無ければNone"""
    key = (w, h, r, fill, bg, border, bw)
    if key in _IMG:
        return _IMG[key]
    try:
        import base64 as _b64
        k = 4
        img = np.zeros((h * k, w * k, 3), np.uint8)
        img[:] = _bgr(bg)

        def rrect(x1, y1, x2, y2, rad, col):
            rad = max(0, min(rad, (x2 - x1) // 2, (y2 - y1) // 2))
            cv2.rectangle(img, (x1 + rad, y1), (x2 - rad, y2), col, -1)
            cv2.rectangle(img, (x1, y1 + rad), (x2, y2 - rad), col, -1)
            for cx, cy in ((x1 + rad, y1 + rad), (x2 - rad, y1 + rad), (x1 + rad, y2 - rad), (x2 - rad, y2 - rad)):
                cv2.circle(img, (cx, cy), rad, col, -1, cv2.LINE_8)
        if border and bw:
            rrect(0, 0, w * k - 1, h * k - 1, r * k, _bgr(border))
            rrect(bw * k, bw * k, w * k - 1 - bw * k, h * k - 1 - bw * k, max(1, r - bw) * k, _bgr(fill))
        else:
            rrect(0, 0, w * k - 1, h * k - 1, r * k, _bgr(fill))
        small = cv2.resize(img, (w, h), interpolation=cv2.INTER_AREA)
        ok, buf = cv2.imencode(".png", small)
        photo = tk.PhotoImage(data=_b64.b64encode(buf.tobytes()).decode("ascii"))
    except Exception:
        photo = None
    _IMG[key] = photo
    return photo


class MiniBtn(tk.Canvas if NATIVE_MINI_OK else object):
    """丸いボタン(なめらかな画像で描く)"""

    def __init__(self, parent, text, cmd, w, h, color, hover=None, fg="#ffffff", font=None, bg="#ffffff", radius=None,
                 border=""):
        super().__init__(parent, width=w, height=h, bg=bg, highlightthickness=0, bd=0, cursor="hand2")
        self.w, self.h, self.cmd = w, h, cmd
        self.text, self.color, self.hover, self.fg = text, color, hover or color, fg
        self.border = border
        self.bgc = bg
        self.font = font or (MINI_FONT, 9, "bold")
        self.r = radius if radius is not None else h // 2
        self._in = False
        self.bind("<Enter>", lambda e: self._set_in(True))
        self.bind("<Leave>", lambda e: self._set_in(False))
        self.bind("<ButtonRelease-1>", self._click)
        self.draw()

    def _set_in(self, v):
        self._in = v
        self.draw()

    def _click(self, e):
        if 0 <= e.x <= self.w and 0 <= e.y <= self.h and self.cmd:
            self.cmd()

    def draw(self):
        self.delete("all")
        col = self.hover if self._in else self.color
        r = max(2, min(self.r, self.h // 2, self.w // 2))
        img = rr_img(self.w, self.h, r, col, self.bgc, self.border, 2 if self.border else 0)
        if img is not None:
            self.create_image(0, 0, image=img, anchor="nw")
        else:                                           # cv2が無いとき(予備)
            x1, y1, x2, y2 = 1, 1, self.w - 1, self.h - 1
            pts = [x1 + r, y1, x2 - r, y1, x2, y1, x2, y1 + r, x2, y2 - r, x2, y2, x2 - r, y2,
                   x1 + r, y2, x1, y2, x1, y2 - r, x1, y1 + r, x1, y1]
            self.create_polygon(pts, smooth=True, fill=col, outline=self.border or "")
        self.create_text(self.w // 2, self.h // 2, text=self.text, fill=self.fg, font=self.font)

    def update_btn(self, text=None, color=None, hover=None, fg=None, border=None):
        ch = False
        for k, v in (("text", text), ("color", color), ("hover", hover), ("fg", fg), ("border", border)):
            if v is not None and getattr(self, k) != v:
                setattr(self, k, v)
                ch = True
        if ch:
            self.draw()


class RoundBox(tk.Canvas if NATIVE_MINI_OK else object):
    """角丸の枠。中身は .inner(Frame)に入れる"""

    def __init__(self, parent, w, h, r, fill, bg, padx, pady):
        super().__init__(parent, width=w, height=h, bg=bg, highlightthickness=0, bd=0)
        img = rr_img(w, h, r, fill, bg)
        if img is not None:
            self.create_image(0, 0, image=img, anchor="nw")
        else:
            self.configure(bg=fill)
        self.inner = tk.Frame(self, bg=fill)
        self.create_window(padx, pady, window=self.inner, anchor="nw", width=w - 2 * padx, height=h - 2 * pady)


class NativeMini:

    def __init__(self, ctrl, on_back, host=None):
        self.host = host                # 通常画面(tkinter)があるときは、その中の別窓として出す
        self.ctrl = ctrl
        self.on_back = on_back          # 「元に戻す」で呼ぶ(通常のブラウザ画面を開く)
        self.closing = False
        self.alive = False
        self.thread = None
        self.msg = ("", 0.0)            # 一時的なメッセージ(文, 消える時刻)
        self.sugg = []
        self.sel = -1
        self.pop = None

    def start(self):
        if self.host is not None:
            self.alive = True
            self.host.after(0, self._run_host)
            return
        self.thread = threading.Thread(target=self._run, daemon=True)
        self.thread.start()

    def _run_host(self):
        try:
            self.root = tk.Toplevel(self.host)
            self._build()
            self.root.after(400, self._tick)
        except Exception as e:
            self.alive = False
            self.ctrl.mini_active = False
            self.ctrl.log("全体", "ミニ表示を開けませんでした(%s)" % e)
            try:
                self.on_back()
            except Exception:
                pass

    def close(self):
        self.closing = True

    # ---- 窓の組み立て
    def _run(self):
        self.alive = True
        try:
            try:
                import ctypes
                ctypes.windll.shcore.SetProcessDpiAwareness(1)     # くっきり表示(Windows)
            except Exception:
                pass
            _IMG.clear()
            self.root = tk.Tk()
            self._build()
            self.root.after(400, self._tick)
            self.root.mainloop()
            self._release()
        except Exception as e:
            self.alive = False
            self.ctrl.log("全体", "ミニ表示を開けませんでした(%s)。ブラウザ版で開きます" % e)
            self.ctrl.mini_active = False
            try:
                open_app_window("http://127.0.0.1:%d/mini" % WEB_PORT, "870,165")
            except Exception:
                pass
            return
        self.alive = False

    def _release(self, clear=True):
        """Tkの部品は、作ったスレッド(このスレッド)の中で片付ける。別のスレッドで片付くと、Tkが異常終了する"""
        import gc
        for k in list(vars(self)):
            if k not in ("ctrl", "on_back", "closing", "alive", "thread", "msg", "W", "scale", "S", "F"):
                setattr(self, k, None)
        if clear:
            _IMG.clear()
        gc.collect()

    def _build(self):
        c = self.ctrl
        r = self.root
        r.withdraw()
        r.overrideredirect(True)
        try:
            r.attributes("-topmost", True)
        except Exception:
            pass
        r.configure(bg=MC["line"])
        try:
            self.scale = max(1.0, float(r.winfo_fpixels("1i")) / 96.0) * MINI_SIZE
        except Exception:
            self.scale = MINI_SIZE
        S = self.S = lambda v: int(round(v * self.scale))
        F = self.F = lambda size, bold=False: (MINI_FONT, max(7, int(round(size * MINI_SIZE))), "bold") if bold else (MINI_FONT, max(7, int(round(size * MINI_SIZE))))
        fr = self.fr = tk.Frame(r, bg=MC["card"])
        fr.pack(fill="both", expand=True, padx=1, pady=1)

        # 3列: 左=稼働数・クエスト・宝箱/絆・周回数 | 中=各台の設定(縦3段) | 右=全台開始・元に戻す
        body = tk.Frame(fr, bg=MC["card"])
        body.pack(fill="x", padx=S(14), pady=(S(12), 0))
        left = tk.Frame(body, bg=MC["card"])
        left.pack(side="left", fill="y")
        HEADH = S(30)         # 「稼働 ○/3台」の段の高さ
        mid = tk.Frame(body, bg=MC["card"])
        mid.pack(side="left", padx=(S(16), S(16)), pady=(HEADH, 0))
        right = tk.Frame(body, bg=MC["card"])
        right.pack(side="left", fill="y", pady=(HEADH + S(10), 0))
        RH = S(49)            # 1段の高さ(左と中は同じ高さで揃える)

        # --- 左: 0段目 稼働数
        head = tk.Frame(left, bg=MC["card"], height=HEADH, width=S(320))
        head.pack(fill="x")
        head.pack_propagate(False)
        self.grip = tk.Label(head, text="⠿", bg=MC["card"], fg=MC["sub"], font=F(13), cursor="fleur")
        self.grip.pack(side="left")
        self.info = tk.Label(head, text="", bg=MC["card"], fg=MC["text"], font=F(11, True), cursor="fleur", anchor="w")
        self.info.pack(side="left", padx=(S(4), 0))
        self.tab_btns = {}
        for key, label in (("other", "その他"), ("main", "周回")):
            tb = MiniBtn(head, label, (lambda kk=key: self._set_view(kk)), S(58), S(24), MC["acc"], MC["acc_h"], "#ffffff",
                         F(9, True), MC["card"])
            tb.pack(side="right", padx=(S(4), 0))
            self.tab_btns[key] = tb

        # 左の中身は「周回」用(lm)と「その他」用(lo)を切り替える
        lm = self.lm = tk.Frame(left, bg=MC["card"])
        lm.pack(fill="x")
        lo = self.lo = tk.Frame(left, bg=MC["card"])
        self.view = "main"

        # --- 左: 1段目 クエスト
        qrow = tk.Frame(lm, bg=MC["card"], height=RH, width=S(320))
        qrow.pack(fill="x")
        qrow.pack_propagate(False)
        self.hist_btn = MiniBtn(qrow, "最近 ▾", self._hist_menu, S(76), S(44), MC["gray"], MC["gray_h"], MC["text"],
                                F(10, True), MC["card"])
        self.hist_btn.pack(side="right", padx=(S(8), 0))
        ebox = RoundBox(qrow, S(236), S(44), S(22), MC["field"], MC["card"], S(18), S(8))
        ebox.pack(side="left", pady=S(2))
        self.ph = "クエスト名を入力"
        self.entry = tk.Entry(ebox.inner, bd=0, relief="flat", bg=MC["field"], fg=MC["muted"], font=F(12),
                              insertbackground=MC["text"], highlightthickness=0)
        self.entry.pack(fill="both", expand=True)
        self.entry.insert(0, self.ph)
        self.entry.bind("<Button-1>", lambda e: (self.entry.focus_force(), None)[1])
        self.entry.bind("<FocusIn>", self._e_in)
        self.entry.bind("<FocusOut>", lambda e: self.root.after(180, self._e_out))
        self.entry.bind("<KeyRelease>", self._e_key)
        self.entry.bind("<Return>", lambda e: self._e_enter())
        self.entry.bind("<Escape>", lambda e: self._close_pop())
        self.entry.bind("<Down>", lambda e: self._move_sel(1))
        self.entry.bind("<Up>", lambda e: self._move_sel(-1))

        # --- 左: 2段目 宝箱・絆確認
        trow = tk.Frame(lm, bg=MC["card"], height=RH, width=S(320))
        trow.pack(fill="x")
        trow.pack_propagate(False)
        self.b_item = MiniBtn(trow, "宝箱 OFF", self._toggle_item, S(116), S(44), MC["gray"], MC["gray_h"], MC["text"],
                              F(10, True), MC["card"])
        self.b_item.pack(side="left", pady=S(2))
        self.b_kz = MiniBtn(trow, "絆確認 OFF", self._toggle_kz, S(130), S(44), MC["gray"], MC["gray_h"], MC["text"],
                            F(10, True), MC["card"])
        self.b_kz.pack(side="left", padx=(S(8), 0), pady=S(2))

        # --- 左: 3段目 ホスト交代の周回数
        mrow = tk.Frame(lm, bg=MC["card"], height=RH, width=S(320))
        mrow.pack(fill="x")
        mrow.pack_propagate(False)
        tk.Label(mrow, text="ホスト交代", bg=MC["card"], fg=MC["sub"], font=F(10)).pack(side="left")
        self.b_minus = MiniBtn(mrow, "－", lambda: self._rot(-1), S(44), S(44), MC["gray"], MC["gray_h"], MC["text"],
                               F(12, True), MC["card"])
        self.b_minus.pack(side="left", padx=(S(10), 0))
        self.rot_lb = tk.Label(mrow, text="5", bg=MC["card"], fg=MC["text"], font=F(13, True), width=4)
        self.rot_lb.pack(side="left")
        self.b_plus = MiniBtn(mrow, "＋", lambda: self._rot(1), S(44), S(44), MC["gray"], MC["gray_h"], MC["text"],
                              F(12, True), MC["card"])
        self.b_plus.pack(side="left")
        tk.Label(mrow, text="周ごと", bg=MC["card"], fg=MC["sub"], font=F(10)).pack(side="left", padx=(S(6), 0))

        # --- 左(その他): 周回機能(1つだけON)
        self.mode_btns = []
        for k in range(3):
            fr_ = tk.Frame(lo, bg=MC["card"], height=RH, width=S(320))
            fr_.pack(fill="x")
            fr_.pack_propagate(False)
            mb_ = MiniBtn(fr_, "", (lambda kk=k: self._pick_mode(kk)), S(256), S(35), MC["gray"], MC["gray_h"], MC["text"],
                          F(8, True), MC["card"])
            mb_.pack(side="left", pady=S(7))
            self.mode_btns.append(mb_)
        self.qo_modes = []

        # --- 中: 各台(縦に3段)
        self.rows = []
        self.sbs = []
        for i in range(3):
            cell = RoundBox(mid, S(540), RH - S(4), S(22), MC["field"], MC["card"], S(12), S(3))
            cell.pack(pady=(0 if i == 0 else S(4), 0))
            inner = cell.inner
            bs = S(34)
            badge = tk.Canvas(inner, width=bs, height=bs, bg=MC["field"], highlightthickness=0, bd=0)
            bimg = rr_img(bs, bs, bs // 2, MC["inst"][i], MC["field"])      # なめらかな丸(数字の背景)
            if bimg is not None:
                badge.create_image(0, 0, image=bimg, anchor="nw")
            else:
                badge.create_oval(1, 1, bs - 1, bs - 1, fill=MC["inst"][i], outline="")
            badge.create_text(bs // 2, bs // 2, text=str(i + 1), fill="#ffffff", font=F(12, True))
            badge.pack(side="left")
            btns = []
            rbf = tk.Frame(inner, bg=MC["field"])
            rbf.pack(side="left")
            sb = MiniBtn(inner, "開始", (lambda ii=i: self._qo_row(ii)), S(62), S(30), MC["acc"], MC["acc_h"], "#ffffff",
                         F(9, True), MC["field"])
            sb.pack(side="left", padx=(S(8), 0))
            self.sbs.append(sb)
            qb = MiniBtn(inner, "開始", (lambda ii=i: self._qo_row(ii)), S(62), S(30), MC["acc"], MC["acc_h"], "#ffffff",
                         F(9, True), MC["field"])
            for role in (ROLE_HOST, ROLE_GUEST, ROLE_OFF):
                bt = MiniBtn(rbf, role, (lambda ii=i, rr=role: self._role(ii, rr)), S(72), S(38), MC["cellbtn"],
                             MC["cellbtn_h"], MC["sub"], F(10, True), MC["field"])
                bt.pack(side="left", padx=(S(8), 0))
                btns.append((role, bt))
            st = tk.Label(inner, text="", bg=MC["field"], fg=MC["sub"], font=F(10), anchor="w", cursor="fleur", width=1)
            st.pack(side="left", padx=(S(12), 0), fill="x", expand=True)
            self.rows.append((badge, btns, st, cell, inner, rbf, qb))

        # --- 右: 全台開始/停止、元に戻す
        self.big = MiniBtn(right, "全台開始", self._toggle_all, S(190), S(70), MC["acc"], MC["acc_h"], "#ffffff",
                           F(14, True), MC["card"])
        self.big.pack()
        MiniBtn(right, "元に戻す", self._back, S(190), S(44), MC["gray"], MC["gray_h"], MC["text"], F(10, True),
                MC["card"]).pack(pady=(S(8), 0))

        self.stat = tk.Label(fr, text="", bg=MC["card"], fg=MC["sub"], font=F(10), anchor="w", cursor="fleur")
        self.stat.pack(fill="x", padx=S(16), pady=(S(6), S(8)))

        # ドラッグで移動
        self.drag = {}

        def press(e):
            self.drag["x"], self.drag["y"] = e.x_root - r.winfo_x(), e.y_root - r.winfo_y()

        def move(e):
            if "x" in self.drag:
                r.geometry("+%d+%d" % (e.x_root - self.drag["x"], e.y_root - self.drag["y"]))

        def release(e):
            self.drag.clear()
            self._save_pos()
        widgets = [fr, body, left, mid, right, head, trow, mrow, qrow, self.grip, self.info, self.stat] + [x[2] for x in self.rows]
        for w in widgets:
            w.bind("<ButtonPress-1>", press)
            w.bind("<B1-Motion>", move)
            w.bind("<ButtonRelease-1>", release)

        r.update_idletasks()
        W = r.winfo_reqwidth()
        self.pw = W
        pos = c.cfg.get("mini_pos")
        sw, sh = r.winfo_screenwidth(), r.winfo_screenheight()
        h = r.winfo_reqheight()

        if isinstance(pos, (list, tuple)) and len(pos) == 2 and 0 <= pos[0] < sw - S(60) and 0 <= pos[1] < sh - S(60):
            x, y = int(pos[0]), int(pos[1])
        else:
            x, y = 0, sh - h - S(60)           # 初期位置: 画面の左下(タスクバーの上)
        r.geometry("%dx%d+%d+%d" % (W, h, max(0, x), max(0, y)))
        r.deiconify()
        r.lift()
        self._round_window(W, h)
        self._refresh(force=True)

    def _round_window(self, w, h):
        """窓の四隅を丸くする(Windowsのみ。失敗しても見た目が四角いだけ)"""
        if sys.platform != "win32":
            return
        try:
            import ctypes
            r = self.root
            r.update_idletasks()
            u, g = ctypes.windll.user32, ctypes.windll.gdi32
            hwnd = u.GetParent(r.winfo_id()) or r.winfo_id()
            rad = self.S(40)
            rgn = g.CreateRoundRectRgn(0, 0, r.winfo_width() + 1, r.winfo_height() + 1, rad, rad)
            u.SetWindowRgn(hwnd, rgn, True)
        except Exception:
            pass

    # ---- 操作
    def _save_pos(self):
        try:
            self.ctrl.cfg["mini_pos"] = [int(self.root.winfo_x()), int(self.root.winfo_y())]
            save_config(self.ctrl.cfg)
        except Exception:
            pass

    def _flash(self, text, sec=3.0):
        self.msg = (text, time.time() + sec)

    def _back(self):
        self._save_pos()
        self.closing = True
        if self.host is not None:
            self.on_back()
        else:
            threading.Thread(target=self.on_back, daemon=True).start()

    def _role(self, i, role):
        r = self.ctrl.set_role(i, role)
        if not r.get("ok"):
            self._flash(r.get("msg", "変更できません"))
        self._refresh(force=True)

    def _set_view(self, v):
        """周回 / その他 の切り替え(左の中身と、各台のボタンが入れ替わる)"""
        if v == self.view:
            return
        self.view = v
        if v == "other":
            self.lm.pack_forget()
            self.lo.pack(fill="x")
        else:
            self.lo.pack_forget()
            self.lm.pack(fill="x")
        for (badge, btns, st, cell, inner, rbf, qb), sb in zip(self.rows, self.sbs):
            if v == "other":
                rbf.pack_forget()
                sb.pack_forget()
                qb.pack(side="left", padx=(self.S(8), 0), before=st)
            else:
                qb.pack_forget()
                rbf.pack(side="left", before=st)
                sb.pack(side="left", padx=(self.S(8), 0), before=st)
        self._refresh(force=True)

    def _pick_mode(self, k):
        if k >= len(self.qo_modes):
            return
        m = self.qo_modes[k]
        cur = self.ctrl.cfg.get("qo_mode", "")
        r = self.ctrl.set_qo_mode("" if cur == m["id"] else m["id"])
        if r.get("msg"):
            self._flash(r["msg"])
        self._refresh(force=True)

    def _qo_row(self, i):
        if self.ctrl.running(i):
            r = self.ctrl.stop(i)
        elif self.view == "other":
            r = self.ctrl.start_quest_only([i])
        else:
            r = self.ctrl.start(i)
        if r.get("msg"):
            self._flash(r["msg"])
        self.root.after(300, lambda: self._refresh(force=True))

    def _toggle_all(self):
        if self.view == "other":
            busy = any(w.quest_only and w.is_alive() for w in list(self.ctrl.workers.values()))
            r = self.ctrl.stop_quest_only() if busy else self.ctrl.start_quest_only([0, 1, 2])
            if r.get("msg"):
                self._flash(r["msg"])
            self.root.after(300, lambda: self._refresh(force=True))
            return
        any_run = any(self.ctrl.running(i) for i in range(3))
        r = self.ctrl.stop_all() if any_run else self.ctrl.start_all()
        if r.get("msg"):
            self._flash(r["msg"])
        self.root.after(300, lambda: self._refresh(force=True))

    def _toggle_item(self):
        self.ctrl.set_item(not self.ctrl.cfg.get("item_on"))
        self._refresh(force=True)

    def _toggle_kz(self):
        self.ctrl.set_kizuna(not self.ctrl.cfg.get("kizuna_on"))
        self._refresh(force=True)

    def _rot(self, d):
        n = int(self.ctrl.cfg.get("rotate_n", 5)) + d
        self.ctrl.set_rotate(max(0, min(99, n)))
        self._refresh(force=True)

    # ---- クエストの選択
    def _pick(self, monster, attr="", diff=""):
        self.ctrl.set_monster(monster, attr, diff)
        self._close_pop()
        self.entry.delete(0, "end")
        self.entry.insert(0, monster)
        self.entry.configure(fg=MC["text"])
        self.fr.focus_set()
        self._flash("選択: " + monster)

    def _e_in(self, e):
        if self.entry.get() == self.ph:
            self.entry.delete(0, "end")
            self.entry.configure(fg=MC["text"])
        else:
            self.entry.select_range(0, "end")
        self._suggest()

    def _e_out(self):
        try:
            if self.root.focus_get() is not self.entry:
                self._close_pop()
                self._sync_entry(force=True)
        except Exception:
            pass

    def _e_key(self, e):
        if e.keysym in ("Return", "Escape", "Down", "Up", "Tab", "Shift_L", "Shift_R", "Control_L", "Control_R"):
            return
        self._suggest()

    def _candidates(self):
        txt = self.entry.get().strip()
        if txt == self.ph:
            txt = ""
        k = _norm_kana(txt)
        qs = self.ctrl.quests
        hits = [q for q in qs if not k or k in _norm_kana(q["monster"])]
        out = hits[:30]
        if txt and not any(q["monster"] == txt for q in qs):     # 一覧に無い名前は、最後の候補として「そのまま検索」
            out.append({"monster": txt, "attr": "", "diff": "", "free": True})
        return out

    def _suggest(self):
        S = self.S
        self.sugg = self._candidates()
        self.sel = 0 if self.sugg else -1
        if not self.sugg:
            self._close_pop()
            return
        rh = self.rowh = S(34)
        shown = min(8, len(self.sugg))
        w = max(S(320), self.entry.winfo_width() + S(8))
        if self.pop is None:
            p = self.pop = tk.Toplevel(self.root)
            p.overrideredirect(True)
            try:
                p.attributes("-topmost", True)
            except Exception:
                pass
            p.configure(bg=MC["line"])
            self.pcv = tk.Canvas(p, bd=0, highlightthickness=0, bg="#ffffff")
            self.pcv.pack(fill="both", expand=True, padx=1, pady=1)
            self.pcv.bind("<Button-1>", lambda e: self._pick_idx(int(self.pcv.canvasy(e.y) // self.rowh)))
            self.pcv.bind("<Motion>", lambda e: self._set_sel(int(self.pcv.canvasy(e.y) // self.rowh), False))
            self.pcv.bind("<MouseWheel>", lambda e: self.pcv.yview_scroll(int(-e.delta / 120) * 2, "units"))
        cv = self.pcv
        cv.delete("all")
        self.prow, self._pimgs = [], []
        fn, fb = self.F(10), self.F(8, True)
        iw = w - 2
        for k, q in enumerate(self.sugg):
            y = k * rh
            rect = cv.create_rectangle(0, y, iw, y + rh, fill="#ffffff", outline="")
            x = S(10)
            if q.get("free"):
                cv.create_text(x + S(8), y + rh // 2, text="✎", fill="#666", font=fn)
                nm = "「%s」でそのまま検索" % q["monster"]
            else:
                try:
                    im = attr_img(q.get("attr"), S(22)) if q.get("attr") else None
                except Exception:
                    im = None
                if im is not None:
                    self._pimgs.append(im)
                    cv.create_image(x + S(2), y + rh // 2, image=im, anchor="w")
                nm = q["monster"]
            name = cv.create_text(x + S(36), y + rh // 2, text=nm, anchor="w", fill=MC["text"], font=fn)
            bd = brect = None
            if q.get("diff") and not q.get("free"):
                bd = cv.create_text(iw - S(14), y + rh // 2, text=q["diff"], anchor="e", fill="#444", font=fb)
                bb = cv.bbox(bd)
                brect = cv.create_rectangle(bb[0] - S(6), bb[1] - S(2), bb[2] + S(6), bb[3] + S(2), fill="#ececec", outline="")
                cv.tag_raise(bd, brect)
            self.prow.append((rect, name, brect, bd))
        cv.configure(scrollregion=(0, 0, iw, len(self.sugg) * rh))
        cv.yview_moveto(0)
        h = shown * rh + 2
        self.sel = -1
        self._set_sel(0, False)
        x = self.entry.winfo_rootx() - S(4)
        y = self.entry.winfo_rooty() + self.entry.winfo_height() + S(8)
        self.pop.geometry("%dx%d+%d+%d" % (w, h, x, y))
        self.pop.lift()

    def _set_sel(self, k, scroll=True):
        if not self.prow or not (0 <= k < len(self.prow)):
            return
        old = self.sel
        if old == k and not scroll:
            return
        self.sel = k
        cv = self.pcv
        for idx, on in ((old, False), (k, True)):
            if 0 <= idx < len(self.prow):
                rect, name, brect, bd = self.prow[idx]
                cv.itemconfigure(rect, fill="#111111" if on else "#ffffff")
                cv.itemconfigure(name, fill="#ffffff" if on else MC["text"])
                if brect:
                    cv.itemconfigure(brect, fill="#3a3a3a" if on else "#ececec")
                    cv.itemconfigure(bd, fill="#eeeeee" if on else "#444444")
        if scroll:
            tot = max(1, len(self.sugg) * self.rowh)
            top, bot = cv.yview()
            y0, y1 = k * self.rowh / tot, (k + 1) * self.rowh / tot
            if y0 < top:
                cv.yview_moveto(y0)
            elif y1 > bot:
                cv.yview_moveto(y1 - (bot - top))

    def _close_pop(self):
        if self.pop is not None:
            try:
                self.pop.destroy()
            except Exception:
                pass
            self.pop = None
        self.sugg, self.sel, self.prow = [], -1, []

    def _move_sel(self, d):
        if not self.sugg or self.pop is None:
            return "break"
        self._set_sel(max(0, min(len(self.sugg) - 1, self.sel + d)))
        return "break"

    def _pick_idx(self, idx):
        try:
            q = self.sugg[idx]
        except Exception:
            return
        self._pick(q["monster"], q.get("attr", ""), q.get("diff", ""))

    def _e_enter(self):
        if self.sugg and 0 <= self.sel < len(self.sugg):
            q = self.sugg[self.sel]
            self._pick(q["monster"], q.get("attr", ""), q.get("diff", ""))
        else:
            txt = self.entry.get().strip()
            if txt and txt != self.ph:
                self._pick(txt)

    def _hist_menu(self):
        m = tk.Menu(self.root, tearoff=0, font=self.F(10))
        hist = list(self.ctrl.history)[:5]
        if not hist:
            m.add_command(label="(履歴はありません)", state="disabled")
        for h in hist:
            lab = h["monster"] + ("(%s)" % h["diff"] if h.get("diff") else "")
            m.add_command(label=lab, command=(lambda hh=h: self._pick(hh["monster"], hh.get("attr", ""), hh.get("diff", ""))))
        try:
            m.tk_popup(self.hist_btn.winfo_rootx(), self.hist_btn.winfo_rooty() + self.hist_btn.winfo_height())
        finally:
            m.grab_release()

    def _sync_entry(self, force=False):
        """入力中でなければ、いま選ばれているクエスト名を表示する"""
        try:
            if not force and self.root.focus_get() is self.entry:
                return
        except Exception:
            pass
        cur = self.ctrl.cfg.get("monster", "")
        want = cur if cur else self.ph
        if self.entry.get() != want:
            self.entry.delete(0, "end")
            self.entry.insert(0, want)
        self.entry.configure(fg=MC["text"] if cur else MC["muted"])

    # ---- 表示の更新
    def _tick(self):
        if self.closing or self.ctrl.quit_ev.is_set():
            self._close_pop()
            try:
                self.root.destroy()
            except Exception:
                pass
            if self.host is not None:
                self.alive = False
                self._release(clear=False)
            return
        try:
            self._refresh()
        except Exception:
            pass
        self.root.after(500, self._tick)

    def _refresh(self, force=False):
        c = self.ctrl
        s = c.state(local=True)
        run = [x for x in s["instances"] if x["running"]]
        mon = s.get("monster") or ""
        self.info.configure(text="稼働 %d/3台%s" % (len(run), (" ・ " + (mon if len(mon) <= 7 else mon[:6] + "…")) if mon else ""))
        for k, tb in self.tab_btns.items():
            sel = (k == self.view)
            tb.update_btn(color=MC["acc"] if sel else MC["gray"], hover=MC["acc_h"] if sel else MC["gray_h"],
                          fg="#ffffff" if sel else MC["sub"])
        self.qo_modes = s.get("qo_modes") or []
        qo_busy = any(x.get("qo") and x["running"] for x in s["instances"])
        for k, mb_ in enumerate(self.mode_btns):
            if k < len(self.qo_modes):
                m = self.qo_modes[k]
                on = (s.get("qo_mode") == m["id"])
                mb_.update_btn(text="%s  %s" % (m["name"], "ON" if on else "OFF"), color=MC["acc"] if on else MC["gray"],
                               hover=MC["acc_h"] if on else MC["gray_h"],
                               fg="#ffffff" if on else (MC["muted"] if qo_busy else MC["text"]))
        for i, it in enumerate(s["instances"]):
            badge, btns, st, cell, inner, rbf, qb = self.rows[i]
            for role, b in btns:
                on = (it["role"] == role)
                b.update_btn(color=MC["inst"][i] if on else MC["cellbtn"], hover=MC["inst"][i] if on else MC["cellbtn_h"],
                             fg="#ffffff" if on else MC["sub"])
            if self.view == "other":
                txt = (it["status"] if it.get("qo") else "周回中のため使えません") if it["running"] else (it.get("qo_last") or "待機中")
                if it["running"]:
                    qb.update_btn(text="停止" if it.get("qo") else "周回中", color="#ffffff" if it.get("qo") else MC["cellbtn"],
                                  hover=MC["gray_h"] if it.get("qo") else MC["cellbtn"],
                                  fg=MC["text"] if it.get("qo") else MC["muted"], border=MC["text"] if it.get("qo") else "")
                else:
                    has = bool(s.get("qo_mode"))
                    qb.update_btn(text="開始", color=MC["acc"] if has else MC["cellbtn"], hover=MC["acc_h"] if has else MC["cellbtn"],
                                  fg="#ffffff" if has else MC["muted"], border="")
            else:
                txt = (it["status"] + ("(%d周)" % it["lap"] if it["lap"] else "")) if it["running"] else "待機中"
                sb = self.sbs[i]
                if it["running"]:
                    sb.update_btn(text="停止", color="#ffffff", hover=MC["gray_h"], fg=MC["text"], border=MC["text"])
                else:
                    off = (it["role"] == ROLE_OFF)
                    sb.update_btn(text="開始", color=MC["cellbtn"] if off else MC["acc"], hover=MC["cellbtn"] if off else MC["acc_h"],
                                  fg=MC["muted"] if off else "#ffffff", border="")
            lim = 30 if self.view == "other" else 17
            st.configure(text=txt if len(txt) <= lim else txt[:lim - 1] + "…", fg=MC["text"] if it["running"] else MC["sub"])
        anyrun = qo_busy if self.view == "other" else bool(run)
        self.big.update_btn(text="全台停止" if anyrun else "全台開始", color="#ffffff" if anyrun else MC["acc"],
                            hover=MC["gray"] if anyrun else MC["acc_h"], fg=MC["text"] if anyrun else "#ffffff",
                            border=MC["text"] if anyrun else "")
        on = bool(s.get("item_on"))
        self.b_item.update_btn(text="宝箱 ON" if on else "宝箱 OFF", color=MC["acc"] if on else MC["gray"],
                               hover=MC["acc_h"] if on else MC["gray_h"], fg="#ffffff" if on else MC["text"])
        kz = bool(s.get("kizuna_on"))
        self.b_kz.update_btn(text="絆確認 ON" if kz else "絆確認 OFF", color=MC["acc"] if kz else MC["gray"],
                             hover=MC["acc_h"] if kz else MC["gray_h"], fg="#ffffff" if kz else MC["text"])
        n = int(s.get("rotate_n", 0))
        self.rot_lb.configure(text=str(n) if n else "なし")
        if time.time() < self.msg[1]:
            self.stat.configure(text="● " + self.msg[0], fg=MC["text"])
        elif run:
            i = s["instances"].index(run[0])
            self.stat.configure(text="● %d台目 %s" % (i + 1, run[0]["status"]), fg=MC["text"])
        else:
            self.stat.configure(text="● 停止中", fg=MC["sub"])
        self._sync_entry()


# ---------------------------------------------------------------- 自動更新(GitHubから新しい版を取ってくる)
# exeは「ランチャー」版(.pyを読み込んで動くもの)のときだけ、.pyを自分で置き換えられる。
UPDATE_BASE = "https://raw.githubusercontent.com/NEMUi999/monst-tools/main/"
UPDATE_NAME = "shoko_loop"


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


# ---------------------------------------------------------------- 属性アイコン(PNG)
ATTR_PNG = {
 "火": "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",
 "水": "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",
 "木": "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",
 "光": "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",
 "闇": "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",
}


# ---------------------------------------------------------------- PC用の通常画面(tkinter)
# スマホ用のWeb画面(ui.html)とは別物。PCではこの画面を使う(Edgeは使わない)。
# 操作はControllerのメソッドを直接呼ぶ。時間がかかるものは別スレッドで実行して、結果だけ画面に戻す。
try:
    import tkinter.font as tkfont
except Exception:
    tkfont = None

GBG = "#f1f1f1"          # 窓の背景
GCARD = "#ffffff"        # カード
GLINE = "#d4d4d4"        # 枠線
ATTR_COL = {"火": "#E5484D", "水": "#2F80ED", "木": "#12A150", "光": "#D99A00", "闇": "#7C3AED"}
ATTRS = ["火", "水", "木", "光", "闇"]
CIRC = ["①", "②", "③"]
# 動きは短く・減速して止まる。OSの「動きを減らす」や設定のOFFにも従う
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


def btn_radius(h, r=None):
    """ボタンの角の丸み。長丸にはせず、高さの約3割(6〜12px程度)に抑える"""
    cap = int(h * 0.30) + 1
    return max(2, min(cap, r if r else cap))


BTN = {   # 種類: (色, ホバー, 文字, 枠)
    "gray": ("#ffffff", "#f0f0f0", "#333333", "#cfcfcf"),
    "dark": ("#111111", "#333333", "#ffffff", ""),
    "soft": ("#e6e6e6", "#d8d8d8", "#222222", ""),
    "stop": ("#4a4a4a", "#333333", "#ffffff", ""),
    "off": ("#ececec", "#ececec", "#9a9a9a", ""),
}


def app_icon_path(name):
    """アイコン(.ico)の場所を探す(exeに同梱 → exeのフォルダ → .pyのフォルダ)"""
    dirs = [getattr(sys, "_MEIPASS", ""), os.path.dirname(os.path.abspath(sys.executable)),
            os.path.dirname(os.path.abspath(globals().get("__file__") or "."))]
    for d in dirs:
        p = os.path.join(d, name + ".ico") if d else ""
        if p and os.path.isfile(p):
            return p
    return ""


def attr_img(attr, px):
    """属性アイコン(丸い色つき)を、指定の大きさの画像にして返す。無ければNone"""
    key = ("attr", attr, px)
    if key in _IMG:
        return _IMG[key]
    photo = None
    try:
        import base64 as _b64
        raw = np.frombuffer(_b64.b64decode(ATTR_PNG[attr]), np.uint8)
        im = cv2.imdecode(raw, cv2.IMREAD_UNCHANGED)
        im = cv2.resize(im, (px, px), interpolation=cv2.INTER_AREA)
        ok, buf = cv2.imencode(".png", im)
        photo = tk.PhotoImage(data=_b64.b64encode(buf.tobytes()).decode("ascii"))
    except Exception:
        photo = None
    _IMG[key] = photo
    return photo


def _hex2rgb(h):
    return [int(h[1:3], 16), int(h[3:5], 16), int(h[5:7], 16)]


def _rgb2hex(c):
    return "#%02x%02x%02x" % tuple(max(0, min(255, int(round(v)))) for v in c)


class AnimBtn(MiniBtn if NATIVE_MINI_OK else object):
    """丸いボタン。マウスを乗せる・押す・状態が変わるとき、色がなめらかに移り変わる。文字の左に小さな絵も付けられる"""

    def __init__(self, parent, text, cmd, w, h, color, hover, fg, font, bg, border="", icon=None):
        self.icon = icon
        self._job = None
        self._press = False
        self._cur = _hex2rgb(color)
        self._curfg = _hex2rgb(fg)
        super().__init__(parent, text, cmd, w, h, color, hover, fg, font, bg=bg, border=border)
        self.bind("<ButtonPress-1>", self._down)
        self.bind("<ButtonRelease-1>", self._up, add="+")

    def _target(self):
        base = _hex2rgb(self.hover if self._in else self.color)
        if self._press:
            base = [v * 0.86 for v in base]
        return base

    def _down(self, e):
        self._press = True
        self._kick()

    def _up(self, e):
        self._press = False
        self._kick()

    def _set_in(self, v):
        self._in = v
        if not v:
            self._press = False
        self._kick()

    def update_btn(self, text=None, color=None, hover=None, fg=None, border=None):
        ch = False
        for k, v in (("text", text), ("color", color), ("hover", hover), ("fg", fg), ("border", border)):
            if v is not None and getattr(self, k) != v:
                setattr(self, k, v)
                ch = True
        if ch:
            self._kick()
            if text is not None:
                self.draw()

    def _kick(self):
        if REDUCED["on"]:
            self._cur, self._curfg = list(self._target()), list(_hex2rgb(self.fg))
            self.draw()
            return
        if self._job is None:
            self._job = self.after(16, self._step)

    def _step(self):
        self._job = None
        t, tf = self._target(), _hex2rgb(self.fg)
        done = True
        for cur, tgt in ((self._cur, t), (self._curfg, tf)):
            for i in range(3):
                d = tgt[i] - cur[i]
                if abs(d) > 2:
                    cur[i] += d * 0.38
                    done = False
                else:
                    cur[i] = tgt[i]
        self.draw()
        if not done:
            self._job = self.after(16, self._step)

    def draw(self):
        self.delete("all")
        col = _rgb2hex(self._cur)
        fg = _rgb2hex(self._curfg)
        r = btn_radius(self.h, self.r)
        pi = 2 if self._press else 0                      # 押している間は、ほんの少し縮む
        img = rr_img(self.w - 2 * pi, self.h - 2 * pi, r, col, self.bgc, self.border, 2 if self.border else 0)
        if img is not None:
            self.create_image(pi, pi, image=img, anchor="nw")
        ic = self.icon
        if ic is not None:
            tw = tkfont.Font(font=self.font).measure(self.text)
            gap = 6
            x0 = (self.w - (ic.width() + gap + tw)) // 2
            self.create_image(x0, self.h // 2, image=ic, anchor="w")
            self.create_text(x0 + ic.width() + gap, self.h // 2, text=self.text, fill=fg, font=self.font, anchor="w")
        else:
            self.create_text(self.w // 2, self.h // 2, text=self.text, fill=fg, font=self.font)


def card_img(w, h, r, fill, bg, border, shadow=True):
    """やわらかい影つきの角丸カードの画像(なめらか)。cv2が無ければNone"""
    try:
        import base64 as _b64
        k = 3
        W, H = w * k, h * k
        m = 5 * k                                   # 影のぶんの余白
        mask = np.zeros((H, W), np.uint8)

        def rrect(img, x1, y1, x2, y2, rad, val):
            rad = max(0, min(rad, (x2 - x1) // 2, (y2 - y1) // 2))
            cv2.rectangle(img, (x1 + rad, y1), (x2 - rad, y2), val, -1)
            cv2.rectangle(img, (x1, y1 + rad), (x2, y2 - rad), val, -1)
            for cx, cy in ((x1 + rad, y1 + rad), (x2 - rad, y1 + rad), (x1 + rad, y2 - rad), (x2 - rad, y2 - rad)):
                cv2.circle(img, (cx, cy), rad, val, -1)
        base = np.zeros((H, W, 3), np.float32)
        base[:] = _bgr(bg)
        if shadow:
            sh = np.zeros((H, W), np.uint8)
            rrect(sh, m, m + 2 * k, W - 1 - m, H - 1 - m + 2 * k, r * k, 255)
            sh = cv2.GaussianBlur(sh, (0, 0), 3.2 * k).astype(np.float32) / 255.0 * 0.10   # 影は控えめに
            base *= (1.0 - sh[:, :, None])
        out = base.astype(np.uint8)
        card = np.zeros((H, W), np.uint8)
        rrect(card, m, m, W - 1 - m, H - 1 - m, r * k, 255)
        inner = np.zeros((H, W), np.uint8)
        bw = 1 * k
        rrect(inner, m + bw, m + bw, W - 1 - m - bw, H - 1 - m - bw, max(1, r - 1) * k, 255)
        for msk, col in ((card, border or fill), (inner, fill)):
            a = (cv2.GaussianBlur(msk, (0, 0), 0.6).astype(np.float32) / 255.0)[:, :, None]
            out = (out * (1 - a) + np.array(_bgr(col), np.float32) * a).astype(np.uint8)
        small = cv2.resize(out, (w, h), interpolation=cv2.INTER_AREA)
        ok, buf = cv2.imencode(".png", small)
        photo = tk.PhotoImage(data=_b64.b64encode(buf.tobytes()).decode("ascii"))
    except Exception:
        photo = None
    return photo                                      # 使い回さない(持ち主のカードが自分で持っておく)


class RCard(tk.Canvas if NATIVE_MINI_OK else object):
    """角丸でやわらかい影つきの枠(中身は .inner に入れる)。中身の高さに合わせて伸びる"""

    def __init__(self, parent, bg, fill=GCARD, border="#dcdcdc", radius=18, stretch=False, shadow=True):
        super().__init__(parent, bg=bg, highlightthickness=0, bd=0, height=20)
        self.stretch = stretch
        self.page_bg, self.fill, self.border, self.rad, self.shadow = bg, fill, border, radius, shadow
        self.pad = radius // 3 + 1 + (5 if shadow else 0)
        self.inner = tk.Frame(self, bg=fill)
        self.win = self.create_window(self.pad, self.pad, window=self.inner, anchor="nw")
        self._key = None
        self._wh = (0, 0)
        self.bind("<Configure>", self._cfg)
        self.inner.bind("<Configure>", self._inner_cfg)

    def _inner_cfg(self, e):
        if self.stretch:
            return
        h = e.height + 2 * self.pad
        if int(self.cget("height")) != h:
            self.configure(height=h)
            self.after_idle(self._redraw)

    def _redraw(self):
        try:
            w, h = self.winfo_width(), self.winfo_height()
        except Exception:
            return
        if w > 20 and h > 10 and (w, h) != self._wh:
            self._wh = (w, h)
            self._draw(w, h)

    def _cfg(self, e):
        self.itemconfigure(self.win, width=max(10, e.width - 2 * self.pad))
        if self.stretch:
            self.itemconfigure(self.win, height=max(10, e.height - 2 * self.pad))
        if (e.width, e.height) != self._wh and e.width > 20 and e.height > 10:
            self._wh = (e.width, e.height)
            self._draw(e.width, e.height)

    def _draw(self, w, h):
        ck = getattr(self, "cache", None)
        img = ck.get((w, h)) if ck is not None else None
        if img is None:
            img = card_img(w, h, self.rad, self.fill, self.page_bg, self.border, self.shadow)
            if ck is not None and len(ck) < 24:
                ck[(w, h)] = img
        self._photo = img                                  # 参照を持っておかないと、画像が消えてしまう
        self.delete("bg")
        if img is not None:
            self.create_image(0, 0, image=img, anchor="nw", tags="bg")
            self.tag_lower("bg")


class Seg(tk.Canvas if NATIVE_MINI_OK else object):
    """ひとつの長丸の中に並ぶ切り替えボタン。選んだものへ黒い丸がスライドして動く"""

    def __init__(self, parent, options, cmd, seg_w, h, font, bg):
        self.options, self.cmd, self.font = options, cmd, font
        self.sw, self.h, self.bgc = seg_w, h, bg
        self.value, self.locked = None, False
        self.pos = None                    # 黒い丸の今の位置(x)
        self._job = None
        super().__init__(parent, width=seg_w * len(options) + 4, height=h, bg=bg, highlightthickness=0, bd=0, cursor="hand2")
        self.bind("<ButtonRelease-1>", self._click)
        self.draw()

    def _x(self, value):
        return 2 + self.options.index(value) * self.sw if value in self.options else None

    def set(self, value, locked=False):
        if (value, locked) == (self.value, self.locked):
            return
        first = self.value is None
        self.value, self.locked = value, locked
        tx = self._x(value)
        if self.pos is None or first or tx is None or REDUCED["on"]:
            self.pos = tx
            self.draw()
        else:
            self._slide()

    def _slide(self):
        if self._job is None:
            self._job = self.after(14, self._anim)

    def _anim(self):
        self._job = None
        tx = self._x(self.value)
        if tx is None or self.pos is None or REDUCED["on"]:
            self.pos = tx
            self.draw()
            return
        d = tx - self.pos
        if abs(d) < 1.5:
            self.pos = tx
        else:
            self.pos += d * 0.32
            self._job = self.after(14, self._anim)
        self.draw()

    def _click(self, e):
        i = (e.x - 2) // self.sw
        if 0 <= i < len(self.options) and self.cmd:
            self.cmd(self.options[i])

    def draw(self):
        self.delete("all")
        W = self.sw * len(self.options) + 4
        track = rr_img(W, self.h, btn_radius(self.h), "#e4e4e4", self.bgc)
        if track is not None:
            self.create_image(0, 0, image=track, anchor="nw")
        if self.pos is not None:
            pill = rr_img(self.sw, self.h - 4, max(2, btn_radius(self.h) - 2), "#111111", "#e4e4e4")
            if pill is not None:
                self.create_image(int(round(self.pos)), 2, image=pill, anchor="nw")
        for i, o in enumerate(self.options):
            x = 2 + i * self.sw
            near = self.pos is not None and abs(self.pos - x) < self.sw * 0.5
            fg = "#ffffff" if near else ("#b5b5b5" if self.locked else "#444444")
            self.create_text(x + self.sw // 2, self.h // 2, text=o, fill=fg, font=self.font)


class Flow(tk.Frame if NATIVE_MINI_OK else object):
    """部品を左から並べて、入りきらなければ次の行に折り返す"""

    def __init__(self, parent, bg, gap=6):
        super().__init__(parent, bg=bg)
        self.gap = gap
        self.items = []
        self.bind("<Configure>", lambda e: self.layout(e.width))

    def set_items(self, widgets):
        for w in self.items:
            w.destroy()
        self.items = list(widgets)
        self.layout(self.winfo_width())

    def layout(self, width):
        if width < 20:
            return
        x = y = rowh = 0
        for w in self.items:
            w.update_idletasks()
            ww, wh = w.winfo_reqwidth(), w.winfo_reqheight()
            if x and x + ww > width:
                x, y, rowh = 0, y + rowh + self.gap, 0
            w.place(x=x, y=y)
            x += ww + self.gap
            rowh = max(rowh, wh)
        h = y + rowh
        if int(self.cget("height") or 0) != h:
            self.configure(height=h)


class MainGui:
    def __init__(self, ctrl):
        REDUCED["on"] = bool(ctrl.cfg.get("reduce_motion")) or os_reduced_motion()
        self.ctrl = ctrl
        self.q = queue.Queue()
        self.S = lambda v: v
        self.s = None
        self.tab = "main"
        self.f_attr = ""
        self.f_diff = ""
        self.pop = None
        self.sugg = []
        self.sel = -1
        self.toast_until = 0
        self.qrev = -1
        self.sig = {}
        self.upd_busy = False
        self.mini_on = False

    # ------------------------------------------------------------ 部品
    def font(self, size, bold=False):
        if bold:
            semi = getattr(self, "semi", "")
            return (semi, size) if semi else (MINI_FONT, size, "bold")
        return (MINI_FONT, size)

    def btn(self, parent, text, cmd, kind="gray", w=None, h=30, size=10, bold=True, icon=None):
        S = self.S
        col, hov, fg, bd = BTN[kind]
        f = self.font(size, bold)
        if w is None:
            w = tkfont.Font(font=f).measure(text) + S(30) + ((icon.width() + 6) if icon else 0)
        return AnimBtn(parent, text, cmd, w, S(h), col, hov, fg, f, bg=parent["bg"], border=bd, icon=icon)

    def card(self, parent, stretch=False, **pk):
        rc = RCard(parent, parent["bg"], radius=self.S(14), stretch=stretch)
        rc.pack(**pk)
        return rc.inner

    def bg(self, fn, *a, cb=None):
        """時間のかかる処理は別スレッドで実行して、結果を画面スレッドに戻す"""
        def run():
            try:
                r = fn(*a)
            except Exception as e:
                r = {"ok": False, "msg": "エラー: %s" % e}
            self.q.put((cb, r))
        threading.Thread(target=run, daemon=True).start()

    def say(self, text, sec=3.0):
        self.toast.configure(text=text, fg="#111")
        self.toast_until = time.time() + sec
        if not REDUCED["on"] and text:                    # 新しい知らせは、ふわっと濃くなる
            self._toast_tok = tok = object()
            t0 = time.time()

            def fade():
                if getattr(self, "_toast_tok", None) is not tok:
                    return
                p = min(1.0, (time.time() - t0) / 0.22)
                v = int(190 - 190 * (1 - (1 - p) ** 3) + 17 * (1 - (1 - p) ** 3))
                try:
                    self.toast.configure(fg="#%02x%02x%02x" % (v, v, v))
                    if p < 1.0:
                        self.root.after(16, fade)
                except Exception:
                    pass
            fade()

    def act(self, fn, *a):
        """操作を実行して、返ってきたメッセージを出す"""
        def done(r):
            if isinstance(r, dict) and r.get("msg"):
                self.say(r["msg"])
            self.refresh()
        self.bg(fn, *a, cb=done)

    # ------------------------------------------------------------ 窓
    def run(self):
        try:
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("monst.shoko_loop")
        except Exception:
            pass
        _IMG.clear()
        self.root = r = tk.Tk()
        try:
            fams = set(tkfont.families())
            if "Yu Gothic UI Semibold" in fams:        # 太字より上品な「やや太い」書体
                self.semi = "Yu Gothic UI Semibold"
        except Exception:
            pass
        r.title("書庫周回")
        r.configure(bg=GBG)
        try:
            ico = app_icon_path("shoko_loop")
            if ico:
                r.iconbitmap(default=ico)
        except Exception:
            pass
        try:
            sc = max(1.0, float(r.winfo_fpixels("1i")) / 96.0)
        except Exception:
            sc = 1.0
        self.S = lambda v: int(round(v * sc))
        S = self.S
        r.geometry("%dx%d" % (min(S(1120), r.winfo_screenwidth() - S(40)), min(S(900), r.winfo_screenheight() - S(80))))
        r.minsize(S(860), S(600))
        r.protocol("WM_DELETE_WINDOW", self.quit)
        self.build()
        self.ctrl.gui = self
        r.after(100, self.pump)
        r.after(200, self.tick)
        if self.ctrl.cfg.get("last_view") == "mini":
            r.after(150, self.to_mini)
        r.mainloop()

    def quit(self):
        self.ctrl.quit_ev.set()
        try:
            self.root.destroy()
        except Exception:
            pass

    def pump(self):
        try:
            while True:
                cb, r = self.q.get_nowait()
                if cb:
                    try:
                        cb(r)
                    except Exception:
                        pass
        except queue.Empty:
            pass
        if self.ctrl.quit_ev.is_set():
            try:
                self.root.destroy()
            except Exception:
                pass
            return
        self.root.after(80, self.pump)

    def tick(self):
        try:
            self.refresh()
            if self.toast_until and time.time() > self.toast_until:
                self.toast.configure(text="")
                self.toast_until = 0
        except Exception:
            pass
        self.root.after(600, self.tick)

    # ミニ表示 ⇄ 通常表示
    def to_mini(self):
        c = self.ctrl
        c.cfg["last_view"] = "mini"
        save_config(c.cfg)
        if c.show_native_mini():
            self.mini_on = True
            self.root.withdraw()
        else:
            self.say("ミニ表示を開けませんでした")

    def restore(self):
        self.mini_on = False
        try:
            self.root.deiconify()
            self.root.lift()
            self.root.focus_force()
        except Exception:
            pass

    # ------------------------------------------------------------ 画面の組み立て
    def build(self):
        S, r = self.S, self.root
        head = tk.Frame(r, bg=GBG)
        head.pack(fill="x", padx=S(20), pady=(S(14), 0))
        tl = tk.Frame(head, bg=GBG)
        tl.pack(side="left")
        tk.Label(tl, text="書庫周回", bg=GBG, fg="#111", font=self.font(24, True)).pack(anchor="w")
        tk.Label(tl, text="追憶の書庫 マルチ周回", bg=GBG, fg="#5c5c5c", font=self.font(9)).pack(anchor="w")
        chips = tk.Frame(head, bg=GBG)
        chips.pack(side="right")
        self.b_set = self.btn(chips, "設定", self.open_settings, "gray", h=30)
        self.b_set.pack(side="right", padx=(S(6), 0))
        self.b_phone = self.btn(chips, "スマホ", self.open_phone, "gray", h=30)
        self.b_phone.pack(side="right", padx=(S(6), 0))
        self.b_mini = self.btn(chips, "ミニ表示", self.to_mini, "gray", h=30)
        self.b_mini.pack(side="right", padx=(S(6), 0))
        self.b_upd = self.btn(chips, "v" + APP_VERSION, self.upd_click, "gray", w=S(130), h=30)
        self.b_upd.pack(side="right", padx=(S(6), 0))

        tabs = tk.Frame(r, bg=GBG)
        tabs.pack(fill="x", padx=S(20), pady=(S(12), S(8)))
        self.tabbtn = {}
        for k, t in (("main", "周回"), ("other", "その他")):
            b = self.btn(tabs, t, (lambda kk=k: self.set_tab(kk)), "gray", w=S(96), h=32)
            b.pack(side="left", padx=(0, S(6)))
            self.tabbtn[k] = b

        # 下の操作バー(全台開始など)
        bar = tk.Frame(r, bg=GCARD, highlightbackground=GLINE, highlightthickness=1)
        bar.pack(side="bottom", fill="x")
        bi = tk.Frame(bar, bg=GCARD)
        bi.pack(fill="x", padx=S(20), pady=S(10))
        self.b_all = self.btn(bi, "全台開始", self.toggle_all, "dark", w=S(280), h=50, size=14)
        self.b_all.pack(side="left")
        self.toast = tk.Label(bi, text="", bg=GCARD, fg="#111", font=self.font(10, True), anchor="w")
        self.toast.pack(side="left", padx=S(16), fill="x", expand=True)
        self.note = tk.Label(bi, text="", bg=GCARD, fg="#666666", font=self.font(9))
        self.note.pack(side="right")

        self.body = tk.Frame(r, bg=GBG)
        self.body.pack(fill="both", expand=True, padx=S(20))
        self.build_main()
        self.build_other()
        self.set_tab("main")

    def set_tab(self, t):
        self.tab = t
        try:
            self.close_pop()                              # タブを切り替えたら、開いていた候補は閉じる
        except Exception:
            pass
        for k, b in self.tabbtn.items():
            on = (k == t)
            b.update_btn(color="#111111" if on else "#ffffff", hover="#333333" if on else "#f0f0f0",
                         fg="#ffffff" if on else "#333333")
        if t == "main":
            self.f_other.pack_forget()
            self.f_main.pack(fill="both", expand=True)
            self.b_all.pack(side="left")
        else:
            self.f_main.pack_forget()
            self.f_other.pack(fill="both", expand=True)
        self.refresh()

    # ---- 周回タブ
    def build_main(self):
        S = self.S
        self.f_main = tk.Frame(self.body, bg=GBG)
        left = tk.Frame(self.f_main, bg=GBG)
        left.pack(side="left", fill="both", expand=True)
        right = tk.Frame(self.f_main, bg=GBG)
        right.pack(side="left", fill="both", padx=(S(14), 0))

        # クエスト選択
        qc = self.card(left, fill="x")
        qi = tk.Frame(qc, bg=GCARD)
        qi.pack(fill="x", padx=S(10), pady=S(6))
        top = tk.Frame(qi, bg=GCARD)
        top.pack(fill="x")
        tk.Label(top, text="クエスト選択", bg=GCARD, fg="#111", font=self.font(13, True)).pack(side="left")
        self.qinfo = tk.Label(top, text="", bg=GCARD, fg="#8a8a8a", font=self.font(9))
        self.qinfo.pack(side="left", padx=S(10))
        self.btn(top, "一覧を更新", self.update_quests, "gray", h=28, size=9).pack(side="right")
        self.attr_flow = Flow(qi, GCARD)
        self.attr_flow.pack(fill="x", pady=(S(8), 0))
        self.diff_flow = Flow(qi, GCARD)
        self.diff_flow.pack(fill="x", pady=(S(6), 0))
        self.ph = "モンスター名を入力して絞り込み"
        self.entry = tk.Entry(qi, font=self.font(11), relief="flat", bg="#f4f4f4", fg="#6a6a6a", insertbackground="#111",
                              highlightthickness=1, highlightbackground="#dcdcdc", highlightcolor="#111")
        self.entry.pack(fill="x", pady=(S(8), 0), ipady=S(6))
        self.entry.insert(0, self.ph)
        self.entry.bind("<FocusIn>", self.e_in)
        self.entry.bind("<FocusOut>", lambda e: self.root.after(120, self.e_out))
        self.root.bind("<Button-1>", self.root_click, add="+")
        self.entry.bind("<KeyRelease>", self.e_key)
        self.entry.bind("<Down>", lambda e: self.move_sel(1))
        self.entry.bind("<Up>", lambda e: self.move_sel(-1))
        self.entry.bind("<Return>", lambda e: self.e_enter())
        self.entry.bind("<Escape>", lambda e: (self.close_pop(), self.body.focus_set()))
        self.picked = tk.Frame(qi, bg=GCARD)
        self.picked.pack(fill="x", pady=(S(8), 0))
        self.hist = Flow(qi, GCARD)
        self.hist.pack(fill="x", pady=(S(6), 0))

        # その他設定
        mc = self.card(left, fill="x", pady=(S(4), 0))
        mi = tk.Frame(mc, bg=GCARD)
        mi.pack(fill="x", padx=S(10), pady=S(6))
        tk.Label(mi, text="その他設定", bg=GCARD, fg="#111", font=self.font(13, True)).pack(anchor="w")
        row = Flow(mi, GCARD, gap=S(8))
        row.pack(fill="x", pady=(S(8), 0))
        self.b_item = self.btn(row, "宝箱アイテム OFF", self.toggle_item, "off", w=S(150), h=30, size=9)
        self.b_au = self.btn(row, "自動更新 ON", self.toggle_au, "off", w=S(120), h=30, size=9)
        self.b_kz = self.btn(row, "絆メーター確認 OFF", self.toggle_kz, "off", w=S(170), h=30, size=9)
        rot = tk.Frame(row, bg=GCARD)
        tk.Label(rot, text="ホスト交代", bg=GCARD, fg="#555", font=self.font(9, True)).pack(side="left", padx=(S(8), S(6)))
        self.btn(rot, "−", lambda: self.rot(-1), "gray", w=S(30), h=28, size=11).pack(side="left")
        self.rot_n = tk.Label(rot, text="0", bg=GCARD, fg="#111", font=self.font(11, True), width=3)
        self.rot_n.pack(side="left")
        self.btn(rot, "＋", lambda: self.rot(1), "gray", w=S(30), h=28, size=11).pack(side="left")
        self.rot_u = tk.Label(rot, text="交代なし", bg=GCARD, fg="#5c5c5c", font=self.font(9), width=7, anchor="w")
        self.rot_u.pack(side="left", padx=(S(6), 0))
        row.set_items([self.b_item, self.b_au, self.b_kz, rot])

        # 各台
        tk.Frame(left, bg=GBG, height=S(2)).pack()
        self.rows = []
        for i in range(3):
            self.rows.append(self.inst_row(left, i, other=False))

        # ログ
        lc = self.card(right, stretch=True, fill="both", expand=True)
        lh = tk.Frame(lc, bg=GCARD)
        lh.pack(fill="x", padx=S(14), pady=(S(12), S(4)))
        tk.Label(lh, text="ログ", bg=GCARD, fg="#111", font=self.font(13, True)).pack(side="left")
        wrap = tk.Frame(lc, bg=GCARD)
        wrap.pack(fill="both", expand=True, padx=S(8), pady=(0, S(8)))
        sb = tk.Scrollbar(wrap)
        sb.pack(side="right", fill="y")
        self.log = tk.Text(wrap, width=44, height=6, bg="#fafafa", fg="#222", relief="flat", wrap="word", state="disabled",
                           font=("Consolas", 9), yscrollcommand=sb.set, highlightthickness=0, padx=6, pady=4)
        self.log.pack(side="left", fill="both", expand=True)
        sb.config(command=self.log.yview)

    def inst_row(self, parent, i, other):
        S = self.S
        c = self.card(parent, fill="x", pady=(0, S(2)))
        f = tk.Frame(c, bg=GCARD)
        f.pack(fill="x", padx=S(10), pady=S(4))
        badge = MiniBtn(f, str(i + 1), None, S(32), S(32), MC["inst"][i], MC["inst"][i], "#ffffff",
                        self.font(12, True), bg=GCARD, radius=S(12))
        badge.pack(side="left")
        d = {"card": c, "badge": badge}
        cmd = (lambda: self.qo_row(i)) if other else (lambda: self.run_row(i))
        d["run"] = self.btn(f, "開始", cmd, "dark", w=S(96), h=38, size=11)
        d["run"].pack(side="right")
        if not other:
            d["seg"] = Seg(f, [ROLE_HOST, ROLE_GUEST, "停止"], (lambda role, ii=i: self.set_role(ii, role)), S(74), S(36),
                           self.font(9, True), GCARD)
            d["seg"].pack(side="left", padx=(S(12), 0))
        mid = tk.Frame(f, bg=GCARD)
        mid.pack(side="left", padx=S(12), fill="x", expand=True)
        d["st"] = tk.Label(mid, text="待機中", bg=GCARD, fg="#222", font=self.font(11, True), anchor="w")
        d["st"].pack(side="left")
        d["lap"] = tk.Label(mid, text="", bg=GCARD, fg="#666666", font=self.font(9), anchor="w")
        d["lap"].pack(side="left", padx=(S(10), 0))
        return d

    # ---- その他タブ
    def build_other(self):
        S = self.S
        self.f_other = tk.Frame(self.body, bg=GBG)
        c = self.card(self.f_other, fill="x")
        ci = tk.Frame(c, bg=GCARD)
        ci.pack(fill="x", padx=S(14), pady=S(12))
        t = tk.Frame(ci, bg=GCARD)
        t.pack(fill="x")
        tk.Label(t, text="周回機能", bg=GCARD, fg="#111", font=self.font(13, True)).pack(side="left")
        tk.Label(t, text="ONにできるのは1つだけ", bg=GCARD, fg="#666666", font=self.font(9)).pack(side="left", padx=S(10))
        self.qo_flow = Flow(ci, GCARD)
        self.qo_flow.pack(fill="x", pady=(S(8), 0))
        self.qo_desc = tk.Label(ci, text="", bg=GCARD, fg="#555555", font=self.font(9), justify="left", anchor="w", wraplength=S(900))
        self.qo_desc.pack(fill="x", pady=(S(8), 0))
        tk.Frame(self.f_other, bg=GBG, height=S(10)).pack()
        self.qrows = [self.inst_row(self.f_other, i, other=True) for i in range(3)]
        self.qo_modes_sig = None

    # ------------------------------------------------------------ 操作
    def set_role(self, i, role):
        self.act(self.ctrl.set_role, i, role)

    def run_row(self, i):
        it = self.s["instances"][i] if self.s else None
        if it and it["running"]:
            self.act(self.ctrl.stop, i)
        else:
            self.act(self.ctrl.start, i)

    def qo_row(self, i):
        it = self.s["instances"][i] if self.s else None
        if not it:
            return
        if it["running"]:
            self.act(self.ctrl.stop, i)
        else:
            self.act(self.ctrl.start_quest_only, [i])

    def toggle_all(self):
        s = self.s or {}
        if self.tab == "other":
            busy = any(x["running"] and x.get("qo") for x in s.get("instances", []))
            if busy:
                self.act(self.ctrl.stop_quest_only)
            else:
                self.act(self.ctrl.start_quest_only, [0, 1, 2])
        else:
            any_run = any(x["running"] for x in s.get("instances", []))
            self.act(self.ctrl.stop_all if any_run else self.ctrl.start_all)

    def toggle_item(self):
        self.act(self.ctrl.set_item, not (self.s or {}).get("item_on"))

    def toggle_kz(self):
        self.act(self.ctrl.set_kizuna, not (self.s or {}).get("kizuna_on"))

    def toggle_au(self):
        self.act(self.ctrl.set_auto_update, not (self.s or {}).get("auto_update"))

    def rot(self, d):
        n = max(0, min(99, int((self.s or {}).get("rotate_n") or 0) + d))
        self.act(self.ctrl.set_rotate, n)

    def update_quests(self):
        self.act(self.ctrl.update_quests)

    def pick_mode(self, mid):
        on = (self.s or {}).get("qo_mode") == mid
        self.act(self.ctrl.set_qo_mode, "" if on else mid)

    # ---- 更新
    def upd_click(self):
        up = (self.s or {}).get("update") or {}
        if self.upd_busy:
            return
        if up.get("new"):
            from tkinter import messagebox
            if not messagebox.askyesno("更新", "v%s に更新します。\n動いている周回は止まり、ツールが自動で再起動します。\nよろしいですか?" % up.get("latest"), parent=self.root):
                return
            self.upd_busy = True
            self.say("更新しています…", 30)

            def done(r):
                self.upd_busy = False
                self.say((r or {}).get("msg") or "失敗しました")
            self.bg(self.ctrl.update_apply, cb=done)
        else:
            self.upd_busy = True
            self.say("確認しています…", 30)

            def done2(r):
                self.upd_busy = False
                self.say((r or {}).get("msg") or ("新しい版 v%s があります" % r["latest"] if r and r.get("new") else "最新です(v%s)" % APP_VERSION))
                self.refresh()
            self.bg(self.ctrl.update_check, cb=done2)

    # ------------------------------------------------------------ クエスト選択
    def quests(self):
        return self.ctrl.quests or []

    def build_chips(self):
        S = self.S
        qs = self.quests()

        def chip(label, on, cmd, color=None):
            kind = "dark" if on else "gray"
            return self.btn(self.attr_flow, label, cmd, kind, h=26, size=9)
        items = [self.btn(self.attr_flow, "すべて", lambda: self.set_filter(attr=""), "dark" if not self.f_attr else "gray", h=26, size=9)]
        for a in ATTRS:
            items.append(self.btn(self.attr_flow, a + "属性", (lambda aa=a: self.set_filter(attr=aa)),
                                  "dark" if self.f_attr == a else "gray", h=28, size=9, icon=attr_img(a, S(20))))
        self.attr_flow.set_items(items)
        order = (self.s or {}).get("diff_order") or []
        ds = sorted({q.get("diff") for q in qs if q.get("diff")},
                    key=lambda x: (order.index(x) if x in order else 99))
        di = [self.btn(self.diff_flow, "全難易度", lambda: self.set_filter(diff=""), "dark" if not self.f_diff else "gray", h=26, size=9)]
        for d in ds:
            di.append(self.btn(self.diff_flow, d, (lambda dd=d: self.set_filter(diff=dd)),
                               "dark" if self.f_diff == d else "gray", h=26, size=9))
        self.diff_flow.set_items(di)

    def set_filter(self, attr=None, diff=None):
        if attr is not None:
            self.f_attr = attr
        if diff is not None:
            self.f_diff = diff
        self.build_chips()
        self.suggest()                                  # 絞り込んだ結果が、すぐ見えるように候補を開く

    def candidates(self):
        txt = self.entry.get().strip()
        if txt == self.ph:
            txt = ""
        k = _norm_kana(txt)
        qs = [q for q in self.quests() if (not self.f_attr or q.get("attr") == self.f_attr)
              and (not self.f_diff or q.get("diff") == self.f_diff) and (not k or k in _norm_kana(q["monster"]))]
        out = []
        if not txt:
            out += [dict(h, hist=True) for h in list(self.ctrl.history)
                    if (not self.f_attr or h.get('attr') == self.f_attr) and (not self.f_diff or h.get('diff') == self.f_diff)][:5]
        out += qs[:200]
        if txt and not any(q["monster"] == txt for q in self.quests()):
            out.append({"monster": txt, "attr": "", "diff": "", "free": True})
        return out

    def suggest(self):
        S = self.S
        cands = self.candidates()
        extra = max(0, len(cands) - 60)
        self.sugg = cands[:60]                         # 多すぎると重いので、絞り込んでもらう
        if not self.sugg:
            self.close_pop()
            return
        self.rowh = rh = S(36)
        rx = self.entry.winfo_rootx() - self.root.winfo_rootx()
        ry = self.entry.winfo_rooty() - self.root.winfo_rooty() + self.entry.winfo_height() + S(2)
        ew = self.entry.winfo_width()
        bottom_limit = self.root.winfo_height() - S(84)           # 下の操作バーにかぶらない
        pad = S(16) // 3 + 1 + 5
        fit = max(3, int((bottom_limit - ry - 2 * pad) // rh))
        rows = min(10, len(self.sugg) + (1 if extra else 0), fit)
        height = rows * rh + 2 * pad
        cw = ew + 2 * pad - S(8)
        iw = cw - 2 * pad
        if getattr(self, "_pop_obj", None) is None:        # 作りっぱなしにして使い回す(毎回作ると重い)
            self._pop_obj = RCard(self.root, "#ffffff", radius=S(12), stretch=True)
            self._pop_obj.cache = {}
            self.pcv = tk.Canvas(self._pop_obj.inner, bg="#ffffff", highlightthickness=0, bd=0)
            self.pcv.pack(fill="both", expand=True)
            self.pcv.bind("<MouseWheel>", self.pop_wheel)
            self.pcv.bind("<Button-1>", lambda e: self.pick_idx(int(self.pcv.canvasy(e.y) // self.rowh)))
            self.pcv.bind("<Motion>", lambda e: self.set_sel(int(self.pcv.canvasy(e.y) // self.rowh), False))
        self.pop = self._pop_obj
        self.pop.place(x=rx - pad + S(4), y=ry, width=cw, height=height)
        tk.Misc.lift(self.pop)
        cv = self.pcv
        cv.delete("all")
        self.prow = []
        self._pimgs = []
        fn, fb = self.font(11), self.font(9, True)
        for k, q in enumerate(self.sugg):
            y = k * rh
            rect = cv.create_rectangle(0, y, iw, y + rh, fill="#ffffff", outline="")
            x = S(14)
            if q.get("free"):
                cv.create_text(x + S(8), y + rh // 2, text="✎", fill="#666", font=fn)
                nm = "「%s」でそのまま検索" % q["monster"]
            else:
                im = attr_img(q.get("attr"), S(24)) if q.get("attr") else None
                if im is not None:
                    self._pimgs.append(im)
                    cv.create_image(x + S(2), y + rh // 2, image=im, anchor="w")
                elif q.get("hist"):
                    cv.create_text(x + S(8), y + rh // 2, text="★", fill="#999", font=fn)
                nm = q["monster"]
            name = cv.create_text(x + S(40), y + rh // 2, text=nm, anchor="w", fill="#111", font=fn)
            bd = brect = None
            if q.get("diff") and not q.get("free"):
                bd = cv.create_text(iw - S(18), y + rh // 2, text=q["diff"], anchor="e", fill="#444", font=fb)
                bb = cv.bbox(bd)
                brect = cv.create_rectangle(bb[0] - S(7), bb[1] - S(2), bb[2] + S(7), bb[3] + S(2), fill="#ececec", outline="")
                cv.tag_raise(bd, brect)
            self.prow.append((rect, name, brect, bd))
        tot = len(self.sugg) * rh
        if extra:
            cv.create_text(iw // 2, tot + rh // 2, text="…ほか %d件(絞り込んでください)" % extra, fill="#888", font=self.font(9))
            tot += rh
        self._ptot = tot
        cv.configure(scrollregion=(0, 0, iw, tot))
        cv.yview_moveto(0)
        self.sel = -1
        self.set_sel(0, False)

    def set_sel(self, k, scroll=True):
        if not self.prow or not (0 <= k < len(self.prow)):
            return
        old = self.sel
        if old == k and not scroll:
            return
        self.sel = k
        cv = self.pcv
        for idx, on in ((old, False), (k, True)):
            if 0 <= idx < len(self.prow):
                rect, name, brect, bd = self.prow[idx]
                cv.itemconfigure(rect, fill="#111111" if on else "#ffffff")
                cv.itemconfigure(name, fill="#ffffff" if on else "#111111")
                if brect:
                    cv.itemconfigure(brect, fill="#3a3a3a" if on else "#ececec")
                    cv.itemconfigure(bd, fill="#eeeeee" if on else "#444444")
        if scroll:
            tot = max(1, self._ptot)
            top, bot = cv.yview()
            y0, y1 = k * self.rowh / tot, (k + 1) * self.rowh / tot
            if y0 < top:
                cv.yview_moveto(y0)
            elif y1 > bot:
                cv.yview_moveto(y1 - (bot - top))

    def pop_wheel(self, e):
        self.pcv.yview_scroll(int(-e.delta / 120) * 2, "units")

    def close_pop(self):
        if self.pop is not None:
            try:
                self.pop.place_forget()
            except Exception:
                pass
            self.pop = None
        self.sugg, self.sel, self.prow = [], -1, []

    def move_sel(self, d):
        if not self.sugg or self.pop is None:
            self.suggest()
            return "break"
        self.set_sel(max(0, min(len(self.sugg) - 1, self.sel + d)))
        return "break"

    def pick_idx(self, k):
        try:
            q = self.sugg[k]
        except Exception:
            return
        self.pick(q["monster"], q.get("attr", ""), q.get("diff", ""))

    def root_click(self, e):
        """候補の外をクリックしたら、候補を閉じる"""
        if self.pop is None:
            return
        w = e.widget
        while w is not None:
            if w is self.pop or w is self.entry:
                return
            w = getattr(w, "master", None)
        self.close_pop()
        self.body.focus_set()
        self.e_out()

    def e_in(self, e=None):
        if self.entry.get() == self.ph:
            self.entry.delete(0, "end")
        self.entry.configure(fg="#111")
        self.suggest()

    def e_out(self):
        try:
            if self.root.focus_get() is not self.entry:
                self.close_pop()
                self.entry.delete(0, "end")
                self.entry.insert(0, self.ph)
                self.entry.configure(fg="#6a6a6a")
        except Exception:
            pass

    def e_key(self, e):
        if e.keysym in ("Return", "Escape", "Down", "Up", "Tab", "Shift_L", "Shift_R", "Control_L", "Control_R"):
            return
        self.suggest()

    def e_enter(self):
        if self.sugg and 0 <= self.sel < len(self.sugg):
            q = self.sugg[self.sel]
            self.pick(q["monster"], q.get("attr", ""), q.get("diff", ""))
        else:
            t = self.entry.get().strip()
            if t and t != self.ph:
                self.pick(t)

    def pick(self, monster, attr="", diff=""):
        self.ctrl.set_monster(monster, attr, diff)
        self.close_pop()
        self.body.focus_set()
        self.say("選択: " + monster)
        self.refresh()

    def clear_pick(self):
        self.ctrl.set_monster("", "", "")
        self.refresh()

    def render_picked(self, s):
        sig = (s.get("monster"), json.dumps(s.get("pick") or {}, sort_keys=True), json.dumps(s.get("history") or [], sort_keys=True))
        if self.sig.get("picked") == sig:
            return
        self.sig["picked"] = sig
        S = self.S
        for w in self.picked.winfo_children():
            w.destroy()
        m = s.get("monster") or ""
        if not m:
            tk.Label(self.picked, text="未選択(ショートカット設定済みならそのままでOK)", bg=GCARD, fg="#666666", font=self.font(9)).pack(side="left")
        else:
            pk = s.get("pick") or {}
            tk.Label(self.picked, text="選択中", bg=GCARD, fg="#666666", font=self.font(9)).pack(side="left", padx=(0, S(8)))
            if pk.get("attr") and attr_img(pk["attr"], S(24)) is not None:
                il = tk.Label(self.picked, image=attr_img(pk["attr"], S(24)), bg=GCARD)
                il.pack(side="left", padx=(0, S(6)))
            tk.Label(self.picked, text=m, bg=GCARD, fg="#111", font=self.font(11, True)).pack(side="left")
            if pk.get("diff"):
                tk.Label(self.picked, text=pk["diff"], bg="#e6e6e6", fg="#333", font=self.font(9, True), padx=6).pack(side="left", padx=(S(8), 0))
            self.btn(self.picked, "✕", self.clear_pick, "gray", w=S(28), h=24, size=9).pack(side="left", padx=(S(10), 0))
        hs = s.get("history") or []
        items = []
        if hs:
            items.append(tk.Label(self.hist, text="履歴", bg=GCARD, fg="#666666", font=self.font(9)))
        for q in hs:
            lab = q["monster"] + ("(%s)" % q["diff"] if q.get("diff") else "")
            items.append(self.btn(self.hist, lab, (lambda qq=q: self.pick(qq["monster"], qq.get("attr", ""), qq.get("diff", ""))), "soft", h=26, size=9, bold=False,
                                  icon=attr_img(q.get("attr"), S(18)) if q.get("attr") else None))
        self.hist.set_items(items)

    # ------------------------------------------------------------ 表示の更新
    def refresh(self):
        s = self.s = self.ctrl.state(local=True)
        S = self.S
        insts = s["instances"]
        any_run = any(x["running"] for x in insts)
        qo_busy = any(x["running"] and x.get("qo") for x in insts)

        up = s.get("update") or {}
        self.b_upd.update_btn(text=("⬆ 更新あり v" + up["latest"]) if up.get("new") else ("v" + (up.get("cur") or APP_VERSION)),
                              color="#111111" if up.get("new") else "#ffffff", hover="#333333" if up.get("new") else "#f0f0f0",
                              fg="#ffffff" if up.get("new") else "#333333")
        self.note.configure(text="スマホ操作: ポート %s(キー付きリンクのみ)" % s.get("port"))
        if s.get("quests_rev") != self.qrev:
            self.qrev = s.get("quests_rev")
            self.build_chips()
        m = re.match(r"\d+-(\d+)-(\d+)", s.get("quest_updated") or "")
        self.qinfo.configure(text=("%s件%s" % (s["quest_total"], (" ・%d/%d更新" % (int(m.group(1)), int(m.group(2)))) if m else "")) if s.get("quest_total") else "")

        def tog(b, text, on):
            b.update_btn(text=text, color="#111111" if on else "#ececec", hover="#333333" if on else "#dddddd",
                         fg="#ffffff" if on else "#555555")
        tog(self.b_item, "宝箱アイテム " + ("ON" if s.get("item_on") else "OFF"), s.get("item_on"))
        tog(self.b_au, "自動更新 " + ("ON" if s.get("auto_update") else "OFF"), s.get("auto_update"))
        tog(self.b_kz, "絆メーター確認 " + ("ON" if s.get("kizuna_on") else "OFF"), s.get("kizuna_on"))
        n = int(s.get("rotate_n") or 0)
        self.rot_n.configure(text=str(n))
        self.rot_u.configure(text="周ごと" if n else "交代なし")
        self.render_picked(s)

        if self.tab == "main":
            for i, d in enumerate(self.rows):
                it = insts[i]
                d["seg"].set(it["role"], it["running"])
                st_txt = it["status"] if it["running"] else "待機中"
                bad = bool(re.search("エラー|失敗|できません|見つかりません|止まっ", st_txt or ""))
                d["st"].configure(text=st_txt, fg="#c62a32" if bad else ("#0f8a4a" if it["running"] else "#444444"))
                d["lap"].configure(text=("%d周完了" % it["lap"]) if it.get("lap") else "")
                d["run"].update_btn(text="停止" if it["running"] else "開始", color="#4a4a4a" if it["running"] else "#111111",
                                    hover="#333333")
            self.b_all.update_btn(text="全台停止" if any_run else "全台開始", color="#4a4a4a" if any_run else "#111111")
            self.render_log(s)
        else:
            modes = s.get("qo_modes") or []
            sig = tuple(m["id"] for m in modes)
            if sig != self.qo_modes_sig:
                self.qo_modes_sig = sig
                self.qo_flow.set_items([self.btn(self.qo_flow, m["name"], (lambda mm=m["id"]: self.pick_mode(mm)), "gray", h=30, size=9) for m in modes])
            for b, m in zip(self.qo_flow.items, modes):
                on = (s.get("qo_mode") == m["id"])
                b.update_btn(text=m["name"] + (" ON" if on else " OFF"), color="#111111" if on else ("#ececec" if (qo_busy and not on) else "#ffffff"),
                             hover="#333333" if on else "#f0f0f0", fg="#ffffff" if on else "#555555")
            cur = next((m for m in modes if m["id"] == s.get("qo_mode")), None)
            self.qo_desc.configure(text=cur["desc"] if cur else "周回機能をONにすると、ここから台ごとに開始できます。")
            for i, d in enumerate(self.qrows):
                it = insts[i]
                if it["running"] and it.get("qo"):
                    t = it["status"]
                elif it["running"]:
                    t = "周回中のため使えません"
                else:
                    t = it.get("qo_last") or "待機中"
                d["st"].configure(text=t)
                dis = (it["running"] and not it.get("qo")) or (not it["running"] and not s.get("qo_mode"))
                if dis:
                    d["run"].update_btn(text="停止" if it["running"] else "開始", color="#ececec", hover="#ececec", fg="#9a9a9a")
                else:
                    d["run"].update_btn(text="停止" if it["running"] else "開始", color="#4a4a4a" if it["running"] else "#111111",
                                        hover="#333333", fg="#ffffff")
            dis = (not qo_busy) and (not s.get("qo_mode"))
            self.b_all.update_btn(text="全台停止" if qo_busy else "全台開始",
                                  color="#ececec" if dis else ("#4a4a4a" if qo_busy else "#111111"), fg="#9a9a9a" if dis else "#ffffff")

    def render_log(self, s):
        logs = s.get("logs") or []
        sig = (len(logs), logs[-1] if logs else "")
        if self.sig.get("log") == sig:
            return
        self.sig["log"] = sig
        serials = [x["serial"] for x in s["instances"]]

        def fix(l):
            return re.sub(r"emu(\d+)", lambda m: (CIRC[serials.index("emulator-" + m.group(1))] if ("emulator-" + m.group(1)) in serials else m.group(0)), l)
        at_end = self.log.yview()[1] >= 0.98
        self.log.configure(state="normal")
        self.log.delete("1.0", "end")
        self.log.insert("end", "\n".join(fix(l) for l in logs))
        self.log.configure(state="disabled")
        if at_end:
            self.log.see("end")

    # ------------------------------------------------------------ ダイアログ
    def dialog(self, title, w, h):
        S = self.S
        d = tk.Toplevel(self.root)
        d.title(title)
        d.configure(bg=GCARD)
        d.transient(self.root)
        ww, hh = S(w), min(S(h), self.root.winfo_screenheight() - S(90))
        try:
            x = max(0, self.root.winfo_rootx() + (self.root.winfo_width() - ww) // 2)
            y = max(0, self.root.winfo_rooty() + (self.root.winfo_height() - hh) // 3)
        except Exception:
            x = y = 60
        d.geometry("%dx%d+%d+%d" % (ww, hh, x, y))
        try:
            ico = app_icon_path("shoko_loop")
            if ico:
                d.iconbitmap(ico)
        except Exception:
            pass
        return d

    def open_phone(self):
        S = self.S
        s = self.ctrl.state(local=True)
        d = self.dialog("スマホから操作", 640, 420)
        pad = tk.Frame(d, bg=GCARD)
        pad.pack(fill="both", expand=True, padx=S(20), pady=S(16))
        tk.Label(pad, text="スマホから操作", bg=GCARD, fg="#111", font=self.font(14, True)).pack(anchor="w")
        tk.Label(pad, text="PCとスマホの両方でTailscaleをオンにして、スマホのブラウザで次のどれかを開きます。", bg=GCARD, fg="#555555",
                 font=self.font(9), wraplength=S(580), justify="left").pack(anchor="w", pady=(S(6), S(8)))
        tk.Label(pad, text="リンクの「?k=…」はアクセスキーです。このリンクを知っている人は操作できるので、他の人に送らないでください。漏れたら設定の「再発行」で無効にできます。",
                 bg="#f4f4f4", fg="#444", font=self.font(9), wraplength=S(580), justify="left", padx=10, pady=8).pack(fill="x")
        urls = s.get("urls") or []
        for x in urls:
            row = tk.Frame(pad, bg=GCARD)
            row.pack(fill="x", pady=(S(8), 0))
            tk.Label(row, text=x["url"] + ("  (%s)" % x["label"] if x.get("label") else ""), bg=GCARD, fg="#111",
                     font=("Consolas", 9), anchor="w", wraplength=S(470), justify="left").pack(side="left", fill="x", expand=True)
            self.btn(row, "コピー", (lambda u=x["url"]: self.copy(u)), "gray", h=26, size=9).pack(side="right")
        if not urls:
            tk.Label(pad, text="アドレスを取得できませんでした。TailscaleのPC名または100.x.x.x のアドレスで ポート %s を開いてください。" % s.get("port"),
                     bg=GCARD, fg="#555555", font=self.font(9), wraplength=S(580), justify="left").pack(anchor="w", pady=S(8))
        self.btn(pad, "閉じる", d.destroy, "gray", w=S(100), h=32).pack(anchor="e", side="bottom")

    def copy(self, text):
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append(text)
            self.say("コピーしました")
        except Exception:
            pass

    def open_settings(self):
        S = self.S
        s = self.ctrl.state(local=True)
        d = self.dialog("設定", 700, 820)
        outer = tk.Frame(d, bg=GCARD)
        outer.pack(fill="both", expand=True)
        foot = tk.Frame(outer, bg=GCARD)
        foot.pack(side="bottom", fill="x", padx=S(20), pady=S(12))
        cv = tk.Canvas(outer, bg=GCARD, highlightthickness=0)
        sb = tk.Scrollbar(outer, command=cv.yview)
        cv.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        cv.pack(side="left", fill="both", expand=True)
        pad = tk.Frame(cv, bg=GCARD)
        win = cv.create_window(0, 0, window=pad, anchor="nw")
        pad.bind("<Configure>", lambda e: cv.configure(scrollregion=cv.bbox("all")))
        cv.bind("<Configure>", lambda e: cv.itemconfigure(win, width=e.width))
        d.bind("<MouseWheel>", lambda e: cv.yview_scroll(int(-e.delta / 120), "units"))
        inner = tk.Frame(pad, bg=GCARD)
        inner.pack(fill="x", padx=S(20), pady=S(14))
        st = s["settings"]
        V = {}

        def field(label, key, val="", secret=False, hint=""):
            tk.Label(inner, text=label, bg=GCARD, fg="#555", font=self.font(9, True), anchor="w").pack(fill="x", pady=(S(8), S(2)))
            e = tk.Entry(inner, font=self.font(10), relief="flat", bg="#f4f4f4", fg="#111", insertbackground="#111",
                         highlightthickness=1, highlightbackground="#dcdcdc", highlightcolor="#111", show="*" if secret else "")
            e.pack(fill="x", ipady=S(4))
            e.insert(0, val)
            V[key] = e
            return e

        def head(text):
            tk.Frame(inner, bg=GLINE, height=1).pack(fill="x", pady=(S(14), 0))
            tk.Label(inner, text=text, bg=GCARD, fg="#111", font=self.font(11, True), anchor="w").pack(fill="x", pady=(S(8), 0))

        tk.Label(inner, text="設定", bg=GCARD, fg="#111", font=self.font(14, True), anchor="w").pack(fill="x")
        field("ADBパス", "adb", st.get("adb", ""))
        for i in range(3):
            field("%d台目" % (i + 1), "s%d" % i, insts_serial(s, i))
        head("スマホ用アクセスキー")
        ke = field("固定のキー(自分で決めた文字列に変更もできます)", "key", s.get("key") or "")
        kr = tk.Frame(inner, bg=GCARD)
        kr.pack(fill="x", pady=(S(6), 0))
        self.btn(kr, "コピー", lambda: self.copy(V["key"].get()), "gray", h=26, size=9).pack(side="left", padx=(0, S(6)))

        def newkey():
            from tkinter import messagebox
            if messagebox.askyesno("再発行", "アクセスキーを再発行します。スマホは新しいリンクで開き直す必要があります。\nよろしいですか?", parent=d):
                def done(r):
                    self.say((r or {}).get("msg") or "")
                    V["key"].delete(0, "end")
                    V["key"].insert(0, self.ctrl.cfg.get("key", ""))
                self.bg(self.ctrl.new_key, cb=done)
        self.btn(kr, "再発行", newkey, "gray", h=26, size=9).pack(side="left")

        head("停止の通知(Discord)")
        field("Webhook URL " + ("(設定済み)" if s.get("discord_set") else "(未設定)"), "durl", "", secret=True)
        field("同じ画面で止まったら停止して通知(分。0で無効)", "stuck", str(s.get("stuck_min", 0)))
        dr = tk.Frame(inner, bg=GCARD)
        dr.pack(fill="x", pady=(S(6), 0))

        def save_url():
            u = V["durl"].get().strip()
            if u:
                r = self.ctrl.set_notify(u, None)
                V["durl"].delete(0, "end")
                return r
            return {"ok": True}
        self.btn(dr, "テスト送信", lambda: self.bg(lambda: (save_url(), self.ctrl.notify_test())[1], cb=lambda r: self.say(r.get("msg", ""))), "gray", h=26, size=9).pack(side="left", padx=(0, S(6)))
        self.btn(dr, "URLを削除", lambda: self.act(self.ctrl.clear_discord), "gray", h=26, size=9).pack(side="left")

        head("Discordから操作(Bot) (%s)" % (s.get("bot_status") or "未設定"))
        tk.Label(inner, text="接続すると専用チャンネルに操作パネルが出ます。", bg=GCARD, fg="#5c5c5c", font=self.font(9), anchor="w").pack(fill="x")
        ids = s.get("bot_ids") or [False, False]
        field("Botトークン", "btok", "", secret=True)
        field("チャンネルID" + (" (設定済み)" if ids and ids[0] else ""), "bch", "")
        field("あなたのユーザーID" + (" (設定済み)" if len(ids) > 1 and ids[1] else ""), "bow", "")
        br = tk.Frame(inner, bg=GCARD)
        br.pack(fill="x", pady=(S(6), 0))

        def bot_save():
            t, c, o = V["btok"].get().strip(), V["bch"].get().strip(), V["bow"].get().strip()
            r = self.ctrl.set_bot(t or None, c or None, o or None)
            if r.get("ok"):
                for k in ("btok", "bch", "bow"):
                    V[k].delete(0, "end")
            return r
        self.btn(br, "保存して接続", lambda: self.bg(bot_save, cb=lambda r: self.say(r.get("msg") or "保存しました。接続を確認します…")), "gray", h=26, size=9).pack(side="left", padx=(0, S(6)))
        self.btn(br, "テスト送信", lambda: self.bg(lambda: (bot_save(), self.ctrl.bot_test())[1], cb=lambda r: self.say(r.get("msg", ""))), "gray", h=26, size=9).pack(side="left", padx=(0, S(6)))
        self.btn(br, "解除", lambda: self.act(self.ctrl.clear_bot), "gray", h=26, size=9).pack(side="left")

        head("そのほか")
        lan = tk.BooleanVar(value=bool(st.get("allow_lan")))
        tk.Checkbutton(inner, text="同じLAN内の端末からも操作を許可(Tailscale以外)", variable=lan, bg=GCARD, activebackground=GCARD,
                       font=self.font(10), anchor="w").pack(fill="x", pady=(S(6), 0))
        rm = tk.BooleanVar(value=bool(self.ctrl.cfg.get("reduce_motion")))

        def rm_toggle():
            self.ctrl.cfg["reduce_motion"] = bool(rm.get())
            REDUCED["on"] = bool(rm.get()) or os_reduced_motion()
            try:
                save_config(self.ctrl.cfg)
            except Exception:
                pass
        tk.Checkbutton(inner, text="動きを減らす(アニメーションを止める)", variable=rm, command=rm_toggle,
                       bg=GCARD, activebackground=GCARD, font=self.font(10), anchor="w").pack(fill="x", pady=(S(4), 0))
        fast = tk.BooleanVar(value=bool(st.get("fast_on", True)))
        fl = tk.Label(inner, text=self.ctrl.fast_status(), bg=GCARD, fg="#5c5c5c", font=self.font(9), anchor="w")

        def fast_toggle():
            r = self.ctrl.set_fast(fast.get())
            fl.configure(text=self.ctrl.fast_status())
            if r.get("msg"):
                self.say(r["msg"])
        tk.Checkbutton(inner, text="高速取得を使う(scrcpy + adbutils。失敗したら自動で今までの方法に戻ります)", variable=fast, command=fast_toggle,
                       bg=GCARD, activebackground=GCARD, font=self.font(10), anchor="w").pack(fill="x", pady=(S(4), 0))
        fl.pack(fill="x", padx=S(24))
        orow = tk.Frame(inner, bg=GCARD)
        orow.pack(fill="x", pady=(S(8), 0))
        self.btn(orow, "ホストのADBKeyboardを設定", lambda: self.act(self.ctrl.setup_kb), "gray", h=26, size=9).pack(side="left", padx=(0, S(6)))
        self.btn(orow, "通常のキーボードに戻す(合言葉入力など)", lambda: self.act(self.ctrl.kb_normal), "gray", h=26, size=9).pack(side="left", padx=(0, S(6)))
        orow2 = tk.Frame(inner, bg=GCARD)
        orow2.pack(fill="x", pady=(S(6), 0))

        def open_debug():
            try:
                os.makedirs(DEBUG_DIR, exist_ok=True)
                os.startfile(DEBUG_DIR)
            except Exception as e:
                self.say("開けませんでした: %s" % e)
        self.btn(orow2, "debugフォルダを開く", open_debug, "gray", h=26, size=9).pack(side="left")
        tk.Label(inner, text="書庫周回ツール v%s / ポート %s" % (s.get("version"), s.get("port")), bg=GCARD, fg="#6a6a6a",
                 font=self.font(9), anchor="w").pack(fill="x", pady=(S(14), 0))

        def save():
            body = {"adb": V["adb"].get().strip(), "serials": [V["s%d" % i].get().strip() for i in range(3)], "allow_lan": bool(lan.get())}
            key = V["key"].get().strip()

            def work():
                if key and key != (self.ctrl.cfg.get("key") or ""):
                    r = self.ctrl.set_key(key)
                    if not r.get("ok"):
                        return r
                nb = self.ctrl.set_notify(V["durl"].get().strip() or None, int(V["stuck"].get().strip() or 0) if V["stuck"].get().strip().isdigit() else 0)
                if not nb.get("ok"):
                    return nb
                return self.ctrl.save_settings(body)

            def done(r):
                self.say((r or {}).get("msg") or "保存しました")
                if (r or {}).get("ok"):
                    d.destroy()
                self.refresh()
            self.bg(work, cb=done)

        def quit_tool():
            from tkinter import messagebox
            if messagebox.askyesno("終了", "ツールを終了します。周回も止まります。よろしいですか?", parent=d):
                self.quit()
        self.btn(foot, "保存", save, "dark", w=S(100), h=34).pack(side="left")
        self.btn(foot, "閉じる", d.destroy, "gray", w=S(100), h=34).pack(side="left", padx=(S(8), 0))
        self.btn(foot, "ツールを終了", quit_tool, "soft", h=34).pack(side="right")


def insts_serial(s, i):
    try:
        return s["instances"][i]["serial"]
    except Exception:
        return ""


# ---------------------------------------------------------------- 制御(Web UIから呼ばれる)
def _norm_kana(s):
    import unicodedata
    s = unicodedata.normalize("NFKC", s or "").lower()
    s = "".join(chr(ord(c) - 0x60) if "\u30a1" <= c <= "\u30f6" else c for c in s)
    return re.sub(r"[\s\u30fc\u30fb\-]", "", s)


class DiscordBot(threading.Thread):
    """Discordのチャンネルに書き込まれたコマンドで操作する(REST取得のみ。外から接続を受け付けない)。
    自分のユーザーIDからのメッセージだけを、指定チャンネルでだけ受け付ける。"""
    API = "https://discord.com/api/v10"
    HELP = ("**書庫周回ツール コマンド**\n"
            "`!status` 状況と各台の画面 / `!start` 全台開始 / `!stop` 全台停止\n"
            "`!quest` 履歴を表示 / `!quest 1` 履歴の1番を選択 / `!quest 名前` 名前で検索して選択\n"
            "`!item on|off` 宝箱アイテム / `!rotate 5` ホスト交代の周回数(0で交代なし)\n"
            "`!menu` 操作パネル(ボタン)を出し直す")

    PANEL = [("▶", "start"), ("⏹", "stop"), ("📊", "status"), ("🎯", "quest"), ("📦", "item")]
    NUMS = ["1\ufe0f\u20e3", "2\ufe0f\u20e3", "3\ufe0f\u20e3", "4\ufe0f\u20e3", "5\ufe0f\u20e3"]
    PANEL_TEXT = ("🎮 **書庫周回 操作パネル**(下のボタンをタップ)\n"
                  "▶ 全台開始　⏹ 全台停止　📊 状況と画面　🎯 クエスト選択(履歴)　📦 宝箱アイテム切替\n"
                  "※文字コマンドも使えます(`!help`)")

    def __init__(self, ctrl, token, channel, owner):
        super().__init__(daemon=True)
        self.panel_id = None
        self.quest_id = None
        self.cnt = {}
        self.ctrl, self.token, self.channel, self.owner = ctrl, token, str(channel), str(owner)
        self.stop_ev = threading.Event()
        self.status = "接続中…"
        self.last_id = None

    # -- HTTP
    def _req(self, method, path, body=None, ctype="application/json", timeout=15):
        data = None
        if body is not None:
            data = body if isinstance(body, (bytes, bytearray)) else json.dumps(body, ensure_ascii=False).encode("utf-8")
        req = urllib.request.Request(self.API + path, data=data, method=method, headers={
            "Authorization": "Bot " + self.token, "Content-Type": ctype,
            "User-Agent": "DiscordBot (https://example.invalid, 1.0)"})
        with urllib.request.urlopen(req, timeout=timeout) as r:
            raw = r.read()
            return json.loads(raw.decode("utf-8")) if raw else {}

    def send(self, text, images=None):
        try:
            if images:
                b = "----shoko" + secrets.token_hex(8)
                parts = [("--%s\r\nContent-Disposition: form-data; name=\"payload_json\"\r\nContent-Type: application/json\r\n\r\n%s\r\n"
                          % (b, json.dumps({"content": text[:1900]}, ensure_ascii=False))).encode("utf-8")]
                for i, (fn, d) in enumerate(images[:4]):
                    parts.append(("--%s\r\nContent-Disposition: form-data; name=\"files[%d]\"; filename=\"%s\"\r\nContent-Type: image/jpeg\r\n\r\n"
                                  % (b, i, fn)).encode("utf-8") + d + b"\r\n")
                parts.append(("--%s--\r\n" % b).encode("utf-8"))
                self._req("POST", "/channels/%s/messages" % self.channel, b"".join(parts), "multipart/form-data; boundary=" + b, 30)
            else:
                self._req("POST", "/channels/%s/messages" % self.channel, {"content": text[:1900]})
            return True
        except Exception:
            return False

    # -- リアクション操作パネル(ボタン代わり)
    @staticmethod
    def _e(s):
        return s.replace("\ufe0f", "")

    def post_message(self, text, emojis):
        m = self._req("POST", "/channels/%s/messages" % self.channel, {"content": text})
        for em in emojis:
            try:
                self._req("PUT", "/channels/%s/messages/%s/reactions/%s/@me" % (self.channel, m["id"], urllib.parse.quote(em)))
            except Exception:
                pass
            time.sleep(0.45)
        return m["id"]

    def ensure_panel(self, force=False):
        pid = self.ctrl.cfg.get("bot_panel", "")
        if pid and not force:
            try:
                self._req("GET", "/channels/%s/messages/%s" % (self.channel, pid))
                self.panel_id = pid
                return
            except Exception:
                pass
        self.panel_id = self.post_message(self.PANEL_TEXT, [e for e, _ in self.PANEL])
        self.ctrl.cfg["bot_panel"] = self.panel_id
        self.ctrl._save_user_state()
        try:
            self._req("PUT", "/channels/%s/pins/%s" % (self.channel, self.panel_id))
        except Exception:
            pass

    def _taps(self, mid):
        """メッセージのリアクションから、あなたが押したものを返す(押したら消して、また押せるようにする)"""
        try:
            msg = self._req("GET", "/channels/%s/messages/%s" % (self.channel, mid))
        except urllib.error.HTTPError as e:
            if e.code == 404:
                return None
            return []
        out = []
        for r in msg.get("reactions") or []:
            em = (r.get("emoji") or {}).get("name") or ""
            key = (mid, self._e(em))
            base = 1 if r.get("me") else 0
            last = self.cnt.get(key, base)
            cnt = r.get("count", 0)
            if cnt > last:
                try:
                    users = self._req("GET", "/channels/%s/messages/%s/reactions/%s?limit=10" % (self.channel, mid, urllib.parse.quote(em)))
                except Exception:
                    users = []
                if any(str(u.get("id")) == self.owner for u in users):
                    out.append(self._e(em))
                    try:
                        self._req("DELETE", "/channels/%s/messages/%s/reactions/%s/%s" % (self.channel, mid, urllib.parse.quote(em), self.owner))
                        cnt = base
                    except Exception:
                        pass
            self.cnt[key] = cnt
        return out

    def poll_panels(self):
        if self.panel_id:
            taps = self._taps(self.panel_id)
            if taps is None:
                self.ensure_panel(force=True)
                taps = []
            for t in taps:
                act = next((a for e, a in self.PANEL if self._e(e) == t), None)
                if act:
                    self.do_action(act)
        if self.quest_id:
            taps = self._taps(self.quest_id)
            if taps is None:
                self.quest_id = None
            else:
                for t in taps:
                    for i, n in enumerate(self.NUMS):
                        if self._e(n) == t and i < len(self.ctrl.history):
                            h = self.ctrl.history[i]
                            self.ctrl.set_monster(h["monster"], h.get("attr", ""), h.get("diff", ""))
                            self.send("✅ クエスト: %s" % h["monster"])
                            try:
                                self._req("DELETE", "/channels/%s/messages/%s" % (self.channel, self.quest_id))
                            except Exception:
                                pass
                            self.quest_id = None
                            break
                    if not self.quest_id:
                        break

    def do_action(self, act):
        c = self.ctrl
        if act == "start":
            self.send("▶ " + c.start_all().get("msg", "開始しました"))
        elif act == "stop":
            self.send("■ " + c.stop_all().get("msg", "停止します"))
        elif act == "status":
            self.send(c.status_text(), c.status_images())
        elif act == "item":
            on = not c.cfg.get("item_on")
            c.set_item(on)
            self.send("📦 宝箱アイテム: " + ("ON" if on else "OFF"))
        elif act == "quest":
            hist = c.history[:5]
            if not hist:
                return self.send("履歴がありません。`!quest 名前` で選んでください")
            lines = ["🎯 **クエスト履歴**(番号をタップ)  現在: %s" % (c.cfg.get("monster") or "(未選択)")]
            lines += ["%s %s%s" % (self.NUMS[i], h["monster"], "(%s)" % h["diff"] if h.get("diff") else "") for i, h in enumerate(hist)]
            self.quest_id = self.post_message("\n".join(lines), self.NUMS[:len(hist)])

    # -- ループ
    def run(self):
        try:
            me = self._req("GET", "/users/@me")
            self.status = "接続中: %s" % me.get("username", "bot")
            latest = self._req("GET", "/channels/%s/messages?limit=1" % self.channel)
            self.last_id = latest[0]["id"] if latest else "0"      # 起動前の発言は無視
        except urllib.error.HTTPError as e:
            self.status = {401: "トークンが無効です", 403: "チャンネルを見る権限がありません", 404: "チャンネルIDが違います"}.get(e.code, "エラー %s" % e.code)
            return
        except Exception as e:
            self.status = "接続できません: %s" % e
        fails = 0
        try:
            self.ensure_panel()
        except Exception:
            pass
        while not self.stop_ev.wait(2 if fails == 0 else min(30, 3 + fails * 3)):
            try:
                self.poll_panels()
                msgs = self._req("GET", "/channels/%s/messages?after=%s&limit=20" % (self.channel, self.last_id))
                if fails:
                    self.status = "接続中"
                fails = 0
                for m in sorted(msgs, key=lambda x: int(x["id"])):
                    self.last_id = m["id"]
                    a = m.get("author") or {}
                    if a.get("bot") or str(a.get("id")) != self.owner:
                        continue
                    txt = (m.get("content") or "").strip()
                    if txt.startswith(("!", "！")):
                        self.handle(txt[1:].strip())
            except urllib.error.HTTPError as e:
                fails += 1
                self.status = "エラー %s" % e.code
                if e.code in (401, 403, 404):
                    return
            except Exception:
                fails += 1
                self.status = "通信エラー(再試行中)"

    def handle(self, cmd):
        c = self.ctrl
        parts = cmd.split(None, 1)
        name = parts[0].lower() if parts else ""
        arg = parts[1].strip() if len(parts) > 1 else ""
        try:
            if name in ("menu", "panel", "メニュー", "パネル"):
                self.ensure_panel(force=True)
            elif name in ("help", "ヘルプ", "?"):
                self.send(self.HELP)
            elif name in ("status", "状況", "s"):
                self.send(c.status_text(), c.status_images())
            elif name in ("start", "開始"):
                self.send("▶ " + c.start_all().get("msg", "開始しました"))
            elif name in ("stop", "停止"):
                self.send("■ " + c.stop_all().get("msg", "停止します"))
            elif name in ("item", "宝箱"):
                on = arg.lower() in ("on", "オン", "1", "使う")
                if arg.lower() not in ("on", "off", "オン", "オフ", "1", "0", "使う", "使わない"):
                    return self.send("使い方: `!item on` / `!item off`")
                c.set_item(on)
                self.send("宝箱アイテム: " + ("ON" if on else "OFF"))
            elif name in ("rotate", "交代"):
                if not arg.isdigit():
                    return self.send("使い方: `!rotate 5`(0で交代なし)")
                c.set_rotate(int(arg))
                self.send("ホスト交代: " + ("%d周ごと" % int(arg) if int(arg) else "なし"))
            elif name in ("quest", "クエスト", "q"):
                self.cmd_quest(arg)
            else:
                self.send("コマンドが分かりません。`!help` で一覧を表示します。")
        except Exception as e:
            self.send("エラー: %s" % e)

    def cmd_quest(self, arg):
        c = self.ctrl
        hist = c.history
        if not arg:
            lines = ["現在: %s" % (c.cfg.get("monster") or "(未選択)")]
            lines += ["%d. %s%s" % (i + 1, h["monster"], "(%s)" % h["diff"] if h.get("diff") else "") for i, h in enumerate(hist)]
            return self.send("\n".join(lines) + ("\n`!quest 番号` で選択" if hist else ""))
        if arg.isdigit() and 1 <= int(arg) <= len(hist):
            h = hist[int(arg) - 1]
            c.set_monster(h["monster"], h.get("attr", ""), h.get("diff", ""))
            return self.send("✅ クエスト: %s" % h["monster"])
        k = _norm_kana(arg)
        hits = [q for q in c.quests if k in _norm_kana(q["monster"])]
        exact = [q for q in hits if _norm_kana(q["monster"]) == k]
        hits = exact or hits
        if len(hits) == 1 or exact:
            q = hits[0]
            c.set_monster(q["monster"], q.get("attr", ""), q.get("diff", ""))
            return self.send("✅ クエスト: %s(%s %s)" % (q["monster"], q.get("attr", ""), q.get("diff", "")))
        if not hits:
            return self.send("「%s」に一致するクエストが見つかりません" % arg)
        self.send("候補が%d件あります。もう少し絞ってください:\n%s" % (len(hits), "\n".join("・%s(%s)" % (q["monster"], q.get("diff", "")) for q in hits[:12])))


class Controller:
    def __init__(self, matcher=None, cfg=None):
        self.cfg = cfg if cfg is not None else load_config()
        self.m = matcher or Matcher()
        self.workers = {}            # idx -> Worker
        self.status = {}             # serial -> 状態テキスト
        self.last_lap = {}           # idx -> 直近の周回数
        self.upd = {"ok": False, "new": False, "latest": "", "can": bool(upd_script_path()), "checked": 0, "msg": ""}
        self.qo_last = {}            # idx -> 「クエスト中だけ自動」の直近の結果(完了/中止と時刻)
        self.logs = collections.deque(maxlen=300)
        self.lock = threading.RLock()
        self.quests = sort_quests(load_quests())
        self.quests_rev = 1
        self.updating = False
        self.update_msg = ""
        self.quit_ev = threading.Event()
        self.shot_cache = {}
        self.shot_cache_z = {}
        self.shot_locks = [threading.Lock() for _ in range(3)]
        self._norm_instances()
        self._load_user_state()
        self.bot = None
        FAST.configure(self.cfg.get("fast_on", True), self.cfg.get("adb"), self.log)
        self.swap_ctx = None         # 全台MAX→入れ替え中の情報(None=通常)
        self.boot_imgs = {}
        if not os.environ.get("SHOKO_NO_BOT"):
            self.start_bot()
        if not os.environ.get("SHOKO_NO_HANDOFF"):
            threading.Thread(target=self._handoff_loop, daemon=True).start()
        # スマホ用のアクセスキー: フォルダを入れ替えても変わらないよう、ユーザー領域に保存して固定化する
        k = self._load_key() or self.cfg.get("key") or secrets.token_urlsafe(12)
        self._store_key(k)

    # -- 前回の選択・履歴(フォルダを入れ替えても引き継げるようユーザー領域に保存)
    @staticmethod
    def _state_path():
        base = os.environ.get("APPDATA") or os.path.expanduser("~")
        return os.path.join(base, "shoko_loop", "state.json")

    def _load_user_state(self):
        self.history = []
        try:
            with open(self._state_path(), "r", encoding="utf-8") as f:
                st = json.load(f)
            self.cfg["monster"] = str(st.get("monster", self.cfg.get("monster", "")))
            self.cfg["pick"] = st.get("pick") or {}
            self.cfg["item_on"] = bool(st.get("item_on", self.cfg.get("item_on", False)))
            self.cfg["kizuna_on"] = bool(st.get("kizuna_on", self.cfg.get("kizuna_on", False)))
            self.history = [h for h in (st.get("history") or []) if isinstance(h, dict) and h.get("monster")][:5]
            self.cfg["discord_url"] = str(st.get("discord_url", self.cfg.get("discord_url", "")))
            self.cfg["stuck_min"] = int(st.get("stuck_min", self.cfg.get("stuck_min", 10)))
            self.cfg["rotate_n"] = int(st.get("rotate_n", self.cfg.get("rotate_n", 5)))
            for k in ("bot_token", "bot_channel", "bot_owner", "bot_panel"):
                self.cfg[k] = str(st.get(k, self.cfg.get(k, "")))
        except Exception:
            pass
        if not self.history and self.cfg.get("monster"):
            pk = self.cfg.get("pick") or {}
            self.history = [{"monster": self.cfg["monster"], "attr": pk.get("attr", ""), "diff": pk.get("diff", "")}]

    def _save_user_state(self):
        try:
            os.makedirs(os.path.dirname(self._state_path()), exist_ok=True)
            with open(self._state_path(), "w", encoding="utf-8") as f:
                json.dump({"monster": self.cfg.get("monster", ""), "pick": self.cfg.get("pick") or {},
                           "item_on": bool(self.cfg.get("item_on")), "kizuna_on": bool(self.cfg.get("kizuna_on")), "history": self.history[:5],
                           "discord_url": self.cfg.get("discord_url", ""), "stuck_min": self.cfg.get("stuck_min", 10),
                           "rotate_n": self.cfg.get("rotate_n", 5),
                           "bot_token": self.cfg.get("bot_token", ""), "bot_channel": self.cfg.get("bot_channel", ""),
                           "bot_owner": self.cfg.get("bot_owner", ""), "bot_panel": self.cfg.get("bot_panel", "")},
                          f, ensure_ascii=False, indent=1)
        except Exception:
            pass

    # -- 設定
    def _norm_instances(self):
        ins = list(self.cfg.get("instances") or [])
        defaults = default_config()["instances"]
        while len(ins) < 3:
            ins.append(dict(defaults[len(ins)]))
        for it in ins:
            if it.get("role") not in ROLES:
                it["role"] = ROLE_OFF
        self.cfg["instances"] = ins[:3]

    def serial(self, idx):
        return self.cfg["instances"][idx]["serial"]

    def running(self, idx):
        w = self.workers.get(idx)
        return bool(w and w.is_alive())

    # -- ログ/状態コールバック
    def log(self, serial, msg):
        line = "[%s] %s %s" % (now_str(), serial.replace("emulator-", "emu"), msg)
        self.logs.append(line)

    def _status_cb(self, serial, text):
        self.status[serial] = text.split(" | ", 2)[-1]     # 「役割 | 周回 | 内容」の内容だけ表示

    def _done_cb(self, serial):
        with self.lock:
            for i, w in list(self.workers.items()):
                if w.serial == serial and not w.is_alive():
                    self.last_lap[i] = w.lap
                    if w.quest_only:
                        self.qo_last[i] = "%s %s" % ("停止しました" + ("(%d回完了)" % w.qo_count if w.qo_count else ""), now_str()[:5])
                    self.workers.pop(i, None)

    # -- Discord Bot(操作)
    def status_text(self):
        lines = ["📊 **状況**  クエスト: %s / 宝箱アイテム: %s / ホスト交代: %s" % (
            self.cfg.get("monster") or "(ショートカット)", "ON" if self.cfg.get("item_on") else "OFF",
            "%d周ごと" % self.cfg.get("rotate_n", 0) if self.cfg.get("rotate_n") else "なし")]
        for i, it in enumerate(self.cfg["instances"]):
            run = self.running(i)
            w = self.workers.get(i)
            lines.append("%s %s %s %s" % ("①②③"[i], it["role"], "(%d周)" % (w.lap if w else self.last_lap.get(i, 0)),
                                         self.status.get(it["serial"], "待機中") if run else "停止中"))
        return "\n".join(lines)

    def status_images(self):
        out = []
        for i in range(3):
            if self.running(i):
                d = self.shot(i)
                if d:
                    out.append(("%s.jpg" % "①②③"[i], d))
        return out

    def start_bot(self):
        if getattr(self, "bot", None):
            self.bot.stop_ev.set()
            self.bot = None
        t, ch, ow = self.cfg.get("bot_token", ""), self.cfg.get("bot_channel", ""), self.cfg.get("bot_owner", "")
        if t and ch and ow:
            self.bot = DiscordBot(self, t, ch, ow)
            self.bot.start()

    def bot_status(self):
        if not self.cfg.get("bot_token"):
            return "未設定"
        b = getattr(self, "bot", None)
        return b.status if b else "停止中"

    def set_bot(self, token=None, channel=None, owner=None):
        with self.lock:
            if token is not None and str(token).strip():
                self.cfg["bot_token"] = str(token).strip()
            if channel is not None and str(channel).strip():
                if not re.fullmatch(r"\d{15,25}", str(channel).strip()):
                    return {"ok": False, "msg": "チャンネルIDは数字です"}
                self.cfg["bot_channel"] = str(channel).strip()
                self.cfg["bot_panel"] = ""
            if owner is not None and str(owner).strip():
                if not re.fullmatch(r"\d{15,25}", str(owner).strip()):
                    return {"ok": False, "msg": "ユーザーIDは数字です"}
                self.cfg["bot_owner"] = str(owner).strip()
            self._save_user_state()
        self.start_bot()
        return {"ok": True}

    def clear_bot(self):
        with self.lock:
            for k in ("bot_token", "bot_channel", "bot_owner", "bot_panel"):
                self.cfg[k] = ""
            self._save_user_state()
        self.start_bot()
        return {"ok": True, "msg": "Discord操作を解除しました"}

    def bot_test(self):
        b = getattr(self, "bot", None)
        if not b:
            return {"ok": False, "msg": "未設定です"}
        time.sleep(1.5)
        ok = b.send("✅ 書庫周回ツールに接続しました。`!help` でコマンド一覧を表示します。")
        return {"ok": ok, "msg": "送信しました。Discordを確認してください" if ok else "送信に失敗: " + b.status}

    # -- 停止検知(Discord通知)・ホスト交代
    def _num(self, serial):
        for i, it in enumerate(self.cfg["instances"]):
            if it["serial"] == serial:
                return "①②③"[i]
        return "?"

    def notify(self, text, images=None):
        url = self.cfg.get("discord_url", "")
        if not url:
            return False
        threading.Thread(target=lambda: discord_notify(url, text, images), daemon=True).start()
        return True

    def _stuck_cb(self, serial, screen, idle, img):
        imgs = []
        for w in list(self.workers.values()):          # 全台の最後の画面を添付
            if w.last_img is not None:
                ok, buf = cv2.imencode(".jpg", w.last_img, [cv2.IMWRITE_JPEG_QUALITY, 70])
                if ok:
                    imgs.append(("%s.jpg" % self._num(w.serial), buf.tobytes()))
        self.notify("⚠ 書庫周回を停止しました\n%s が「%s」で %d分以上止まっていました。\nクエスト: %s"
                    % (self._num(serial), screen, int(idle // 60), self.cfg.get("monster") or "(ショートカット)"), imgs)
        self.log("全体", "停止検知のため全台を停止します")
        self.stop_all()

    def _rotate_cb(self, serial):
        """ホストが規定周回を終えた時に呼ばれる。交代できる相手がいれば交代処理を始めてTrue"""
        with self.lock:
            order = [i for i, it in enumerate(self.cfg["instances"])]
            cur = next((i for i in order if self.cfg["instances"][i]["serial"] == serial), None)
            if cur is None:
                return False
            nxt = None
            for k in range(1, 3):
                j = (cur + k) % 3
                if self.cfg["instances"][j]["role"] != ROLE_OFF:
                    nxt = j
                    break
            if nxt is None:
                return False
        threading.Thread(target=self._do_rotate, args=(cur, nxt), daemon=True).start()
        return True

    def _do_rotate(self, old, new):
        self.log("全体", "ホスト交代: %s → %s" % ("①②③"[old], "①②③"[new]))
        for i in (old, new):
            w = self.workers.get(i)
            if w:
                w.stop_ev.set()
        for i in (old, new):
            w = self.workers.get(i)
            if w and w is not threading.current_thread():
                w.join(timeout=15)
        with self.lock:
            self.cfg["instances"][old]["role"] = ROLE_GUEST
            self.cfg["instances"][new]["role"] = ROLE_HOST
            save_config(self.cfg)
        self.start(old)
        self.start(new)

    def show_native_mini(self):
        """枠なし・常に手前の小さなミニ表示(tkinter)を出す。出せなければFalse"""
        if not NATIVE_MINI_OK:
            return False
        if self.native_mini is not None and self.native_mini.alive and not self.native_mini.closing:
            return True
        self.mini_active = True
        self.bye_at = 0
        self.native_mini = NativeMini(self, self._mini_back, host=(self.gui.root if self.gui else None))
        self.native_mini.start()
        return True

    def _mini_back(self):
        """ミニ表示の「元に戻す」: 通常のブラウザ画面を開く"""
        self.cfg["last_view"] = "normal"
        save_config(self.cfg)
        self.bye_at = 0
        self.last_local_poll = 0
        if self.gui:                       # tkinterの通常画面に戻す
            self.mini_active = False
            self.gui.restore()
            return
        try:
            open_app_window("http://127.0.0.1:%d/" % WEB_PORT, "1500,660")
        finally:
            self.mini_active = False

    def set_rotate(self, n):
        with self.lock:
            self.cfg["rotate_n"] = max(0, min(99, int(n)))
            self._save_user_state()
            for w in self.workers.values():
                w.rotate_n = self.cfg["rotate_n"]
        return {"ok": True}

    def set_notify(self, url=None, stuck_min=None):
        with self.lock:
            if url is not None and str(url).strip():
                u = str(url).strip()
                if not u.startswith(("https://discord.com/api/webhooks/", "https://discordapp.com/api/webhooks/")):
                    return {"ok": False, "msg": "DiscordのWebhook URLではありません"}
                self.cfg["discord_url"] = u
            if stuck_min is not None:
                self.cfg["stuck_min"] = max(0, min(240, int(stuck_min)))
                for w in self.workers.values():
                    w.stuck_s = self.cfg["stuck_min"] * 60
            self._save_user_state()
        return {"ok": True}

    def clear_discord(self):
        with self.lock:
            self.cfg["discord_url"] = ""
            self._save_user_state()
        return {"ok": True, "msg": "Discord通知を解除しました"}

    def notify_test(self):
        if not self.cfg.get("discord_url"):
            return {"ok": False, "msg": "Webhook URLが未設定です"}
        ok = discord_notify(self.cfg["discord_url"], "✅ 書庫周回ツールからのテスト通知です")
        return {"ok": ok, "msg": "送信しました" if ok else "送信に失敗しました(URLとネット接続を確認)"}

    # -- 操作
    # -- 絆メーター: 全台MAX → 停止 → (入れ替えツールがアカウント入れ替え) → お知らせOKでホームへ → 再開
    HOME_BOOT_WAIT = 20        # 入れ替え直後、起動を待つ秒数
    HOME_BOOT_LIMIT = 480      # ホームに着くまでの最大秒数

    @staticmethod
    def _hand_path(name):
        return os.path.join(handoff_dir(), name)

    def _hand_read(self, name):
        p = self._hand_path(name)
        if not os.path.exists(p):
            return None
        try:
            with open(p, "r", encoding="utf-8") as f:
                j = json.load(f)
        except Exception:
            j = {}
        try:
            os.remove(p)
        except OSError:
            pass
        return j if isinstance(j, dict) else {}

    def _hand_write(self, name, obj):
        try:
            os.makedirs(handoff_dir(), exist_ok=True)
            p = self._hand_path(name)
            with open(p + ".tmp", "w", encoding="utf-8") as f:
                json.dump(obj, f, ensure_ascii=False)
            os.replace(p + ".tmp", p)
        except OSError:
            pass

    def _handoff_loop(self):
        n = 0
        while not self.quit_ev.is_set():
            try:
                if n % 2 == 0:       # 生きている合図(入れ替えツールが「応答があるか」を調べられるように)
                    self._hand_write("alive.json", {"time": time.time(), "ver": APP_VERSION})
                n += 1
                self._handoff_poll()
            except Exception as e:
                try:
                    self.log("全体", "入れ替え連携でエラー: %r" % (e,))
                except Exception:
                    pass
            self.quit_ev.wait(1.0)

    def _handoff_poll(self):
        j = self._hand_read("command.json")
        if j is not None and j.get("cmd") == "stop_for_swap":
            self._swap_stop(j)
        j = self._hand_read("swapped.json")
        if j is not None:
            self._swap_finished(j, True)
        j = self._hand_read("swap_failed.json")
        if j is not None:
            self._swap_finished(j, False)
        ctx = self.swap_ctx
        if ctx and time.time() - ctx["t"] > 1800:        # 入れ替えが終わらないまま長く経った
            self.swap_ctx = None
            self.notify("⚠ アカウント入れ替えの完了が確認できないため、待つのをやめました(周回は停止したままです)")

    def _swap_stop(self, j):
        sid = str(j.get("id", ""))
        try:
            self._swap_stop2(j, sid)
        except Exception as e:
            self.log("全体", "停止処理でエラー: %r" % (e,))
        finally:                                   # どんな場合でも返事は必ず返す(入れ替えツールが待ち続けないように)
            if not os.path.exists(self._hand_path("stopped.json")):
                self._hand_write("stopped.json", {"id": sid})

    def _swap_stop2(self, j, sid):
        with self.lock:
            idxs = [i for i in range(3) if self.running(i)]
            if not self.cfg.get("kizuna_on") or self.swap_ctx or not idxs:
                self._hand_write("stopped.json", {"id": sid, "refused": True})
                return
            self.swap_ctx = {"id": sid, "idxs": idxs, "t": time.time()}
        self.log("全体", "全台の絆メーターがMAX → 全台を停止してアカウントを入れ替えます")
        self.notify("💖 3台とも絆メーターがMAXになりました。周回を停止して、アカウントを入れ替えます")
        self.stop_all()
        t0 = time.time()
        while time.time() - t0 < 30 and any(self.running(i) for i in range(3)):
            time.sleep(0.3)
        self._hand_write("stopped.json", {"id": sid})

    def _swap_finished(self, j, ok):
        ctx = self.swap_ctx
        if not ctx or str(j.get("id", "")) != ctx["id"]:
            return
        if not ok:
            self.swap_ctx = None
            self.log("全体", "アカウントの入れ替えに失敗したため、停止したままにします")
            self.notify("⚠ アカウントの入れ替えに失敗しました。周回は停止したままです。\n%s" % j.get("msg", ""))
            return
        threading.Thread(target=self._resume_after_swap, args=(ctx,), daemon=True).start()

    def _boot_to_home(self, idx):
        """入れ替え後のゲームを、お知らせのOKなどを押しながらホームまで進める。ホームに着いたらTrue"""
        serial = self.serial(idx)
        dev = Device(self.cfg.get("adb"), serial)
        self.status[serial] = "入れ替え後の起動待ち"
        if self.quit_ev.wait(self.HOME_BOOT_WAIT):
            return False
        t0 = time.time()
        homes = 0
        blind = 0
        thr = self.m.t["ok_news"][2]
        while time.time() - t0 < self.HOME_BOOT_LIMIT and not self.quit_ev.is_set():
            try:
                img = dev.screenshot()
            except Exception:
                img = None
            if img is None:
                self.quit_ev.wait(2.0)
                continue
            self.boot_imgs[idx] = img
            gray = cv2.cvtColor(img, cv2.COLOR_BGR2GRAY)
            scr = self.m.detect(gray)
            if scr == "home":
                homes += 1
                self.status[serial] = "ホームに到着"
                if homes >= 2:               # 一瞬だけホームに見える画面を除く
                    return True
                self.quit_ev.wait(1.2)
                continue
            homes = 0
            sc, pos = self.m.best(gray, "ok_news")
            tw, th = self.m.size("ok_news")
            if sc < thr:                    # 画像で見つからなくても、オレンジ色のボタンの形で探す
                found = self.m.find_orange_ok(img)
                if found:
                    pos, (tw, th) = found[0], found[1]
                    sc = thr
            if sc >= thr:
                dev.tap(pos[0] + random.uniform(-tw * 0.2, tw * 0.2), pos[1] + random.uniform(-th * 0.2, th * 0.2))
                self.status[serial] = "お知らせのOKを押しています"
                self.log(serial, "お知らせのOKを押す")
                self.quit_ev.wait(1.8)
                continue
            self.status[serial] = "画面をタップしてホームへ"
            blind += 1
            if blind % 25 == 0:         # OKが見つからないまま長く続く → 画面を保存(原因調べ用)
                try:
                    os.makedirs(DEBUG_DIR, exist_ok=True)
                    fn = "boot_%s_%s.png" % (serial.replace(":", "-"), datetime.datetime.now().strftime("%H%M%S"))
                    cv2.imwrite(os.path.join(DEBUG_DIR, fn), img)
                    self.log(serial, "OKボタンが見つからない画面が続いています debug/" + fn)
                except Exception:
                    pass
            dev.tap(216 + random.randint(-30, 30), 500 + random.randint(-40, 40))
            self.quit_ev.wait(2.0)
        return False

    def _resume_after_swap(self, ctx):
        idxs = ctx["idxs"]
        self.log("全体", "入れ替え完了 → 各台をホームまで進めます")
        self.notify("🔄 アカウントを入れ替えました。各台をホームまで進めます")
        results = {}

        def work(i):
            results[i] = self._boot_to_home(i)
        ths = [threading.Thread(target=work, args=(i,), daemon=True) for i in idxs]
        for t in ths:
            t.start()
        for t in ths:
            t.join()
        if self.quit_ev.is_set():
            return
        self.swap_ctx = None
        if all(results.get(i) for i in idxs):
            self.log("全体", "全台がホームに着きました → 周回を再開します")
            self.notify("▶ 全台がホームに着きました。周回を再開します")
            for i in idxs:
                self.start(i)
        else:
            bad = [i for i in idxs if not results.get(i)]
            imgs = []
            for i in bad:
                im = self.boot_imgs.get(i)
                if im is not None:
                    ok, buf = cv2.imencode(".jpg", im, [cv2.IMWRITE_JPEG_QUALITY, 70])
                    if ok:
                        imgs.append(("%s.jpg" % "①②③"[i], buf.tobytes()))
            self.log("全体", "ホームに着けない台があるため、周回は再開しません")
            self.notify("⚠ ホームに着けない台があります(%s)。周回は停止したままです" % "".join("①②③"[i] for i in bad), imgs)

    def set_role(self, idx, role):
        if role not in ROLES:
            return {"ok": False, "msg": "役割が不正です"}
        with self.lock:
            if self.running(idx):
                return {"ok": False, "msg": "動作中は役割を変えられません(先に停止)"}
            self.cfg["instances"][idx]["role"] = role
            save_config(self.cfg)
        return {"ok": True}

    def start(self, idx):
        with self.lock:
            it = self.cfg["instances"][idx]
            if self.running(idx):
                return {"ok": True, "msg": "すでに動作中です"}
            if it["role"] == ROLE_OFF:
                return {"ok": False, "msg": "%d台目は「停止」になっています" % (idx + 1)}
            settings = {"adb": self.cfg.get("adb"), "monster": self.cfg.get("monster", ""), "item_on": self.cfg.get("item_on", False),
                        "kizuna_on": self.cfg.get("kizuna_on", False), "stuck_min": self.cfg.get("stuck_min", 10), "rotate_n": self.cfg.get("rotate_n", 5),
                        "coords": self.cfg.get("coords") or {}}
            w = Worker(it["serial"], it["role"], settings, self.m, self.log, self._status_cb, self._done_cb)
            w.stuck_cb = self._stuck_cb
            w.rotate_cb = self._rotate_cb
            self.workers[idx] = w
            self.status[it["serial"]] = "開始中…"
            w.start()
        return {"ok": True}

    # ---- 自動更新
    def update_check(self):
        info = upd_check(UPDATE_NAME, APP_VERSION)
        with self.lock:
            self.upd = info if info.get("ok") else dict(self.upd, msg=info.get("msg", ""), checked=time.time())
            if info.get("ok"):
                self.upd["checked"] = time.time()
                self.upd["msg"] = ""
        return info

    def update_apply(self):
        info = dict(self.upd)
        if not info.get("new"):
            info = self.update_check()
        if not info.get("ok") or not info.get("new"):
            return {"ok": False, "msg": info.get("msg") or "すでに最新です"}
        self.stop_all()
        time.sleep(1.5)
        r = upd_apply(UPDATE_NAME, info)
        if not r.get("ok"):
            return r
        self.log("全体", "v%s に更新しました。再起動します" % info.get("latest"))
        threading.Timer(1.0, self._restart_now).start()
        return {"ok": True, "msg": "v%s に更新しました。再起動します" % info.get("latest")}

    def _restart_now(self):
        try:
            upd_restart()
        finally:
            os._exit(0)

    def _update_loop(self):
        time.sleep(6)
        first = True
        while not self.quit_ev.is_set():
            info = self.update_check()
            if (first and info.get("ok") and info.get("new") and self.cfg.get("auto_update", True)
                    and not os.environ.get("MONST_JUST_UPDATED") and upd_script_path()
                    and not any(self.running(i) for i in range(3))):
                self.update_apply()
            first = False
            if self.quit_ev.wait(4 * 3600):
                break

    def set_fast(self, on):
        self.cfg["fast_on"] = bool(on)
        save_config(self.cfg)
        FAST.fail_until.clear()
        FAST.configure(bool(on), self.cfg.get("adb"), self.log)
        if on and not fast_libs_ok():
            return {"ok": False, "msg": "高速取得に必要な部品(%s)が入っていないため、今までの方法で動きます" % fast_libs_text()}
        return {"ok": True, "msg": "高速取得を%sにしました" % ("ON" if on else "OFF")}

    def fast_status(self):
        n = sum(1 for st in list(FAST.streams.values()) if st.alive)
        if not fast_libs_ok():
            return "高速取得: 使えません(%s)" % fast_libs_text()
        if not FAST.enabled:
            return "高速取得: OFF"
        return "高速取得: ON(接続中 %d台)" % n

    def set_auto_update(self, on):
        self.cfg["auto_update"] = bool(on)
        save_config(self.cfg)
        return {"ok": True}

    def set_qo_mode(self, mode):
        """その他タブの周回機能を選ぶ(同時に1つだけ。""でOFF)"""
        mode = (mode or "").strip()
        with self.lock:
            if any(w.quest_only and w.is_alive() for w in self.workers.values()):
                return {"ok": False, "msg": "動作中は切り替えられません(先に停止)"}
            if mode and mode not in QO_IDS:
                return {"ok": False}
            self.cfg["qo_mode"] = mode
            save_config(self.cfg)
        return {"ok": True}

    def start_quest_only(self, idxs):
        """その他タブ: 選んだ周回機能で、指定の台を動かす(停止するまで続く)"""
        mode = self.cfg.get("qo_mode") or ""
        if not mode:
            return {"ok": False, "msg": "周回機能をONにしてください"}
        started, busy = [], []
        with self.lock:
            for i in idxs:
                if not isinstance(i, int) or not 0 <= i < 3:
                    continue
                if self.running(i):
                    busy.append(i + 1)
                    continue
                it = self.cfg["instances"][i]
                settings = {"adb": self.cfg.get("adb"), "kizuna_on": self.cfg.get("kizuna_on", False),
                            "stuck_min": self.cfg.get("stuck_min", 10), "coords": self.cfg.get("coords") or {}}
                w = Worker(it["serial"], ROLE_GUEST, settings, self.m, self.log, self._status_cb, self._done_cb)
                w.quest_only = True
                w.qo_mode = mode
                w.stuck_cb = self._stuck_cb
                self.workers[i] = w
                self.status[it["serial"]] = "開始中…"
                self.qo_last.pop(i, None)
                w.start()
                started.append(i + 1)
        if not started:
            return {"ok": False, "msg": ("%s台目は動作中です" % "・".join(map(str, busy))) if busy else "対象の台がありません"}
        msg = "%s台目を開始しました" % "・".join(map(str, started))
        if busy:
            msg += "(%s台目は動作中のため除く)" % "・".join(map(str, busy))
        return {"ok": True, "msg": msg}

    def stop_quest_only(self):
        with self.lock:
            for w in self.workers.values():
                if w.quest_only and w.is_alive():
                    w.stop_ev.set()
        return {"ok": True, "msg": "停止します"}

    def stop(self, idx):
        with self.lock:
            w = self.workers.get(idx)
            if w:
                w.stop_ev.set()
        return {"ok": True}

    def start_all(self):
        roles = [it["role"] for it in self.cfg["instances"]]
        warn = ""
        if roles.count(ROLE_HOST) != 1 and ROLE_GUEST in roles:
            warn = "ホストが1台ではありません"
        n = 0
        for i in range(3):
            r = self.start(i)
            if r.get("ok") and self.cfg["instances"][i]["role"] != ROLE_OFF:
                n += 1
        return {"ok": True, "msg": warn or "%d台を開始しました" % n}

    def stop_all(self):
        for i in range(3):
            self.stop(i)
        return {"ok": True, "msg": "停止します"}

    def set_monster(self, monster, attr="", diff=""):
        with self.lock:
            self.cfg["monster"] = (monster or "").strip()
            self.cfg["pick"] = {"attr": attr or "", "diff": diff or ""}
            save_config(self.cfg)
            if self.cfg["monster"]:      # 履歴: 同じクエストは先頭に移動、最大5件
                self.history = [h for h in self.history if h.get("monster") != self.cfg["monster"]]
                self.history.insert(0, {"monster": self.cfg["monster"], "attr": attr or "", "diff": diff or ""})
                self.history = self.history[:5]
            self._save_user_state()
            for w in self.workers.values():
                w.change_monster(self.cfg["monster"])
        return {"ok": True}

    def set_item(self, on):
        with self.lock:
            self.cfg["item_on"] = bool(on)
            save_config(self.cfg)
            self._save_user_state()
            for w in self.workers.values():
                w.set_item(self.cfg["item_on"])
        return {"ok": True}

    def set_kizuna(self, on):
        with self.lock:
            self.cfg["kizuna_on"] = bool(on)
            save_config(self.cfg)
            self._save_user_state()
            for w in self.workers.values():
                w.set_kizuna(self.cfg["kizuna_on"])
        return {"ok": True}

    def update_quests(self):
        with self.lock:
            if self.updating:
                return {"ok": True, "msg": "更新中です"}
            self.updating = True
            self.update_msg = ""

        def job():
            msg = ""
            try:
                res = fetch_gamewith()
                if len(res) < 20:
                    msg = ("一覧を%d件しか読み取れませんでした。一覧は変更していません"
                           "(debug/gamewith_page.html を確認)" % len(res))
                else:
                    save_quests(res)
                    qs = sort_quests(load_quests())
                    with self.lock:
                        self.quests = qs
                        self.quests_rev += 1
                    msg = "クエスト一覧を更新しました(%d件)" % len(res)
            except Exception as e:
                msg = "一覧の取得に失敗: %s" % e
            self.log("-", msg)
            with self.lock:
                self.update_msg = msg
                self.updating = False
        threading.Thread(target=job, daemon=True).start()
        return {"ok": True, "msg": "GameWithから取得中…"}

    def save_settings(self, data):
        with self.lock:
            if any(self.running(i) for i in range(3)):
                return {"ok": False, "msg": "動作中は設定を変更できません(先に停止)"}
            adb = (data.get("adb") or "").strip()
            if adb:
                self.cfg["adb"] = adb
            ser = data.get("serials")
            if isinstance(ser, list) and len(ser) == 3 and all(isinstance(s, str) and s.strip() for s in ser):
                for i in range(3):
                    self.cfg["instances"][i]["serial"] = ser[i].strip()
            if "allow_lan" in data:
                self.cfg["allow_lan"] = bool(data["allow_lan"])
            save_config(self.cfg)
        return {"ok": True, "msg": "保存しました"}

    @staticmethod
    def _key_path():
        base = os.environ.get("APPDATA") or os.path.expanduser("~")
        return os.path.join(base, "shoko_loop", "access_key.txt")

    def _load_key(self):
        try:
            with open(self._key_path(), "r", encoding="utf-8") as f:
                k = f.read().strip()
            return k if re.fullmatch(r"[A-Za-z0-9_\-]{8,64}", k) else ""
        except Exception:
            return ""

    def _store_key(self, k):
        self.cfg["key"] = k
        save_config(self.cfg)
        try:
            os.makedirs(os.path.dirname(self._key_path()), exist_ok=True)
            with open(self._key_path(), "w", encoding="utf-8") as f:
                f.write(k)
        except Exception:
            pass

    def new_key(self):
        with self.lock:
            self._store_key(secrets.token_urlsafe(12))
        return {"ok": True, "msg": "キーを再発行しました(スマホは新しいリンクで開き直してください)"}

    def set_key(self, k):
        k = (k or "").strip()
        if not re.fullmatch(r"[A-Za-z0-9_\-]{8,64}", k):
            return {"ok": False, "msg": "キーは半角英数字と - _ で8〜64文字にしてください"}
        with self.lock:
            self._store_key(k)
        return {"ok": True, "msg": "キーを変更しました"}

    def kb_normal(self):
        for i in range(3):
            if self.running(i) and self.cfg["instances"][i]["role"] == ROLE_HOST:
                return {"ok": False, "msg": "ホスト動作中は切り替えられません(先に停止)"}
        for it in self.cfg["instances"]:
            threading.Thread(target=restore_normal_ime, args=(self.cfg["adb"], it["serial"], self.log), daemon=True).start()
        return {"ok": True, "msg": "通常のキーボードに戻しています(ログを確認)"}

    def setup_kb(self):
        hosts = [it["serial"] for it in self.cfg["instances"] if it["role"] == ROLE_HOST]
        if not hosts:
            return {"ok": False, "msg": "ホストの台がありません"}
        for s in hosts:
            threading.Thread(target=setup_adbkeyboard, args=(self.cfg["adb"], s, self.log), daemon=True).start()
        return {"ok": True, "msg": "ADBKeyboardを設定中(ログを確認)"}

    bye_at = 0
    mini_active = False          # 枠なしのミニ表示を出している間は、ブラウザの画面が無くても終了しない
    native_mini = None
    gui = None                   # PC用の通常画面(tkinter)。使っているときだけ入る
    last_local_poll = 0

    def shutdown(self):
        try:
            FAST.stop_all()
        except Exception:
            pass
        for w in list(self.workers.values()):
            w.stop_ev.set()
        for w in list(self.workers.values()):
            w.join(timeout=3)

    # -- 画面(スマホ表示用JPEG)
    def shot(self, idx, fresh=False):
        """fresh=True: 手で操作する画面用(大きめ・キャッシュ短め・最新の画面を撮る)"""
        cache = self.shot_cache if not fresh else self.shot_cache_z
        ttl = 0.25 if fresh else 0.8
        c = cache.get(idx)
        if c and time.time() - c[0] < ttl:
            return c[1]
        with self.shot_locks[idx]:
            c = cache.get(idx)
            if c and time.time() - c[0] < ttl:
                return c[1]
            img = None
            w = self.workers.get(idx)
            if not fresh and w and w.is_alive() and w.last_img is not None and time.time() - w.last_img_ts < 4:
                img = w.last_img
            else:
                try:
                    img = Device(self.cfg.get("adb"), self.serial(idx)).screenshot()
                except Exception:
                    img = None
            if img is None:
                return None
            size = (360, 640) if fresh else (270, 480)
            small = cv2.resize(img, size, interpolation=cv2.INTER_AREA)
            ok, buf = cv2.imencode(".jpg", small, [cv2.IMWRITE_JPEG_QUALITY, 70 if fresh else 62])
            if not ok:
                return None
            data = buf.tobytes()
            cache[idx] = (time.time(), data)
            return data

    # -- スマホからの手動操作(タップ・スワイプ・戻る)
    def hold(self, idx, on):
        w = self.workers.get(idx)
        if w:
            w.hold_until = time.time() + 20 if on else 0.0
        return {"ok": True}

    def manual(self, idx, kind, d):
        try:
            dev = Device(self.cfg.get("adb"), self.serial(idx))
            def cl(v, hi):
                return max(0, min(hi, int(float(v))))
            if kind == "tap":
                dev.tap(cl(d.get("x"), 431), cl(d.get("y"), 767))
            elif kind == "swipe":
                dev.swipe(cl(d.get("x1"), 431), cl(d.get("y1"), 767), cl(d.get("x2"), 431), cl(d.get("y2"), 767),
                          max(80, min(1500, int(float(d.get("ms", 300))))))
            elif kind == "back":
                dev.keyevent(4)
            else:
                return {"ok": False, "msg": "不明な操作です"}
        except Exception as e:
            return {"ok": False, "msg": "操作できませんでした: %s" % e}
        w = self.workers.get(idx)
        if w and w.is_alive():
            w.hold_until = time.time() + 20       # 手で触ったので、自動操作はしばらく休む
        self.shot_cache_z.pop(idx, None)
        return {"ok": True}

    # -- 状態(UIへ)
    def state(self, local=False):
        with self.lock:
            inst = []
            for i, it in enumerate(self.cfg["instances"]):
                run = self.running(i)
                w = self.workers.get(i)
                inst.append({
                    "idx": i, "serial": it["serial"], "role": it["role"], "running": run,
                    "status": self.status.get(it["serial"], "待機中") if run else "待機中",
                    "lap": (w.lap if w else self.last_lap.get(i, 0)),
                    "qo": bool(w and w.quest_only and run),
                    "qo_last": self.qo_last.get(i, ""),
                })
            return {
                "version": APP_VERSION, "port": WEB_PORT,
                "instances": inst,
                "update": {"cur": APP_VERSION, "new": bool(self.upd.get("new")), "latest": self.upd.get("latest", ""),
                           "can": bool(self.upd.get("can")), "msg": self.upd.get("msg", ""), "checked": self.upd.get("checked", 0)},
                "auto_update": bool(self.cfg.get("auto_update", True)),
                "qo_mode": self.cfg.get("qo_mode", "quest"),
                "qo_modes": [{"id": m[0], "name": m[1], "desc": m[2], "temp": m[3]} for m in QO_MODES],
                "monster": self.cfg.get("monster", ""), "pick": self.cfg.get("pick") or {}, "item_on": bool(self.cfg.get("item_on")), "kizuna_on": bool(self.cfg.get("kizuna_on")), "history": self.history,
                "rotate_n": self.cfg.get("rotate_n", 5), "stuck_min": self.cfg.get("stuck_min", 10),
                "discord_set": bool(self.cfg.get("discord_url")), "bot_status": self.bot_status(),
                "bot_ids": [bool(self.cfg.get("bot_channel")), bool(self.cfg.get("bot_owner"))],
                "settings": {"adb": self.cfg.get("adb", ""), "allow_lan": bool(self.cfg.get("allow_lan")), "fast_on": bool(self.cfg.get("fast_on", True))},
                "local": bool(local),
                "key": self.cfg.get("key", "") if local else "",
                "diff_order": DIFF_ORDER,
                "quest_total": len(self.quests), "quest_updated": quests_updated_str(),
                "quests_rev": self.quests_rev,
                "updating": self.updating, "update_msg": self.update_msg,
                "urls": access_urls(self.cfg.get("key", "")) if local else [],
                "logs": list(self.logs)[-120:],
            }


# ---------------------------------------------------------------- Webサーバ
TAILSCALE_V4 = ipaddress.ip_network("100.64.0.0/10")
TAILSCALE_V6 = ipaddress.ip_network("fd7a:115c:a1e0::/48")


def ip_allowed(ip, allow_lan=False):
    """操作を受け付ける相手: 自分自身 / Tailscale / (許可時)同じLAN"""
    try:
        a = ipaddress.ip_address(ip.split("%")[0])
    except ValueError:
        return False
    if a.is_loopback:
        return True
    if a.version == 4 and a in TAILSCALE_V4:
        return True
    if a.version == 6 and a in TAILSCALE_V6:
        return True
    return bool(allow_lan and a.is_private)


def access_urls(key=""):
    urls, seen = [], set()
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            ip = info[4][0]
            if ip in seen or ip.startswith("127."):
                continue
            seen.add(ip)
            a = ipaddress.ip_address(ip)
            label = "Tailscale" if a in TAILSCALE_V4 else "LAN"
            urls.append({"label": label, "url": "http://%s:%d/?k=%s" % (ip, WEB_PORT, key)})
    except Exception:
        pass
    urls.sort(key=lambda u: 0 if u["label"] == "Tailscale" else 1)
    try:
        host = socket.gethostname()
        if host:
            urls.append({"label": "PC名(MagicDNS)", "url": "http://%s:%d/?k=%s" % (host, WEB_PORT, key)})
    except Exception:
        pass
    return urls


def key_token(key):
    return hmac.new(b"shoko_loop_v3", (key or "").encode("utf-8"), hashlib.sha256).hexdigest()


KEY_PAGE = """<!DOCTYPE html><html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>書庫周回</title><style>body{font-family:system-ui,"Yu Gothic UI",sans-serif;background:#F2F4F8;color:#1B2333;display:flex;min-height:100vh;align-items:center;justify-content:center;margin:0}
.c{background:#fff;border-radius:20px;padding:26px;max-width:340px;box-shadow:0 6px 24px rgba(20,30,60,.1)}h1{font-size:19px;margin:0 0 10px}
p{font-size:13px;color:#7A8499;line-height:1.6}input{width:100%;box-sizing:border-box;border:1.5px solid #E4E8F0;border-radius:12px;padding:11px;font-size:15px;margin:8px 0}
button{width:100%;background:#4C6EF5;color:#fff;border:0;border-radius:14px;padding:13px;font-size:15px;font-weight:700}</style></head>
<body><form class="c" onsubmit="location.href='/?k='+encodeURIComponent(document.getElementById('k').value);return false">
<h1>アクセスキーが必要です</h1><p>PC側の「スマホ」ボタンに出るリンクから開くか、キーを入力してください。</p>
<input id="k" type="password" autocomplete="off" placeholder="アクセスキー"><button>開く</button></form></body></html>"""


def make_handler(ctrl):
    class Handler(BaseHTTPRequestHandler):
        server_version = "ShokoLoop/" + APP_VERSION
        protocol_version = "HTTP/1.1"

        def log_message(self, *a):
            pass

        # -- 共通
        def _ip(self):
            return self.client_address[0]

        def _is_local(self):
            try:
                return ipaddress.ip_address(self._ip().split("%")[0]).is_loopback
            except ValueError:
                return False

        def _send(self, code, body, ctype="application/json; charset=utf-8", headers=None):
            if isinstance(body, (dict, list)):
                body = json.dumps(body, ensure_ascii=False).encode("utf-8")
            elif isinstance(body, str):
                body = body.encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            for k, v in (headers or {}).items():
                self.send_header(k, v)
            self.end_headers()
            if self.command != "HEAD":
                self.wfile.write(body)

        def _authed(self):
            if self._is_local():
                return True
            key = ctrl.cfg.get("key") or ""
            if not key:
                return False
            ck = SimpleCookie(self.headers.get("Cookie", ""))
            tok = ck["tok"].value if "tok" in ck else ""
            return hmac.compare_digest(tok, key_token(key))

        def _cookie_hdr(self):
            return "tok=%s; Path=/; HttpOnly; SameSite=Lax; Max-Age=31536000" % key_token(ctrl.cfg.get("key", ""))

        def _gate(self):
            if not ip_allowed(self._ip(), ctrl.cfg.get("allow_lan")):
                self._send(403, {"ok": False, "msg": "このアドレスからは操作できません"})
                return False
            return True

        def _json_body(self):
            n = int(self.headers.get("Content-Length") or 0)
            raw = self.rfile.read(n) if n else b"{}"
            try:
                d = json.loads(raw.decode("utf-8") or "{}")
                return d if isinstance(d, dict) else {}
            except Exception:
                return {}

        # -- GET
        def do_GET(self):
            if not self._gate():
                return
            u = urllib.parse.urlparse(self.path)
            q = urllib.parse.parse_qs(u.query)
            p = u.path
            if p in ("/", "/index.html", "/mini"):
                if self._authed():
                    return self._send(200, INDEX_HTML, "text/html; charset=utf-8")
                k = (q.get("k") or [""])[0]
                key = ctrl.cfg.get("key") or ""
                if key and k and hmac.compare_digest(k, key):     # 正しいキー付きリンク
                    # リンクは固定のまま使える(ブックマーク可)。Cookieも保存しておく
                    return self._send(200, INDEX_HTML, "text/html; charset=utf-8", {"Set-Cookie": self._cookie_hdr()})
                return self._send(401, KEY_PAGE, "text/html; charset=utf-8")
            if p == "/favicon.ico":
                return self._send(204, b"", "image/x-icon")
            if p == "/api/ping":
                return self._send(200, {"app": "shoko_loop", "version": APP_VERSION})
            if not p.startswith("/api/"):
                return self._send(404, {"ok": False})
            if not self._authed():
                return self._send(401, {"ok": False, "auth": False})
            if p == "/api/state":
                if self._is_local():
                    ctrl.last_local_poll = time.time()
                return self._send(200, ctrl.state(local=self._is_local()))
            if p == "/api/quests":
                return self._send(200, {"quests": ctrl.quests})
            if p == "/api/shot":
                try:
                    idx = int((q.get("i") or ["0"])[0])
                    assert 0 <= idx < 3
                except Exception:
                    return self._send(400, {"ok": False})
                data = ctrl.shot(idx, fresh=(q.get("z") or ["0"])[0] == "1")
                if data is None:
                    return self._send(204, b"", "image/jpeg")
                return self._send(200, data, "image/jpeg")
            return self._send(404, {"ok": False})

        # -- POST
        def do_POST(self):
            if not self._gate():
                return
            if "application/json" not in (self.headers.get("Content-Type") or ""):
                return self._send(415, {"ok": False, "msg": "JSONのみ"})
            p = urllib.parse.urlparse(self.path).path
            d = self._json_body()
            if p == "/api/login":
                key = ctrl.cfg.get("key") or ""
                if key and hmac.compare_digest(str(d.get("key", "")), key):
                    return self._send(200, {"ok": True}, headers={"Set-Cookie": self._cookie_hdr()})
                return self._send(200, {"ok": False})
            if not self._authed():
                return self._send(401, {"ok": False, "auth": False})
            try:
                res = self._route(p, d)
            except Exception as e:
                res = {"ok": False, "msg": "エラー: %s" % e}
            self._send(200, res)

        def _idx(self, d):
            i = d.get("idx")
            if i == "all":
                return "all"
            i = int(i)
            if not 0 <= i < 3:
                raise ValueError("idx")
            return i

        def _route(self, p, d):
            if p == "/api/role":
                return ctrl.set_role(self._idx(d), str(d.get("role")))
            if p == "/api/start":
                i = self._idx(d)
                return ctrl.start_all() if i == "all" else ctrl.start(i)
            if p == "/api/stop":
                i = self._idx(d)
                return ctrl.stop_all() if i == "all" else ctrl.stop(i)
            if p in ("/api/update_check", "/api/update_apply", "/api/auto_update"):
                if not self._is_local():
                    return {"ok": False, "msg": "PC上の画面からのみ"}
                if p == "/api/auto_update":
                    return ctrl.set_auto_update(bool(d.get("on")))
                if p == "/api/update_apply":
                    return ctrl.update_apply()
                r = ctrl.update_check()
                return {"ok": bool(r.get("ok")), "new": bool(r.get("new")), "latest": r.get("latest", ""),
                        "msg": r.get("msg") or ("新しい版 v%s があります" % r.get("latest") if r.get("new") else "最新です(v%s)" % APP_VERSION)}
            if p == "/api/qo_mode":
                return ctrl.set_qo_mode(str(d.get("mode", "")))
            if p == "/api/quest_only":
                if d.get("action") == "stop":
                    return ctrl.stop_quest_only()
                return ctrl.start_quest_only([x for x in (d.get("idxs") or []) if isinstance(x, int)])
            if p == "/api/rotate":
                return ctrl.set_rotate(d.get("n", 0))
            if p in ("/api/bot_settings", "/api/bot_test", "/api/bot_clear"):
                if not self._is_local():
                    return {"ok": False, "msg": "PC上の画面からのみ"}
                if p == "/api/bot_test":
                    return ctrl.bot_test()
                if p == "/api/bot_clear":
                    return ctrl.clear_bot()
                return ctrl.set_bot(d.get("token"), d.get("channel"), d.get("owner"))
            if p in ("/api/notify_settings", "/api/discord_test", "/api/discord_clear"):
                if not self._is_local():
                    return {"ok": False, "msg": "PC上の画面からのみ"}
                if p == "/api/discord_test":
                    return ctrl.notify_test()
                if p == "/api/discord_clear":
                    return ctrl.clear_discord()
                return ctrl.set_notify(d.get("url"), d.get("stuck_min"))
            if p in ("/api/tap", "/api/swipe", "/api/back"):
                idx = self._idx(d)
                if not isinstance(idx, int):
                    return {"ok": False, "msg": "台の指定が不正です"}
                return ctrl.manual(idx, p[5:], d)
            if p == "/api/hold":
                idx = self._idx(d)
                if not isinstance(idx, int):
                    return {"ok": False}
                return ctrl.hold(idx, bool(d.get("on")))
            if p == "/api/kizuna":
                return ctrl.set_kizuna(bool(d.get("on")))
            if p == "/api/item":
                return ctrl.set_item(bool(d.get("on")))
            if p == "/api/monster":
                return ctrl.set_monster(str(d.get("monster", "")), str(d.get("attr", "")), str(d.get("diff", "")))
            if p == "/api/quests/update":
                return ctrl.update_quests()
            if p == "/api/settings":
                if "key" in d:
                    if not self._is_local():
                        return {"ok": False, "msg": "キーの変更はPC上の画面からのみできます"}
                    r = ctrl.set_key(d["key"])
                    if not r["ok"]:
                        return r
                return ctrl.save_settings(d)
            if p == "/api/newkey":
                if not self._is_local():
                    return {"ok": False, "msg": "キーの再発行はPC上の画面からのみできます"}
                return ctrl.new_key()
            if p == "/api/kbnormal":
                return ctrl.kb_normal()
            if p == "/api/adbkb":
                return ctrl.setup_kb()
            if p == "/api/open_debug":
                if not self._is_local():
                    return {"ok": False, "msg": "PC上の画面からのみ開けます"}
                try:
                    os.makedirs(DEBUG_DIR, exist_ok=True)
                    os.startfile(DEBUG_DIR)  # Windowsのみ
                    return {"ok": True, "msg": "開きました"}
                except Exception as e:
                    return {"ok": False, "msg": "開けませんでした: %s" % e}
            if p == "/api/open_window":      # 通常⇄ミニは別ウィンドウ(位置はブラウザが別々に記憶する)
                if not self._is_local():
                    return {"ok": False, "msg": "PC上の画面からのみ"}
                mini = d.get("kind") == "mini"
                ctrl.cfg["last_view"] = "mini" if mini else "normal"
                save_config(ctrl.cfg)
                ctrl.bye_at = 0
                ctrl.last_local_poll = 0
                if ctrl.gui:                                # PC画面(tkinter)の切り替え
                    ctrl.gui.root.after(0, ctrl.gui.to_mini if mini else ctrl.gui.restore)
                    return {"ok": True}
                if mini and ctrl.show_native_mini():       # 枠なし・常に手前のミニ表示
                    return {"ok": True}
                ctrl.mini_active = False
                url = "http://127.0.0.1:%d/%s" % (WEB_PORT, "mini" if mini else "")
                ok = open_app_window(url, "870,165" if mini else "1500,660")
                return {"ok": bool(ok)}
            if p == "/api/pin_mini":     # ミニ表示の窓を「常に手前」にする(LDPlayerの窓の上に出し続ける)
                if self._is_local():
                    threading.Thread(target=pin_window_topmost, args=("書庫周回ミニ",), daemon=True).start()
                return {"ok": True}
            if p == "/api/bye":      # PC上のウィンドウが閉じられた → 少し待って(再読込でなければ)終了
                if self._is_local():
                    ctrl.bye_at = time.time()
                return {"ok": True}
            if p == "/api/quit":
                threading.Thread(target=lambda: (time.sleep(0.3), ctrl.quit_ev.set()), daemon=True).start()
                return {"ok": True}
            return {"ok": False, "msg": "不明な操作"}

    return Handler


class _Server(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = (os.name != "nt")   # Windowsでは二重バインドを防ぐ


# ---------------------------------------------------------------- 起動
def msgbox(title, text):
    try:
        import ctypes
        ctypes.windll.user32.MessageBoxW(0, text, title, 0x10)
    except Exception:
        try:
            print(title + ": " + text)
        except Exception:
            pass


def probe_running(port=None):
    try:
        with urllib.request.urlopen("http://127.0.0.1:%d/api/ping" % (port or WEB_PORT), timeout=2) as r:
            return json.loads(r.read().decode("utf-8")).get("app") == "shoko_loop"
    except Exception:
        return False


def pin_window_topmost(title_prefix, tries=20):
    """タイトルが title_prefix で始まるウィンドウを「常に手前」にする(Windowsのみ)。成功したらTrue"""
    if sys.platform != "win32":
        return False
    try:
        import ctypes
        from ctypes import wintypes
        user32 = ctypes.windll.user32
        EnumProc = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
        user32.SetWindowPos.argtypes = [wintypes.HWND, wintypes.HWND, ctypes.c_int, ctypes.c_int,
                                        ctypes.c_int, ctypes.c_int, wintypes.UINT]
        HWND_TOPMOST = wintypes.HWND(-1)
        flags = 0x0001 | 0x0002 | 0x0010   # NOSIZE | NOMOVE | NOACTIVATE
        for _ in range(tries):
            hits = []
            buf = ctypes.create_unicode_buffer(256)

            def cb(hwnd, _lp):
                if user32.IsWindowVisible(hwnd):
                    user32.GetWindowTextW(hwnd, buf, 256)
                    if buf.value.startswith(title_prefix):
                        hits.append(hwnd)
                return True
            user32.EnumWindows(EnumProc(cb), 0)
            if hits:
                for h in hits:
                    user32.SetWindowPos(h, HWND_TOPMOST, 0, 0, 0, 0, flags)
                return True
            time.sleep(0.3)
    except Exception:
        pass
    return False


def open_app_window(url, size="1500,660"):
    """Edge/Chromeのアプリ表示(アドレスバー無しの専用ウィンドウ)で開く"""
    pf = [os.environ.get("ProgramFiles(x86)", r"C:\Program Files (x86)"),
          os.environ.get("ProgramFiles", r"C:\Program Files"),
          os.environ.get("LOCALAPPDATA", "")]
    rels = [r"Microsoft\Edge\Application\msedge.exe", r"Google\Chrome\Application\chrome.exe"]
    for rel in rels:
        for base in pf:
            if not base:
                continue
            exe = os.path.join(base, rel)
            if os.path.exists(exe):
                try:
                    subprocess.Popen([exe, "--app=" + url, "--window-size=" + size])
                    return True
                except Exception:
                    pass
    try:
        return webbrowser.open(url)
    except Exception:
        return False


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    url = "http://127.0.0.1:%d/" % WEB_PORT
    no_window = "--no-window" in argv
    use_gui = NATIVE_MINI_OK and "--web" not in argv       # PCの画面はtkinter(Edgeは使わない)。--web でブラウザ表示
    def view_args(cfg):
        return (url + "mini", "870,165") if cfg.get("last_view") == "mini" else (url, "1500,660")
    if os.environ.get("MONST_RESTART_WAIT"):      # 更新後の再起動: 古いほうが終わるのを待つ
        t0 = time.time()
        while probe_running() and time.time() - t0 < 20:
            time.sleep(0.4)
    if probe_running():                      # すでに起動中なら画面だけ開く
        if not no_window:
            if use_gui:                      # 動いているほうの画面を前に出す
                try:
                    rq = urllib.request.Request("http://127.0.0.1:%d/api/open_window" % WEB_PORT, data=b'{"kind":"normal"}',
                                                headers={"Content-Type": "application/json"})
                    urllib.request.urlopen(rq, timeout=3).read()
                except Exception:
                    pass
            else:
                open_app_window(*view_args(load_config()))
        return 0
    try:
        ctrl = Controller()
    except FileNotFoundError as e:
        msgbox("書庫周回ツール", str(e))
        return 1
    try:
        srv = _Server(("0.0.0.0", WEB_PORT), make_handler(ctrl))
    except OSError as e:
        msgbox("書庫周回ツール", "ポート %d を開けませんでした。\n他のソフトが使用中の可能性があります。\n\n%s" % (WEB_PORT, e))
        return 1
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    threading.Thread(target=ctrl._update_loop, daemon=True).start()
    if not no_window and use_gui:
        try:
            MainGui(ctrl).run()               # 画面を閉じるまでここで動く
            ctrl.shutdown()
            srv.shutdown()
            return 0
        except Exception as e:
            ctrl.gui = None
            ctrl.log("全体", "PC画面(tkinter)を開けませんでした(%s)。ブラウザで開きます" % e)
            if ctrl.quit_ev.is_set():
                ctrl.shutdown()
                return 0
            use_gui = False
    if not no_window:
        if ctrl.cfg.get("last_view") == "mini" and ctrl.show_native_mini():
            pass
        else:
            open_app_window(*view_args(ctrl.cfg))
    try:
        while not ctrl.quit_ev.wait(0.5):
            # ウィンドウを閉じたら終了(再読込・再接続なら取り消し)
            if ctrl.bye_at and time.time() - ctrl.bye_at > 6 and not ctrl.mini_active:
                break
            if ctrl.bye_at and ctrl.last_local_poll > ctrl.bye_at:
                ctrl.bye_at = 0
    except KeyboardInterrupt:
        pass
    ctrl.shutdown()
    srv.shutdown()
    return 0


INDEX_HTML = r"""<!DOCTYPE html>
<html lang="ja">
<head>
<link rel="icon" type="image/png" href="data:image/png;base64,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">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="theme-color" content="#E6E6E6">
<title>書庫周回</title>
<style>
:root{--bg:#E6E6E6;--card:#fff;--tx:#111;--sub:#6E6E6E;--line:#D9D9D9;--acc:#111;--accbg:#EDEDED;--ok:#111;--danger:#111;--c0:#111;--c1:#4A4A4A;--c2:#7A7A7A}
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}
html,body{margin:0;background:var(--bg);color:var(--tx);font-family:"Yu Gothic UI","Hiragino Sans","Noto Sans JP",system-ui,sans-serif;font-size:15px}
button{font:inherit;color:inherit;border:0;cursor:pointer}
input{font:inherit;color:inherit}
.wrap{max-width:640px;margin:0 auto;padding:18px 16px calc(120px + env(safe-area-inset-bottom))}
.head{display:flex;align-items:flex-start;justify-content:space-between;gap:10px;margin-bottom:14px}
.head h1{margin:0;font-size:24px;letter-spacing:.02em}
.head p{margin:3px 0 0;color:var(--sub);font-size:13px}
.chips{display:flex;gap:8px;flex-wrap:wrap}
.chip{background:var(--accbg);color:var(--acc);border-radius:999px;padding:8px 14px;font-weight:700;font-size:13px;display:inline-flex;align-items:center;gap:6px;white-space:nowrap}
.chip.gray{background:#E3E3E3;color:#333}
.chip.on{background:var(--acc);color:#fff}
.chip:active{transform:scale(.97)}
.card{background:var(--card);border-radius:20px;padding:16px;margin-bottom:14px;box-shadow:0 1px 2px rgba(0,0,0,.04),0 6px 18px rgba(0,0,0,.05)}
.ct{display:flex;align-items:center;justify-content:space-between;gap:8px;margin-bottom:10px}
.ct b{font-size:14px;color:var(--sub);font-weight:700;white-space:nowrap}
.qr{display:flex;align-items:center;gap:8px;min-width:0}
.qr .muted{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.muted{color:var(--sub);font-size:12px}
.fr{display:flex;gap:8px;overflow-x:auto;padding-bottom:6px;margin-bottom:6px;scrollbar-width:none;cursor:grab;user-select:none;-webkit-user-select:none}
.fr.dragging{cursor:grabbing}
.fr .chip{flex:none}
.shot.hide,.inst.noshot .shot{display:none}
.keybox{display:flex;gap:8px;align-items:center;background:#F3F3F3;border-radius:12px;padding:10px 12px;margin-bottom:10px}
.keybox b{flex:1;font-family:Consolas,ui-monospace,monospace;font-size:13px;word-break:break-all}
.warn{background:#EDEDED;color:#444;border-radius:12px;padding:10px 12px;font-size:12px;line-height:1.6;margin-bottom:10px}
.fr::-webkit-scrollbar{display:none}
body.mini{display:grid;grid-template-columns:minmax(200px,1fr) minmax(260px,1.05fr) 150px;grid-template-rows:1fr auto;gap:8px;padding:8px;height:100vh;overflow:hidden;box-sizing:border-box}
body.mini .wrap,body.mini .split{display:contents}
body.mini .head p,body.mini .head h1,body.mini #attrChips,body.mini #diffChips,body.mini .stat,body.mini .lap,body.mini .run-btn,body.mini .shot,body.mini .inst .pt,body.mini .inst .dot,body.mini #qinfo,body.mini #b-qupd,body.mini #logcard,body.mini #portnote,body.mini #b-phone,body.mini #b-set,body.mini #b-upd,body.mini .conn:not(.show){display:none!important}
body.mini .card{margin:0;padding:8px 10px;border-radius:16px}
body.mini .card:not(.inst){grid-column:1;grid-row:1/3;display:flex;flex-direction:column;justify-content:center}
body.mini .ct{margin-bottom:6px}
body.mini .picked{margin-top:6px;min-height:0}
body.mini .combo{margin-top:0}
body.mini .combo input{padding:9px 12px}
body.mini #insts{grid-column:2;grid-row:1/3;display:flex;flex-direction:column;gap:6px;min-height:0}
body.mini .inst{flex:1;display:flex;align-items:center;gap:8px;padding:2px 8px;box-sizing:border-box;overflow:hidden;border-radius:14px;min-height:0}
body.mini .inst .top{margin:0;flex:none;gap:6px}
body.mini .num{width:24px;height:24px;font-size:13px}
body.mini .inst .nm{font-size:13px;white-space:nowrap}
body.mini .inst .inbody{flex:1;min-width:0}
body.mini .seg{padding:2px}
body.mini .seg button{padding:3px 0;font-size:12px}
body.mini .inl{gap:0}
body.mini .head{grid-column:3;grid-row:2;margin:0;display:block}
body.mini .head .chips{display:block}
body.mini #b-mini{width:100%;padding:6px 0;text-align:center;font-size:12px}
body.mini .bar{position:static;grid-column:3;grid-row:1;background:none;box-shadow:none;padding:0;backdrop-filter:none;display:flex}
body.mini .bar .in{max-width:none;width:100%;display:flex}
body.mini .big{border-radius:16px;padding:0 8px;font-size:16px;line-height:1.3}
body.mini .dd{position:static;display:none;max-height:58px;overflow-y:auto;box-shadow:none;background:#F5F5F5;border-radius:12px;padding:3px;margin-top:6px;flex-wrap:wrap;gap:3px}
body.mini .dd.open{display:flex}
body.mini .dd .dh{display:none}
body.mini .dd .row{padding:4px 8px;gap:6px;border-radius:10px;background:#fff;flex:none}
body.mini .dd .row .nm{flex:none;font-size:13px}
body.mini .dd .row .badge{font-size:10px;padding:2px 6px}
body.mini .dd .row .ai{width:18px!important;height:18px!important}
body.mini:has(.dd.open) .picked,body.mini:has(.dd.open) .ct{display:none}
body.mini .dd{max-height:72px!important}
.ai{display:inline-flex;align-items:center;justify-content:center;border-radius:50%;flex:none}
.combo{position:relative;margin-top:6px}
.combo input{width:100%;border:1.5px solid var(--line);background:#F5F5F5;border-radius:14px;padding:12px 14px;outline:none}
.combo input:focus{border-color:var(--acc);background:#fff}
.dd{display:none;position:absolute;left:0;right:0;top:calc(100% + 6px);max-height:min(48vh,360px);overflow:auto;background:#fff;border-radius:16px;box-shadow:0 12px 34px rgba(0,0,0,.22);z-index:30;padding:6px}
.dd.open{display:block}
.dd .dh{padding:6px 10px;color:var(--sub);font-size:12px}
.dd .row{display:flex;align-items:center;gap:10px;padding:10px;border-radius:12px;cursor:pointer}
.dd .row:hover,.dd .row.hi{background:var(--accbg)}
.dd .row .nm{flex:1;font-weight:700}
.badge{background:#EDEDED;color:#444;border-radius:999px;padding:3px 9px;font-size:11px;font-weight:700;white-space:nowrap}
.picked{margin-top:10px;display:flex;align-items:center;gap:8px;flex-wrap:wrap;min-height:34px}
.picked .pill{display:inline-flex;align-items:center;gap:8px;background:var(--accbg);border-radius:999px;padding:6px 8px 6px 10px;font-weight:700}
.picked .x{background:#fff;border-radius:50%;width:22px;height:22px;line-height:22px;text-align:center;color:var(--sub);font-size:12px;padding:0}
.inst{--c:var(--c0);border:2px solid transparent;position:relative}
.inst.run{border-color:var(--c)}
.inst .top{display:flex;align-items:center;gap:10px;margin-bottom:10px}
.num{width:34px;height:34px;border-radius:50%;background:var(--c);color:#fff;display:flex;align-items:center;justify-content:center;font-weight:800}
.inst .nm{font-weight:800;font-size:17px;line-height:1.1}
.inst .pt{font-size:12px;color:var(--sub)}
.dot{margin-left:auto;width:10px;height:10px;border-radius:50%;background:#BDBDBD}
.inst.run .dot{background:var(--ok);box-shadow:0 0 0 4px rgba(0,0,0,.14)}
.inbody{display:flex;gap:12px}
.inl{flex:1;min-width:0;display:flex;flex-direction:column;gap:9px}
.seg{display:flex;background:#E3E3E3;border-radius:12px;padding:3px}
.seg button{flex:1;background:transparent;border-radius:10px;padding:7px 0;font-weight:700;font-size:13px;color:#555}
.seg button.on{background:var(--c);color:#fff}
.seg.lock button{opacity:.55;pointer-events:none}
.stat{font-size:13px;color:#333;min-height:36px;line-height:1.35;word-break:break-all}
.lap{font-size:12px;color:var(--sub)}
.run-btn{background:var(--c);color:#fff;border-radius:12px;padding:10px;font-weight:800}
.inst.run .run-btn{background:#fff;color:var(--danger);box-shadow:inset 0 0 0 2px var(--danger)}
.shot{width:106px;flex:none;aspect-ratio:9/16;border-radius:14px;background:#10131A;overflow:hidden;position:relative;cursor:zoom-in}
.shot img{width:100%;height:100%;object-fit:cover;display:block}
.shot .off{position:absolute;inset:0;display:none;align-items:center;justify-content:center;color:#8C8C8C;font-size:11px;text-align:center;padding:6px}
.shot.bad .off{display:flex}
.shot.bad img{opacity:.15}
#logbox{font:12px/1.5 Consolas,ui-monospace,monospace;background:#F5F5F5;border-radius:12px;padding:10px;max-height:240px;overflow:auto;white-space:pre-wrap;word-break:break-all;color:#333}
.bar{position:fixed;left:0;right:0;bottom:0;background:rgba(255,255,255,.92);backdrop-filter:blur(10px);padding:12px 16px calc(12px + env(safe-area-inset-bottom));box-shadow:0 -4px 20px rgba(0,0,0,.08);z-index:20}
.bar .in{max-width:640px;margin:0 auto}
.big{width:100%;background:var(--acc);color:#fff;border-radius:18px;padding:16px;font-size:17px;font-weight:800}
.big.stop{background:#fff;color:#111;box-shadow:inset 0 0 0 2px #111}
.bar small{display:block;text-align:center;color:var(--sub);margin-top:6px;font-size:11px}
.modal{position:fixed;inset:0;background:rgba(0,0,0,.5);display:none;align-items:flex-end;justify-content:center;z-index:50}
.modal.open{display:flex}
.sheet{background:#fff;border-radius:24px 24px 0 0;width:100%;max-width:640px;max-height:92vh;overflow:auto;padding:20px 18px calc(22px + env(safe-area-inset-bottom))}
@media(min-width:700px){.modal{align-items:center}.sheet{border-radius:24px}}
.sheet h2{margin:0 0 14px;font-size:19px}
.f{display:block;margin-bottom:12px}
.f span{display:block;font-size:12px;color:var(--sub);margin-bottom:4px;font-weight:700}
.f input[type=text],.f input[type=password]{width:100%;border:1.5px solid var(--line);background:#F5F5F5;border-radius:12px;padding:11px 12px;outline:none}
.f input:focus{border-color:var(--acc);background:#fff}
.chk{display:flex;align-items:center;gap:8px;margin:6px 0 14px}
.row2{display:flex;gap:8px;flex-wrap:wrap;margin:8px 0}
.url{display:flex;align-items:center;gap:8px;background:#F3F3F3;border-radius:12px;padding:10px 12px;margin-bottom:8px;word-break:break-all}
.url b{flex:1;font-size:13px}
.zoom{max-width:360px;margin:0 auto;border-radius:16px;overflow:hidden;background:#000}
.zoom img{width:100%;display:block;touch-action:none;user-select:none;-webkit-user-select:none}
.zoom{position:relative;touch-action:none}
#zdot{position:absolute;width:26px;height:26px;margin:-13px 0 0 -13px;border-radius:50%;border:3px solid #fff;background:rgba(255,80,80,.55);box-shadow:0 0 0 1px #0006;pointer-events:none;display:none}
.zhint{font-size:11px;color:#777;margin:8px 2px 0;text-align:center}
#toast{position:fixed;left:50%;bottom:110px;transform:translateX(-50%);background:#111;color:#fff;border-radius:999px;padding:10px 18px;font-size:13px;z-index:60;opacity:0;pointer-events:none;transition:opacity .2s;max-width:90vw;text-align:center}
#toast.show{opacity:1}
.conn{display:none;background:#E3E3E3;color:#111;border-radius:12px;padding:8px 12px;margin-bottom:12px;font-size:13px;font-weight:700}
.conn.show{display:block}
.lg{font-weight:800}
.lg0{color:var(--c0)}.lg1{color:var(--c1)}.lg2{color:var(--c2)}
@media(min-width:900px){
  .wrap{max-width:1560px;padding:14px 18px 4px}
  .head{margin-bottom:10px}
  .card{margin-bottom:10px;padding:14px}
  .split{display:grid;grid-template-columns:7fr 3fr;gap:12px;align-items:stretch}
  #insts .inst{padding:8px 12px;margin-bottom:8px}
  .inst{display:grid;grid-template-columns:160px 240px minmax(0,1fr) 84px auto;align-items:center;column-gap:12px}
  .inst .top{margin:0}
  .inst .inbody{display:contents}
  .inst .inl{display:contents}
  .inst .stat{min-height:0;grid-column:3;grid-row:1;line-height:1.3;word-break:normal;overflow-wrap:anywhere;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden}
  #insts .inst{min-height:62px}
  .inst .lap{display:none}
  .inst .seg{grid-column:2;grid-row:1}
  .inst .top{grid-column:1;grid-row:1}
  .inst .run-btn{grid-column:4;grid-row:1;padding:8px}
  .inst .shot{grid-column:5;grid-row:1;width:60px}
  #logcard{position:relative;margin-bottom:8px}
  #logbox{display:block!important;position:absolute;left:12px;right:12px;top:48px;bottom:12px;max-height:none;font-size:11.5px;line-height:1.55}
  #b-log{display:none}
  .bar{position:static;box-shadow:none;background:none;backdrop-filter:none;padding:0 18px 14px}
  .bar .in{max-width:1524px}
  .big{padding:12px;font-size:16px}
  .bar small{display:none}
  #toast{bottom:20px}
}
.card.inst{}
body.remote .split{display:block}
body.remote #insts{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:8px;margin-bottom:10px}
body.remote #insts .inst{display:block;padding:8px;margin:0;min-height:0}
body.remote .inst .top{margin:0 0 6px;gap:6px}
body.remote .inst .num{width:24px;height:24px;font-size:13px}
body.remote .inst .nm{font-size:13px;white-space:nowrap}
body.remote .inst .pt{display:none}
body.remote .inst .dot{width:8px;height:8px}
body.remote .inst .inbody{display:flex;flex-direction:column-reverse;gap:6px}
body.remote .inst .inl{display:flex;gap:6px}
body.remote .inst .shot{width:100%;grid-column:auto;aspect-ratio:9/16;border-radius:10px}
body.remote .inst .seg{padding:2px}
body.remote .inst .seg button{padding:5px 0;font-size:10px;letter-spacing:-.02em}
body.remote .inst .stat{display:block;font-size:11px;min-height:30px;-webkit-line-clamp:unset}
body.remote .inst .lap{display:none}
body.remote .inst .run-btn{padding:7px;font-size:12px}
body.remote .wrap{max-width:900px}
@media(min-width:900px){body.remote .bar .in{max-width:870px}}
.chip.itemon{background:#111;color:#fff}
body.mini #b-item,body.mini #b-kz{display:inline-block;padding:3px 6px;font-size:10px;white-space:nowrap}
.hist{display:flex;gap:6px;flex-wrap:wrap;align-items:center;margin-top:6px}
.hist .hl{font-size:11px;color:var(--sub);font-weight:700;margin-right:2px}
.hist .hc{display:inline-flex;align-items:center;gap:5px;background:#EDEDED;border-radius:999px;padding:4px 10px 4px 6px;font-size:12px;font-weight:700;color:#333}
.hist .hc:hover{background:var(--accbg)}
body.mini .hist{display:none}
.rot{display:inline-flex;align-items:center;gap:4px;background:#EDEDED;border-radius:999px;padding:3px 8px;font-size:12px;font-weight:700;color:#333}
.rot button{width:24px;height:24px;border-radius:50%;background:#fff;font-size:16px;line-height:1;padding:0;box-shadow:0 1px 3px rgba(0,0,0,.15)}
.rot input{width:38px;border:0;background:transparent;text-align:center;font-weight:800;font-size:14px;outline:none;-moz-appearance:textfield}
.rot input::-webkit-outer-spin-button,.rot input::-webkit-inner-spin-button{-webkit-appearance:none;margin:0}
.rot .ru{color:var(--sub);min-width:46px}
.rot.off{background:#F5F5F5}
body.mini .ct b{display:none}
body.mini .ct{justify-content:flex-start;gap:6px;flex-wrap:nowrap}
body.mini .rot{padding:2px 4px;gap:2px;font-size:11px}
body.mini .rot button{width:20px;height:20px;font-size:14px}
body.mini .rot input{width:26px;font-size:13px}
body.mini .rot .ru{min-width:0;white-space:nowrap;font-size:10px}
body.mini .rot{flex:none;white-space:nowrap}
body.mini .ct{gap:4px}
body.mini .rot .rl{display:none}

.tabs{display:flex;gap:4px;background:#D9D9D9;border-radius:999px;padding:4px;margin:0 0 14px}
.tab{flex:1;background:transparent;border-radius:999px;padding:9px 0;font-weight:800;font-size:14px;color:#555}
.tab.on{background:#111;color:#fff}
body.tab-other .tabmain{display:none!important}
body.tab-other #tabother{display:block!important}
body.mini .tabs{display:none}
.qoi{display:flex;align-items:center;gap:10px;background:#F3F3F3;border-radius:999px;padding:6px 8px 6px 6px;margin-bottom:8px}
.qoi .num{width:30px;height:30px;font-size:14px;flex:none}
.qoi .qs{flex:1;min-width:0;font-size:13px;color:#333;line-height:1.3;overflow-wrap:anywhere}
.qoi .rb{flex:none;border-radius:999px;padding:8px 18px;font-weight:800;font-size:13px;background:#111;color:#fff}
.qoi.run .rb{background:#fff;color:#111;box-shadow:inset 0 0 0 2px #111}
.qoi .rb:disabled,#b-qo:disabled{opacity:.4;cursor:default}
.nsec{border-top:1px solid var(--line);margin-top:6px;padding-top:12px}
.miscrow{display:flex;gap:10px;align-items:center;flex-wrap:wrap}
#miscSum{flex:1;font-size:12px}
body.mini #misc{display:none}
body.mini .ct .miscrow{flex-wrap:nowrap}
</style>
</head>
<body>
<div class="wrap">
  <div class="head">
    <div><h1>書庫周回</h1><p>追憶の書庫 マルチ周回</p></div>
    <div class="chips"><button class="chip gray" id="b-upd" title="新しい版を確認">v</button><button class="chip gray" id="b-mini">ミニ表示</button><button class="chip" id="b-phone">スマホ</button><button class="chip gray" id="b-set">設定</button></div>
  </div>
  <div class="tabs" id="tabs"><button class="tab on" data-tab="main">周回</button><button class="tab" data-tab="other">その他</button></div>
  <div class="conn" id="conn">ツールに接続できません(PCが起動しているか確認してください)</div>

  <div class="card tabmain">
    <div class="ct"><b>クエスト選択</b><span class="qr"><span class="muted" id="qinfo"></span><button class="chip gray" id="b-qupd">一覧を更新</button></span></div>
    <div class="fr" id="attrChips"></div>
    <div class="fr" id="diffChips"></div>
    <div class="combo">
      <input id="qinput" type="text" placeholder="モンスター名を入力して絞り込み" autocomplete="off" autocapitalize="off" spellcheck="false">
      <div class="dd" id="dd"></div>
    </div>
    <div class="picked" id="picked"></div>
    <div class="hist" id="hist"></div>
  </div>

  <div class="card tabmain" id="misc">
    <div class="ct" style="margin-bottom:0"><b>その他設定</b><span class="muted" id="miscSum"></span><button class="chip gray" id="b-misc">開く</button></div>
    <div id="miscBody" style="display:none;margin-top:10px"><div id="miscRow" class="miscrow"><button class="chip gray" id="b-item" title="デッキ選択で左の宝箱(お助けアイテム)を使うか">宝箱アイテム OFF</button><button class="chip gray" id="b-au" title="起動したときに、新しい版があれば自動で更新します">自動更新 ON</button><button class="chip gray" id="b-kz" title="リザルトのOK前に下へスクロールし、入れ替えツールが絆メーターを確認し終えるまで待つ">絆メーター確認 OFF</button>
      <span class="rot" title="ホストを交代する周回数(0=交代しない)"><span class="rl">ホスト交代</span><button id="b-rm">−</button><input id="rotn" type="number" min="0" max="99" inputmode="numeric"><button id="b-rp">+</button><span class="ru" id="rotu">周ごと</span></span></div></div>
  </div>

  <div class="card" id="tabother" style="display:none">
    <div class="ct"><b>周回機能</b><span class="muted">ONにできるのは1つだけ</span></div>
    <div class="miscrow" id="qoModes"></div>
    <p class="muted" id="qoDesc" style="margin:10px 0 12px;line-height:1.6"></p>
    <div id="qoRows"></div>
    <button class="big" id="b-qo" style="margin-top:10px">全台開始</button>
  </div>

  <div class="split tabmain">
    <div id="insts"></div>
    <div class="card" id="logcard">
      <div class="ct"><b>ログ</b><button class="chip gray" id="b-log">開く</button></div>
      <div id="logbox" style="display:none"></div>
    </div>
  </div>
</div>

<div class="bar tabmain"><div class="in">
  <button class="big" id="b-all">全台開始</button>
  <small id="portnote"></small>
</div></div>

<div class="modal" id="m-set"><div class="sheet">
  <h2>設定</h2>
  <label class="f"><span>ADBパス</span><input type="text" id="s-adb"></label>
  <label class="f"><span>1台目</span><input type="text" id="s-s0"></label>
  <label class="f"><span>2台目</span><input type="text" id="s-s1"></label>
  <label class="f"><span>3台目</span><input type="text" id="s-s2"></label>
  <div id="keywrap"><span class="muted" style="font-weight:700">スマホ用アクセスキー(固定。自分で決めた文字列に変更もできます)</span>
    <div class="keybox"><input type="text" id="s-key" spellcheck="false" autocomplete="off" style="flex:1;min-width:0;border:0;background:transparent;outline:none;font:13px Consolas,ui-monospace,monospace"><button class="chip" id="b-copykey">コピー</button><button class="chip gray" id="b-newkey">再発行</button></div></div>
  <div class="nsec"><span class="muted" style="font-weight:700">停止の通知(Discord)</span>
    <label class="f" style="margin-top:6px"><span>Webhook URL <b id="s-dset" style="color:var(--ok)"></b></span><input type="password" id="s-durl" autocomplete="off" placeholder="変更する場合のみ貼り付け"></label>
    <label class="f"><span>同じ画面で止まったら停止して通知(分。0で無効)</span><input type="text" id="s-stuck" inputmode="numeric"></label>
    <div class="row2"><button class="chip" id="b-dtest">テスト送信</button><button class="chip gray" id="b-dclr">URLを削除</button></div></div>
  <div class="nsec"><span class="muted" style="font-weight:700">Discordから操作(Bot) <b id="s-bset" style="color:var(--ok)"></b></span>
    <p class="muted" style="margin:6px 0">接続すると専用チャンネルに操作パネルが出ます。▶⏹📊🎯📦をタップして操作できます(文字コマンドも可)。</p>
    <label class="f"><span>Botトークン</span><input type="password" id="s-btok" autocomplete="off" placeholder="変更する場合のみ貼り付け"></label>
    <label class="f"><span>チャンネルID <b id="s-bch" style="color:var(--ok)"></b></span><input type="text" id="s-bchan" inputmode="numeric" placeholder="操作用チャンネルのID"></label>
    <label class="f"><span>あなたのユーザーID <b id="s-bow" style="color:var(--ok)"></b></span><input type="text" id="s-bown" inputmode="numeric" placeholder="このIDの発言だけ受け付けます"></label>
    <div class="row2"><button class="chip" id="b-bsave">保存して接続</button><button class="chip" id="b-btest">テスト送信</button><button class="chip gray" id="b-bclr">解除</button></div></div>
  <label class="chk"><input type="checkbox" id="s-lan"> 同じLAN内の端末からも操作を許可(Tailscale以外)</label>
  <div class="row2">
    <button class="chip" id="b-kb">ホストのADBKeyboardを設定</button>
    <button class="chip gray" id="b-kbn">通常のキーボードに戻す(合言葉入力など)</button>
    <button class="chip gray" id="b-dbg">debugフォルダを開く</button>
  </div>
  <div class="row2">
    <button class="chip" id="b-save" style="background:var(--acc);color:#fff">保存</button>
    <button class="chip gray" data-close>閉じる</button>
    <button class="chip" id="b-quit" style="background:#E3E3E3;color:#111;margin-left:auto">ツールを終了</button>
  </div>
  <p class="muted" id="ver"></p>
</div></div>

<div class="modal" id="m-phone"><div class="sheet">
  <h2>スマホから操作</h2>
  <p class="muted">PCとスマホの両方でTailscaleをオンにして、スマホのブラウザで次のどれかを開きます。</p>
  <div class="warn">リンクの「?k=…」はアクセスキーです。このリンクを知っている人は操作できるので、他の人に送らないでください。漏れたら設定の「再発行」で無効にできます。</div>
  <div id="urls"></div>
  <div class="row2"><button class="chip gray" data-close>閉じる</button></div>
</div></div>

<div class="modal" id="m-zoom"><div class="sheet">
  <h2 id="zt"></h2>
  <div class="zoom" id="zbox"><img id="zimg" alt="" draggable="false"><i id="zdot"></i></div>
  <div class="zhint" id="zhint">画面をタップ／なぞって操作できます。操作中は、この台の自動操作を休みます</div>
  <div class="row2"><button class="chip gray" id="z-back">◀ 戻る</button><button class="chip gray" data-close>閉じる</button></div>
</div></div>

<div class="modal" id="m-login"><div class="sheet">
  <h2>アクセスキーを入力</h2>
  <label class="f"><span>キー(PC側の「スマホ」ボタンのリンクに含まれます)</span><input type="password" id="l-pin" autocomplete="off"></label>
  <div class="row2"><button class="chip" id="b-login" style="background:var(--acc);color:#fff">開く</button></div>
</div></div>
<div id="toast"></div>

<script>
const $=s=>document.querySelector(s), $$=s=>[...document.querySelectorAll(s)];
const ATTRS=['火','水','木','光','闇'];
const AST={'火':['#FFE7E3','#E5484D'],'水':['#DDEEFF','#2F80ED'],'木':['#DCF5E4','#12A150'],'光':['#FFF2C7','#D99A00'],'闇':['#EBE1FF','#7C3AED']};
const AIC={
 '火':'<path d="M12 2.5c.8 3 4.2 5 4.2 9.2a4.2 4.2 0 0 1-8.4 0c0-2 .9-3.2 2-4.2.1 1.8.9 2.6 1.8 2.8C11.2 8.4 11 5.6 12 2.5z"/>',
 '水':'<path d="M12 2.8s5.8 6.2 5.8 10.6a5.8 5.8 0 0 1-11.6 0C6.2 9 12 2.8 12 2.8z"/>',
 '木':'<path d="M5 19.2C4.6 10.6 9.6 5.2 19.2 4.8c.4 9.6-5 14.8-14.2 14.4z"/><path d="M5.2 19 13 11" stroke="#fff" stroke-width="1.5" fill="none" stroke-linecap="round"/>',
 '光':'<circle cx="12" cy="12" r="4"/><path d="M12 2.5v3M12 18.5v3M2.5 12h3M18.5 12h3M5.3 5.3l2.1 2.1M16.6 16.6l2.1 2.1M18.7 5.3l-2.1 2.1M7.4 16.6l-2.1 2.1" stroke="currentColor" stroke-width="2" fill="none" stroke-linecap="round"/>',
 '闇':'<path d="M19.5 14.6A8 8 0 0 1 9.4 4.5a8 8 0 1 0 10.1 10.1z"/>'
};
function attrIcon(a,size){size=size||22;const st=AST[a];if(!st)return'';
  return '<span class="ai" style="width:'+size+'px;height:'+size+'px;background:'+st[0]+';color:'+st[1]+'"><svg viewBox="0 0 24 24" width="'+Math.round(size*.68)+'" height="'+Math.round(size*.68)+'" fill="currentColor">'+AIC[a]+'</svg></span>';}
const norm=s=>(s||'').normalize('NFKC').toLowerCase().replace(/[\u30a1-\u30f6]/g,c=>String.fromCharCode(c.charCodeAt(0)-0x60)).replace(/[\s\u30fc\u30fb\-]/g,'');

let S=null,QUESTS=[],QREV=0,fAttr='',fDiff='',hi=-1,curList=[];
const COLORS=['var(--c0)','var(--c1)','var(--c2)'];

async function api(path,body){
  const opt=body===undefined?{}:{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)};
  const r=await fetch(path,opt);
  if(r.status===401){openM('m-login');throw new Error('auth');}
  return r.json();
}
function toast(t){const e=$('#toast');e.textContent=t;e.classList.add('show');clearTimeout(toast.t);toast.t=setTimeout(()=>e.classList.remove('show'),2400);}
function openM(id){$('#'+id).classList.add('open');}
function closeM(id){$('#'+id).classList.remove('open');}
$$('[data-close]').forEach(b=>b.onclick=()=>b.closest('.modal').classList.remove('open'));
$$('.modal').forEach(m=>m.addEventListener('click',e=>{if(e.target===m&&m.id!=='m-login')m.classList.remove('open');}));

/* ---------- 横スクロール(ホイール/ドラッグ) ---------- */
function dragScroll(el){
  let down=false,sx=0,sl=0,moved=false;
  el.addEventListener('wheel',e=>{if(el.scrollWidth>el.clientWidth){el.scrollLeft+=(Math.abs(e.deltaX)>Math.abs(e.deltaY)?e.deltaX:e.deltaY);e.preventDefault();}},{passive:false});
  el.addEventListener('pointerdown',e=>{if(e.pointerType!=='mouse'||e.button!==0)return;down=true;moved=false;sx=e.clientX;sl=el.scrollLeft;});
  window.addEventListener('pointermove',e=>{if(!down)return;const dx=e.clientX-sx;if(Math.abs(dx)>5){moved=true;el.classList.add('dragging');}if(moved)el.scrollLeft=sl-dx;});
  window.addEventListener('pointerup',()=>{if(!down)return;down=false;el.classList.remove('dragging');if(moved){el.dataset.drag='1';setTimeout(()=>{delete el.dataset.drag;},50);}});
  el.addEventListener('click',e=>{if(el.dataset.drag){e.stopPropagation();e.preventDefault();}},true);
}

/* ---------- クエスト選択 ---------- */
function buildChips(){
  const a=$('#attrChips');a.innerHTML='';
  const mk=(label,val,icon)=>{const b=document.createElement('button');b.className='chip gray'+(fAttr===val?' on':'');
    b.innerHTML=(icon||'')+'<span></span>';b.lastChild.textContent=label;
    b.onclick=()=>{fAttr=val;buildChips();renderDD(true);};return b;};
  a.appendChild(mk('すべて','',''));
  ATTRS.forEach(x=>a.appendChild(mk(x+'属性',x,attrIcon(x,20))));
  const d=$('#diffChips');d.innerHTML='';
  const order=(S&&S.diff_order)||[];
  const ds=[...new Set(QUESTS.map(q=>q.diff).filter(Boolean))].sort((x,y)=>{const i=order.indexOf(x),j=order.indexOf(y);return (i<0?99:i)-(j<0?99:j);});
  const mk2=(label,val)=>{const b=document.createElement('button');b.className='chip gray'+(fDiff===val?' on':'');b.textContent=label;
    b.onclick=()=>{fDiff=val;buildChips();renderDD(true);};return b;};
  d.appendChild(mk2('全難易度',''));ds.forEach(x=>d.appendChild(mk2(x,x)));
}
function filtered(){
  const k=norm($('#qinput').value);
  return QUESTS.filter(q=>(!fAttr||q.attr===fAttr)&&(!fDiff||q.diff===fDiff)&&(!k||q._n.includes(k)));
}
function renderDD(forceOpen){
  const dd=$('#dd');
  if(!forceOpen&&!dd.classList.contains('open'))return;
  const txt=$('#qinput').value.trim();
  const list=filtered();curList=[];dd.innerHTML='';
  const h=document.createElement('div');h.className='dh';
  const fl=[fAttr?fAttr+'属性':'',fDiff].filter(Boolean).join('・');
  h.textContent=(QUESTS.length?'候補 '+list.length+'件'+(fl?'  (絞り込み: '+fl+')':''):'クエスト一覧が未取得です。「一覧を更新」を押してください');dd.appendChild(h);
  if(QUESTS.length&&!list.length&&(fAttr||fDiff)){const c=document.createElement('div');c.className='row';
    c.innerHTML='<span class="ai" style="width:22px;height:22px;background:#EDEDED;color:#555">↺</span><span class="nm">属性・難易度の絞り込みを解除して探す</span>';
    c.onmousedown=e=>{e.preventDefault();fAttr='';fDiff='';buildChips();renderDD(true);};dd.appendChild(c);}
  const add=(q,free)=>{curList.push(q);const r=document.createElement('div');r.className='row';
    if(free){r.innerHTML='<span class="ai" style="width:22px;height:22px;background:#EDEDED;color:#555">✎</span><span class="nm"></span>';r.querySelector('.nm').textContent='「'+q.monster+'」でそのまま検索';}
    else{r.innerHTML=attrIcon(q.attr,22)+'<span class="nm"></span><span class="badge"></span>';r.querySelector('.nm').textContent=q.monster;r.querySelector('.badge').textContent=q.diff||'-';}
    r.onmousedown=e=>{e.preventDefault();pick(q);};
    r.ontouchstart=null;dd.appendChild(r);};
  if(!txt&&S&&S.history&&S.history.length){
    const hh=document.createElement('div');hh.className='dh';hh.textContent='最近の選択';dd.appendChild(hh);
    S.history.forEach(q=>add(q,false));
    const h2=document.createElement('div');h2.className='dh';h2.textContent='すべての候補';dd.appendChild(h2);}
  if(txt&&!QUESTS.some(q=>q.monster===txt))add({monster:txt,attr:'',diff:'',free:true},true);
  list.slice(0,400).forEach(q=>add(q,false));
  if(list.length>400){const m=document.createElement('div');m.className='dh';m.textContent='…ほか '+(list.length-400)+'件(絞り込んでください)';dd.appendChild(m);}
  hi=-1;dd.classList.add('open');
}
function closeDD(){$('#dd').classList.remove('open');}
async function pick(q){
  closeDD();$('#qinput').value='';$('#qinput').blur();
  const r=await api('/api/monster',{monster:q.monster,attr:q.attr||'',diff:q.diff||''});
  if(S){S.monster=q.monster;S.pick={attr:q.attr||'',diff:q.diff||''};S.history=[{monster:q.monster,attr:q.attr||'',diff:q.diff||''}].concat((S.history||[]).filter(x=>x.monster!==q.monster)).slice(0,5);}
  renderPicked();toast('選択: '+q.monster);
}
function renderHist(){
  const hb=$('#hist');hb.innerHTML='';const hs=(S&&S.history)||[];
  if(!hs.length)return;
  const l=document.createElement('span');l.className='hl';l.textContent='履歴';hb.appendChild(l);
  hs.forEach(q=>{const b=document.createElement('button');b.className='hc';
    b.innerHTML=attrIcon(q.attr,16)+'<span class="n"></span>';b.querySelector('.n').textContent=q.monster+(q.diff?'('+q.diff+')':'');
    b.onclick=()=>pick(q);hb.appendChild(b);});
}
function renderPicked(){
  renderHist();
  const p=$('#picked');p.innerHTML='';
  if(!S||!S.monster){p.innerHTML='<span class="muted">未選択(ショートカット設定済みならそのままでOK)</span>';return;}
  const pl=document.createElement('span');pl.className='pill';
  const at=(S.pick&&S.pick.attr)||'';
  pl.innerHTML=attrIcon(at,22)+'<span class="n"></span>'+((S.pick&&S.pick.diff)?'<span class="badge"></span>':'')+'<button class="x">✕</button>';
  pl.querySelector('.n').textContent=S.monster;
  if(S.pick&&S.pick.diff)pl.querySelector('.badge').textContent=S.pick.diff;
  pl.querySelector('.x').onclick=async()=>{await api('/api/monster',{monster:'',attr:'',diff:''});S.monster='';S.pick={};renderPicked();};
  p.appendChild(pl);
}
const qi=$('#qinput');
qi.addEventListener('focus',()=>renderDD(true));
qi.addEventListener('input',()=>renderDD(true));
qi.addEventListener('keydown',e=>{
  const rows=$$('#dd .row');
  if(e.key==='ArrowDown'||e.key==='ArrowUp'){e.preventDefault();if(!rows.length)return;
    hi=(hi+(e.key==='ArrowDown'?1:-1)+rows.length)%rows.length;rows.forEach((r,i)=>r.classList.toggle('hi',i===hi));rows[hi].scrollIntoView({block:'nearest'});}
  else if(e.key==='Enter'){e.preventDefault();const q=hi>=0?curList[hi]:(curList.find(x=>!x.free)||curList[0]);if(q)pick(q);}
  else if(e.key==='Escape'){closeDD();qi.blur();}
});
document.addEventListener('mousedown',e=>{if(!e.target.closest('.combo'))closeDD();});
document.addEventListener('touchstart',e=>{if(!e.target.closest('.combo'))closeDD();},{passive:true});
async function loadQuests(){
  const r=await api('/api/quests');
  QUESTS=(r.quests||[]).map(q=>Object.assign({_n:norm(q.monster)},q));
  buildChips();renderDD(false);
}
$('#b-qupd').onclick=async()=>{const r=await api('/api/quests/update',{});toast(r.msg||'更新を開始しました');};

/* ---------- インスタンス ---------- */
function buildInsts(){
  const box=$('#insts');box.innerHTML='';
  for(let i=0;i<3;i++){
    const d=document.createElement('div');d.className='card inst';d.style.setProperty('--c',COLORS[i]);d.dataset.i=i;
    d.innerHTML='<div class="top"><span class="num">'+(i+1)+'</span><div><div class="nm">'+(i+1)+'台目</div><div class="pt"></div></div><span class="dot"></span></div>'+
     '<div class="inbody"><div class="inl"><div class="seg"><button data-r="ホスト">ホスト</button><button data-r="ゲスト">ゲスト</button><button data-r="停止">停止</button></div>'+
     '<div class="stat">待機中</div><div class="lap"></div><button class="run-btn">開始</button></div>'+
     '<div class="shot bad"><img alt=""><div class="off">画面なし</div></div></div>';
    d.querySelectorAll('.seg button').forEach(b=>b.onclick=async()=>{const r=await api('/api/role',{idx:i,role:b.dataset.r});if(!r.ok)toast(r.msg);tick();});
    d.querySelector('.run-btn').onclick=async()=>{const run=S&&S.instances[i].running;const r=await api(run?'/api/stop':'/api/start',{idx:i});if(r.msg)toast(r.msg);tick();};
    d.querySelector('.shot').onclick=()=>openZoom(i);
    box.appendChild(d);
  }
}
const CIRC=['①','②','③'];
const esc=t=>t.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
function renderLog(s,force){
  const lb=$('#logbox');
  if(!force&&lb.style.display==='none'&&!matchMedia('(min-width:900px)').matches)return;
  if(!force&&lb.dataset.sig===s.logs.length+'|'+(s.logs[s.logs.length-1]||''))return;
  lb.dataset.sig=s.logs.length+'|'+(s.logs[s.logs.length-1]||'');
  const atEnd=lb.scrollTop+lb.clientHeight>=lb.scrollHeight-20;
  lb.innerHTML=s.logs.map(l=>esc(l).replace(/emu(\d+)/,(m,n)=>{const i=s.instances.findIndex(x=>x.serial==='emulator-'+n);return i<0?m:'<span class="lg lg'+i+'">'+CIRC[i]+'</span>';})).join('\n');
  if(atEnd||force)lb.scrollTop=lb.scrollHeight;
}
function renderState(s){
  S=s;$('#conn').classList.remove('show');document.body.classList.toggle('remote',!s.local);applyMini();
  if(IS_MINI_PAGE&&s.local&&!miniSized){miniSized=true;winResize(MINI_W,MINI_H);}
  s.instances.forEach((it,i)=>{
    const d=$('.inst[data-i="'+i+'"]');if(!d)return;
    d.classList.toggle('run',it.running);
    d.querySelector('.pt').textContent=it.serial.replace('emulator-','ポート ');
    d.querySelectorAll('.seg button').forEach(b=>b.classList.toggle('on',b.dataset.r===it.role));
    d.querySelector('.seg').classList.toggle('lock',it.running);
    d.querySelector('.stat').textContent=it.running?it.status:'待機中';
    d.querySelector('.lap').textContent=it.lap?it.lap+'周完了':'';
    d.querySelector('.run-btn').textContent=it.running?'停止':'開始';
  });
  $$('.inst').forEach(d=>d.classList.toggle('noshot',!!s.local));
  $('#b-phone').style.display=s.local?'':'none';$('#b-mini').style.display=s.local?'':'none';
  $('#keywrap').style.display=s.local?'':'none';
  const any=s.instances.some(x=>x.running);
  const b=$('#b-all');b.textContent=any?'全台停止':'全台開始';b.classList.toggle('stop',any);
  $('#portnote').textContent=s.local?('スマホ操作: ポート '+s.port+'(キー付きリンクのみ)'):('接続中 ポート '+s.port);
  {const m=(s.quest_updated||'').match(/\d+-(\d+)-(\d+)/);$('#qinfo').textContent=s.quest_total?(s.quest_total+'件'+(m?' ・'+(+m[1])+'/'+(+m[2])+'更新':'')):'';}
  if(s.quests_rev!==QREV){QREV=s.quests_rev;loadQuests();}
  if(!s.updating&&s.update_msg&&s.update_msg!==renderState.lastMsg){if(renderState.lastMsg!==undefined)toast(s.update_msg);renderState.lastMsg=s.update_msg;}
  if(renderState.lastMsg===undefined)renderState.lastMsg=s.update_msg||'';
  if(document.activeElement!==$('#rotn')&&typeof s.rotate_n==='number'&&$('#rotn').dataset.last!==String(s.rotate_n)){$('#rotn').dataset.last=String(s.rotate_n);setRot(s.rotate_n,false);}
  renderPicked();miscSummary();
  {const up=s.update||{},ub=$('#b-upd');ub.textContent=up.new?('⬆ 更新あり v'+up.latest):('v'+(up.cur||''));ub.classList.toggle('gray',!up.new);
   const au=$('#b-au');au.textContent='自動更新 '+(s.auto_update?'ON':'OFF');au.classList.toggle('itemon',!!s.auto_update);au.classList.toggle('gray',!s.auto_update);}
  {const k=$('#b-kz');k.textContent='絆メーター確認 '+(s.kizuna_on?'ON':'OFF');k.classList.toggle('itemon',!!s.kizuna_on);k.classList.toggle('gray',!s.kizuna_on);}
  {const b=$('#b-item');b.textContent='宝箱アイテム '+(s.item_on?'ON':'OFF');b.classList.toggle('itemon',!!s.item_on);b.classList.toggle('gray',!s.item_on);}
  renderLog(s,false);
  renderQo(s);
}
function setRot(n,send){setTimeout(miscSummary,0);n=Math.max(0,Math.min(99,parseInt(n)||0));$('#rotn').value=n;$('#rotu').textContent=n?'周ごと':'交代なし';$('.rot').classList.toggle('off',!n);if(S)S.rotate_n=n;if(send)api('/api/rotate',{n});}
$('#b-rm').onclick=()=>setRot((parseInt($('#rotn').value)||0)-1,true);
$('#b-rp').onclick=()=>setRot((parseInt($('#rotn').value)||0)+1,true);
$('#rotn').addEventListener('change',()=>setRot($('#rotn').value,true));
$('#b-au').onclick=async()=>{await api('/api/auto_update',{on:!(S&&S.auto_update)});tick();};
$('#b-upd').onclick=async()=>{
  const up=(S&&S.update)||{};
  if(up.new){
    if(!confirm('v'+up.latest+' に更新します。\n動いている周回は止まり、ツールが自動で再起動します。よろしいですか?'))return;
    toast('更新しています…');const r=await api('/api/update_apply',{});toast((r&&r.msg)||'失敗しました');
    if(r&&r.ok)setTimeout(()=>{try{window.close();}catch(e){}},2500);return;
  }
  toast('確認しています…');const r=await api('/api/update_check',{});toast((r&&r.msg)||'確認できませんでした');tick();
};
$('#b-kz').onclick=async()=>{await api('/api/kizuna',{on:!(S&&S.kizuna_on)});tick();};
$('#b-item').onclick=async()=>{await api('/api/item',{on:!(S&&S.item_on)});tick();};
$('#b-all').onclick=async()=>{const any=S&&S.instances.some(x=>x.running);const r=await api(any?'/api/stop':'/api/start',{idx:'all'});if(r.msg)toast(r.msg);tick();};
$('#b-log').onclick=()=>{const l=$('#logbox');const open=l.style.display==='none';l.style.display=open?'block':'none';$('#b-log').textContent=open?'閉じる':'開く';if(S)renderLog(S,true);};


/* ---------- タブ(周回 / その他) ---------- */
function setTab(t){
  if(IS_MINI_PAGE)t='main';
  document.body.classList.toggle('tab-other',t==='other');
  $$('.tab').forEach(b=>b.classList.toggle('on',b.dataset.tab===t));
  try{localStorage.setItem('tab',t);}catch(e){}
}
$$('.tab').forEach(b=>b.onclick=()=>setTab(b.dataset.tab));

/* ---------- その他: 周回機能(1つだけON) ---------- */
function renderQo(s){
  const modes=s.qo_modes||[];const busy=s.instances.some(x=>x.running&&x.qo);
  const mb=$('#qoModes');
  if(mb.children.length!==modes.length){
    mb.innerHTML='';
    modes.forEach(m=>{const b=document.createElement('button');b.className='chip gray';b.dataset.id=m.id;
      b.onclick=async()=>{const on=S&&S.qo_mode===m.id;const r=await api('/api/qo_mode',{mode:on?'':m.id});if(r&&r.msg)toast(r.msg);tick();};mb.appendChild(b);});
  }
  [...mb.children].forEach((b,i)=>{const m=modes[i],on=s.qo_mode===m.id;b.textContent=m.name+' '+(on?'ON':'OFF');b.classList.toggle('itemon',on);b.classList.toggle('gray',!on);b.style.opacity=(busy&&!on)?.45:1;});
  const cur=modes.find(m=>m.id===s.qo_mode);
  $('#qoDesc').textContent=cur?cur.desc:'周回機能をONにすると、ここから台ごとに開始できます。';
  const box=$('#qoRows');
  if(!box.children.length){
    [0,1,2].forEach(i=>{
      const d=document.createElement('div');d.className='qoi';d.dataset.i=i;
      d.innerHTML='<span class="num" style="--c:var(--c'+i+')">'+(i+1)+'</span><span class="qs"></span><button class="rb"></button>';
      d.querySelector('.rb').onclick=async()=>{const it=S&&S.instances[i];if(!it)return;const run=it.running;
        const r=await api(run?'/api/stop':'/api/quest_only',run?{idx:i}:{action:'start',idxs:[i]});if(r&&r.msg)toast(r.msg);tick();};
      box.appendChild(d);
    });
  }
  s.instances.forEach((it,i)=>{
    const d=box.children[i];if(!d)return;
    d.classList.toggle('run',it.running&&it.qo);
    d.querySelector('.qs').textContent=(it.running&&it.qo)?it.status:(it.running?'周回中のため使えません':(it.qo_last||'待機中'));
    const b=d.querySelector('.rb');b.textContent=it.running?'停止':'開始';b.disabled=(it.running&&!it.qo)||(!it.running&&!s.qo_mode);
  });
  const bb=$('#b-qo');bb.textContent=busy?'全台停止':'全台開始';bb.classList.toggle('stop',busy);bb.disabled=!busy&&!s.qo_mode;
}
$('#b-qo').onclick=async()=>{
  const busy=S&&S.instances.some(x=>x.running&&x.qo);
  const r=await api('/api/quest_only',busy?{action:'stop'}:{action:'start',idxs:[0,1,2]});
  if(r&&r.msg)toast(r.msg);tick();
};

/* ---------- 画面の更新(1秒) ---------- */
const shotBusy=[false,false,false];
function refreshShot(i){
  if(shotBusy[i])return;shotBusy[i]=true;
  const im=new Image();const d=$('.inst[data-i="'+i+'"] .shot');
  im.onload=()=>{d.querySelector('img').src=im.src;d.classList.remove('bad');shotBusy[i]=false;};
  im.onerror=()=>{d.classList.add('bad');shotBusy[i]=false;};
  im.src='/api/shot?i='+i+'&t='+Date.now();
}
let zoomI=-1,zoomBusy=false,zoomHold=null;
function zoomOpen(){return $('#m-zoom').classList.contains('open');}
function openZoom(i){zoomI=i;$('#zt').textContent=(i+1)+'台目の画面';openM('m-zoom');refreshZoom();
  api('/api/hold',{idx:i,on:true});clearInterval(zoomHold);zoomHold=setInterval(()=>{if(zoomOpen())api('/api/hold',{idx:zoomI,on:true});},5000);}
function releaseZoom(){clearInterval(zoomHold);zoomHold=null;if(zoomI>=0)api('/api/hold',{idx:zoomI,on:false});}
function refreshZoom(){if(zoomI<0||zoomBusy||!zoomOpen())return;zoomBusy=true;
  const im=new Image();im.onload=()=>{$('#zimg').src=im.src;zoomBusy=false;};im.onerror=()=>{zoomBusy=false;};im.src='/api/shot?i='+zoomI+'&z=1&t='+Date.now();}
setInterval(refreshZoom,700);
new MutationObserver(()=>{if(!zoomOpen()&&zoomHold)releaseZoom();}).observe($('#m-zoom'),{attributes:true,attributeFilter:['class']});
(function(){const img=$('#zimg'),dot=$('#zdot'),box=$('#zbox');let st=null;
  const pt=e=>{const r=img.getBoundingClientRect();return {x:Math.max(0,Math.min(431,(e.clientX-r.left)/r.width*432)),y:Math.max(0,Math.min(767,(e.clientY-r.top)/r.height*768)),px:e.clientX-box.getBoundingClientRect().left,py:e.clientY-box.getBoundingClientRect().top};};
  const show=p=>{dot.style.left=p.px+'px';dot.style.top=p.py+'px';dot.style.display='block';};
  box.addEventListener('pointerdown',e=>{e.preventDefault();box.setPointerCapture(e.pointerId);st={p:pt(e),t:Date.now()};show(st.p);});
  box.addEventListener('pointermove',e=>{if(st)show(pt(e));});
  box.addEventListener('pointerup',async e=>{if(!st)return;const a=st.p,b=pt(e),ms=Date.now()-st.t;st=null;
    const dist=Math.hypot(b.x-a.x,b.y-a.y);
    try{if(dist<12)await api('/api/tap',{idx:zoomI,x:Math.round(a.x),y:Math.round(a.y)});
      else await api('/api/swipe',{idx:zoomI,x1:Math.round(a.x),y1:Math.round(a.y),x2:Math.round(b.x),y2:Math.round(b.y),ms:Math.max(120,Math.min(900,ms))});}catch(_){}
    setTimeout(()=>{dot.style.display='none';},250);setTimeout(refreshZoom,400);setTimeout(refreshZoom,1100);});
  box.addEventListener('pointercancel',()=>{st=null;dot.style.display='none';});
  $('#z-back').onclick=async()=>{await api('/api/back',{idx:zoomI});setTimeout(refreshZoom,500);};
})();
let busy=false;
async function tick(){
  if(document.hidden||busy)return;busy=true;
  try{const s=await api('/api/state');renderState(s);if(!s.local){for(let i=0;i<3;i++)refreshShot(i);refreshZoom();}}
  catch(e){if(e.message!=='auth')$('#conn').classList.add('show');}
  busy=false;
}

/* ---------- モーダル類 ---------- */
$('#b-set').onclick=()=>{if(!S)return;const st=S.settings;
  $('#s-adb').value=st.adb;[0,1,2].forEach(i=>$('#s-s'+i).value=S.instances[i].serial);
  $('#s-key').value=S.key||'';
  $('#s-btok').value='';$('#s-bchan').value='';$('#s-bown').value='';$('#s-bset').textContent='('+(S.bot_status||'')+')';$('#s-bch').textContent=S.bot_ids&&S.bot_ids[0]?'(設定済み)':'';$('#s-bow').textContent=S.bot_ids&&S.bot_ids[1]?'(設定済み)':'';
  $('#s-durl').value='';$('#s-dset').textContent=S.discord_set?'(設定済み)':'(未設定)';$('#s-stuck').value=S.stuck_min;
  $('#s-lan').checked=!!st.allow_lan;$('#ver').textContent='書庫周回ツール v'+S.version+' / ポート '+S.port;openM('m-set');};
$('#b-save').onclick=async()=>{
  const body={adb:$('#s-adb').value.trim(),serials:[0,1,2].map(i=>$('#s-s'+i).value.trim()),allow_lan:$('#s-lan').checked};
  if(S.local&&$('#s-key').value.trim()!==S.key)body.key=$('#s-key').value.trim();
  {const nb={stuck_min:parseInt($('#s-stuck').value)||0};const u=$('#s-durl').value.trim();if(u)nb.url=u;const nr=await api('/api/notify_settings',nb);if(!nr.ok){toast(nr.msg);return;}}
  const r=await api('/api/settings',body);toast(r.msg||'保存しました');if(r.ok){closeM('m-set');tick();}};
$('#b-kbn').onclick=async()=>{const r=await api('/api/kbnormal',{});toast(r.msg);};
$('#b-dtest').onclick=async()=>{const u=$('#s-durl').value.trim();if(u){const nr=await api('/api/notify_settings',{url:u});if(!nr.ok){toast(nr.msg);return;}$('#s-durl').value='';}const r=await api('/api/discord_test',{});toast(r.msg);tick();};
$('#b-dclr').onclick=async()=>{const r=await api('/api/discord_clear',{});toast(r.msg);tick();$('#s-dset').textContent='(未設定)';};
async function botSave(){const nb={};const t=$('#s-btok').value.trim(),c=$('#s-bchan').value.trim(),o=$('#s-bown').value.trim();if(t)nb.token=t;if(c)nb.channel=c;if(o)nb.owner=o;
  const r=await api('/api/bot_settings',nb);if(!r.ok){toast(r.msg);return false;}$('#s-btok').value='';$('#s-bchan').value='';$('#s-bown').value='';return true;}
$('#b-bsave').onclick=async()=>{if(await botSave()){toast('保存しました。接続を確認します…');setTimeout(async()=>{await tick();$('#s-bset').textContent='('+(S.bot_status||'')+')';toast(S.bot_status||'');},2500);}};
$('#b-btest').onclick=async()=>{if(!await botSave())return;const r=await api('/api/bot_test',{});toast(r.msg);await tick();$('#s-bset').textContent='('+(S.bot_status||'')+')';};
$('#b-bclr').onclick=async()=>{const r=await api('/api/bot_clear',{});toast(r.msg);tick();$('#s-bset').textContent='(未設定)';};
$('#b-kb').onclick=async()=>{const r=await api('/api/adbkb',{});toast(r.msg);};
$('#b-copykey').onclick=async()=>{try{await navigator.clipboard.writeText($('#s-key').value);toast('コピーしました');}catch(e){toast(S.key);}};
$('#b-newkey').onclick=async()=>{if(!confirm('アクセスキーを再発行します。スマホは新しいリンクで開き直す必要があります。よろしいですか?'))return;const r=await api('/api/newkey',{});toast(r.msg);await tick();$('#s-key').value=(S&&S.key)||'';};
$('#b-dbg').onclick=async()=>{const r=await api('/api/open_debug',{});toast(r.msg);};
addEventListener('pagehide',()=>{if(S&&S.local){try{navigator.sendBeacon('/api/bye',new Blob(['{}'],{type:'application/json'}));}catch(e){}}});
const MINI_W=860,MINI_H=128;
function winResize(w,hInner){try{resizeTo(w+(outerWidth-innerWidth),hInner+(outerHeight-innerHeight));}catch(e){}}
/* 通常表示(/)とミニ表示(/mini)は別ウィンドウ。位置はブラウザが別々に覚えるので、画面をまたいでも互いに動かない */
const IS_MINI_PAGE=location.pathname==='/mini';
function placeMisc(){
  const row=$('#miscRow');const on=document.body.classList.contains('mini');
  const tgt=on?document.querySelector('.card:not(.inst):not(#misc):not(#logcard) .ct'):$('#miscBody');
  if(tgt&&row.parentNode!==tgt){if(on)tgt.insertBefore(row,tgt.querySelector('.qr'));else tgt.appendChild(row);}
}
function miscSummary(){if(!S)return;$('#miscSum').textContent='宝箱 '+(S.item_on?'ON':'OFF')+' ・ 絆 '+(S.kizuna_on?'ON':'OFF')+' ・ ホスト交代 '+(S.rotate_n?S.rotate_n+'周ごと':'なし');}
function setMisc(open){$('#miscBody').style.display=open?'block':'none';$('#b-misc').textContent=open?'閉じる':'開く';try{localStorage.setItem('miscOpen',open?'1':'');}catch(e){}}
$('#b-misc').onclick=()=>setMisc($('#miscBody').style.display==='none');
try{if(localStorage.getItem('miscOpen'))setMisc(true);}catch(e){}
function applyMini(){
  const on=IS_MINI_PAGE&&!(S&&!S.local);
  document.body.classList.toggle('mini',on);
  $('#b-mini').textContent=on?'元に戻す':'ミニ表示';
  placeMisc();
}
let miniSized=false;
function setMini(on){
  const wasShown=document.body.style.visibility;
  document.body.style.visibility='hidden';
  api('/api/open_window',{kind:on?'mini':'normal'}).then(r=>{
    if(!r||!r.ok){document.body.style.visibility=wasShown;toast('ウィンドウを開けませんでした');return;}
    try{window.close();}catch(e){}
    setTimeout(()=>{try{window.close();}catch(e){}},300);
  });
}
try{setTab(localStorage.getItem('tab')||'main');}catch(e){setTab('main');}
if(IS_MINI_PAGE){document.body.classList.add('mini');document.title='書庫周回ミニ';placeMisc();api('/api/pin_mini',{});}
$('#b-mini').onclick=()=>setMini(!document.body.classList.contains('mini'));
$('#b-quit').onclick=async()=>{if(!confirm('ツールを終了します。周回も止まります。よろしいですか?'))return;await api('/api/quit',{});document.body.innerHTML='<p style="padding:40px;text-align:center">ツールを終了しました</p>';};
$('#b-phone').onclick=()=>{if(!S)return;const u=$('#urls');u.innerHTML='';
  (S.urls||[]).forEach(x=>{const d=document.createElement('div');d.className='url';d.innerHTML='<b></b><button class="chip">コピー</button>';
    d.querySelector('b').textContent=x.url+(x.label?'  ('+x.label+')':'');
    d.querySelector('button').onclick=async()=>{try{await navigator.clipboard.writeText(x.url);toast('コピーしました');}catch(e){toast(x.url);}};u.appendChild(d);});
  if(!(S.urls||[]).length)u.innerHTML='<p class="muted">アドレスを取得できませんでした。TailscaleのPC名または100.x.x.x のアドレスで ポート '+S.port+' を開いてください。</p>';
  openM('m-phone');};
$('#b-login').onclick=async()=>{const r=await fetch('/api/login',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({key:$('#l-pin').value})}).then(x=>x.json());
  if(r.ok){closeM('m-login');$('#l-pin').value='';tick();}else toast('キーが違います');};
$('#l-pin').addEventListener('keydown',e=>{if(e.key==='Enter')$('#b-login').click();});

dragScroll($('#attrChips'));dragScroll($('#diffChips'));
buildInsts();buildChips();renderPicked();tick();setInterval(tick,1000);
</script>
</body>
</html>
"""


if __name__ == "__main__":
    sys.exit(main())
