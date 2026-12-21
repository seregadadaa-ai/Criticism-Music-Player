from __future__ import annotations

import hashlib
import json
import math
import os
import random
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
import urllib.request
import wave
import zipfile
from collections import Counter, OrderedDict
from dataclasses import dataclass
from datetime import datetime, timedelta
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
from PyQt6.QtCore import (
    QEvent,
    QMimeData,
    QObject,
    QParallelAnimationGroup,
    QPoint,
    QPointF,
    QPropertyAnimation,
    QEasingCurve,
    QLineF,
    QRect,
    QRectF,
    QRunnable,
    QSize,
    Qt,
    QThread,
    QThreadPool,
    QTimer,
    QUrl,
    QVariantAnimation,
    pyqtSignal,
)
from PyQt6.QtNetwork import QLocalServer, QLocalSocket
from PyQt6.QtGui import (
    QAction,
    QColor,
    QDesktopServices,
    QDrag,
    QFont,
    QFontMetrics,
    QIcon,
    QImage,
    QKeySequence,
    QLinearGradient,
    QPainter,
    QPainterPath,
    QPen,
    QPixmap,
    QPixmapCache,
    QPolygonF,
    QShortcut,
)
from PyQt6.QtMultimedia import QAudioOutput, QMediaDevices, QMediaPlayer
from PyQt6.QtWidgets import (
    QAbstractItemView,
    QApplication,
    QCheckBox,
    QComboBox,
    QDialog,
    QDoubleSpinBox,
    QFileDialog,
    QFormLayout,
    QFrame,
    QGraphicsBlurEffect,
    QGraphicsOpacityEffect,
    QGridLayout,
    QHBoxLayout,
    QSizeGrip,
    QToolTip,
    QHeaderView,
    QInputDialog,
    QLabel,
    QLayout,
    QLineEdit,
    QListWidget,
    QListWidgetItem,
    QMainWindow,
    QMenu,
    QMessageBox,
    QPlainTextEdit,
    QProgressBar,
    QPushButton,
    QScrollArea,
    QScrollBar,
    QSizePolicy,
    QSlider,
    QSpinBox,
    QStackedWidget,
    QTabWidget,
    QTableWidget,
    QTableWidgetItem,
    QTextEdit,
    QVBoxLayout,
    QWidget,
)

try:
    import mutagen
    from mutagen.flac import FLAC, Picture
    from mutagen.id3 import (
        APIC,
        COMM,
        ID3,
        ID3NoHeaderError,
        TALB,
        TCON,
        TDRC,
        TIT2,
        TPE1,
        TPE2,
        TRCK,
    )
    from mutagen.mp4 import MP4, MP4Cover
except ImportError:
    mutagen = None

try:
    import imageio_ffmpeg
except ImportError:
    imageio_ffmpeg = None


SUPPORTED_EXTS = {".mp3", ".flac", ".wav", ".m4a", ".ogg", ".aac", ".opus", ".wma", ".amr", ".3gp"}
MIME_TRACKS = "application/x-dopamine-track-paths"
MIME_TAB = "application/x-dopamine-tab-key"
USER_AGENT = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) DopamineSpekPlayer/1.0"


def clean_search_part(raw: str) -> str:
    txt = re.sub(r"\([^)]*(official|video|audio|lyrics|remaster|hd|hq|mv|feat|ft\.|bonus|live)[^)]*\)", " ", raw, flags=re.I)
    txt = re.sub(r"\[[^\]]*\]", " ", txt)
    txt = txt.replace("_", " ")
    txt = re.sub(r"\b(320\s*kbps|256\s*kbps|192\s*kbps|128\s*kbps|flac|wav|mp3|lossless|hi-?res)\b", " ", txt, flags=re.I)
    return re.sub(r"\s+", " ", txt).strip()


BASE_DIR = os.path.dirname(os.path.abspath(sys.executable if getattr(sys, "frozen", False) else __file__))
ARTIST_PHOTOS_DIR = os.path.join(BASE_DIR, "artist_photos")


def _no_window_flags() -> int:
    return getattr(subprocess, "CREATE_NO_WINDOW", 0) if os.name == "nt" else 0


def _silent_subprocess_kwargs() -> dict:
    kw: dict = {}
    if os.name == "nt":
        kw["creationflags"] = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        si = subprocess.STARTUPINFO()
        si.dwFlags |= subprocess.STARTF_USESHOWWINDOW
        si.wShowWindow = subprocess.SW_HIDE
        kw["startupinfo"] = si
    return kw


def get_app_dir() -> Path:
    return Path(BASE_DIR)


DATA_FILE = get_app_dir() / "library_data.json"
PROGRESS_FILE = get_app_dir() / "listening_progress.json"
LIBRARY_CACHE_FILE = get_app_dir() / "library_cache.json"
LYRICS_CACHE_FILE = get_app_dir() / "lyrics_cache.json"


def _is_soundtrack_token(raw: str) -> bool:
    """Проверяет строку жанра/тега (в т.ч. списки через ';' или '/') на Soundtrack / Soundrack / Саундтрек."""
    if not raw:
        return False
    parts = re.split(r"[;/,\x00|]+", str(raw).lower())
    for part in parts:
        p = part.strip()
        if any(tok in p for tok in ("soundtrack", "soundrack", "саундтрек")):
            return True
    return False


def _normalize_genre(raw: str, _album: str = "") -> str:
    """Нормализует жанр 'Саундтрек' строго по тегу genre (Soundtrack / Soundrack / Саундтрек)."""
    g = (raw or "").strip()
    if not g:
        return "Без жанра"
    if _is_soundtrack_token(g):
        return "Саундтрек"
    return g


def _classify_release_type(
    album_name: str,
    folder_path: str = "",
    track_count: int = 0,
    in_extras_folder: bool = False,
    folder_category: str = "",
) -> Tuple[str, str]:
    """Определяет тип релиза ('АЛЬБОМ' | 'СИНГЛ' | 'EP' | 'LIVE' | 'ИНСТРУМЕНТАЛ')
    и одну из 5 раздельных групп ('albums' | 'singles' | 'ep' | 'live' | 'instrumental')."""
    combined = f"{album_name or ''} {os.path.basename(folder_path or '')}".lower()
    fc = (folder_category or "").strip().lower()
    is_live = bool(re.search(r"\b(live|concert|in concert|unplugged|tour|festival)\b|лайв|концерт", combined))
    is_inst = bool(re.search(r"\b(instrumental|instrumentals|score|orchestral|karaoke)\b|инструментал|минус", combined))
    is_ep = bool(re.search(r"\(ep\)|\bep\b|мини-альбом", combined))
    is_single = bool(re.search(r"\bsingle\b|сингл", combined))

    # 1. Приоритет явной категории папки, выбранной пользователем (5 раздельных групп)
    if fc == "live":
        return ("LIVE", "live")
    if fc == "instrumental":
        return ("ИНСТРУМЕНТАЛ", "instrumental")
    if fc == "extras" or in_extras_folder:
        return ("LIVE", "live") if is_live else ("ИНСТРУМЕНТАЛ", "instrumental")
    if fc == "singles":
        return ("СИНГЛ", "singles")
    if fc == "ep":
        return ("EP", "ep")
    if fc == "albums":
        if is_live:
            return ("LIVE", "live")
        if is_inst:
            return ("ИНСТРУМЕНТАЛ", "instrumental")
        if is_ep:
            return ("EP", "ep")
        return ("АЛЬБОМ", "albums")

    # 2. Автоопределение по названию папки/тегам/числу треков
    if is_live:
        return ("LIVE", "live")
    if is_inst:
        return ("ИНСТРУМЕНТАЛ", "instrumental")
    if is_ep:
        return ("EP", "ep")
    if is_single or (0 < track_count <= 3):
        return ("СИНГЛ", "singles")
    return ("АЛЬБОМ", "albums")


def _release_badge_style(rel_type: str) -> Tuple[str, str]:
    """Возвращает (fg_hex, bg_hex) для бейджа типа релиза в тёмной теме."""
    return {
        "LIVE": ("#FCD34D", "rgba(245,158,11,0.16)"),
        "ИНСТРУМЕНТАЛ": ("#C4B5FD", "rgba(139,92,246,0.16)"),
        "EP": ("#67E8F9", "rgba(6,182,212,0.16)"),
        "СИНГЛ": ("#93C5FD", "rgba(59,130,246,0.16)"),
        "АЛЬБОМ": ("#CBD5E1", "rgba(148,163,184,0.14)"),
    }.get(rel_type, ("#CBD5E1", "rgba(148,163,184,0.14)"))


def _lastfm_sign(params: Dict[str, str], api_secret: str) -> str:
    """Формирует MD5 api_sig для Last.fm Web Services API."""
    sig_raw = "".join(f"{k}{params[k]}" for k in sorted(params.keys()) if k not in ("format", "callback"))
    sig_raw += api_secret or ""
    return hashlib.md5(sig_raw.encode("utf-8")).hexdigest()


def _lastfm_post(params: Dict[str, str], api_secret: str, timeout: int = 6) -> Tuple[bool, dict, str]:
    """Выполняет подписанный HTTPS POST к https://ws.audioscrobbler.com/2.0/."""
    try:
        signed = dict(params)
        signed["api_sig"] = _lastfm_sign(signed, api_secret)
        signed["format"] = "json"
        data = urllib.parse.urlencode(signed).encode("utf-8")
        req = urllib.request.Request(
            "https://ws.audioscrobbler.com/2.0/",
            data=data,
            headers={"User-Agent": "DopamineSpekPlayer/1.0", "Content-Type": "application/x-www-form-urlencoded"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
        obj = json.loads(raw)
        if isinstance(obj, dict) and obj.get("error"):
            return False, obj, str(obj.get("message") or f"Ошибка Last.fm #{obj.get('error')}")
        return True, (obj if isinstance(obj, dict) else {}), ""
    except Exception as exc:
        return False, {}, str(exc)


class _LastFmSignals(QObject):
    authDone = pyqtSignal(bool, str, str)


class AddDiscographyDialog(QDialog):
    """Тёмный диалог добавления дискографии исполнителя (5 отдельных категорий папок)."""

    def __init__(self, parent: Optional[QWidget] = None) -> None:
        super().__init__(parent)
        self.setWindowTitle("Добавить дискографию исполнителя")
        self.setModal(True)
        self.setMinimumWidth(560)
        self.setStyleSheet(
            "QDialog { background: #0B111E; color: #F1F5F9; }"
            "QLabel { color: #CBD5E1; font-size: 12.5px; border: none; }"
            "QLineEdit { background: #131C2E; color: #F8FAFC; border: 1px solid rgba(255,255,255,0.12); "
            "border-radius: 8px; padding: 7px 10px; font-size: 12.5px; }"
            "QLineEdit:focus { border: 1px solid #3B82F6; }"
            "QPushButton { background: #1E293B; color: #E2E8F0; border: 1px solid rgba(255,255,255,0.10); "
            "border-radius: 8px; padding: 7px 14px; font-size: 12.5px; font-weight: 600; }"
            "QPushButton:hover { background: #2A3A52; }"
            "QPushButton#AddDiscoBtn { background: #2563EB; color: #FFFFFF; border: none; }"
            "QPushButton#AddDiscoBtn:hover { background: #3B82F6; }"
        )
        lay = QVBoxLayout(self)
        lay.setContentsMargins(20, 18, 20, 18)
        lay.setSpacing(10)

        hdr = QLabel("Укажите папки релизов исполнителя")
        hdr.setStyleSheet("font-size: 15px; font-weight: 700; color: #FFFFFF; border: none;")
        lay.addWidget(hdr)

        def _add_dir_field(label_txt: str, placeholder: str, dlg_title: str) -> QLineEdit:
            lbl = QLabel(label_txt, self)
            lay.addWidget(lbl)
            row = QHBoxLayout()
            row.setSpacing(8)
            ed = QLineEdit(self)
            ed.setPlaceholderText(placeholder)
            btn = QPushButton("Обзор...", self)
            btn.setCursor(Qt.CursorShape.PointingHandCursor)
            btn.clicked.connect(lambda: self._pick_dir(ed, dlg_title))
            row.addWidget(ed, 1)
            row.addWidget(btn, 0)
            lay.addLayout(row)
            return ed

        self.ed_main = _add_dir_field(
            "Студийные альбомы (основная дискография)",
            "Выберите папку со студийными альбомами...",
            "Студийные альбомы",
        )
        self.ed_singles = _add_dir_field(
            "Синглы (необязательно)",
            "Опциональная папка с синглами...",
            "Синглы",
        )
        self.ed_ep = _add_dir_field(
            "EP (необязательно)",
            "Опциональная папка с мини-альбомами (EP)...",
            "EP",
        )
        self.ed_live = _add_dir_field(
            "Лайвы (необязательно)",
            "Опциональная папка с концертными записями (Live)...",
            "Лайвы",
        )
        self.ed_instrumental = _add_dir_field(
            "Инструменталы (необязательно)",
            "Опциональная папка с инструменталами и минусами...",
            "Инструменталы",
        )

        self.err_lbl = QLabel("", self)
        self.err_lbl.setStyleSheet("color: #F87171; font-size: 11.5px; border: none;")
        lay.addWidget(self.err_lbl)

        btns = QHBoxLayout()
        btns.setSpacing(8)
        btns.addStretch(1)
        cancel_btn = QPushButton("Отмена", self)
        cancel_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        cancel_btn.clicked.connect(self.reject)
        add_btn = QPushButton("Добавить", self)
        add_btn.setObjectName("AddDiscoBtn")
        add_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        add_btn.clicked.connect(self._on_accept)
        btns.addWidget(cancel_btn)
        btns.addWidget(add_btn)
        lay.addLayout(btns)

    def _pick_dir(self, target_edit: QLineEdit, title: str) -> None:
        folder = QFileDialog.getExistingDirectory(self, title, target_edit.text().strip() or "")
        if folder:
            target_edit.setText(os.path.normpath(folder))
            self.err_lbl.setText("")

    def _on_accept(self) -> None:
        fields = [
            (self.ed_main.text().strip(), "Студийные альбомы"),
            (self.ed_singles.text().strip(), "Синглы"),
            (self.ed_ep.text().strip(), "EP"),
            (self.ed_live.text().strip(), "Лайвы"),
            (self.ed_instrumental.text().strip(), "Инструменталы"),
        ]
        if not any(p for p, _lbl in fields):
            self.err_lbl.setText("Укажите хотя бы одну папку.")
            return
        for p, lbl in fields:
            if p and not os.path.isdir(p):
                self.err_lbl.setText(f"Папка «{lbl}» не найдена.")
                return
        self.accept()

    def get_all_folders(self) -> Dict[str, str]:
        return {
            "albums": os.path.normpath(self.ed_main.text().strip()) if self.ed_main.text().strip() else "",
            "singles": os.path.normpath(self.ed_singles.text().strip()) if self.ed_singles.text().strip() else "",
            "ep": os.path.normpath(self.ed_ep.text().strip()) if self.ed_ep.text().strip() else "",
            "live": os.path.normpath(self.ed_live.text().strip()) if self.ed_live.text().strip() else "",
            "instrumental": os.path.normpath(self.ed_instrumental.text().strip()) if self.ed_instrumental.text().strip() else "",
        }

    def get_folders(self) -> Tuple[str, str]:
        d = self.get_all_folders()
        return d["albums"], d["live"] or d["instrumental"]


def _format_int_ru(n: int) -> str:
    return f"{int(n):,}".replace(",", " ")


def format_time_sec(seconds: float) -> str:
    if not seconds or seconds < 0 or math.isnan(seconds):
        return "0:00"
    total = int(seconds)
    return f"{total // 60}:{total % 60:02d}"


def format_size_bytes(size_bytes: int) -> str:
    mb = size_bytes / (1024 * 1024)
    return f"{mb:.0f} MB" if mb >= 100 else f"{mb:.1f} MB"


def plural_tracks(n: int) -> str:
    n_abs = abs(int(n))
    if n_abs % 10 == 1 and n_abs % 100 != 11:
        return f"{n} трек"
    if n_abs % 10 in (2, 3, 4) and n_abs % 100 not in (12, 13, 14):
        return f"{n} трека"
    return f"{n} треков"


def plural_albums(n: int) -> str:
    n_abs = abs(int(n))
    if n_abs % 10 == 1 and n_abs % 100 != 11:
        return f"{n} альбом"
    if n_abs % 10 in (2, 3, 4) and n_abs % 100 not in (12, 13, 14):
        return f"{n} альбома"
    return f"{n} альбомов"


def plural_plays(n: int) -> str:
    n_abs = abs(int(n))
    if n_abs % 10 == 1 and n_abs % 100 != 11:
        return f"{n} прослушивание"
    if n_abs % 10 in (2, 3, 4) and n_abs % 100 not in (12, 13, 14):
        return f"{n} прослушивания"
    return f"{n} прослушиваний"


def make_dark_menu(parent=None) -> QMenu:
    """Единое кастомное тёмное контекстное меню без системной белой рамки Windows."""
    menu = QMenu(parent)
    menu.setWindowFlags(
        menu.windowFlags()
        | Qt.WindowType.FramelessWindowHint
        | Qt.WindowType.NoDropShadowWindowHint
    )
    menu.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
    menu.setStyleSheet(
        "QMenu { background-color: #162235; border: 1px solid #26364d; color: #f8fafc; "
        "border-radius: 10px; padding: 6px; color: #E5E7EB; }"
        "QMenu::item { background: transparent; padding: 8px 14px; border-radius: 6px; "
        "font-size: 12.5px; margin: 1px 0; }"
        "QMenu::item:selected { background-color: #2563EB; color: #FFFFFF; }"
        "QMenu::separator { height: 1px; background: rgba(255,255,255,0.08); margin: 4px 10px; }"
    )
    return menu


class _AlbumDragCard(QFrame):
    """Карточка альбома: одиночный клик играет, перетаскивание кидает все треки в Playlist, ПКМ открывает меню."""
    clicked = pyqtSignal()
    doubleClicked = pyqtSignal()
    contextRequested = pyqtSignal(QPoint)

    def __init__(self, track_paths: Optional[List[str]] = None, parent=None):
        super().__init__(parent)
        self._track_paths: List[str] = list(track_paths or [])
        self._drag_start: Optional[QPoint] = None
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def set_track_paths(self, paths: List[str]) -> None:
        self._track_paths = list(paths)

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.RightButton:
            self.contextRequested.emit(event.globalPosition().toPoint())
            event.accept()
            return
        if event.button() == Qt.MouseButton.LeftButton:
            self._drag_start = event.position().toPoint()
            event.accept()
            return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event) -> None:
        if (
            self._track_paths
            and self._drag_start is not None
            and (event.buttons() & Qt.MouseButton.LeftButton)
            and (event.position().toPoint() - self._drag_start).manhattanLength() > 10
        ):
            self._drag_start = None
            drag = QDrag(self)
            mime = QMimeData()
            mime.setData(MIME_TRACKS, json.dumps(self._track_paths, ensure_ascii=False).encode("utf-8"))
            mime.setText("\n".join(self._track_paths))
            drag.setMimeData(mime)
            drag.exec(Qt.DropAction.CopyAction)
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton and self._drag_start is not None:
            self._drag_start = None
            child = self.childAt(event.position().toPoint())
            if not isinstance(child, (QPushButton, QLineEdit, QComboBox)):
                self.clicked.emit()
            event.accept()
            return
        self._drag_start = None
        super().mouseReleaseEvent(event)

    def mouseDoubleClickEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            self.doubleClicked.emit()
        super().mouseDoubleClickEvent(event)


_PIXMAP_CACHE_LIMIT = 400
_PIXMAP_CACHE: "OrderedDict[Tuple[int, int, int, float], QPixmap]" = OrderedDict()


def make_square_rounded_pixmap(
    pm: Optional[QPixmap],
    size: int,
    radius: float = 8.0,
    cache_key: Optional[int] = None,
) -> QPixmap:
    """Строго квадратное (1:1) масштабирование с глобальным LRU-кэшем (400 готовых QPixmap)."""
    ck = cache_key if cache_key is not None else (int(pm.cacheKey()) if (pm is not None and not pm.isNull()) else 0)
    full_key = (ck, int(size), int(size), round(float(radius), 1))
    hit = _PIXMAP_CACHE.get(full_key)
    if hit is not None and not hit.isNull():
        _PIXMAP_CACHE.move_to_end(full_key)
        return hit

    out = QPixmap(size, size)
    out.fill(Qt.GlobalColor.transparent)
    p = QPainter(out)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
    clip = QPainterPath()
    clip.addRoundedRect(QRectF(0, 0, size, size), radius, radius)
    p.setClipPath(clip)
    if pm is not None and not pm.isNull():
        scaled = pm.scaled(
            size, size,
            Qt.AspectRatioMode.KeepAspectRatioByExpanding,
            Qt.TransformationMode.SmoothTransformation,
        )
        sx = max(0, (scaled.width() - size) // 2)
        sy = max(0, (scaled.height() - size) // 2)
        p.drawPixmap(0, 0, scaled.copy(sx, sy, size, size))
    else:
        p.fillRect(0, 0, size, size, QColor("#182235"))
        cx, cy = size * 0.5, size * 0.52
        sw = max(2.0, size * 0.022)
        p.setPen(QPen(QColor("#8FA0B8"), sw, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.setBrush(Qt.BrushStyle.NoBrush)
        s = size / 140.0
        p.drawLine(QPointF(cx - 10 * s, cy + 16 * s), QPointF(cx - 10 * s, cy - 18 * s))
        p.drawLine(QPointF(cx + 16 * s, cy + 11 * s), QPointF(cx + 16 * s, cy - 24 * s))
        p.drawLine(QPointF(cx - 10 * s, cy - 18 * s), QPointF(cx + 16 * s, cy - 24 * s))
        p.drawLine(QPointF(cx - 10 * s, cy - 10 * s), QPointF(cx + 16 * s, cy - 16 * s))
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#8FA0B8"))
        p.drawEllipse(QPointF(cx - 16 * s, cy + 17 * s), 7.5 * s, 5.5 * s)
        p.drawEllipse(QPointF(cx + 10 * s, cy + 12 * s), 7.5 * s, 5.5 * s)
    p.end()

    _PIXMAP_CACHE[full_key] = out
    _PIXMAP_CACHE.move_to_end(full_key)
    while len(_PIXMAP_CACHE) > _PIXMAP_CACHE_LIMIT:
        _PIXMAP_CACHE.popitem(last=False)
    return out


class _MiniCoverCanvas(QWidget):
    """Отрисовка обложки мини-плеера через paintEvent — никогда не чернеет при растяжении окна."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self._pm: Optional[QPixmap] = None
        self.setAttribute(Qt.WidgetAttribute.WA_OpaquePaintEvent, False)

    def set_pixmap(self, pm: Optional[QPixmap]) -> None:
        self._pm = pm
        self.update()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        w, h = self.width(), self.height()
        clip = QPainterPath()
        clip.moveTo(0, h)
        clip.lineTo(0, 13)
        clip.quadTo(0, 0, 13, 0)
        clip.lineTo(w - 13, 0)
        clip.quadTo(w, 0, w, 13)
        clip.lineTo(w, h)
        clip.closeSubpath()
        p.setClipPath(clip)
        if self._pm is not None and not self._pm.isNull():
            sc = self._pm.scaled(
                max(1, w), max(1, h),
                Qt.AspectRatioMode.KeepAspectRatioByExpanding,
                Qt.TransformationMode.SmoothTransformation,
            )
            sx = max(0, (sc.width() - w) // 2)
            sy = max(0, (sc.height() - h) // 2)
            p.drawPixmap(0, 0, sc.copy(sx, sy, w, h))
        else:
            _draw_vinyl_placeholder(p, QRectF(0, 0, w, h))
        p.end()


class CoverCarouselWidget(QWidget):
    """Плавная QPainter-карусель обложек с предкэшированием 210×210 QPixmap (без scaled()/диска в paintEvent)."""
    indexSelected = pyqtSignal(int)

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedHeight(176)
        self.setMinimumWidth(260)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setStyleSheet("background: transparent; border: none;")
        self._pixmaps: List[QPixmap] = []
        self._current_idx: int = 0
        self._anim_offset: float = 0.0
        self._anim_target: float = 0.0
        self._anim_start: float = 0.0
        self._anim_start_ts: float = 0.0
        self._anim_duration_sec: float = 0.32
        self._easing = QEasingCurve(QEasingCurve.Type.OutCubic)
        self._hit_rects: List[Tuple[int, QRectF]] = []
        self._border_pen = QPen(QColor(255, 255, 255, 55), 1.5)
        self._anim_timer = QTimer(self)
        self._anim_timer.setTimerType(Qt.TimerType.PreciseTimer)
        self._anim_timer.setInterval(16)
        self._anim_timer.timeout.connect(self._on_anim_tick)

    def _on_anim_tick(self) -> None:
        t = (time.perf_counter() - self._anim_start_ts) / max(0.05, self._anim_duration_sec)
        if t >= 1.0:
            self._anim_offset = self._anim_target
            self._anim_timer.stop()
        else:
            # Ease OutCubic (60 FPS, PreciseTimer 16ms)
            eased = self._easing.valueForProgress(max(0.0, min(1.0, t)))
            self._anim_offset = self._anim_start + (self._anim_target - self._anim_start) * eased
        self.update()

    def set_covers(self, raw_pixmaps: List[Optional[QPixmap]], active_idx: int, start_idx: Optional[int] = None) -> None:
        # Предварительно масштабируем и скругляем все обложки в 210×210 один раз в памяти
        self._pixmaps = [make_square_rounded_pixmap(pm, 210, 14.0) for pm in raw_pixmaps]
        if not self._pixmaps:
            self._current_idx = 0
            self._anim_offset = 0.0
            self._anim_timer.stop()
            self.update()
            return
        clamped = max(0, min(len(self._pixmaps) - 1, int(active_idx)))
        self._current_idx = clamped
        if start_idx is not None and start_idx != clamped:
            s_clamped = max(0, min(len(self._pixmaps) - 1, int(start_idx)))
            self._anim_start = float(s_clamped)
            self._anim_target = float(clamped)
            self._anim_offset = float(s_clamped)
            self._anim_start_ts = time.perf_counter()
            self._anim_timer.start()
        else:
            self._anim_timer.stop()
            self._anim_offset = float(clamped)
            self._anim_target = float(clamped)
            self.update()

    def animate_to(self, target_idx: int) -> None:
        if not self._pixmaps:
            return
        clamped = max(0, min(len(self._pixmaps) - 1, int(target_idx)))
        if clamped == self._current_idx and abs(self._anim_offset - float(clamped)) < 0.01:
            return
        self._current_idx = clamped
        self._anim_start = float(self._anim_offset)
        self._anim_target = float(clamped)
        self._anim_start_ts = time.perf_counter()
        if not self._anim_timer.isActive():
            self._anim_timer.start()

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            pos = event.position()
            for idx, rc in reversed(self._hit_rects):
                if rc.contains(pos):
                    if idx != self._current_idx:
                        self.animate_to(idx)
                        self.indexSelected.emit(idx)
                    event.accept()
                    return
        super().mousePressEvent(event)

    def paintEvent(self, event) -> None:
        if not self._pixmaps:
            return
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, True)
        w = float(self.width())
        h = float(self.height())
        cx = w * 0.5
        cy = h * 0.5
        n = len(self._pixmaps)

        draw_order = []
        for i in range(n):
            d = float(i) - self._anim_offset
            ad = abs(d)
            if ad > 2.65:
                continue
            draw_order.append((ad, d, i))
        draw_order.sort(key=lambda item: -item[0])

        self._hit_rects = []
        for ad, d, i in draw_order:
            pm = self._pixmaps[i]
            if pm.isNull():
                continue
            # Линейная интерполяция позиции X, размера и прозрачности (без scaled() в paintEvent!)
            if ad <= 1.0:
                sz = 152.0 - (152.0 - 114.0) * ad
                op = 1.0 - 0.30 * ad
                tx = d * 102.0
            else:
                t2 = min(1.0, ad - 1.0)
                sz = 114.0 - (114.0 - 82.0) * t2
                op = 0.70 - 0.32 * t2
                sign = 1.0 if d >= 0 else -1.0
                tx = sign * (102.0 + 74.0 * t2)
            rc = QRectF(cx + tx - sz * 0.5, cy - sz * 0.5, sz, sz)
            p.setOpacity(max(0.18, min(1.0, op)))
            p.drawPixmap(rc, pm, QRectF(0.0, 0.0, float(pm.width()), float(pm.height())))
            if n > 1 and ad < 0.35:
                p.setOpacity(max(0.0, 1.0 - ad / 0.35))
                p.setPen(self._border_pen)
                p.setBrush(Qt.BrushStyle.NoBrush)
                p.drawRoundedRect(rc.adjusted(0.75, 0.75, -0.75, -0.75), 10.0, 10.0)
            self._hit_rects.append((i, rc))
        p.end()


class _ArtistPosterCard(QFrame):
    """Компактная симметричная карточка исполнителя с квадратной обложкой 1:1 (6 в ряд)."""
    clicked = pyqtSignal()
    contextRequested = pyqtSignal(QPoint)

    def __init__(
        self,
        artist_name: str,
        album_count: int,
        pm: Optional[QPixmap],
        card_w: int = 165,
        card_h: Optional[int] = None,
        cov_sz: Optional[int] = None,
        parent=None,
    ):
        super().__init__(parent)
        self.artist_name = artist_name
        self.album_count = album_count
        self._pm = pm
        self._hovered = False
        self._card_w = card_w
        self._cov_sz = cov_sz if cov_sz is not None else max(80, card_w - 20)
        self._card_h = card_h if card_h is not None else (self._cov_sz + 65)
        self.setFixedSize(self._card_w, self._card_h)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setAttribute(Qt.WidgetAttribute.WA_Hover, True)
        self._cached_sq: Optional[QPixmap] = make_square_rounded_pixmap(pm, self._cov_sz, 8.0)

    def set_photo(self, pm: Optional[QPixmap]) -> None:
        self._pm = pm
        self._cached_sq = make_square_rounded_pixmap(pm, self._cov_sz, 8.0)
        self.update()

    def rescale(self, card_w: int, card_h: int, cov_sz: int) -> None:
        if self._card_w == card_w and self._card_h == card_h and self._cov_sz == cov_sz:
            return
        self._card_w = card_w
        self._card_h = card_h
        self._cov_sz = cov_sz
        self.setFixedSize(card_w, card_h)
        self._cached_sq = make_square_rounded_pixmap(self._pm, cov_sz, 8.0)
        self.update()

    def enterEvent(self, event) -> None:
        self._hovered = True
        self.update()
        super().enterEvent(event)

    def leaveEvent(self, event) -> None:
        self._hovered = False
        self.update()
        super().leaveEvent(event)

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.RightButton:
            self.contextRequested.emit(event.globalPosition().toPoint())
            event.accept()
            return
        if event.button() == Qt.MouseButton.LeftButton:
            self.clicked.emit()
            event.accept()
            return
        super().mousePressEvent(event)

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        p.setPen(QPen(QColor("#2563EB") if self._hovered else QColor(255, 255, 255, 20), 1.5 if self._hovered else 1.0))
        p.setBrush(QColor("#162033") if self._hovered else QColor("#131C2E"))
        p.drawRoundedRect(QRectF(0.75, 0.75, w - 1.5, h - 1.5), 10.0, 10.0)

        pad_x = max(6, (self._card_w - self._cov_sz) // 2)
        if self._cached_sq and not self._cached_sq.isNull():
            p.drawPixmap(pad_x, pad_x, self._cached_sq)

        name_y = pad_x + self._cov_sz + 6
        name_font = QFont("Segoe UI")
        name_font.setPointSizeF(9.5)
        name_font.setBold(True)
        p.setFont(name_font)
        p.setPen(QColor("#F8FAFC"))
        elided = QFontMetrics(name_font).elidedText(self.artist_name, Qt.TextElideMode.ElideRight, w - pad_x * 2)
        p.drawText(QRectF(pad_x, name_y, w - pad_x * 2, 20), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, elided)

        sf = QFont("Segoe UI")
        sf.setPointSizeF(8.5)
        p.setFont(sf)
        p.setPen(QColor("#94A3B8"))
        alb_txt = plural_albums(self.album_count)
        p.drawText(QRectF(pad_x, name_y + 19, w - pad_x * 2, 18), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, alb_txt)
        p.end()


def make_youtube_icon_pixmap(w: int = 22, h: int = 16) -> QPixmap:
    """Компактная векторная красная иконка YouTube."""
    pm = QPixmap(w, h)
    pm.fill(Qt.GlobalColor.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    p.setPen(Qt.PenStyle.NoPen)
    p.setBrush(QColor("#EF4444"))
    p.drawRoundedRect(QRectF(0.5, 0.5, w - 1.0, h - 1.0), 4.0, 4.0)
    cx, cy = w * 0.5, h * 0.5
    tri = QPolygonF([
        QPointF(cx - 2.6, cy - 3.6),
        QPointF(cx - 2.6, cy + 3.6),
        QPointF(cx + 3.9, cy),
    ])
    p.setBrush(QColor("#FFFFFF"))
    p.drawPolygon(tri)
    p.end()
    return pm


def _artist_photo_key(artist_name: str) -> str:
    """Нормализованный ключ первого главного артиста для файла в папке artist_photos (напр. 'bon jovi')."""
    primary = _split_primary_artist(artist_name or "") or (artist_name or "").strip()
    low = primary.lower().strip()
    low = re.sub(r'[<>:"/\\|?*\x00-\x1f]+', " ", low)
    low = re.sub(r"\s+", " ", low).strip(" .")
    return low[:80] or "artist"


def make_track_tag_key(artist: str, album: str, title: str) -> str:
    """Устойчивый ключ трека по тегам (artist|album|title) для вечной статистики и оценок."""
    def _n(s: str) -> str:
        return re.sub(r"\s+", " ", (s or "").strip().lower())
    return f"{_n(artist)}|{_n(album)}|{_n(title)}"


class LiveEqualizerWidget(QWidget):
    """Живая анимация 3 вертикальных полосок эквалайзера (|||) для активно играющего трека."""

    def __init__(self, color: str = "#60A5FA", parent=None):
        super().__init__(parent)
        self._color = QColor(color)
        self._active = False
        self._phase = 0.0
        self.setFixedSize(18, 14)
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        self._timer = QTimer(self)
        self._timer.setInterval(16)
        self._timer.timeout.connect(self._tick)

    def set_active(self, active: bool) -> None:
        self._active = bool(active)
        if self._active and self.isVisible():
            if not self._timer.isActive():
                self._timer.start()
        else:
            if self._timer.isActive():
                self._timer.stop()
        self.update()

    def showEvent(self, event) -> None:
        super().showEvent(event)
        if self._active and not self._timer.isActive():
            self._timer.start()

    def hideEvent(self, event) -> None:
        if self._timer.isActive():
            self._timer.stop()
        super().hideEvent(event)

    def _tick(self) -> None:
        self._phase += 0.10
        self.update()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(self._color)
        h = float(self.height())
        bar_w = 3.0
        gap = 3.0
        x0 = (float(self.width()) - (3.0 * bar_w + 2.0 * gap)) * 0.5
        for i, offset in enumerate((0.0, 2.1, 4.2)):
            if self._active:
                amp = 0.30 + 0.68 * (0.5 + 0.5 * math.sin(self._phase + offset))
            else:
                amp = (0.45, 0.72, 0.38)[i]
            bh = max(3.0, h * amp)
            p.drawRoundedRect(QRectF(x0 + i * (bar_w + gap), h - bh, bar_w, bh), 1.4, 1.4)
        p.end()


def _http_json(url: str, timeout: int = 4):
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "Mozilla/5.0",
            "Accept": "application/json",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8", errors="ignore")
    return json.loads(raw)


def _http_bytes(url: str, timeout: int = 4) -> bytes:
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "Mozilla/5.0"},
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


_FEAT_SPLIT_RE = re.compile(
    r"\s*(?:[,;/]|\b(?:featuring|feat\.?|ft\.?|with)\b|\s+&\s+|\s+x\s+)\s*",
    flags=re.IGNORECASE,
)


def _extract_artist_feat_parts(name: str) -> Tuple[str, str]:
    """Разделяет тег артиста на (главный_исполнитель, гостевые_артисты)."""
    raw = re.sub(r"\s+", " ", (name or "").strip())
    if not raw:
        return "", ""
    m = _FEAT_SPLIT_RE.search(raw)
    if not m:
        return raw, ""
    primary = raw[: m.start()].strip(" ,;/&()-")
    feat = raw[m.end() :].strip(" ,;/&()-")
    if not primary:
        return raw, ""
    return primary, feat


def _split_primary_artist(name: str) -> str:
    """Берёт первого главного исполнителя из составных тегов (',', '&', 'feat.', 'ft.', 'featuring', 'with')."""
    primary, _feat = _extract_artist_feat_parts(name)
    return primary or (name or "").strip()


def _is_deezer_placeholder(url: str) -> bool:
    low = (url or "").lower()
    if not low:
        return True
    if "artist//" in low or "d41d8cd98f00b204e9800998ecf8427e" in low or "/images/artist/0/" in low:
        return True
    return False


def _extract_dominant_colors(pm: Optional[QPixmap]) -> Tuple[QColor, QColor, QColor]:
    """Извлекает 3 насыщенных мягких доминирующих цвета из фото/обложки для градиента шапки исполнителя."""
    fallback = (QColor(46, 78, 138), QColor(24, 42, 76), QColor(11, 17, 30))
    if not pm or pm.isNull():
        return fallback
    try:
        img = pm.scaled(24, 24, Qt.AspectRatioMode.IgnoreAspectRatio, Qt.TransformationMode.FastTransformation).toImage()
        buckets: Dict[Tuple[int, int, int], List[float]] = {}
        total_sat = 0.0
        total_cnt = 0
        for y in range(img.height()):
            for x in range(img.width()):
                c = img.pixelColor(x, y)
                r, g, b = c.red(), c.green(), c.blue()
                lum = 0.299 * r + 0.587 * g + 0.114 * b
                if lum < 22 or lum > 238:
                    continue
                mx = max(r, g, b)
                mn = min(r, g, b)
                sat = (mx - mn) / float(mx) if mx > 0 else 0.0
                total_sat += sat
                total_cnt += 1
                # Повышаем вес цветных пикселей, чтобы акцент фото задавал живой оттенок баннера
                w = 1.0 + sat * 4.5
                key = (r // 28, g // 28, b // 28)
                acc = buckets.get(key)
                if acc is None:
                    buckets[key] = [r * w, g * w, b * w, w]
                else:
                    acc[0] += r * w
                    acc[1] += g * w
                    acc[2] += b * w
                    acc[3] += w
        if not buckets:
            return fallback
        avg_sat = (total_sat / max(1, total_cnt)) if total_cnt else 0.0
        # Для ч/б портретов (например Dave Brubeck) даём благородный сине-стальной атмосферный градиент вместо серого фона
        if avg_sat < 0.11:
            return (QColor(52, 82, 132), QColor(28, 45, 78), QColor(11, 17, 30))
        ranked = sorted(buckets.values(), key=lambda a: a[3], reverse=True)

        def _tone(acc: List[float], dim: float, sat_boost: float = 1.18) -> QColor:
            wt = max(1e-4, acc[3])
            cr = acc[0] / wt
            cg = acc[1] / wt
            cb = acc[2] / wt
            qc = QColor(int(max(0, min(255, cr))), int(max(0, min(255, cg))), int(max(0, min(255, cb))))
            h, s, v, _a = qc.getHsvF()
            if s >= 0:
                s = min(0.72, max(0.24, s * sat_boost))
            v = min(0.68, max(0.26, (v if v >= 0 else 0.4) * dim))
            out = QColor.fromHsvF(h if h >= 0 else 0.6, s, v)
            return out

        c1 = _tone(ranked[0], 0.96, 1.24)
        c2 = _tone(ranked[1], 0.72, 1.12) if len(ranked) > 1 else _tone(ranked[0], 0.62, 1.05)
        c3 = QColor(11, 17, 30)
        return (c1, c2, c3)
    except Exception:
        return fallback


class _ArtistHeroFrame(QFrame):
    """Верхняя шапка-баннер исполнителя с прямой отрисовкой градиента через QPainter (без сброса QSS)."""

    def __init__(self, parent: Optional[QWidget] = None) -> None:
        super().__init__(parent)
        self._c1 = QColor(46, 78, 138)
        self._c2 = QColor(24, 42, 76)
        self._c3 = QColor(11, 17, 30)
        self.setAttribute(Qt.WidgetAttribute.WA_StyledBackground, False)

    def set_gradient_colors(self, c1: QColor, c2: QColor, c3: QColor) -> None:
        self._c1 = QColor(c1)
        self._c2 = QColor(c2)
        self._c3 = QColor(c3)
        self.update()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        rect = QRectF(self.rect()).adjusted(0.5, 0.5, -0.5, -0.5)
        path = QPainterPath()
        path.addRoundedRect(rect, 14.0, 14.0)
        p.setClipPath(path)

        # Диагональный цветной градиент по всей ширине баннера
        grad_h = QLinearGradient(0, 0, rect.width(), rect.height() * 0.65)
        grad_h.setColorAt(0.0, self._c1)
        grad_h.setColorAt(0.52, self._c2)
        grad_h.setColorAt(1.0, self._c3)
        p.fillRect(rect, grad_h)

        # Мягкий переход снизу в тёмный фон интерфейса #0B111E
        fade_v = QLinearGradient(0, 0, 0, rect.height())
        fade_v.setColorAt(0.0, QColor(11, 17, 30, 18))
        fade_v.setColorAt(0.58, QColor(11, 17, 30, 72))
        fade_v.setColorAt(1.0, QColor(11, 17, 30, 215))
        p.fillRect(rect, fade_v)

        p.setClipping(False)
        p.setPen(QPen(QColor(255, 255, 255, 18), 1.0))
        p.drawRoundedRect(rect, 14.0, 14.0)
        p.end()


def _is_bad_wiki_image(url: str) -> bool:
    low = (url or "").lower()
    if not low or not low.startswith("http"):
        return True
    bad = (".svg", "logo", "flag_", "icon", "commons-logo", "wikimedia-logo", "disambig", "signature", "wordmark")
    return any(b in low for b in bad)


_ARTIST_BANNER_LRU: Dict[str, QPixmap] = {}


def _fetch_artist_assets_online(artist_name: str) -> Tuple[str, str]:
    """Чистый загрузчик портрета и баннера артиста (timeout=4s, UA=Mozilla/5.0):
    1) Deezer Artist API -> picture_xl / picture_big (отбрасывая artist// и d41d8cd98f00b204e9800998ecf8427e)
    2) TheAudioDB API    -> strArtistThumb + strArtistFanart (широкий баннер)
    3) Wikipedia REST    -> originalimage.source / thumbnail.source
    """
    low = (artist_name or "").strip().lower()
    if not low or low.startswith("неизвестный"):
        return "", ""
    q = urllib.parse.quote(artist_name.strip())
    portrait_url = ""
    banner_url = ""

    # Nightwish: Deezer иногда отдаёт обложку сборника 30 Years, поэтому для Nightwish сначала берём TheAudioDB и Wikipedia
    prefer_audiodb = (low == "nightwish")

    if not prefer_audiodb:
        # 1) Deezer Artist API (точное совпадение имени)
        try:
            data = _http_json(f"https://api.deezer.com/search/artist?q={q}&limit=10", timeout=4)
            items = data.get("data", []) if isinstance(data, dict) else []
            for x in items:
                nm = str(x.get("name", "")).strip().lower()
                if nm == low:
                    pic = str(x.get("picture_xl") or x.get("picture_big") or "")
                    if pic and not _is_deezer_placeholder(pic):
                        portrait_url = pic
                        break
        except Exception:
            pass

    # 2) TheAudioDB API (strArtistThumb + strArtistFanart для широкой шапки)
    try:
        data = _http_json(f"https://www.theaudiodb.com/api/v1/json/2/search.php?s={q}", timeout=4)
        items = data.get("artists") if isinstance(data, dict) else None
        if isinstance(items, list):
            for x in items:
                nm = str(x.get("strArtist", "")).strip().lower()
                if nm == low:
                    thumb = str(x.get("strArtistThumb") or "").strip()
                    fanart = str(x.get("strArtistFanart") or "").strip()
                    if not portrait_url and thumb.startswith("http"):
                        portrait_url = thumb
                    if fanart.startswith("http"):
                        banner_url = fanart
                    if not portrait_url and banner_url:
                        portrait_url = banner_url
                    break
    except Exception:
        pass

    # 3) Wikipedia / Wikimedia REST API (реальный портрет группы / fallback)
    if not portrait_url:
        try:
            slug = urllib.parse.quote(artist_name.strip().replace(" ", "_"))
            data = _http_json(f"https://en.wikipedia.org/api/rest_v1/page/summary/{slug}", timeout=4)
            if isinstance(data, dict):
                pic = str(
                    ((data.get("originalimage") or {}).get("source"))
                    or ((data.get("thumbnail") or {}).get("source"))
                    or ""
                ).strip()
                if pic and not _is_bad_wiki_image(pic):
                    portrait_url = pic
        except Exception:
            pass

    # 4) Fallback Deezer для Nightwish, если TheAudioDB/Wikipedia недоступны
    if prefer_audiodb and not portrait_url:
        try:
            data = _http_json(f"https://api.deezer.com/search/artist?q={q}&limit=10", timeout=4)
            items = data.get("data", []) if isinstance(data, dict) else []
            for x in items:
                nm = str(x.get("name", "")).strip().lower()
                if nm == low:
                    pic = str(x.get("picture_xl") or x.get("picture_big") or "")
                    if pic and not _is_deezer_placeholder(pic):
                        portrait_url = pic
                        break
        except Exception:
            pass

    return portrait_url, banner_url


def _download_artist_assets_to_cache(artist_name: str, cache_dir: Path) -> Tuple[str, str]:
    name = (artist_name or "").strip()
    if not name or name.lower().startswith("неизвестный"):
        return "", ""
    portrait_path_str = ""
    banner_path_str = ""
    try:
        cache_dir.mkdir(parents=True, exist_ok=True)
        key = _artist_photo_key(name)
        p_out = cache_dir / f"{key}.jpg"
        b_out = cache_dir / f"{key}_banner.jpg"
        # Одноразовый сброс устаревшего кэша Nightwish (замена обложки сборника на реальный портрет группы)
        if key == "nightwish":
            nw_flag = cache_dir / "nightwish_portrait_v2.ok"
            if not nw_flag.exists():
                try:
                    if p_out.exists():
                        p_out.unlink()
                    _ARTIST_PHOTO_LRU.pop(key, None)
                    nw_flag.write_text("ok", encoding="utf-8")
                except Exception:
                    pass
        if p_out.exists() and p_out.stat().st_size > 1024:
            portrait_path_str = str(p_out)
        if b_out.exists() and b_out.stat().st_size > 1024:
            banner_path_str = str(b_out)
        if portrait_path_str and banner_path_str:
            return portrait_path_str, banner_path_str

        primary = _split_primary_artist(name)
        candidates = [primary] if primary else []
        if name and name.lower() != (primary or "").lower():
            candidates.append(name)

        for cand in candidates:
            p_url, b_url = _fetch_artist_assets_online(cand)
            if not portrait_path_str and p_url:
                try:
                    raw_p = _http_bytes(p_url, timeout=4)
                    if raw_p and len(raw_p) > 1024:
                        p_out.write_bytes(raw_p)
                        portrait_path_str = str(p_out)
                except Exception:
                    pass
            if not banner_path_str and b_url:
                try:
                    raw_b = _http_bytes(b_url, timeout=4)
                    if raw_b and len(raw_b) > 1024:
                        b_out.write_bytes(raw_b)
                        banner_path_str = str(b_out)
                except Exception:
                    pass
            if portrait_path_str:
                break
    except Exception:
        pass
    return portrait_path_str, banner_path_str


class _ArtistPhotoSignals(QObject):
    photoReady = pyqtSignal(str, str, str)  # artist_name, portrait_path, banner_path
    finished = pyqtSignal(str)              # artist_name


class ArtistPhotoRunnable(QRunnable):
    """Асинхронная задача для пула из 10 потоков (Deezer -> TheAudioDB -> Wikipedia)."""

    def __init__(self, artist_name: str, cache_dir: Path, signals: _ArtistPhotoSignals):
        super().__init__()
        self.artist_name = artist_name
        self.cache_dir = cache_dir
        self.signals = signals
        self.setAutoDelete(True)

    def run(self) -> None:
        try:
            p_path, b_path = _download_artist_assets_to_cache(self.artist_name, self.cache_dir)
            if p_path or b_path:
                self.signals.photoReady.emit(self.artist_name, p_path, b_path)
        finally:
            try:
                self.signals.finished.emit(self.artist_name)
            except RuntimeError:
                pass


class ArtistPhotoThread(QThread):
    photoReady = pyqtSignal(str, str, str)

    def __init__(self, artist_name: str, cache_dir: Path, parent=None):
        super().__init__(parent)
        self.artist_name = artist_name
        self.cache_dir = cache_dir

    def run(self) -> None:
        p_path, b_path = _download_artist_assets_to_cache(self.artist_name, self.cache_dir)
        if p_path or b_path:
            self.photoReady.emit(self.artist_name, p_path, b_path)


class YouTubeSearchThread(QThread):
    """Умный фоновый поиск официальных видеоклипов на YouTube (отсекает лайвы, аудио, OST, каверы)."""
    clipFound = pyqtSignal(str, str)     # track_path, youtube_url
    clipChecked = pyqtSignal(str, str)   # track_path, youtube_url_or_empty

    _POS_MARKERS = (
        "official music video",
        "official video",
        "music video",
        "официальный клип",
        "видеоклип",
        "клип",
    )
    _STOP_WORDS = (
        "live",
        "concert",
        "wacken",
        "audio",
        "lyrics",
        "lyric video",
        "soundtrack",
        "ost",
        "topic",
        "cover",
        "reaction",
        "review",
        "tutorial",
        "lesson",
        "remix",
        "instrumental",
        "karaoke",
        "slowed",
        "nightcore",
    )

    def __init__(self, jobs: List[Tuple[str, str, str]], parent=None):
        super().__init__(parent)
        self.jobs = jobs  # (path, artist, title)
        self._cancel = False

    def cancel(self) -> None:
        self._cancel = True

    @staticmethod
    def _clean_yt_token(raw: str) -> str:
        txt = re.sub(r"^\s*\d{1,3}[.\s_-]+", "", (raw or "").strip())
        txt = re.sub(r"\([^)]*(remaster|deluxe|bonus|edition|live|version|radio|mono|stereo|feat|ft\.)[^)]*\)", " ", txt, flags=re.IGNORECASE)
        txt = re.sub(r"\[[^]]*\]", " ", txt)
        return re.sub(r"\s+", " ", txt).strip()

    def _score_clip_candidate(self, vid_title: str, channel: str, clean_art: str, clean_ttl: str) -> int:
        low = (vid_title or "").lower()
        ch_low = (channel or "").lower()
        if not low:
            return -1
        if " - topic" in ch_low or ch_low.endswith("topic"):
            return -1
        if any(sw in low for sw in self._STOP_WORDS):
            return -1
        has_pos = any(pm in low for pm in self._POS_MARKERS)
        if not has_pos:
            return -1
        art_low = clean_art.lower()
        ttl_low = clean_ttl.lower()
        if ttl_low and ttl_low not in low:
            return -1
        score = 10
        if art_low and (art_low in low or art_low in ch_low):
            score += 20
        if "official music video" in low:
            score += 12
        elif "official video" in low:
            score += 8
        if "vevo" in ch_low:
            score += 5
        return score

    def run(self) -> None:
        for path, artist, title in self.jobs:
            if self._cancel:
                return
            found_url = ""
            try:
                clean_art = self._clean_yt_token(_split_primary_artist(artist))
                clean_ttl = self._clean_yt_token(title)
                query = f'"{clean_art}" "{clean_ttl}" official music video'.strip()
                q = urllib.parse.quote(query)
                req = urllib.request.Request(
                    f"https://www.youtube.com/results?search_query={q}",
                    headers={
                        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/124.0 Safari/537.36",
                        "Accept-Language": "en-US,en;q=0.9",
                    },
                )
                with urllib.request.urlopen(req, timeout=8) as resp:
                    html = resp.read().decode("utf-8", errors="ignore")
                m_init = re.search(r"var ytInitialData\s*=\s*(\{.*?\});</script>", html, re.S)
                if m_init:
                    try:
                        payload = json.loads(m_init.group(1))
                        contents = (
                            payload.get("contents", {})
                            .get("twoColumnSearchResultsRenderer", {})
                            .get("primaryContents", {})
                            .get("sectionListRenderer", {})
                            .get("contents", [])
                        )
                        best_score = -1
                        for sec in contents:
                            items = sec.get("itemSectionRenderer", {}).get("contents", [])
                            for it in items:
                                vr = it.get("videoRenderer")
                                if not isinstance(vr, dict):
                                    continue
                                vid = str(vr.get("videoId", "")).strip()
                                if len(vid) != 11:
                                    continue
                                runs = vr.get("title", {}).get("runs", [])
                                vt = "".join(str(r.get("text", "")) for r in runs)
                                ow_runs = vr.get("ownerText", {}).get("runs", [])
                                ch = "".join(str(r.get("text", "")) for r in ow_runs)
                                sc = self._score_clip_candidate(vt, ch, clean_art, clean_ttl)
                                if sc > best_score:
                                    best_score = sc
                                    found_url = f"https://www.youtube.com/watch?v={vid}"
                    except Exception:
                        pass
            except Exception:
                found_url = ""
            self.clipChecked.emit(path, found_url)
            if found_url:
                self.clipFound.emit(path, found_url)


class _SigEmitter:
    def __init__(self):
        self._slots = []
    def connect(self, fn):
        self._slots.append(fn)
    def emit(self, *args):
        for fn in list(self._slots):
            try:
                fn(*args)
            except TypeError:
                fn()


class DarkDropdown(QPushButton):
    """100% кастомный тёмный выпадающий список без системных белых рамок Windows."""
    currentIndexChanged = pyqtSignal(int)

    def __init__(self, parent=None):
        super().__init__(parent)
        self._items: List[Tuple[str, object]] = []
        self._idx: int = -1
        self._block_sig: bool = False
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.setMinimumHeight(32)
        self.setStyleSheet(
            "QPushButton { background-color: #131C2E; color: #E5E7EB; border: 1px solid rgba(255,255,255,0.08); "
            "border-radius: 8px; padding: 5px 28px 5px 12px; text-align: left; font-size: 12.5px; }"
            "QPushButton:hover { background-color: #1C2029; border-color: rgba(255,255,255,0.16); }"
        )
        self.clicked.connect(self._open_menu)

    def paintEvent(self, event) -> None:
        super().paintEvent(event)
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        cx = self.width() - 14.0
        cy = self.height() * 0.5
        p.setPen(QPen(QColor("#9CA3AF"), 1.4, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.drawLine(QPointF(cx - 4.0, cy - 1.8), QPointF(cx, cy + 2.2))
        p.drawLine(QPointF(cx + 4.0, cy - 1.8), QPointF(cx, cy + 2.2))
        p.end()

    def _open_menu(self) -> None:
        if not self._items:
            return
        menu = QMenu(self)
        menu.setWindowFlags(menu.windowFlags() | Qt.WindowType.FramelessWindowHint | Qt.WindowType.NoDropShadowWindowHint)
        menu.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        menu.setMinimumWidth(max(self.width(), 140))
        menu.setStyleSheet(
            "QMenu { background-color: #162235; border: 1px solid #26364d; border-radius: 10px; padding: 5px; color: #f8fafc; }"
            "QMenu::item { background: transparent; padding: 7px 14px; border-radius: 6px; font-size: 12.5px; margin: 1px 0; }"
            "QMenu::item:selected { background-color: rgba(59,130,246,0.22); color: #FFFFFF; }"
        )
        acts = {}
        for i, (txt, _data) in enumerate(self._items):
            a = QAction(txt, menu)
            if i == self._idx:
                f = a.font()
                f.setBold(True)
                a.setFont(f)
            menu.addAction(a)
            acts[a] = i
        chosen = menu.exec(self.mapToGlobal(QPoint(0, self.height() + 4)))
        if chosen in acts:
            self.setCurrentIndex(acts[chosen])

    def addItem(self, text: str, data: object = None) -> None:
        self._items.append((str(text), data))
        if self._idx == -1:
            self._idx = 0
            self.setText(str(text))

    def addItems(self, texts: List[str]) -> None:
        for t in texts:
            self.addItem(t, None)

    def clear(self) -> None:
        self._items.clear()
        self._idx = -1
        self.setText("")

    def count(self) -> int:
        return len(self._items)

    def currentIndex(self) -> int:
        return self._idx

    def currentText(self) -> str:
        return self._items[self._idx][0] if 0 <= self._idx < len(self._items) else ""

    def currentData(self) -> object:
        return self._items[self._idx][1] if 0 <= self._idx < len(self._items) else None

    def itemData(self, idx: int) -> object:
        return self._items[idx][1] if 0 <= idx < len(self._items) else None

    def findData(self, val: object) -> int:
        for i, (_t, d) in enumerate(self._items):
            if d == val:
                return i
        return -1

    def blockSignals(self, b: bool) -> bool:
        prev = self._block_sig
        self._block_sig = bool(b)
        return prev

    def setCurrentIndex(self, idx: int) -> None:
        if not (0 <= idx < len(self._items)):
            return
        changed = idx != self._idx
        self._idx = idx
        self.setText(self._items[idx][0])
        if changed and not self._block_sig:
            self.currentIndexChanged.emit(idx)

    def wheelEvent(self, event) -> None:
        event.ignore()


class NoWheelSpinBox(QSpinBox):
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFocusPolicy(Qt.FocusPolicy.StrongFocus)

    def wheelEvent(self, event) -> None:
        if self.hasFocus():
            super().wheelEvent(event)
        else:
            event.ignore()


class ToggleSwitch(QCheckBox):
    """Современный переключатель (pill toggle) с рабочей областью клика по всей кнопке."""
    def __init__(self, label_text: str = "", parent=None):
        super().__init__(label_text, parent)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setFixedSize(46, 26)
        self.toggled.connect(lambda _c: self.update())

    def hitButton(self, pos) -> bool:
        return self.rect().contains(pos)

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        checked = self.isChecked()
        pill_rect = QRectF(1, (self.height() - 22) / 2.0, 44, 22)
        if checked:
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor("#3B82F6"))
        else:
            p.setPen(QPen(QColor("#475569"), 1.0))
            p.setBrush(QColor("#1F2937"))
        p.drawRoundedRect(pill_rect, 11, 11)
        knob_x = pill_rect.right() - 19 if checked else pill_rect.left() + 3
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#FFFFFF"))
        p.drawEllipse(QRectF(knob_x, pill_rect.top() + 3, 16, 16))
        p.end()


class _DoubleClickCard(QFrame):
    doubleClicked = pyqtSignal()

    def mouseDoubleClickEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            self.doubleClicked.emit()
        super().mouseDoubleClickEvent(event)


def make_blurred_bg_pixmap(pm: Optional[QPixmap], w: int, h: int) -> Optional[QPixmap]:
    """Fast cross-platform blurred cover backdrop for Artist page album cards."""
    if pm is None or pm.isNull() or w <= 0 or h <= 0:
        return None
    tiny = pm.scaled(22, 22, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
    stretched = tiny.scaled(w, h, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
    cx = max(0, (stretched.width() - w) // 2)
    cy = max(0, (stretched.height() - h) // 2)
    out = stretched.copy(cx, cy, w, h)
    p = QPainter(out)
    p.fillRect(out.rect(), QColor(11, 14, 20, 178))
    p.end()
    return out


_LYRICS_LANG_OPTIONS: List[Tuple[str, str]] = [
    ("ru", "Русский"),
    ("en", "English"),
    ("uk", "Українська"),
    ("de", "Deutsch"),
    ("es", "Español"),
    ("fr", "Français"),
    ("it", "Italiano"),
    ("pl", "Polski"),
    ("ja", "日本語"),
    ("ko", "한국어"),
    ("zh-CN", "中文"),
    ("tr", "Türkçe"),
    ("pt", "Português"),
    ("nl", "Nederlands"),
    ("ar", "العربية"),
]

_LRC_TS_RE = re.compile(r"\[(\d{1,2}):(\d{2})(?:[.:](\d{1,3}))?\]")


def _parse_lrc_lines(raw_text: str) -> Tuple[List[Tuple[float, str]], bool]:
    """Парсит LRC-текст в список (секунды, строка). Если таймингов нет — возвращает (строки, False)."""
    if not raw_text or not raw_text.strip():
        return [], False
    timed: List[Tuple[float, str]] = []
    plain: List[str] = []
    for raw_ln in raw_text.splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        matches = list(_LRC_TS_RE.finditer(ln))
        if matches:
            text_part = _LRC_TS_RE.sub("", ln).strip()
            if not text_part:
                continue
            for m in matches:
                mm = int(m.group(1))
                ss = int(m.group(2))
                frac_s = m.group(3) or "0"
                frac = int(frac_s) / (10.0 ** len(frac_s)) if frac_s else 0.0
                timed.append((mm * 60.0 + ss + frac, text_part))
        else:
            # Пропускаем мета-теги LRC вида [ar:...], [ti:...], [al:...]
            if re.match(r"^\[[a-zA-Z]{2,}:[^\]]*\]$", ln):
                continue
            plain.append(ln)
    if timed:
        timed.sort(key=lambda x: x[0])
        return timed, True
    return [(0.0, s) for s in plain], False


def _read_local_or_embedded_lyrics(audio_path: str) -> Tuple[str, bool]:
    """Читает текст трека из соседнего .lrc файла или встроенных тегов (USLT / SYLT / lyrics / ©lyr)."""
    if not audio_path:
        return "", False
    try:
        lrc_path = Path(audio_path).with_suffix(".lrc")
        if lrc_path.is_file():
            txt = lrc_path.read_text(encoding="utf-8", errors="replace").strip()
            if txt:
                _lines, has_ts = _parse_lrc_lines(txt)
                return txt, has_ts
    except Exception:
        pass
    if mutagen is not None and os.path.isfile(audio_path):
        try:
            af = mutagen.File(audio_path)
            if af is not None and getattr(af, "tags", None) is not None:
                tags = af.tags
                # ID3 (MP3): USLT
                if hasattr(tags, "getall"):
                    for fr in tags.getall("USLT"):
                        val = str(getattr(fr, "text", "") or "").strip()
                        if val:
                            _lines, has_ts = _parse_lrc_lines(val)
                            return val, has_ts
                # MP4 / M4A: \xa9lyr
                if "\xa9lyr" in tags:
                    raw_v = tags["\xa9lyr"]
                    val = str(raw_v[0] if isinstance(raw_v, list) and raw_v else raw_v).strip()
                    if val:
                        _lines, has_ts = _parse_lrc_lines(val)
                        return val, has_ts
                # FLAC / OGG / Opus
                for key in ("lyrics", "LYRICS", "unsyncedlyrics", "UNSYNCEDLYRICS"):
                    if key in tags:
                        raw_v = tags[key]
                        val = str(raw_v[0] if isinstance(raw_v, list) and raw_v else raw_v).strip()
                        if val:
                            _lines, has_ts = _parse_lrc_lines(val)
                            return val, has_ts
        except Exception:
            pass
    return "", False


def _clean_lyrics_query(artist: str, title: str) -> Tuple[str, str]:
    """Очищает имя исполнителя и название трека от суффиксов (Remastered, Deluxe, feat., номеров треков)."""
    a = (artist or "").strip()
    t = (title or "").strip()
    if a.lower().startswith("неизвестный"):
        a = ""
    # Убираем feat. / ft. / featuring из исполнителя
    a = re.sub(r"\s*(?:\(|\[)?\b(?:feat\.?|ft\.?|featuring)\b[^)\]]*(?:\)|\])?", "", a, flags=re.I).strip()
    a = re.sub(r"\s+", " ", a).strip(" -–—_,")

    # Убираем ведущие номера треков ("01 - ", "01. ", "1-02 ")
    t = re.sub(r"^\s*\d{1,2}(?:[-.]\d{1,2})?\s*[-._)]\s*", "", t).strip()
    # Убираем скобочные издания (Remastered, Deluxe, Bonus, Live, Version, Mono, Stereo, Mix, Edit, etc.)
    t = re.sub(
        r"\s*[\(\[][^)\]]*\b(?:remaster(?:ed)?|deluxe|bonus|expanded|special|anniversary|edition|live|mono|stereo|"
        r"radio\s*edit|single\s*version|album\s*version|acoustic|instrumental|demo|re-?recorded|feat\.?|ft\.?|"
        r"featuring|explicit|clean|original\s*mix|extended|hd|flac|mp3|\d{4})\b[^)\]]*[\)\]]",
        "",
        t,
        flags=re.I,
    )
    # Убираем хвосты после " - Remastered 2011" / " - Live at ..."
    t = re.sub(
        r"\s*[-–—]\s*(?:\d{4}\s+)?(?:remaster(?:ed)?|deluxe|bonus|live|acoustic|instrumental|demo|radio\s*edit|single\s*version).*$",
        "",
        t,
        flags=re.I,
    )
    # Убираем хвост feat. / ft. без скобок
    t = re.sub(r"\s*\b(?:feat\.?|ft\.?|featuring)\b.*$", "", t, flags=re.I)
    t = re.sub(r"\s+", " ", t).strip(" -–—_")
    return a, t


def _fetch_lyrics_online(artist: str, title: str, album: str = "", duration_sec: float = 0.0) -> Tuple[str, bool]:
    """Ищет синхронизированный текст трека через LRCLIB API со строгим приоритетом совпадения длительности (<= 3 сек)."""
    raw_a = (artist or "").strip()
    raw_t = (title or "").strip()
    clean_a, clean_t = _clean_lyrics_query(raw_a, raw_t)
    primary_a = re.split(r"\s*(?:,|&|;|/|×|\band\b|\bwith\b)\s*", clean_a, maxsplit=1)[0].strip() if clean_a else ""
    t_query = clean_t or raw_t
    if not t_query:
        return "", False
    clean_alb = re.sub(r"\s*[\(\[][^)\]]*(?:remaster|deluxe|bonus|edition|disc\s*\d+|cd\s*\d+)[^)\]]*[\)\]]", "", (album or "").strip(), flags=re.I).strip()
    if clean_alb.lower().startswith("без альбома"):
        clean_alb = ""

    target_dur = float(duration_sec or 0.0)
    has_dur = target_dur > 5.0
    headers = {"User-Agent": "DopamineSpekPlayer/1.2 (https://lrclib.net)"}

    def _dur_diff(item: dict) -> float:
        if not has_dur:
            return 0.0
        try:
            d = float(item.get("duration") or 0.0)
            if d > 5.0:
                return abs(d - target_dur)
        except Exception:
            pass
        # Неизвестная длительность получает большой штраф, чтобы не побеждать точное совпадение
        return 9999.0

    def _rank_candidate(item: dict) -> Tuple[int, float]:
        s_lyr = str(item.get("syncedLyrics") or "").strip()
        p_lyr = str(item.get("plainLyrics") or "").strip()
        diff = _dur_diff(item)
        if s_lyr:
            if not has_dur or diff <= 3.0:
                return (0, diff)
            if diff <= 8.0:
                return (1, diff)
            return (2, diff)
        if p_lyr:
            if not has_dur or diff <= 3.0:
                return (3, diff)
            return (4, diff)
        return (9, 9999.0)

    candidates: List[dict] = []

    def _add_candidate(obj: dict) -> bool:
        if not isinstance(obj, dict):
            return False
        s_lyr = str(obj.get("syncedLyrics") or "").strip()
        p_lyr = str(obj.get("plainLyrics") or "").strip()
        if not s_lyr and not p_lyr:
            return False
        candidates.append(obj)
        # Немедленно возвращаем только идеальное совпадение: syncedLyrics + abs(lrc_dur - track_dur) <= 3 сек
        if s_lyr and (not has_dur or _dur_diff(obj) <= 3.0):
            return True
        return False

    # 1. Точный запрос /api/get (сначала с альбомом+длительностью, потом только с длительностью, потом без неё)
    get_variants: List[Dict[str, str]] = []
    for a_cand in dict.fromkeys([clean_a, primary_a, raw_a]):
        if a_cand and not a_cand.lower().startswith("неизвестный"):
            if has_dur:
                p1: Dict[str, str] = {"track_name": t_query, "artist_name": a_cand, "duration": str(int(round(target_dur)))}
                if clean_alb:
                    p1["album_name"] = clean_alb
                get_variants.append(p1)
                if clean_alb:
                    get_variants.append({"track_name": t_query, "artist_name": a_cand, "duration": str(int(round(target_dur)))})
            get_variants.append({"track_name": t_query, "artist_name": a_cand})

    for params in get_variants[:4]:
        try:
            url = "https://lrclib.net/api/get?" + urllib.parse.urlencode(params)
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=8) as resp:
                obj = json.loads(resp.read().decode("utf-8", errors="replace"))
            if isinstance(obj, dict) and _add_candidate(obj):
                return str(obj["syncedLyrics"]).strip(), True
        except Exception:
            continue

    # 2. Поиск /api/search: собираем все подходящие варианты и выбираем лучший по совпадению длительности
    search_queries: List[str] = []
    if clean_a and clean_t:
        search_queries.append(f"{clean_a} {clean_t}")
    if primary_a and primary_a != clean_a and clean_t:
        search_queries.append(f"{primary_a} {clean_t}")
    if raw_a and raw_t and f"{raw_a} {raw_t}" not in search_queries:
        search_queries.append(f"{raw_a} {raw_t}")
    if clean_t:
        search_queries.append(clean_t)

    for q in search_queries[:3]:
        try:
            url = "https://lrclib.net/api/search?" + urllib.parse.urlencode({"q": q})
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=8) as resp:
                items = json.loads(resp.read().decode("utf-8", errors="replace"))
            if isinstance(items, list):
                for item in items:
                    if isinstance(item, dict):
                        _add_candidate(item)
                # Если уже нашли syncedLyrics с точным совпадением длительности (<= 3 сек) — дальше не ищем
                if candidates:
                    best_so_far = min(candidates, key=_rank_candidate)
                    if _rank_candidate(best_so_far)[0] == 0:
                        return str(best_so_far["syncedLyrics"]).strip(), True
        except Exception:
            continue

    if not candidates:
        return "", False
    best = min(candidates, key=_rank_candidate)
    s_best = str(best.get("syncedLyrics") or "").strip()
    if s_best:
        return s_best, True
    return str(best.get("plainLyrics") or "").strip(), False


def _translate_chunk_gtx(ch: List[str], target_lang: str) -> List[str]:
    """Переводит пакет строк через бесплатный Google Translate GTX (без ключей)."""
    sep = "\n"
    joined = sep.join(ch)
    url = (
        "https://translate.googleapis.com/translate_a/single?"
        + urllib.parse.urlencode({"client": "gtx", "sl": "auto", "tl": target_lang, "dt": "t", "q": joined})
    )
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"})
    with urllib.request.urlopen(req, timeout=10) as resp:
        data = json.loads(resp.read().decode("utf-8", errors="replace"))
    translated_blob = "".join(
        str(part[0]) for part in (data[0] or []) if isinstance(part, list) and part and part[0] is not None
    )
    parts = [p.strip() for p in translated_blob.split("\n")]
    if len(parts) == len(ch):
        return parts
    # Если GTX склеил/разбил переносы — пробуем с нумерованными маркерами ⟦i⟧
    tagged = "\n".join(f"[[{i}]] {s}" for i, s in enumerate(ch))
    url2 = (
        "https://translate.googleapis.com/translate_a/single?"
        + urllib.parse.urlencode({"client": "gtx", "sl": "auto", "tl": target_lang, "dt": "t", "q": tagged})
    )
    req2 = urllib.request.Request(url2, headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"})
    with urllib.request.urlopen(req2, timeout=10) as resp2:
        data2 = json.loads(resp2.read().decode("utf-8", errors="replace"))
    blob2 = "".join(
        str(part[0]) for part in (data2[0] or []) if isinstance(part, list) and part and part[0] is not None
    )
    mapped: Dict[int, str] = {}
    for m in re.finditer(r"\[\[\s*(\d+)\s*\]\]\s*(.*?)(?=\[\[\s*\d+\s*\]\]|$)", blob2, flags=re.S):
        mapped[int(m.group(1))] = m.group(2).strip()
    if mapped:
        return [mapped.get(i, "") for i in range(len(ch))]
    padded = parts[: len(ch)]
    while len(padded) < len(ch):
        padded.append("")
    return padded


def _translate_chunk_mymemory(ch: List[str], target_lang: str) -> List[str]:
    """Резервный перевод через бесплатный API MyMemory (если GTX временно недоступен)."""
    out: List[str] = []
    # Определяем исходный язык эвристически (кириллица -> ru, иначе en)
    sample = " ".join(ch[:5])
    src_lang = "ru" if re.search(r"[а-яА-ЯёЁ]", sample) else "en"
    if src_lang == target_lang:
        return list(ch)
    for ln in ch:
        s = (ln or "").strip()
        if not s:
            out.append("")
            continue
        try:
            url = (
                "https://api.mymemory.translated.net/get?"
                + urllib.parse.urlencode({"q": s[:450], "langpair": f"{src_lang}|{target_lang}"})
            )
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=8) as resp:
                obj = json.loads(resp.read().decode("utf-8", errors="replace"))
            txt = str(((obj or {}).get("responseData") or {}).get("translatedText") or "").strip()
            out.append(txt)
        except Exception:
            out.append("")
    return out


def _translate_lines_online(lines: List[str], target_lang: str) -> List[str]:
    """Переводит строки текста на выбранный язык (Google Translate GTX с фолбэком на MyMemory)."""
    if not lines or not target_lang:
        return []
    out: List[str] = []
    chunk: List[str] = []
    chunk_len = 0
    chunks: List[List[str]] = []
    for ln in lines:
        s = (ln or "").strip() or " "
        if chunk and (chunk_len + len(s) + 1 > 1100 or len(chunk) >= 24):
            chunks.append(chunk)
            chunk = []
            chunk_len = 0
        chunk.append(s)
        chunk_len += len(s) + 1
    if chunk:
        chunks.append(chunk)

    for ch in chunks:
        tr_ch: List[str] = []
        try:
            tr_ch = _translate_chunk_gtx(ch, target_lang)
        except Exception:
            tr_ch = []
        if not tr_ch or not any(x.strip() for x in tr_ch):
            try:
                tr_ch = _translate_chunk_mymemory(ch, target_lang)
            except Exception:
                tr_ch = [""] * len(ch)
        out.extend(tr_ch)
    return out


class _LyricsSignals(QObject):
    lyricsReady = pyqtSignal(str, str, bool)       # (track_path, raw_text, is_synced)
    translationReady = pyqtSignal(str, str, list)  # (track_path, lang_code, translated_lines)


class _LyricLineWidget(QWidget):
    """Плавная строка текста с прямой отрисовкой через QPainter (60 FPS без скачков и QSS-лагов)."""
    seekClicked = pyqtSignal(float)

    def __init__(
        self,
        ts_sec: float,
        orig_text: str,
        trans_text: str = "",
        compact: bool = False,
        centered: bool = False,
        parent: Optional[QWidget] = None,
    ) -> None:
        super().__init__(parent)
        self.ts_sec = float(ts_sec)
        self._orig_text = orig_text or ""
        self._trans_text = trans_text or ""
        self._compact = bool(compact)
        self._centered = bool(centered)
        self._anim_t = 0.0        # 0.0 (неактивная) -> 1.0 (активная)
        self._target_t = 0.0
        self._dist = 2
        self._hovered = False
        self._base_orig_px = 18.0 if self._compact else 23.0
        self._act_orig_px = 24.0 if self._compact else 33.0
        self._base_trans_px = 12.5 if self._compact else 15.5
        self._act_trans_px = 15.0 if self._compact else 19.0
        self._last_layout_w = -1
        self._cached_h = 44
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setAttribute(Qt.WidgetAttribute.WA_Hover, True)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
        self.setFixedHeight(self._measure_height(560))

    def set_content(self, orig_text: str, trans_text: str = "") -> None:
        self._orig_text = orig_text or ""
        self._trans_text = trans_text or ""
        self._last_layout_w = -1
        self._update_height()
        self.update()

    def set_state_target(self, target_t: float, dist: int, instant: bool = False) -> None:
        self._target_t = max(0.0, min(1.0, float(target_t)))
        self._dist = int(dist)
        if instant:
            self._anim_t = self._target_t
        self.update()

    def step_anim(self) -> bool:
        diff = self._target_t - self._anim_t
        if abs(diff) < 0.008:
            if self._anim_t != self._target_t:
                self._anim_t = self._target_t
                self.update()
                return True
            return False
        self._anim_t += diff * 0.22
        self.update()
        return True

    def _measure_height(self, width: int) -> int:
        avail = max(120, width - 20)
        f_orig = QFont("Segoe UI")
        f_orig.setPixelSize(int(round(self._act_orig_px)))
        f_orig.setWeight(QFont.Weight.ExtraBold)
        fm_o = QFontMetrics(f_orig)
        flags = Qt.TextFlag.TextWordWrap | (Qt.AlignmentFlag.AlignHCenter if self._centered else Qt.AlignmentFlag.AlignLeft)
        r_o = fm_o.boundingRect(QRect(0, 0, avail, 800), flags, self._orig_text or " ")
        h = r_o.height() + 14
        if self._trans_text:
            f_tr = QFont("Segoe UI")
            f_tr.setPixelSize(int(round(self._act_trans_px)))
            f_tr.setWeight(QFont.Weight.DemiBold)
            fm_t = QFontMetrics(f_tr)
            r_t = fm_t.boundingRect(QRect(0, 0, avail, 600), flags, self._trans_text)
            h += r_t.height() + 6
        return max(38, h)

    def _update_height(self) -> None:
        w = max(180, self.width() or 560)
        if w == self._last_layout_w:
            return
        self._last_layout_w = w
        nh = self._measure_height(w)
        if nh != self._cached_h:
            self._cached_h = nh
            self.setFixedHeight(nh)

    def resizeEvent(self, event) -> None:
        super().resizeEvent(event)
        self._update_height()

    def enterEvent(self, event) -> None:
        self._hovered = True
        self.update()
        super().enterEvent(event)

    def leaveEvent(self, event) -> None:
        self._hovered = False
        self.update()
        super().leaveEvent(event)

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            self.seekClicked.emit(self.ts_sec)
        super().mousePressEvent(event)

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.TextAntialiasing)
        w, h = self.width(), self.height()
        t = self._anim_t
        base_alpha = max(0.24, 0.56 - self._dist * 0.08)
        if self._hovered:
            base_alpha = min(0.95, base_alpha + 0.25)
        alpha = base_alpha + (1.0 - base_alpha) * t

        scale = (self._base_orig_px + (self._act_orig_px - self._base_orig_px) * t) / max(1.0, self._act_orig_px)
        align_h = Qt.AlignmentFlag.AlignHCenter if self._centered else Qt.AlignmentFlag.AlignLeft
        flags = Qt.TextFlag.TextWordWrap | align_h | Qt.AlignmentFlag.AlignVCenter

        p.save()
        if self._centered:
            p.translate(w / 2.0, h / 2.0)
            p.scale(scale, scale)
            p.translate(-w / 2.0, -h / 2.0)
        else:
            p.translate(6.0, h / 2.0)
            p.scale(scale, scale)
            p.translate(-6.0, -h / 2.0)

        draw_w = max(120, w - 20)
        f_orig = QFont("Segoe UI")
        f_orig.setPixelSize(int(round(self._act_orig_px)))
        f_orig.setWeight(QFont.Weight.ExtraBold if t > 0.45 else QFont.Weight.Bold)
        p.setFont(f_orig)
        col_o = QColor(255, 255, 255, int(max(30, min(255, round(alpha * 255)))))
        p.setPen(col_o)

        if self._trans_text:
            fm_o = QFontMetrics(f_orig)
            r_o = fm_o.boundingRect(QRect(0, 0, draw_w, 800), Qt.TextFlag.TextWordWrap | align_h, self._orig_text)
            f_tr = QFont("Segoe UI")
            f_tr.setPixelSize(int(round(self._act_trans_px)))
            f_tr.setWeight(QFont.Weight.DemiBold if t > 0.45 else QFont.Weight.Medium)
            fm_t = QFontMetrics(f_tr)
            r_t = fm_t.boundingRect(QRect(0, 0, draw_w, 600), Qt.TextFlag.TextWordWrap | align_h, self._trans_text)
            tot_h = r_o.height() + 5 + r_t.height()
            y0 = max(2, (h - tot_h) // 2)
            p.drawText(QRect(10, y0, draw_w, r_o.height() + 2), Qt.TextFlag.TextWordWrap | align_h | Qt.AlignmentFlag.AlignTop, self._orig_text)
            p.setFont(f_tr)
            tr_alpha = max(0.18, alpha * (0.86 if t > 0.4 else 0.72))
            p.setPen(QColor(226, 232, 240, int(max(24, min(240, round(tr_alpha * 255))))))
            p.drawText(QRect(10, y0 + r_o.height() + 5, draw_w, r_t.height() + 2), Qt.TextFlag.TextWordWrap | align_h | Qt.AlignmentFlag.AlignTop, self._trans_text)
        else:
            p.drawText(QRect(10, 0, draw_w, h), flags, self._orig_text)
        p.restore()
        p.end()


class LyricsOverlayWidget(QFrame):
    """Режим синхронизированного текста (в основном окне — по центру без дублирования плеера; в мини-плеере — 2 колонки)."""

    def __init__(
        self,
        host: "DopamineSpekWindow",
        compact: bool = False,
        on_close=None,
        parent: Optional[QWidget] = None,
    ) -> None:
        super().__init__(parent)
        self.host = host
        self._compact = bool(compact)
        self._on_close = on_close
        self._bg_cover_path = ""
        self._bg_pixmap: Optional[QPixmap] = None
        self._cover_pm: Optional[QPixmap] = None
        self._dom_c1 = QColor(42, 68, 120)
        self._dom_c2 = QColor(18, 28, 48)
        self._line_widgets: List[_LyricLineWidget] = []
        self._parsed_lines: List[Tuple[float, str]] = []
        self._is_synced = False
        self._active_idx = -1
        self._last_render_sig = None
        self._scroll_cur_y = 0.0
        self._scroll_target_y = 0.0
        self._scroll_animating = False
        self._last_track_path = ""
        self._last_synced_pos_ms = -1
        self._last_synced_dur_ms = -1
        self._pending_scroll_idx = -1
        self._radius = 14.0 if self._compact else 0.0

        # 60 FPS таймер синхронизации (работает только пока панель видима)
        self._fps_timer = QTimer(self)
        self._fps_timer.setInterval(16)
        self._fps_timer.timeout.connect(self._on_60fps_tick)

        self.setObjectName("LyricsOverlayRoot")
        self.setStyleSheet("#LyricsOverlayRoot { background: transparent; border: none; }")

        outer = QHBoxLayout(self)
        outer.setContentsMargins(
            24 if self._compact else 36,
            18 if self._compact else 18,
            24 if self._compact else 36,
            18 if self._compact else 18,
        )
        outer.setSpacing(28 if self._compact else 0)

        # ---- Левая колонка: ТОЛЬКО в мини-плеере (в основном окне управление уже в нижней панели!) ----
        self.left_col = QWidget(self)
        self.left_col.setStyleSheet("background: transparent; border: none;")
        cov_sz = 232 if self._compact else 280
        self.left_col.setFixedWidth(cov_sz + 32)
        ll = QVBoxLayout(self.left_col)
        ll.setContentsMargins(12, 0, 12, 0)
        ll.setSpacing(12)
        ll.addStretch(1)

        self.cov_lbl = QLabel(self.left_col)
        self.cov_lbl.setFixedSize(cov_sz, cov_sz)
        self.cov_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.cov_lbl.setStyleSheet("background: rgba(15,23,42,0.55); border-radius: 16px; border: none;")
        ll.addWidget(self.cov_lbl, 0, Qt.AlignmentFlag.AlignHCenter)

        ll.addSpacing(4)
        self.title_lbl = QLabel("Выберите трек", self.left_col)
        self.title_lbl.setWordWrap(False)
        self.title_lbl.setStyleSheet(
            f"color: #FFFFFF; font-size: {'17px' if self._compact else '20px'}; font-weight: 700; background: transparent; border: none;"
        )
        self.sub_lbl = QLabel("", self.left_col)
        self.sub_lbl.setWordWrap(False)
        self.sub_lbl.setStyleSheet(
            f"color: rgba(255,255,255,0.68); font-size: {'12.5px' if self._compact else '13.5px'}; font-weight: 500; background: transparent; border: none;"
        )
        ll.addWidget(self.title_lbl)
        ll.addWidget(self.sub_lbl)

        self.seek_bar = _AppleMiniProgressBar()
        self.seek_bar.seekRequested.connect(self._on_seek)
        ll.addWidget(self.seek_bar)

        t_row = QHBoxLayout()
        t_row.setContentsMargins(0, 0, 0, 0)
        self.elapsed_lbl = QLabel("0:00", self.left_col)
        self.elapsed_lbl.setStyleSheet("color: rgba(255,255,255,0.60); font-family: Consolas, monospace; font-size: 11px; background: transparent; border: none;")
        self.total_lbl = QLabel("0:00", self.left_col)
        self.total_lbl.setStyleSheet("color: rgba(255,255,255,0.60); font-family: Consolas, monospace; font-size: 11px; background: transparent; border: none;")
        t_row.addWidget(self.elapsed_lbl)
        t_row.addStretch(1)
        t_row.addWidget(self.total_lbl)
        ll.addLayout(t_row)

        ctrl_row = QHBoxLayout()
        ctrl_row.setSpacing(18)
        ctrl_row.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.prev_btn = TransportIconButton("prev", 32, parent=self.left_col)
        self.play_btn = TransportIconButton("play", 44, parent=self.left_col)
        self.next_btn = TransportIconButton("next", 32, parent=self.left_col)
        self.prev_btn.clicked.connect(host._prev_track)
        self.play_btn.clicked.connect(host._toggle_play)
        self.next_btn.clicked.connect(lambda: host._next_track(False))
        ctrl_row.addWidget(self.prev_btn)
        ctrl_row.addWidget(self.play_btn)
        ctrl_row.addWidget(self.next_btn)
        ll.addLayout(ctrl_row)
        ll.addStretch(1)
        outer.addWidget(self.left_col, 0)
        if not self._compact:
            self.left_col.hide()

        # ---- Колонка текста: панель режимов, ручной сдвиг -0.5с/+0.5с, синхронизированные строки ----
        right_col = QWidget(self)
        right_col.setStyleSheet("background: transparent; border: none;")
        rl = QVBoxLayout(right_col)
        rl.setContentsMargins(0, 0, 0, 0)
        rl.setSpacing(10)

        # Единая полупрозрачная капсула управления текстом (Apple Music / Spotify style)
        capsule = QFrame(right_col)
        capsule.setObjectName("LyricsCapsuleBar")
        capsule.setStyleSheet(
            "#LyricsCapsuleBar { background: rgba(15,23,42,0.58); border: 1px solid rgba(255,255,255,0.14); "
            "border-radius: 21px; }"
        )
        capsule.setFixedHeight(42)
        top_bar = QHBoxLayout(capsule)
        top_bar.setContentsMargins(8, 5, 8, 5)
        top_bar.setSpacing(6)

        self.mode_btns: Dict[str, QPushButton] = {}
        for m_key, m_lbl in [("original", "Оригинал"), ("dual", "Два языка")]:
            b = QPushButton(m_lbl, capsule)
            b.setCursor(Qt.CursorShape.PointingHandCursor)
            b.setFixedHeight(30)
            b.setMinimumWidth(92 if m_key == "original" else 102)
            b.clicked.connect(lambda _=False, mk=m_key: self._on_mode_clicked(mk))
            self.mode_btns[m_key] = b
            top_bar.addWidget(b, 0)

        self.lang_combo = DarkDropdown()
        for code, lbl in _LYRICS_LANG_OPTIONS:
            self.lang_combo.addItem(lbl, code)
        self.lang_combo.setMinimumWidth(148)
        self.lang_combo.setFixedHeight(30)
        self.lang_combo.setToolTip("Язык перевода текста песни")
        self.lang_combo.currentIndexChanged.connect(self._on_lang_changed)
        top_bar.addWidget(self.lang_combo, 0)

        self.fetch_btn = QPushButton("Найти", capsule)
        self.fetch_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.fetch_btn.setFixedHeight(30)
        self.fetch_btn.setMinimumWidth(74)
        self.fetch_btn.setToolTip("Найти синхронизированный текст трека (LRCLIB)")
        self.fetch_btn.setStyleSheet(
            "QPushButton { background: rgba(59,130,246,0.22); color: #DBEAFE; border: 1px solid rgba(96,165,250,0.34); "
            "border-radius: 15px; padding: 0 14px; font-size: 12px; font-weight: 600; }"
            "QPushButton:hover { background: rgba(59,130,246,0.38); color: #FFFFFF; }"
        )
        self.fetch_btn.clicked.connect(lambda: self.host._ensure_lyrics_loaded_for_current(force_online=True))
        top_bar.addWidget(self.fetch_btn, 0)

        # Компактный блок смещения тайминга (-0.5с / 0.0с / +0.5с)
        _off_css = (
            "QPushButton { background: rgba(255,255,255,0.08); color: #E2E8F0; "
            "border: 1px solid rgba(255,255,255,0.12); border-radius: 14px; padding: 0 8px; "
            "font-family: Consolas, monospace; font-size: 11px; font-weight: 600; }"
            "QPushButton:hover { background: rgba(255,255,255,0.20); color: #FFFFFF; }"
        )
        self.off_minus_btn = QPushButton("-0.5с", capsule)
        self.off_minus_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.off_minus_btn.setFixedHeight(28)
        self.off_minus_btn.setToolTip("Сдвинуть текст раньше на 0.5 сек")
        self.off_minus_btn.setStyleSheet(_off_css)
        self.off_minus_btn.clicked.connect(lambda: self._adjust_offset(-0.5))
        top_bar.addWidget(self.off_minus_btn, 0)

        self.off_val_btn = QPushButton("0.0с", capsule)
        self.off_val_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.off_val_btn.setFixedHeight(28)
        self.off_val_btn.setMinimumWidth(48)
        self.off_val_btn.setToolTip("Текущее смещение тайминга (нажмите для сброса в 0.0с)")
        self.off_val_btn.clicked.connect(lambda: self._set_offset(0.0))
        top_bar.addWidget(self.off_val_btn, 0)

        self.off_plus_btn = QPushButton("+0.5с", capsule)
        self.off_plus_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.off_plus_btn.setFixedHeight(28)
        self.off_plus_btn.setToolTip("Сдвинуть текст позже на 0.5 сек")
        self.off_plus_btn.setStyleSheet(_off_css)
        self.off_plus_btn.clicked.connect(lambda: self._adjust_offset(0.5))
        top_bar.addWidget(self.off_plus_btn, 0)

        self.edit_btn = QPushButton("Правка", capsule)
        self.edit_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.edit_btn.setFixedHeight(28)
        self.edit_btn.setStyleSheet(_off_css)
        self.edit_btn.clicked.connect(self._edit_offline)
        self.edit_btn.hide()

        close_btn = QPushButton("×", capsule)
        close_btn.setFixedSize(30, 30)
        close_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        close_btn.setToolTip("Закрыть режим текста")
        close_btn.setStyleSheet(
            "QPushButton { background: rgba(255,255,255,0.12); color: #F8FAFC; border: none; "
            "border-radius: 15px; font-size: 16px; font-weight: 700; }"
            "QPushButton:hover { background: rgba(239,68,68,0.82); color: #FFFFFF; }"
        )
        close_btn.clicked.connect(lambda: callable(self._on_close) and self._on_close())
        top_bar.addWidget(close_btn, 0)

        cap_row = QHBoxLayout()
        cap_row.setContentsMargins(0, 0, 0, 0)
        cap_row.addStretch(1)
        cap_row.addWidget(capsule, 0)
        cap_row.addStretch(1)
        rl.addLayout(cap_row)

        self.status_lbl = QLabel("", right_col)
        self.status_lbl.setAlignment(Qt.AlignmentFlag.AlignHCenter if not self._compact else Qt.AlignmentFlag.AlignLeft)
        self.status_lbl.setStyleSheet("color: rgba(255,255,255,0.72); font-size: 12px; background: transparent; border: none;")
        self.status_lbl.hide()
        rl.addWidget(self.status_lbl)

        self.scroll = QScrollArea(right_col)
        self.scroll.setWidgetResizable(True)
        self.scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.scroll.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        self.scroll.setStyleSheet(
            "QScrollArea { border: none; background: transparent; }"
            "QScrollBar:vertical { width: 5px; background: transparent; margin: 0; }"
            "QScrollBar::handle:vertical { background: rgba(255,255,255,0.22); border-radius: 2px; min-height: 24px; }"
            "QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical { height: 0; }"
        )
        self.lines_inner = QWidget()
        self.lines_inner.setStyleSheet("background: transparent;")
        self.lines_lay = QVBoxLayout(self.lines_inner)
        if not self._compact:
            self.lines_lay.setContentsMargins(64, 140, 64, 220)
            self.lines_lay.setSpacing(14)
        else:
            self.lines_lay.setContentsMargins(4, 90, 12, 160)
            self.lines_lay.setSpacing(10)
        self.scroll.setWidget(self.lines_inner)
        rl.addWidget(self.scroll, 1)

        outer.addWidget(right_col, 1)
        self._sync_mode_buttons()
        self._sync_offset_label()

    def showEvent(self, event) -> None:
        super().showEvent(event)
        if not self._fps_timer.isActive():
            self._fps_timer.start()

    def hideEvent(self, event) -> None:
        super().hideEvent(event)
        if self._fps_timer.isActive():
            self._fps_timer.stop()

    def _current_offset(self) -> float:
        p = self.host.current_playing_path or ""
        return float(getattr(self.host, "lyrics_offset_map", {}).get(p, 0.0) or 0.0)

    def _sync_offset_label(self) -> None:
        off = self._current_offset()
        txt = f"{off:+.1f}с" if abs(off) >= 0.05 else "0.0с"
        self.off_val_btn.setText(txt)
        active = abs(off) >= 0.05
        self.off_val_btn.setStyleSheet(
            f"QPushButton {{ background: {'rgba(37,99,235,0.45)' if active else 'rgba(255,255,255,0.06)'}; "
            f"color: {'#FFFFFF' if active else 'rgba(255,255,255,0.65)'}; "
            f"border: 1px solid {'rgba(96,165,250,0.55)' if active else 'rgba(255,255,255,0.10)'}; "
            "border-radius: 7px; padding: 0 7px; font-family: Consolas, monospace; font-size: 11px; font-weight: 600; }"
            "QPushButton:hover { background: rgba(255,255,255,0.18); color: #FFFFFF; }"
        )

    def _adjust_offset(self, delta: float) -> None:
        self._set_offset(round(self._current_offset() + delta, 1))

    def _set_offset(self, val: float) -> None:
        p = self.host.current_playing_path or ""
        if not p:
            return
        v = max(-30.0, min(30.0, round(float(val), 1)))
        om = getattr(self.host, "lyrics_offset_map", None)
        if om is None:
            om = {}
            self.host.lyrics_offset_map = om
        if abs(v) < 0.05:
            om.pop(p, None)
        else:
            om[p] = v
        self.host._save_state()
        self._sync_offset_label()
        self.host._sync_other_lyrics_views(except_widget=self)
        self.update_progress(self.host.player.position(), self.host.player.duration(), force_recalc=True)

    def _sync_mode_buttons(self) -> None:
        cur_mode = getattr(self.host, "lyrics_display_mode", "original")
        if cur_mode == "translation":
            cur_mode = "dual"
        for k, b in self.mode_btns.items():
            active = (k == cur_mode)
            b.setStyleSheet(
                f"QPushButton {{ background: {'rgba(255,255,255,0.24)' if active else 'rgba(255,255,255,0.08)'}; "
                f"color: {'#FFFFFF' if active else 'rgba(255,255,255,0.72)'}; "
                f"border: 1px solid {'rgba(255,255,255,0.34)' if active else 'rgba(255,255,255,0.10)'}; "
                "border-radius: 15px; padding: 0 14px; font-size: 12px; font-weight: 600; }"
                "QPushButton:hover { background: rgba(255,255,255,0.22); color: #FFFFFF; }"
            )
        cur_lang = getattr(self.host, "lyrics_target_lang", "ru")
        idx = self.lang_combo.findData(cur_lang)
        if idx >= 0 and self.lang_combo.currentIndex() != idx:
            self.lang_combo.blockSignals(True)
            self.lang_combo.setCurrentIndex(idx)
            self.lang_combo.blockSignals(False)

    def _on_mode_clicked(self, mode_key: str) -> None:
        self.host.lyrics_display_mode = mode_key
        self.host._save_state()
        self._sync_mode_buttons()
        if mode_key in ("translation", "dual"):
            self.host._ensure_translation_for_current(user_requested=True)
        self.refresh_lyrics(force=True)
        self.host._sync_other_lyrics_views(except_widget=self)

    def _on_lang_changed(self, _idx: int) -> None:
        code = str(self.lang_combo.currentData() or "ru")
        if code == getattr(self.host, "lyrics_target_lang", "ru"):
            return
        self.host.lyrics_target_lang = code
        self.host._save_state()
        if getattr(self.host, "lyrics_display_mode", "original") in ("translation", "dual"):
            self.host._ensure_translation_for_current(user_requested=True)
        self.refresh_lyrics(force=True)
        self.host._sync_other_lyrics_views(except_widget=self)

    def _on_seek(self, val: int) -> None:
        dur = int(self.host.player.duration() or 0)
        if dur > 0:
            target_ms = int((val / 1000.0) * dur)
            self.host._seek_to(val)
            self.update_progress(target_ms, dur, force_recalc=True, instant_jump=True)

    def _on_line_seek(self, ts_sec: float) -> None:
        if self._is_synced and ts_sec >= 0.0:
            off = self._current_offset()
            target_ms = max(0, int((ts_sec - off) * 1000))
            dur = int(self.host.player.duration() or 0)
            if dur > 0:
                val = int(max(0, min(1000, target_ms * 1000 / dur)))
                self.host._seek_to(val)
                self.update_progress(target_ms, dur, force_recalc=True, instant_jump=True)

    def _edit_offline(self) -> None:
        p = self.host.current_playing_path
        if not p:
            return
        cur = self.host.lyrics_map.get(p, "")
        txt, ok = dark_get_multiline(self, "Текст трека (поддерживается формат LRC [mm:ss.xx])", "Текст:", cur)
        if ok:
            self.host.lyrics_map[p] = txt
            self.host._save_state()
            self.refresh_lyrics(force=True)
            self.host._sync_other_lyrics_views(except_widget=self)

    def _update_backdrop(self, path: str, meta: Optional["TrackMeta"]) -> None:
        if path == self._bg_cover_path and self._bg_pixmap is not None:
            return
        self._bg_cover_path = path
        if path and meta:
            peers = self.host._get_album_peers_fast(meta) if hasattr(self.host, "_get_album_peers_fast") else None
            pm = extract_cover_pixmap(path, 600 if self._compact else 256, album_peers=peers)
        elif path:
            pm = extract_cover_pixmap(path, 600 if self._compact else 256)
        else:
            pm = None
        self._cover_pm = pm if (pm and not pm.isNull()) else None
        if self._cover_pm is not None:
            if self._compact:
                self.cov_lbl.setPixmap(make_square_rounded_pixmap(self._cover_pm, self.cov_lbl.width(), 16.0))
            self._dom_c1, self._dom_c2, _ = _extract_dominant_colors(self._cover_pm)
            tiny = self._cover_pm.scaled(28, 28, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
            self._bg_pixmap = tiny
        else:
            if self._compact:
                self.cov_lbl.setPixmap(QPixmap())
            self._dom_c1, self._dom_c2 = QColor(42, 68, 120), QColor(18, 28, 48)
            self._bg_pixmap = None
        self.update()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        rect = QRectF(self.rect())
        if self._radius > 0:
            clip = QPainterPath()
            clip.addRoundedRect(rect, self._radius, self._radius)
            p.setClipPath(clip)
        if self._bg_pixmap is not None and not self._bg_pixmap.isNull():
            scaled = self._bg_pixmap.scaled(
                max(1, self.width()),
                max(1, self.height()),
                Qt.AspectRatioMode.KeepAspectRatioByExpanding,
                Qt.TransformationMode.SmoothTransformation,
            )
            sx = max(0, (scaled.width() - self.width()) // 2)
            sy = max(0, (scaled.height() - self.height()) // 2)
            p.drawPixmap(0, 0, scaled, sx, sy, self.width(), self.height())
            ov = QLinearGradient(0, 0, rect.width(), rect.height())
            c1 = QColor(self._dom_c1); c1.setAlpha(155)
            c2 = QColor(self._dom_c2); c2.setAlpha(195)
            ov.setColorAt(0.0, c1)
            ov.setColorAt(1.0, c2)
            p.fillRect(rect, ov)
            p.fillRect(rect, QColor(8, 12, 22, 126))
        else:
            grad = QLinearGradient(0, 0, rect.width(), rect.height())
            grad.setColorAt(0.0, self._dom_c1)
            grad.setColorAt(0.55, self._dom_c2)
            grad.setColorAt(1.0, QColor(11, 17, 30))
            p.fillRect(rect, grad)
        p.end()

    def set_status(self, txt: str) -> None:
        if txt:
            self.status_lbl.setText(txt)
            self.status_lbl.show()
        else:
            self.status_lbl.setText("")
            self.status_lbl.hide()

    def reset_for_new_track(self, new_path: str = "") -> None:
        """Мгновенно сбрасывает старые таймкоды и подсветку при смене трека."""
        self._last_track_path = new_path or ""
        self._last_render_sig = None
        self._parsed_lines = []
        self._is_synced = False
        self._active_idx = -1
        self._last_synced_pos_ms = -1
        self._last_synced_dur_ms = -1
        self._pending_scroll_idx = -1
        self._scroll_cur_y = 0.0
        self._scroll_target_y = 0.0
        self._scroll_animating = False
        self._clear_lines()
        try:
            self.scroll.verticalScrollBar().setValue(0)
        except Exception:
            pass
        if self._compact:
            self.seek_bar.setValue(0)
            self.elapsed_lbl.setText("0:00")
            self.total_lbl.setText("0:00")

    def sync_from_host(self) -> None:
        h = self.host
        p = h.current_playing_path or ""
        if p != self._last_track_path:
            self.reset_for_new_track(p)
        meta = h._get_track_by_path(p) if hasattr(h, "_get_track_by_path") else next((t for t in h.tracks if t.path == p), None)
        if self._compact:
            raw_t = meta.title if meta else (getattr(h, "_raw_now_title", h.now_title.text()) or "Выберите трек")
            raw_s = (f"{meta.artist} — {meta.album}" if (meta and meta.album) else meta.artist) if meta else (getattr(h, "_raw_now_artist", h.now_artist.text()) or "")
            self.title_lbl.setText(QFontMetrics(self.title_lbl.font()).elidedText(raw_t, Qt.TextElideMode.ElideRight, max(120, self.title_lbl.width())))
            self.sub_lbl.setText(QFontMetrics(self.sub_lbl.font()).elidedText(raw_s, Qt.TextElideMode.ElideRight, max(120, self.sub_lbl.width())))
            playing = h.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
            self.play_btn.set_kind("pause" if playing else "play")
        self._update_backdrop(p, meta)
        self._sync_mode_buttons()
        self._sync_offset_label()
        self.refresh_lyrics(force=False)
        cur_pos = int(h.player.position() or 0)
        cur_dur = int(h.player.duration() or 0)
        self.update_progress(cur_pos, cur_dur, force_recalc=True, instant_jump=True)
        # Повторное выравнивание после завершения раскладки Qt, чтобы прокрутка не застревала вверху
        if self._active_idx >= 0:
            self._pending_scroll_idx = self._active_idx
            QTimer.singleShot(35, self._apply_deferred_scroll)
        if self.isVisible() and not self._fps_timer.isActive():
            self._fps_timer.start()

    def _apply_deferred_scroll(self) -> None:
        idx = self._pending_scroll_idx
        self._pending_scroll_idx = -1
        if self.isVisible() and 0 <= idx < len(self._line_widgets):
            self._scroll_to_line(idx, instant=True)

    def _clear_lines(self) -> None:
        self._line_widgets.clear()
        self._scroll_animating = False
        while self.lines_lay.count():
            it = self.lines_lay.takeAt(0)
            w = it.widget()
            if w is not None:
                w.hide()
                w.deleteLater()

    def _style_lines(self, active_idx: int, instant: bool = False) -> None:
        for i, lw in enumerate(self._line_widgets):
            dist = abs(i - active_idx) if active_idx >= 0 else 2
            lw.set_state_target(1.0 if i == active_idx else 0.0, dist, instant=instant)

    def _scroll_to_line(self, idx: int, instant: bool = False) -> None:
        if not (0 <= idx < len(self._line_widgets)):
            return
        w = self._line_widgets[idx]
        sb = self.scroll.verticalScrollBar()
        vp_h = max(120, self.scroll.viewport().height())
        # Центрируем активную строку (плюс половина высоты самой строки)
        center_offset = (vp_h - w.height()) * 0.44
        target_y = float(max(0, min(sb.maximum(), w.y() - int(center_offset))))
        self._scroll_target_y = target_y
        if instant:
            self._scroll_cur_y = target_y
            self._scroll_animating = False
            sb.setValue(int(round(target_y)))
        else:
            if not self._scroll_animating:
                self._scroll_cur_y = float(sb.value())
            self._scroll_animating = True

    def _on_60fps_tick(self) -> None:
        if not self.isVisible():
            self._fps_timer.stop()
            return
        h = self.host
        cur_path = h.current_playing_path or ""
        # Мгновенный сброс при смене трека, даже если sync_from_host ещё не успел вызваться
        if cur_path != self._last_track_path:
            self.sync_from_host()
            return
        # Прямое чтение актуальной позиции player.position() и длительности player.duration() на каждом кадре (60 FPS)
        pos_ms = int(h.player.position() or 0)
        dur_ms = int(h.player.duration() or 0)
        jumped = self._last_synced_pos_ms >= 0 and abs(pos_ms - self._last_synced_pos_ms) > 1200
        if pos_ms != self._last_synced_pos_ms or dur_ms != self._last_synced_dur_ms or h.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState:
            self.update_progress(pos_ms, dur_ms, force_recalc=jumped, instant_jump=jumped)

        # Плавная прокрутка (ease-out 60 FPS)
        if self._scroll_animating:
            sb = self.scroll.verticalScrollBar()
            diff = self._scroll_target_y - self._scroll_cur_y
            if abs(diff) < 0.75:
                self._scroll_cur_y = self._scroll_target_y
                sb.setValue(int(round(self._scroll_cur_y)))
                self._scroll_animating = False
            else:
                self._scroll_cur_y += diff * 0.17
                sb.setValue(int(round(self._scroll_cur_y)))

        # Плавная анимация размера и яркости каждой строки
        for lw in self._line_widgets:
            lw.step_anim()

    def refresh_lyrics(self, force: bool = False) -> None:
        h = self.host
        p = h.current_playing_path or ""
        mode = getattr(h, "lyrics_display_mode", "original")
        lang = getattr(h, "lyrics_target_lang", "ru")
        raw, is_synced = h._get_lyrics_entry(p)
        parsed, has_ts = _parse_lrc_lines(raw)
        is_synced = is_synced or has_ts
        trans_lines = h._get_cached_translation(p, lang)
        self._sync_offset_label()
        sig = (p, raw, mode, lang, tuple(trans_lines))
        if force or sig != self._last_render_sig:
            self._last_render_sig = sig
            self._parsed_lines = parsed
            self._is_synced = is_synced
            self._active_idx = -1
            self._clear_lines()
            if not parsed:
                if p in getattr(h, "_lyrics_inflight", set()):
                    hint = "Поиск синхронизированного текста..."
                elif getattr(h, "auto_lyrics_enabled", False):
                    hint = "Текст для этого трека пока не найден.\nНажмите «Найти» для повторного поиска в LRCLIB или «Правка» для ввода вручную."
                else:
                    hint = "Автопоиск текста выключен в «Настройках» (нулевая нагрузка).\nНажмите «Найти» для разового поиска или «Правка» для ввода вручную."
                empty = QLabel(hint, self.lines_inner)
                empty.setWordWrap(True)
                empty.setAlignment(Qt.AlignmentFlag.AlignCenter if not self._compact else Qt.AlignmentFlag.AlignLeft)
                empty.setStyleSheet(f"color: rgba(255,255,255,0.68); font-size: {'14px' if self._compact else '17px'}; font-weight: 500; background: transparent; border: none; padding: 24px 12px;")
                self.lines_lay.addWidget(empty)
                self.lines_lay.addStretch(1)
                return
            centered = not self._compact
            for i, (ts_s, orig_txt) in enumerate(parsed):
                tr_txt = trans_lines[i] if i < len(trans_lines) else ""
                if mode == "translation":
                    disp_o = tr_txt or orig_txt
                    disp_t = ""
                elif mode == "dual":
                    disp_o = orig_txt
                    disp_t = tr_txt
                else:
                    disp_o = orig_txt
                    disp_t = ""
                lw = _LyricLineWidget(ts_s, disp_o, disp_t, compact=self._compact, centered=centered, parent=self.lines_inner)
                lw.seekClicked.connect(self._on_line_seek)
                self.lines_lay.addWidget(lw)
                self._line_widgets.append(lw)
            self.lines_lay.addStretch(1)
            self._style_lines(self._active_idx, instant=True)
        self.update_progress(h.player.position(), h.player.duration(), force_recalc=True)

    def update_progress(self, pos_ms: int, dur_ms: int, force_recalc: bool = False, instant_jump: bool = False) -> None:
        pos_ms = max(0, int(pos_ms or 0))
        dur_ms = max(0, int(dur_ms or 0))
        if dur_ms <= 0 and self.host.current_playing_path:
            meta = self.host._get_track_by_path(self.host.current_playing_path) if hasattr(self.host, "_get_track_by_path") else None
            if meta is not None and float(meta.duration_sec or 0.0) > 0:
                dur_ms = int(meta.duration_sec * 1000)
        self._last_synced_pos_ms = pos_ms
        self._last_synced_dur_ms = dur_ms
        if self._compact and dur_ms > 0:
            self.seek_bar.setValue(int(min(1000, max(0, pos_ms * 1000 / dur_ms))))
            self.elapsed_lbl.setText(format_time_sec(pos_ms / 1000.0))
            self.total_lbl.setText(format_time_sec(dur_ms / 1000.0))
        if not self._parsed_lines or not self._line_widgets:
            return
        pos_sec = max(0.0, (pos_ms / 1000.0) + self._current_offset())
        new_idx = -1
        if self._is_synced:
            for i, (ts_s, _tx) in enumerate(self._parsed_lines):
                if ts_s <= pos_sec + 0.06:
                    new_idx = i
                else:
                    break
            if new_idx < 0:
                new_idx = 0
        elif dur_ms > 0:
            new_idx = min(len(self._parsed_lines) - 1, max(0, int((pos_ms / dur_ms) * len(self._parsed_lines))))
        else:
            new_idx = 0
        if new_idx != self._active_idx or force_recalc:
            was_initial = (self._active_idx < 0) or instant_jump
            self._active_idx = new_idx
            self._style_lines(new_idx, instant=was_initial)
            if new_idx > 0 and len(self._line_widgets) > 1 and self._line_widgets[-1].y() == 0:
                # Виджеты строк ещё не разложены Qt — докрутим сразу после layout
                self._pending_scroll_idx = new_idx
                QTimer.singleShot(25, self._apply_deferred_scroll)
            else:
                self._scroll_to_line(new_idx, instant=was_initial)


class _BlurredAlbumCard(QFrame):
    clicked = pyqtSignal()
    contextRequested = pyqtSignal(QPoint)

    def __init__(self, bg_pm: Optional[QPixmap], active: bool, track_paths: Optional[List[str]] = None, parent=None):
        super().__init__(parent)
        self._src_pm = bg_pm
        self._active = active
        self._track_paths: List[str] = list(track_paths or [])
        self._drag_start: Optional[QPoint] = None
        self._blurred_cache: Optional[QPixmap] = None
        self._blurred_sz: Tuple[int, int] = (0, 0)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setAttribute(Qt.WidgetAttribute.WA_StyledBackground, True)
        self.setStyleSheet("QFrame { background: transparent; border: none; border-radius: 12px; }")

    def set_active(self, active: bool) -> None:
        if self._active != active:
            self._active = active
            self.update()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = max(1, self.width()), max(1, self.height())
        path = QPainterPath()
        path.addRoundedRect(QRectF(0.5, 0.5, w - 1.0, h - 1.0), 12.0, 12.0)
        p.setClipPath(path)
        p.fillRect(self.rect(), QColor("#131C2E"))
        if self._blurred_sz != (w, h):
            self._blurred_cache = make_blurred_bg_pixmap(self._src_pm, w, h)
            self._blurred_sz = (w, h)
        if self._blurred_cache is not None:
            p.drawPixmap(0, 0, self._blurred_cache)
        p.setClipping(False)
        bd = QColor(59, 130, 246, 190) if self._active else QColor(255, 255, 255, 20)
        p.setPen(QPen(bd, 1.4 if self._active else 1.0))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawRoundedRect(QRectF(0.6, 0.6, w - 1.2, h - 1.2), 12.0, 12.0)
        p.end()

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.RightButton:
            self.contextRequested.emit(event.globalPosition().toPoint())
            event.accept()
            return
        if event.button() == Qt.MouseButton.LeftButton:
            self._drag_start = event.position().toPoint()
            event.accept()
            return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event) -> None:
        if (
            self._track_paths
            and self._drag_start is not None
            and (event.buttons() & Qt.MouseButton.LeftButton)
            and (event.position().toPoint() - self._drag_start).manhattanLength() > 10
        ):
            self._drag_start = None
            drag = QDrag(self)
            mime = QMimeData()
            mime.setData(MIME_TRACKS, json.dumps(self._track_paths, ensure_ascii=False).encode("utf-8"))
            drag.setMimeData(mime)
            drag.exec(Qt.DropAction.CopyAction)
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton and self._drag_start is not None:
            self._drag_start = None
            self.clicked.emit()
            event.accept()
            return
        self._drag_start = None
        super().mouseReleaseEvent(event)


class _TrackRowFrame(QFrame):
    clicked = pyqtSignal()
    contextRequested = pyqtSignal(QPoint)

    def __init__(self, track_path: str = "", parent=None):
        super().__init__(parent)
        self._track_path = track_path
        self._drag_start: Optional[QPoint] = None
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.RightButton:
            self.contextRequested.emit(event.globalPosition().toPoint())
            event.accept()
            return
        if event.button() == Qt.MouseButton.LeftButton:
            self._drag_start = event.position().toPoint()
            event.accept()
            return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event) -> None:
        if (
            self._track_path
            and self._drag_start is not None
            and (event.buttons() & Qt.MouseButton.LeftButton)
            and (event.position().toPoint() - self._drag_start).manhattanLength() > 10
        ):
            self._drag_start = None
            drag = QDrag(self)
            mime = QMimeData()
            mime.setData(MIME_TRACKS, json.dumps([self._track_path]).encode("utf-8"))
            drag.setMimeData(mime)
            drag.exec(Qt.DropAction.CopyAction)
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton and self._drag_start is not None:
            self._drag_start = None
            child = self.childAt(event.position().toPoint())
            if not isinstance(child, (QPushButton, QLineEdit, QComboBox)):
                self.clicked.emit()
            event.accept()
            return
        self._drag_start = None
        super().mouseReleaseEvent(event)


class DarkModalDialog(QDialog):
    """Frameless dark modal dialog matching Dopamine Spek Player style (#151B28, radius 16px)."""
    def __init__(self, parent=None, title: str = "", min_w: int = 440):
        super().__init__(parent)
        self._drag_pos: Optional[QPoint] = None
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.Dialog)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setMinimumWidth(min_w)

        outer = QVBoxLayout(self)
        outer.setContentsMargins(10, 10, 10, 10)
        self.card = QFrame(self)
        self.card.setObjectName("DarkModalCard")
        self.card.setStyleSheet("""
            QFrame#DarkModalCard {
                background-color: #151B28;
                border: 1px solid rgba(255,255,255,0.10);
                border-radius: 16px;
            }
            QLabel { color: #E5E7EB; background: transparent; border: none; }
            QLineEdit, QTextEdit, QSpinBox {
                background-color: #0B111E;
                border: 1px solid rgba(255,255,255,0.10);
                border-radius: 10px;
                padding: 9px 12px;
                color: #F3F4F6;
                font-size: 13px;
            }
            QLineEdit:focus, QTextEdit:focus, QSpinBox:focus {
                border: 1px solid #3B82F6;
            }
            QPushButton#ModalPrimary {
                background: qlineargradient(x1:0, y1:0, x2:1, y2:0, stop:0 #3B82F6, stop:1 #2563EB);
                color: #FFFFFF;
                border: none;
                border-radius: 10px;
                padding: 8px 18px;
                font-size: 12.5px;
                font-weight: 600;
            }
            QPushButton#ModalPrimary:hover {
                background: qlineargradient(x1:0, y1:0, x2:1, y2:0, stop:0 #4F92FF, stop:1 #3370F0);
            }
            QPushButton#ModalSecondary {
                background-color: rgba(255,255,255,0.06);
                color: #E5E7EB;
                border: 1px solid rgba(255,255,255,0.08);
                border-radius: 10px;
                padding: 8px 16px;
                font-size: 12.5px;
                font-weight: 500;
            }
            QPushButton#ModalSecondary:hover {
                background-color: rgba(255,255,255,0.11);
                color: #FFFFFF;
            }
            QCheckBox { color: #CBD5E1; font-size: 12px; spacing: 8px; background: transparent; }
        """)
        outer.addWidget(self.card)

        self.card_lay = QVBoxLayout(self.card)
        self.card_lay.setContentsMargins(20, 16, 20, 18)
        self.card_lay.setSpacing(12)

        self.hdr_row = QHBoxLayout()
        self.hdr_row.setContentsMargins(0, 0, 0, 4)
        self.title_lbl = QLabel(title)
        self.title_lbl.setStyleSheet("font-size: 14.5px; font-weight: 700; color: #FFFFFF; background: transparent; border: none;")
        self.hdr_row.addWidget(self.title_lbl, 1)
        self.x_btn = QPushButton("×")
        self.x_btn.setFixedSize(28, 28)
        self.x_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.x_btn.setStyleSheet(
            "QPushButton { background: transparent; color: #94A3B8; border: none; border-radius: 14px; font-size: 13px; padding: 0; }"
            "QPushButton:hover { background: rgba(255,255,255,0.10); color: #FFFFFF; }"
        )
        self.x_btn.clicked.connect(self.reject)
        self.hdr_row.addWidget(self.x_btn)
        self.card_lay.addLayout(self.hdr_row)

        self.body_lay = QVBoxLayout()
        self.body_lay.setSpacing(10)
        self.card_lay.addLayout(self.body_lay, 1)

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton and event.position().y() <= 54:
            self._drag_pos = event.globalPosition().toPoint() - self.frameGeometry().topLeft()
            event.accept()
            return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event) -> None:
        if self._drag_pos is not None and (event.buttons() & Qt.MouseButton.LeftButton):
            self.move(event.globalPosition().toPoint() - self._drag_pos)
            event.accept()
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event) -> None:
        self._drag_pos = None
        super().mouseReleaseEvent(event)


def dark_message_box(parent, title: str, text: str, ok_text: str = "OK") -> None:
    dlg = DarkModalDialog(parent, title=title, min_w=380)
    lbl = QLabel(text)
    lbl.setWordWrap(True)
    lbl.setStyleSheet("color: #CBD5E1; font-size: 12.5px; padding: 2px 0;")
    dlg.body_lay.addWidget(lbl)
    br = QHBoxLayout()
    br.addStretch(1)
    ok_b = QPushButton(ok_text)
    ok_b.setObjectName("ModalPrimary")
    ok_b.clicked.connect(dlg.accept)
    br.addWidget(ok_b)
    dlg.body_lay.addLayout(br)
    dlg.exec()


def dark_confirm_dialog(parent, title: str, text: str, yes_text: str = "Да", no_text: str = "Отмена") -> bool:
    dlg = DarkModalDialog(parent, title=title, min_w=400)
    lbl = QLabel(text)
    lbl.setWordWrap(True)
    lbl.setStyleSheet("color: #CBD5E1; font-size: 12.5px; padding: 2px 0;")
    dlg.body_lay.addWidget(lbl)
    br = QHBoxLayout()
    br.addStretch(1)
    no_b = QPushButton(no_text)
    no_b.setObjectName("ModalSecondary")
    no_b.clicked.connect(dlg.reject)
    yes_b = QPushButton(yes_text)
    yes_b.setObjectName("ModalPrimary")
    yes_b.clicked.connect(dlg.accept)
    br.addWidget(no_b)
    br.addWidget(yes_b)
    dlg.body_lay.addLayout(br)
    return dlg.exec() == QDialog.DialogCode.Accepted


def dark_get_text(parent, title: str, label: str, text: str = "", placeholder: str = "") -> Tuple[str, bool]:
    dlg = DarkModalDialog(parent, title=title, min_w=420)
    lbl = QLabel(label)
    lbl.setWordWrap(True)
    lbl.setStyleSheet("color: #94A3B8; font-size: 12px;")
    dlg.body_lay.addWidget(lbl)
    ed = QLineEdit(text)
    if placeholder:
        ed.setPlaceholderText(placeholder)
    ed.returnPressed.connect(dlg.accept)
    dlg.body_lay.addWidget(ed)
    br = QHBoxLayout()
    br.addStretch(1)
    c_b = QPushButton("Отмена")
    c_b.setObjectName("ModalSecondary")
    c_b.clicked.connect(dlg.reject)
    ok_b = QPushButton("Сохранить")
    ok_b.setObjectName("ModalPrimary")
    ok_b.clicked.connect(dlg.accept)
    br.addWidget(c_b)
    br.addWidget(ok_b)
    dlg.body_lay.addLayout(br)
    ed.setFocus()
    ed.selectAll()
    ok = dlg.exec() == QDialog.DialogCode.Accepted
    return ed.text(), ok


def dark_get_int(parent, title: str, label: str, val: int = 1, mn: int = 1, mx: int = 999) -> Tuple[int, bool]:
    dlg = DarkModalDialog(parent, title=title, min_w=380)
    lbl = QLabel(label)
    lbl.setWordWrap(True)
    lbl.setStyleSheet("color: #94A3B8; font-size: 12px;")
    dlg.body_lay.addWidget(lbl)
    sp = NoWheelSpinBox()
    sp.setRange(mn, mx)
    sp.setValue(val)
    dlg.body_lay.addWidget(sp)
    br = QHBoxLayout()
    br.addStretch(1)
    c_b = QPushButton("Отмена")
    c_b.setObjectName("ModalSecondary")
    c_b.clicked.connect(dlg.reject)
    ok_b = QPushButton("Сохранить")
    ok_b.setObjectName("ModalPrimary")
    ok_b.clicked.connect(dlg.accept)
    br.addWidget(c_b)
    br.addWidget(ok_b)
    dlg.body_lay.addLayout(br)
    sp.setFocus()
    sp.selectAll()
    ok = dlg.exec() == QDialog.DialogCode.Accepted
    return int(sp.value()), ok


def dark_get_multiline(parent, title: str, label: str, text: str = "") -> Tuple[str, bool]:
    dlg = DarkModalDialog(parent, title=title, min_w=460)
    dlg.resize(480, 380)
    lbl = QLabel(label)
    lbl.setStyleSheet("color: #94A3B8; font-size: 12px;")
    dlg.body_lay.addWidget(lbl)
    ed = QTextEdit()
    ed.setPlainText(text)
    dlg.body_lay.addWidget(ed, 1)
    br = QHBoxLayout()
    br.addStretch(1)
    c_b = QPushButton("Отмена")
    c_b.setObjectName("ModalSecondary")
    c_b.clicked.connect(dlg.reject)
    ok_b = QPushButton("Сохранить")
    ok_b.setObjectName("ModalPrimary")
    ok_b.clicked.connect(dlg.accept)
    br.addWidget(c_b)
    br.addWidget(ok_b)
    dlg.body_lay.addLayout(br)
    ed.setFocus()
    ok = dlg.exec() == QDialog.DialogCode.Accepted
    return ed.toPlainText(), ok


def dark_directcut_save_dialog(parent, body: str) -> Tuple[str, bool]:
    dlg = DarkModalDialog(parent, title="Куда сохранить файл?", min_w=460)
    lbl = QLabel(body)
    lbl.setWordWrap(True)
    lbl.setStyleSheet("color: #CBD5E1; font-size: 12.5px;")
    dlg.body_lay.addWidget(lbl)
    rem_cb = QCheckBox("Запомнить выбор (можно изменить в Настройках)")
    dlg.body_lay.addWidget(rem_cb)
    res = {"choice": ""}
    br = QHBoxLayout()
    br.setSpacing(8)
    c_b = QPushButton("Отмена")
    c_b.setObjectName("ModalSecondary")
    c_b.clicked.connect(dlg.reject)
    rep_b = QPushButton("Заменить оригинал")
    rep_b.setObjectName("ModalSecondary")
    rep_b.clicked.connect(lambda: (res.__setitem__("choice", "replace"), dlg.accept()))
    cpy_b = QPushButton("Сохранить копию...")
    cpy_b.setObjectName("ModalPrimary")
    cpy_b.clicked.connect(lambda: (res.__setitem__("choice", "copy"), dlg.accept()))
    br.addStretch(1)
    br.addWidget(c_b)
    br.addWidget(rep_b)
    br.addWidget(cpy_b)
    dlg.body_lay.addLayout(br)
    dlg.exec()
    return res["choice"], rem_cb.isChecked()


def is_path_in_folder(file_path: str, folder_path: str) -> bool:
    try:
        fp = os.path.normcase(os.path.abspath(file_path))
        dp = os.path.normcase(os.path.abspath(folder_path))
        return os.path.commonpath([fp, dp]) == dp
    except Exception:
        return False


def reveal_in_explorer(file_path: str) -> None:
    if not file_path:
        return
    norm_path = os.path.normpath(os.path.abspath(file_path))
    if not os.path.exists(norm_path):
        return
    try:
        if os.name == "nt":
            subprocess.Popen(["explorer", "/select,", norm_path], **_silent_subprocess_kwargs())
        elif sys.platform == "darwin":
            subprocess.Popen(["open", "-R", norm_path])
        else:
            subprocess.Popen(["xdg-open", str(Path(norm_path).parent)])
    except Exception:
        pass


@dataclass
class TrackMeta:
    path: str
    title: str
    artist: str
    album: str
    album_artist: str
    year: str
    genre: str
    track_number: str
    comment: str
    fmt: str
    bitrate_kbps: int
    sample_rate: int
    size_bytes: int
    duration_sec: float
    composer: str = ""
    added_time: float = 0.0
    is_soundtrack: bool = False
    is_online: bool = False
    online_source: str = ""
    online_id: str = ""
    cover_url: str = ""


def _track_meta_to_cache_dict(t: TrackMeta, mtime: float = 0.0) -> dict:
    return {
        "path": t.path,
        "title": t.title,
        "artist": t.artist,
        "album": t.album,
        "album_artist": t.album_artist,
        "year": t.year,
        "genre": t.genre,
        "track_number": t.track_number,
        "comment": t.comment,
        "fmt": t.fmt,
        "bitrate_kbps": int(t.bitrate_kbps or 0),
        "sample_rate": int(t.sample_rate or 0),
        "size_bytes": int(t.size_bytes or 0),
        "duration_sec": float(t.duration_sec or 0.0),
        "composer": t.composer or "",
        "added_time": float(t.added_time or 0.0),
        "is_soundtrack": bool(getattr(t, "is_soundtrack", False)),
        "is_online": bool(getattr(t, "is_online", False)),
        "online_source": str(getattr(t, "online_source", "") or ""),
        "online_id": str(getattr(t, "online_id", "") or ""),
        "cover_url": str(getattr(t, "cover_url", "") or ""),
        "mtime": float(mtime or 0.0),
    }


def _track_meta_from_cache_dict(d: dict) -> TrackMeta:
    p = str(d.get("path", ""))
    return TrackMeta(
        path=p,
        title=str(d.get("title") or Path(p).stem),
        artist=str(d.get("artist") or "Неизвестный исполнитель"),
        album=str(d.get("album") or ""),
        album_artist=str(d.get("album_artist") or ""),
        year=str(d.get("year") or ""),
        genre=str(d.get("genre") or ""),
        track_number=str(d.get("track_number") or ""),
        comment=str(d.get("comment") or ""),
        fmt=str(d.get("fmt") or Path(p).suffix.lstrip(".").upper()),
        bitrate_kbps=int(d.get("bitrate_kbps") or 0),
        sample_rate=int(d.get("sample_rate") or 0),
        size_bytes=int(d.get("size_bytes") or 0),
        duration_sec=float(d.get("duration_sec") or 0.0),
        composer=str(d.get("composer") or ""),
        added_time=float(d.get("added_time") or 0.0),
        is_soundtrack=bool(d.get("is_soundtrack", False) or _is_soundtrack_token(str(d.get("genre") or ""))),
        is_online=bool(d.get("is_online", False)),
        online_source=str(d.get("online_source") or ""),
        online_id=str(d.get("online_id") or ""),
        cover_url=str(d.get("cover_url") or ""),
    )



# =====================================================================
# ОНЛАЙН-РЕЖИМ (yt-dlp + library.db, выключен по умолчанию — нулевая нагрузка)
# =====================================================================

class OnlineLibraryDB:
    """Локальная база SQLite library.db рядом с исполняемым файлом для онлайн-карточек без скачивания MP3."""

    def __init__(self, db_path: Path) -> None:
        self.db_path = db_path
        self._lock = threading.Lock()
        self._initialized = False

    def ensure_init(self) -> None:
        if self._initialized:
            return
        with self._lock:
            if self._initialized:
                return
            try:
                self.db_path.parent.mkdir(parents=True, exist_ok=True)
                conn = sqlite3.connect(str(self.db_path))
                conn.execute(
                    """
                    CREATE TABLE IF NOT EXISTS online_tracks (
                        source_id TEXT PRIMARY KEY,
                        source TEXT NOT NULL,
                        title TEXT NOT NULL,
                        artist TEXT NOT NULL,
                        album TEXT DEFAULT '',
                        cover_url TEXT DEFAULT '',
                        duration_sec REAL DEFAULT 0.0,
                        year TEXT DEFAULT '',
                        genre TEXT DEFAULT '',
                        play_count INTEGER DEFAULT 0,
                        cached_path TEXT DEFAULT '',
                        in_listen_later INTEGER DEFAULT 0,
                        rating INTEGER DEFAULT 0,
                        skipped INTEGER DEFAULT 0,
                        in_library INTEGER DEFAULT 0,
                        added_at INTEGER DEFAULT 0
                    )
                    """
                )
                try:
                    cols = {str(r[1]) for r in conn.execute("PRAGMA table_info(online_tracks)").fetchall()}
                    if "in_library" not in cols:
                        conn.execute("ALTER TABLE online_tracks ADD COLUMN in_library INTEGER DEFAULT 0")
                except Exception:
                    pass
                conn.commit()
                conn.close()
                self._initialized = True
            except Exception:
                pass

    def upsert_track(self, meta: TrackMeta, in_library: Optional[bool] = None) -> None:
        if not meta.online_id:
            return
        self.ensure_init()
        with self._lock:
            try:
                conn = sqlite3.connect(str(self.db_path))
                lib_flag = 1 if in_library else 0
                if in_library is None:
                    conn.execute(
                        """
                        INSERT INTO online_tracks (source_id, source, title, artist, album, cover_url, duration_sec, year, genre, added_at)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        ON CONFLICT(source_id) DO UPDATE SET
                            title=excluded.title, artist=excluded.artist, album=excluded.album,
                            cover_url=excluded.cover_url, duration_sec=excluded.duration_sec
                        """,
                        (
                            meta.online_id, meta.online_source or "youtube",
                            meta.title, meta.artist, meta.album, meta.cover_url,
                            float(meta.duration_sec or 0.0), meta.year, meta.genre, int(time.time()),
                        ),
                    )
                else:
                    conn.execute(
                        """
                        INSERT INTO online_tracks (source_id, source, title, artist, album, cover_url, duration_sec, year, genre, in_library, added_at)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        ON CONFLICT(source_id) DO UPDATE SET
                            title=excluded.title, artist=excluded.artist, album=excluded.album,
                            cover_url=excluded.cover_url, duration_sec=excluded.duration_sec,
                            in_library=excluded.in_library
                        """,
                        (
                            meta.online_id, meta.online_source or "youtube",
                            meta.title, meta.artist, meta.album, meta.cover_url,
                            float(meta.duration_sec or 0.0), meta.year, meta.genre, lib_flag, int(time.time()),
                        ),
                    )
                conn.commit()
                conn.close()
            except Exception:
                pass

    def mark_in_library(self, source_id: str, in_library: bool = True) -> None:
        if not source_id:
            return
        self.ensure_init()
        with self._lock:
            try:
                conn = sqlite3.connect(str(self.db_path))
                conn.execute("UPDATE online_tracks SET in_library = ? WHERE source_id = ?", (1 if in_library else 0, source_id))
                conn.commit()
                conn.close()
            except Exception:
                pass

    def increment_play_and_get(self, source_id: str) -> Tuple[int, str]:
        self.ensure_init()
        with self._lock:
            try:
                conn = sqlite3.connect(str(self.db_path))
                conn.execute("UPDATE online_tracks SET play_count = play_count + 1 WHERE source_id = ?", (source_id,))
                conn.commit()
                row = conn.execute("SELECT play_count, cached_path FROM online_tracks WHERE source_id = ?", (source_id,)).fetchone()
                conn.close()
                if row:
                    return int(row[0] or 0), str(row[1] or "")
            except Exception:
                pass
            return 0, ""

    def set_cached_path(self, source_id: str, cached_path: str) -> None:
        self.ensure_init()
        with self._lock:
            try:
                conn = sqlite3.connect(str(self.db_path))
                conn.execute("UPDATE online_tracks SET cached_path = ? WHERE source_id = ?", (cached_path, source_id))
                conn.commit()
                conn.close()
            except Exception:
                pass

    def get_cached_path(self, source_id: str) -> str:
        self.ensure_init()
        with self._lock:
            try:
                conn = sqlite3.connect(str(self.db_path))
                row = conn.execute("SELECT cached_path FROM online_tracks WHERE source_id = ?", (source_id,)).fetchone()
                conn.close()
                p = str(row[0] or "") if row else ""
                return p if (p and os.path.isfile(p)) else ""
            except Exception:
                return ""

    def list_tracks(self, only_saved: bool = False) -> List[TrackMeta]:
        self.ensure_init()
        out: List[TrackMeta] = []
        with self._lock:
            try:
                conn = sqlite3.connect(str(self.db_path))
                sql = (
                    "SELECT source_id, source, title, artist, album, cover_url, duration_sec, year, genre, cached_path, in_library, added_at "
                    "FROM online_tracks "
                )
                if only_saved:
                    sql += "WHERE in_library = 1 "
                sql += "ORDER BY added_at DESC"
                rows = conn.execute(sql).fetchall()
                conn.close()
                for sid, src_n, title, artist, album, cov, dur, yr, gen, cp, in_lib, added in rows:
                    is_saved = bool(in_lib)
                    out.append(TrackMeta(
                        path=f"online://{src_n}:{sid}",
                        title=title or sid,
                        artist=artist or "YouTube Music",
                        album=album or "Онлайн-медиатека",
                        album_artist=artist or "YouTube Music",
                        year=yr or "",
                        genre=gen or "",
                        track_number="",
                        comment="saved" if is_saved else ("cached" if (cp and os.path.isfile(cp)) else "stream"),
                        fmt="STREAM",
                        bitrate_kbps=160,
                        sample_rate=48000,
                        size_bytes=0,
                        duration_sec=float(dur or 0.0),
                        added_time=float(added or 0.0),
                        is_soundtrack=_is_soundtrack_token(gen or ""),
                        is_online=True,
                        online_source=src_n or "youtube",
                        online_id=sid,
                        cover_url=cov or "",
                    ))
            except Exception:
                pass
        return out


def _find_ytdlp_cli() -> Optional[List[str]]:
    """Возвращает безопасную CLI-команду для yt-dlp (никогда не вызывает frozen .exe как python -m)."""
    local_bin = get_app_dir() / ("yt-dlp.exe" if os.name == "nt" else "yt-dlp")
    if local_bin.is_file():
        return [str(local_bin)]
    sys_bin = shutil.which("yt-dlp")
    if sys_bin:
        return [sys_bin]
    if not getattr(sys, "frozen", False):
        return [sys.executable, "-m", "yt_dlp"]
    return None


_JUNK_TITLE_RE = re.compile(
    r"\s*[\(\[](?:"
    r"official\s+(?:music\s+)?video|official\s+audio|official\s+lyric(?:s)?\s+video|"
    r"official\s+visualizer|music\s+video|lyric(?:s)?\s+video|audio\s+only|visualizer|"
    r"audio|video|hd|4k|hq|8k|mv|m/v|официальн(?:ый|ое)\s+(?:клип|видео|аудио)|"
    r"премьера\s+клипа|клип|лирик\s*видео|премьера\s+песни|премьера\s+трека|официально"
    r")[\)\]]",
    re.IGNORECASE,
)
_TOPIC_SUFFIX_RE = re.compile(r"\s*-\s*topic$", re.IGNORECASE)
_VEVO_SUFFIX_RE = re.compile(r"vevo$", re.IGNORECASE)
_VIDEO_PENALTY_RE = re.compile(
    r"(?:official\s+music\s+video|official\s+video|music\s+video|клип|премьера\s+клипа|"
    r"pre[-\s]?release|announcement|анонс|trailer|трейлер|teaser|тизер|"
    r"live\s+at|live\s+in|\blive\b|concert|концерт|лайв|cover|кавер|reaction|реакция|karaoke|караоке|"
    r"sped\s*up|slowed\s*\+?\s*reverb|nightcore|8d\s*audio|\b8d\b|shorts|tiktok|1\s*hour|10\s*hours|"
    r"full\s+album|целый\s+альбом|podcast|подкаст|interview|интервью)",
    re.IGNORECASE,
)
_HARD_DROP_RE = re.compile(
    r"(?:\b8d\s*audio\b|\b8d\b|pre[-\s]?release\s*event|announcement|trailer|teaser|"
    r"reaction|реакция|karaoke|караоке|full\s+concert|полный\s+концерт|1\s*hour|10\s*hours|"
    r"\blive\s+at\b|\blive\s+in\b|трейлер|тизер|анонс)",
    re.IGNORECASE,
)
_MAX_SONG_DURATION_SEC = 720.0  # Строгий лимит 12 минут для студийных треков


def _normalize_folder_path(raw_path: str) -> str:
    s = str(raw_path or "").strip().strip('"').strip("'").strip()
    if not s:
        return ""
    try:
        return os.path.normpath(s)
    except Exception:
        return s


def _parse_duration_text(txt: str) -> float:
    parts = [p for p in str(txt or "").strip().split(":") if p.isdigit()]
    if not parts:
        return 0.0
    try:
        if len(parts) == 2:
            return float(int(parts[0]) * 60 + int(parts[1]))
        if len(parts) == 3:
            return float(int(parts[0]) * 3600 + int(parts[1]) * 60 + int(parts[2]))
    except Exception:
        pass
    return 0.0


def _is_junk_song_title(title: str, query: str, duration_sec: float) -> bool:
    if duration_sec > _MAX_SONG_DURATION_SEC:
        return True
    if 0 < duration_sec < 25:
        return True
    tl = str(title or "").lower()
    ql = str(query or "").lower()
    if _HARD_DROP_RE.search(tl):
        for allow_kw in ("live", "лайв", "концерт", "8d", "cover", "кавер", "karaoke", "караоке", "trailer"):
            if allow_kw in ql and allow_kw in tl:
                return False
        return True
    return False


def _score_ytmusic_song(title: str, artist: str, album: str, duration_sec: float, query: str, is_song_source: bool = True) -> int:
    tl = (title or "").lower()
    al = (artist or "").lower()
    ql = (query or "").strip().lower()
    score = 120 if is_song_source else 0
    if al == ql or ql in al:
        score += 110
    if tl == ql:
        score += 95
    elif ql in tl:
        score += 55
    q_tokens = [tok for tok in re.split(r"[\s,;:.!?\-–—/]+", ql) if len(tok) >= 2]
    hay = f"{al} {tl} {(album or '').lower()}"
    if q_tokens:
        hits = sum(1 for tok in q_tokens if tok in hay)
        score += hits * 32
        if hits == len(q_tokens):
            score += 65
        elif hits == 0:
            score -= 100
    if _VIDEO_PENALTY_RE.search(tl):
        penalize = True
        for allow_kw in ("live", "лайв", "концерт", "cover", "кавер", "slowed", "sped up", "клип"):
            if allow_kw in ql and allow_kw in tl:
                penalize = False
                break
        if penalize:
            score -= 120
    if 90 <= duration_sec <= 420:
        score += 25
    elif duration_sec > 540:
        score -= 35
    return score


def _search_ytmusic_via_lib(query: str, limit: int = 20) -> List[Tuple[int, TrackMeta]]:
    """Tier 1: ytmusicapi (только официальные студийные песни filter='songs')."""
    out: List[Tuple[int, TrackMeta]] = []
    try:
        from ytmusicapi import YTMusic  # type: ignore
    except Exception:
        return out
    try:
        ytm = YTMusic(language="ru")
        raw = ytm.search(query, filter="songs", limit=limit) or []
        for item in raw:
            if not isinstance(item, dict):
                continue
            vid = str(item.get("videoId") or "").strip()
            if not vid:
                continue
            title = str(item.get("title") or "").strip()
            artists_list = item.get("artists") or []
            artist = ", ".join(str(a.get("name") or "").strip() for a in artists_list if isinstance(a, dict) and a.get("name")).strip() or "YouTube Music"
            alb_d = item.get("album")
            album = str(alb_d.get("name") or "YouTube Music").strip() if isinstance(alb_d, dict) else "YouTube Music"
            dur = float(item.get("duration_seconds") or _parse_duration_text(str(item.get("duration") or "")))
            if _is_junk_song_title(title, query, dur):
                continue
            thumbs = item.get("thumbnails") or []
            cov_url = str(thumbs[-1].get("url") or "") if (isinstance(thumbs, list) and thumbs and isinstance(thumbs[-1], dict)) else f"https://i.ytimg.com/vi/{vid}/hqdefault.jpg"
            clean_t, clean_a = _clean_studio_track_title(title, artist)
            meta = TrackMeta(
                path=f"online://youtube:{vid}",
                title=clean_t,
                artist=clean_a,
                album=album,
                album_artist=clean_a,
                year="",
                genre="",
                track_number="",
                comment="stream_search",
                fmt="STREAM",
                bitrate_kbps=160,
                sample_rate=48000,
                size_bytes=0,
                duration_sec=dur,
                is_online=True,
                online_source="youtube",
                online_id=vid,
                cover_url=cov_url,
            )
            out.append((_score_ytmusic_song(clean_t, clean_a, album, dur, query, is_song_source=True), meta))
    except Exception:
        pass
    return out


def _extract_ytmusic_runs_text(node: dict) -> str:
    runs = node.get("runs") if isinstance(node, dict) else None
    if isinstance(runs, list):
        return "".join(str(r.get("text") or "") for r in runs if isinstance(r, dict)).strip()
    return str(node.get("simpleText") or "").strip() if isinstance(node, dict) else ""


def _search_ytmusic_inner_api(query: str, limit: int = 20, timeout_sec: int = 6) -> List[Tuple[int, TrackMeta]]:
    """Tier 2: Прямой быстрый запрос в music.youtube.com/youtubei/v1/search (filter=songs, без доп. пакетов)."""
    out: List[Tuple[int, TrackMeta]] = []
    payload = {
        "context": {
            "client": {
                "clientName": "WEB_REMIX",
                "clientVersion": "1.20241101.01.00",
                "hl": "ru",
                "gl": "RU",
            }
        },
        "query": query,
        "params": "EgWKAQIIAWoKEAMQBBAJEAoQBQ%3D%3D",  # YouTube Music: ТОЛЬКО песни (Songs)
    }
    try:
        req = urllib.request.Request(
            "https://music.youtube.com/youtubei/v1/search?prettyPrint=false",
            data=json.dumps(payload).encode("utf-8"),
            headers={
                "Content-Type": "application/json",
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
                "Origin": "https://music.youtube.com",
                "Referer": "https://music.youtube.com/",
                "Accept-Language": "ru-RU,ru;q=0.9,en-US;q=0.8,en;q=0.7",
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=timeout_sec) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
    except Exception:
        return out

    # Рекурсивно находим все musicResponsiveListItemRenderer (официальные строки песен)
    renderers: List[dict] = []
    stack = [data]
    while stack:
        cur = stack.pop()
        if isinstance(cur, dict):
            if "musicResponsiveListItemRenderer" in cur and isinstance(cur["musicResponsiveListItemRenderer"], dict):
                renderers.append(cur["musicResponsiveListItemRenderer"])
            else:
                for v in cur.values():
                    if isinstance(v, (dict, list)):
                        stack.append(v)
        elif isinstance(cur, list):
            for it in cur:
                if isinstance(it, (dict, list)):
                    stack.append(it)

    for r in renderers:
        try:
            vid = ""
            pl_item = r.get("playlistItemData") or {}
            if isinstance(pl_item, dict):
                vid = str(pl_item.get("videoId") or "").strip()
            if not vid:
                ov = r.get("overlay", {}).get("musicItemThumbnailOverlayRenderer", {}).get("content", {}).get("musicPlayButtonRenderer", {})
                vid = str(ov.get("playNavigationEndpoint", {}).get("watchEndpoint", {}).get("videoId") or "").strip()
            if not vid:
                continue
            flex_cols = r.get("flexColumns") or []
            title = ""
            subtitle_parts: List[str] = []
            if flex_cols and isinstance(flex_cols[0], dict):
                t_node = flex_cols[0].get("musicResponsiveListItemFlexColumnRenderer", {}).get("text", {})
                title = _extract_ytmusic_runs_text(t_node)
            if len(flex_cols) > 1 and isinstance(flex_cols[1], dict):
                s_node = flex_cols[1].get("musicResponsiveListItemFlexColumnRenderer", {}).get("text", {})
                raw_runs = s_node.get("runs") or []
                buf = "".join(str(x.get("text") or "") for x in raw_runs if isinstance(x, dict))
                subtitle_parts = [part.strip() for part in buf.split("•") if part.strip()]
            if not title:
                continue
            dur = 0.0
            artist = "YouTube Music"
            album = "YouTube Music"
            # Парсим subtitle_parts: обычно [Тип ("Песня"), ] Исполнитель • Альбом • Длительность
            cleaned_parts: List[str] = []
            for sp in subtitle_parts:
                if re.fullmatch(r"\d{1,2}:\d{2}(?::\d{2})?", sp):
                    dur = _parse_duration_text(sp)
                elif sp.lower() in ("песня", "song", "сингл", "single", "видео", "video"):
                    continue
                elif re.search(r"просмотр|plays|views|слушател", sp.lower()):
                    continue
                else:
                    cleaned_parts.append(sp)
            if cleaned_parts:
                artist = cleaned_parts[0]
            if len(cleaned_parts) >= 2:
                album = cleaned_parts[1]
            if _is_junk_song_title(title, query, dur):
                continue
            thumbs = r.get("thumbnail", {}).get("musicThumbnailRenderer", {}).get("thumbnail", {}).get("thumbnails", [])
            cov_url = str(thumbs[-1].get("url") or "") if (isinstance(thumbs, list) and thumbs and isinstance(thumbs[-1], dict)) else f"https://i.ytimg.com/vi/{vid}/hqdefault.jpg"
            clean_t, clean_a = _clean_studio_track_title(title, artist)
            meta = TrackMeta(
                path=f"online://youtube:{vid}",
                title=clean_t,
                artist=clean_a,
                album=album,
                album_artist=clean_a,
                year="",
                genre="",
                track_number="",
                comment="stream_search",
                fmt="STREAM",
                bitrate_kbps=160,
                sample_rate=48000,
                size_bytes=0,
                duration_sec=dur,
                is_online=True,
                online_source="youtube",
                online_id=vid,
                cover_url=cov_url,
            )
            out.append((_score_ytmusic_song(clean_t, clean_a, album, dur, query, is_song_source=True), meta))
            if len(out) >= limit * 2:
                break
        except Exception:
            continue
    return out


def _clean_artist_name(raw_artist: str) -> str:
    a = str(raw_artist or "").strip()
    a = _TOPIC_SUFFIX_RE.sub("", a).strip()
    a = _VEVO_SUFFIX_RE.sub("", a).strip()
    return a or "YouTube Music"


def _clean_studio_track_title(raw_title: str, raw_artist: str = "") -> Tuple[str, str]:
    t = str(raw_title or "").strip()
    a = _clean_artist_name(raw_artist)
    prev = None
    while prev != t:
        prev = t
        t = _JUNK_TITLE_RE.sub("", t).strip()
    t = re.sub(r"\s+\|\s+.*$", "", t).strip()
    t = re.sub(r"\s{2,}", " ", t).strip(" -–—")
    # Если заголовок вида "Исполнитель - Название" и канал не совпал — аккуратно разделяем
    for sep in (" — ", " – ", " - "):
        if sep in t:
            left, right = t.split(sep, 1)
            left, right = left.strip(), right.strip()
            if left and right and len(left) <= 48 and len(right) <= 90:
                if a.lower() in ("youtube", "youtube music", "soundcloud", "") or left.lower() == a.lower():
                    a = left
                    t = right
                    break
                if _TOPIC_SUFFIX_RE.search(str(raw_artist or "")):
                    # У - Topic каналов title уже чистый
                    break
                a = left
                t = right
                break
    return (t or str(raw_title or "").strip()), (a or "YouTube Music")


def _score_studio_candidate(entry: dict, query: str, source_tag: str) -> int:
    title_l = str(entry.get("title") or "").lower()
    chan_l = str(entry.get("uploader") or entry.get("channel") or entry.get("artist") or "").lower()
    q_l = (query or "").strip().lower()
    score = 0
    # Высокий приоритет официальным студийным источникам
    if "- topic" in chan_l or chan_l.endswith("topic"):
        score += 120
    if source_tag == "soundcloud":
        score += 45
    if "provided to youtube" in str(entry.get("description") or "").lower():
        score += 90
    if "official audio" in title_l or "(audio)" in title_l or "[audio]" in title_l:
        score += 40
    # Совпадение слов запроса (кириллица + латиница)
    q_tokens = [tok for tok in re.split(r"[\s,;:.!?\-–—/]+", q_l) if len(tok) >= 2]
    hay = f"{title_l} {chan_l}"
    if q_tokens:
        hits = sum(1 for tok in q_tokens if tok in hay)
        score += int(hits * 22)
        if hits == len(q_tokens):
            score += 35
    # Штрафы за клипы, концерты, шортсы и любительские каверы
    if _VIDEO_PENALTY_RE.search(title_l):
        # Не штрафуем live/slowed/cover, если пользователь сам их искал
        penalize = True
        for allow_kw in ("live", "лайв", "концерт", "cover", "кавер", "slowed", "sped up", "клип"):
            if allow_kw in q_l and allow_kw in title_l:
                penalize = False
                break
        if penalize:
            score -= 85
    dur = float(entry.get("duration") or 0.0)
    if 0 < dur < 45:
        score -= 60
    elif 90 <= dur <= 420:
        score += 20
    elif dur > 900:
        score -= 70
    return score


def _is_ytdlp_available() -> bool:
    try:
        import yt_dlp  # type: ignore  # noqa: F401
        return True
    except Exception:
        return _find_ytdlp_cli() is not None


def _source_url_for_online(source_id: str, online_source: str = "youtube") -> str:
    sid = str(source_id or "").strip()
    if sid.startswith("http://") or sid.startswith("https://"):
        return sid
    if online_source == "soundcloud":
        return sid
    return f"https://www.youtube.com/watch?v={sid}"




def _filter_strict_artist_matches(items: List[Tuple[int, TrackMeta]], query: str) -> List[Tuple[int, TrackMeta]]:
    """Если введён конкретный исполнитель (например «Сплин» или «Кино») — оставляем строго его официальные треки."""
    ql = (query or "").strip().lower()
    if not ql or not items:
        return items
    exact_art = [
        (sc, m) for sc, m in items
        if (m.artist or "").strip().lower() == ql
    ]
    if len(exact_art) >= 3:
        return exact_art
    # Также поддерживаем случаи вроде «Сплин, ...» или «Кино & ...»
    starts_art = [
        (sc, m) for sc, m in items
        if re.split(r"[,&/]|\bfeat\.?\b|\bft\.?\b", (m.artist or "").strip().lower())[0].strip() == ql
    ]
    if len(starts_art) >= 3:
        return starts_art
    return items


def _search_deezer_catalog(query: str, limit: int = 30, timeout_sec: int = 5) -> List[Tuple[int, TrackMeta]]:
    """Мгновенный поиск официальных студийных треков через Deezer API (0.2–0.4 сек, без видео и мусора)."""
    q = (query or "").strip()
    if not q:
        return []
    out: List[Tuple[int, TrackMeta]] = []
    try:
        url = f"https://api.deezer.com/search?q={urllib.parse.quote(q)}&limit={int(limit)}"
        req = urllib.request.Request(
            url,
            headers={
                "User-Agent": "DopamineSpekPlayer/1.0",
                "Accept": "application/json",
                "Accept-Language": "ru-RU,ru;q=0.9,en-US;q=0.8",
            },
        )
        with urllib.request.urlopen(req, timeout=timeout_sec) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
        rows = data.get("data") or [] if isinstance(data, dict) else []
        for d in rows:
            if not isinstance(d, dict):
                continue
            tid = str(d.get("id") or "").strip()
            title = str(d.get("title") or "").strip()
            if not tid or not title:
                continue
            art_obj = d.get("artist") if isinstance(d.get("artist"), dict) else {}
            alb_obj = d.get("album") if isinstance(d.get("album"), dict) else {}
            artist = str(art_obj.get("name") or "Deezer").strip()
            album = str(alb_obj.get("title") or "Deezer").strip()
            cov_url = str(alb_obj.get("cover_big") or alb_obj.get("cover_medium") or alb_obj.get("cover") or "").strip()
            dur = float(d.get("duration") or 0.0)
            if dur <= 0 or dur > _MAX_SONG_DURATION_SEC:
                continue
            sc = _score_ytmusic_song(title, artist, album, dur, q, is_song_source=True)
            # Бонус студийному рангу Deezer (если не ремикс/караоке, которые не искали)
            if re.search(r"\b(remix|ремикс|karaoke|караоке|instrumental|инструментал|cover|кавер|tribute)\b", title.lower()):
                if not any(kw in q.lower() for kw in ("remix", "ремикс", "karaoke", "караоке", "instrumental", "cover", "кавер")):
                    sc -= 55
            meta = TrackMeta(
                path=f"online://deezer:{tid}",
                title=title,
                artist=artist,
                album=album,
                album_artist=artist,
                year="",
                genre="",
                track_number="",
                comment="stream_search",
                fmt="DEEZER",
                bitrate_kbps=320,
                sample_rate=44100,
                size_bytes=0,
                duration_sec=dur,
                is_online=True,
                online_source="deezer",
                online_id=tid,
                cover_url=cov_url,
            )
            out.append((sc, meta))
    except Exception:
        return []
    return _filter_strict_artist_matches(out, q)


def _search_itunes_catalog(query: str, limit: int = 25, timeout_sec: int = 4, country: str = "RU") -> List[Tuple[int, TrackMeta]]:
    """Мгновенный поиск официальных студийных треков через iTunes Search API (RU / US)."""
    q = (query or "").strip()
    if not q:
        return []
    cc = (country or "RU").upper()
    lang = "ru_ru" if cc == "RU" else "en_us"
    out: List[Tuple[int, TrackMeta]] = []
    try:
        url = (
            f"https://itunes.apple.com/search?term={urllib.parse.quote(q)}"
            f"&media=music&entity=song&limit={int(limit)}&country={cc}&lang={lang}"
        )
        req = urllib.request.Request(
            url,
            headers={
                "User-Agent": "DopamineSpekPlayer/1.0",
                "Accept": "application/json",
            },
        )
        with urllib.request.urlopen(req, timeout=timeout_sec) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
        rows = data.get("results") or [] if isinstance(data, dict) else []
        for d in rows:
            if not isinstance(d, dict):
                continue
            tid = str(d.get("trackId") or "").strip()
            title = str(d.get("trackName") or "").strip()
            if not tid or not title:
                continue
            artist = str(d.get("artistName") or "Apple Music").strip()
            album = str(d.get("collectionName") or "Single").strip()
            rel_date = str(d.get("releaseDate") or "")
            year = rel_date[:4] if len(rel_date) >= 4 and rel_date[:4].isdigit() else ""
            genre = str(d.get("primaryGenreName") or "").strip()
            dur = float(d.get("trackTimeMillis") or 0.0) / 1000.0
            if dur <= 0 or dur > _MAX_SONG_DURATION_SEC:
                continue
            cov = str(d.get("artworkUrl100") or d.get("artworkUrl60") or "").strip()
            if cov:
                cov = cov.replace("100x100bb", "600x600bb").replace("60x60bb", "600x600bb")
            sc = _score_ytmusic_song(title, artist, album, dur, q, is_song_source=True)
            if re.search(r"\b(remix|ремикс|karaoke|караоке|instrumental|инструментал|cover|кавер|tribute)\b", title.lower()):
                if not any(kw in q.lower() for kw in ("remix", "ремикс", "karaoke", "караоке", "instrumental", "cover", "кавер")):
                    sc -= 55
            meta = TrackMeta(
                path=f"online://itunes:{tid}",
                title=title,
                artist=artist,
                album=album,
                album_artist=artist,
                year=year,
                genre=genre,
                track_number="",
                comment="stream_search",
                fmt="ITUNES",
                bitrate_kbps=256,
                sample_rate=44100,
                size_bytes=0,
                duration_sec=dur,
                is_online=True,
                online_source="itunes",
                online_id=tid,
                cover_url=cov,
            )
            out.append((sc, meta))
    except Exception:
        return []
    return _filter_strict_artist_matches(out, q)


def _fast_ytdlp_audio_opts(timeout_sec: int = 3) -> dict:
    """Быстрые мобильные клиенты YouTube без скачивания и расшифровки медленного JS-плеера веб-версии."""
    return {
        "format": "bestaudio[ext=m4a]/bestaudio[acodec=opus]/bestaudio",
        "quiet": True,
        "no_warnings": True,
        "noplaylist": True,
        "skip_download": True,
        "socket_timeout": max(2, int(timeout_sec)),
        "retries": 1,
        "extractor_retries": 1,
        "extractor_args": {
            "youtube": {
                "player_client": ["android_music", "android", "ios"],
                "skip": ["webpage", "configs"],
            }
        },
    }


def _extract_stream_url_from_info(info: dict) -> str:
    if not isinstance(info, dict):
        return ""
    if "entries" in info and isinstance(info["entries"], list) and info["entries"]:
        info = info["entries"][0] or {}
    stream_url = str(info.get("url") or "")
    if stream_url.startswith("http"):
        return stream_url
    fmts = info.get("formats") or []
    for f in reversed(fmts):
        if isinstance(f, dict) and f.get("acodec") not in (None, "none") and str(f.get("url") or "").startswith("http"):
            return str(f["url"])
    return ""


def _resolve_catalog_track_stream_url(artist: str, title: str, duration_sec: float = 0.0, timeout_sec: int = 3) -> str:
    """Гонка потоков: параллельно YouTube Music / ytsearch1 и SoundCloud scsearch1 — берём ПЕРВЫЙ рабочий поток (<1 сек)."""
    art = (artist or "").strip()
    ttl = (title or "").strip()
    q_ytm = f"{art} {ttl}".strip()
    if not q_ytm:
        return ""

    from concurrent.futures import ThreadPoolExecutor, as_completed

    def _try_youtube_fast() -> str:
        # Сначала быстрый запрос videoId в YouTube Music (songs, ~0.35s)
        vid = ""
        try:
            cands = _search_ytmusic_inner_api(q_ytm, limit=5, timeout_sec=3)
            if not cands:
                cands = _search_ytmusic_via_lib(q_ytm, limit=5)
            best_sc = -10**9
            for sc, m in cands:
                if not m.online_id:
                    continue
                adj = sc
                if duration_sec > 0 and m.duration_sec > 0:
                    diff = abs(m.duration_sec - duration_sec)
                    if diff <= 5:
                        adj += 90
                    elif diff <= 15:
                        adj += 45
                    elif diff > 45:
                        adj -= 70
                if adj > best_sc:
                    best_sc = adj
                    vid = m.online_id
        except Exception:
            vid = ""
        if vid:
            u = _extract_stream_url_fast(vid, "youtube", timeout_sec=timeout_sec)
            if u:
                return u
        # Мгновенный прямой ytsearch1: через мобильный клиент без JS-парсера
        try:
            import yt_dlp  # type: ignore
            q_spec = f"ytsearch1:{art} - {ttl} official audio" if art else f"ytsearch1:{ttl} official audio"
            with yt_dlp.YoutubeDL(_fast_ytdlp_audio_opts(timeout_sec=timeout_sec)) as ydl:
                info = ydl.extract_info(q_spec, download=False)
            return _extract_stream_url_from_info(info)
        except Exception:
            return ""

    def _try_soundcloud_fast() -> str:
        try:
            import yt_dlp  # type: ignore
            q_spec = f"scsearch1:{art} {ttl}".strip()
            with yt_dlp.YoutubeDL(_fast_ytdlp_audio_opts(timeout_sec=timeout_sec)) as ydl:
                info = ydl.extract_info(q_spec, download=False)
            return _extract_stream_url_from_info(info)
        except Exception:
            return ""

    pool = ThreadPoolExecutor(max_workers=2)
    try:
        futs = [
            pool.submit(_try_youtube_fast),
            pool.submit(_try_soundcloud_fast),
        ]
        for fut in as_completed(futs, timeout=max(6, timeout_sec + 4)):
            try:
                res = fut.result()
                if res and res.startswith("http"):
                    return res
            except Exception:
                continue
    except Exception:
        pass
    finally:
        pool.shutdown(wait=False, cancel_futures=True)
    return ""


def _extract_stream_url_fast(source_id: str, online_source: str = "youtube", timeout_sec: int = 3) -> str:
    """Быстрое извлечение прямого аудио-потока (мобильные клиенты android_music/android/ios без медленного JS-парсера)."""
    url = _source_url_for_online(source_id, online_source)
    if not url:
        return ""
    try:
        import yt_dlp  # type: ignore
        with yt_dlp.YoutubeDL(_fast_ytdlp_audio_opts(timeout_sec=timeout_sec)) as ydl:
            info = ydl.extract_info(url, download=False)
        stream_url = _extract_stream_url_from_info(info)
        if stream_url:
            return stream_url
    except Exception:
        pass
    cmd = _find_ytdlp_cli()
    if not cmd:
        return ""
    try:
        proc = subprocess.run(
            cmd + [
                "-f", "bestaudio[ext=m4a]/bestaudio[acodec=opus]/bestaudio",
                "--extractor-args", "youtube:player_client=android_music,android,ios;skip=webpage,configs",
                "--get-url", "--no-playlist", "--no-warnings",
                "--socket-timeout", str(max(2, int(timeout_sec))),
                url,
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=max(6, int(timeout_sec) + 4),
            **_silent_subprocess_kwargs(),
        )
        lines = (proc.stdout or "").strip().splitlines()
        stream_url = lines[0].strip() if lines else ""
        if stream_url.startswith("http"):
            return stream_url
    except Exception:
        pass
    return ""


def _parse_ytdlp_entry_to_meta(d: dict, source_tag: str = "youtube") -> Optional[TrackMeta]:
    if not isinstance(d, dict):
        return None
    raw_id = str(d.get("id") or "").strip()
    web_url = str(d.get("webpage_url") or d.get("url") or "").strip()
    if source_tag == "soundcloud":
        sid = web_url if web_url.startswith("http") else raw_id
        if not sid:
            return None
        path_id = raw_id or str(abs(hash(sid)))
    else:
        sid = raw_id
        if not sid:
            return None
        path_id = sid
    raw_title = str(d.get("title") or sid).strip()
    raw_artist = str(d.get("artist") or d.get("uploader") or d.get("channel") or "YouTube Music").strip()
    clean_title, clean_artist = _clean_studio_track_title(raw_title, raw_artist)
    dur = float(d.get("duration") or 0.0)
    thumbs = d.get("thumbnails") or []
    cov_url = ""
    if isinstance(thumbs, list) and thumbs:
        best_t = thumbs[-1] if isinstance(thumbs[-1], dict) else None
        if best_t and best_t.get("url"):
            cov_url = str(best_t["url"])
    if not cov_url:
        cov_url = str(d.get("thumbnail") or (f"https://i.ytimg.com/vi/{sid}/hqdefault.jpg" if source_tag == "youtube" else ""))
    is_topic = "- topic" in raw_artist.lower()
    alb_label = "Studio Audio" if (is_topic or source_tag == "soundcloud") else "Онлайн-поиск"
    return TrackMeta(
        path=f"online://{source_tag}:{path_id}",
        title=clean_title,
        artist=clean_artist,
        album=alb_label,
        album_artist=clean_artist,
        year="",
        genre="",
        track_number="",
        comment="stream_search",
        fmt="STREAM",
        bitrate_kbps=160 if source_tag == "youtube" else 128,
        sample_rate=48000,
        size_bytes=0,
        duration_sec=dur,
        is_online=True,
        online_source=source_tag,
        online_id=sid,
        cover_url=cov_url,
    )


def _download_online_audio_bg(
    source_id: str,
    out_dir: Path,
    online_source: str = "youtube",
    artist: str = "",
    title: str = "",
    duration_sec: float = 0.0,
) -> str:
    """Скачивает аудио в фоне для локального кэша (поддерживает Deezer/iTunes через точный студийный поток)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    safe_key = re.sub(r"[^a-zA-Z0-9_-]", "_", f"{online_source}_{source_id}")[-48:]
    out_tpl = str(out_dir / f"{safe_key}.%(ext)s")
    if online_source in ("deezer", "itunes"):
        art_t = f"{artist} {title}".strip()
        cand = _search_ytmusic_via_lib(art_t, limit=5) or _search_ytmusic_inner_api(art_t, limit=5, timeout_sec=5)
        if cand:
            cand.sort(key=lambda pair: pair[0] - (abs(pair[1].duration_sec - duration_sec) if duration_sec > 0 and pair[1].duration_sec > 0 else 0), reverse=True)
            url = _source_url_for_online(cand[0][1].online_id, "youtube")
        else:
            return ""
    else:
        url = _source_url_for_online(source_id, online_source)
    try:
        import yt_dlp  # type: ignore
        opts = {
            "format": "bestaudio[ext=m4a]/bestaudio",
            "noplaylist": True,
            "quiet": True,
            "no_warnings": True,
            "socket_timeout": 12,
            "outtmpl": out_tpl,
        }
        with yt_dlp.YoutubeDL(opts) as ydl:
            ydl.download([url])
    except Exception:
        cmd = _find_ytdlp_cli()
        if cmd:
            subprocess.run(
                cmd + ["-f", "bestaudio[ext=m4a]/bestaudio", "--no-playlist", "--quiet", "-o", out_tpl, url],
                capture_output=True,
                timeout=90,
                **_silent_subprocess_kwargs(),
            )
    for cand in out_dir.glob(f"{safe_key}.*"):
        if cand.is_file():
            return str(cand)
    return ""


class _OnlineCoverSignals(QObject):
    coverReady = pyqtSignal(str, str)  # (track_path, local_image_path)


class YtDlpSearchThread(QThread):
    """Быстрый студийный поиск треков без клипов (кириллица + латиница, in-process yt_dlp -> CLI fallback)."""
    resultsReady = pyqtSignal(str, list)
    searchError = pyqtSignal(str, bool)  # (error_text, is_missing_ytdlp)

    def __init__(self, query: str, parent=None) -> None:
        super().__init__(parent)
        self.query = (query or "").strip()

    def _run_ytdlp_query(self, yt_dlp_mod, search_spec: str, source_tag: str) -> List[Tuple[int, dict, str]]:
        opts = {
            "quiet": True,
            "no_warnings": True,
            "extract_flat": "in_playlist",
            "skip_download": True,
            "noplaylist": True,
            "socket_timeout": 8,
            "retries": 1,
        }
        out: List[Tuple[int, dict, str]] = []
        try:
            with yt_dlp_mod.YoutubeDL(opts) as ydl:
                info = ydl.extract_info(search_spec, download=False)
            entries = (info or {}).get("entries") or [] if isinstance(info, dict) else []
            for e in entries:
                if isinstance(e, dict) and (e.get("id") or e.get("url")):
                    out.append((_score_studio_candidate(e, self.query, source_tag), e, source_tag))
        except Exception:
            pass
        return out

    def _finalize_ranked(self, scored: List[Tuple[int, dict, str]]) -> List[TrackMeta]:
        scored.sort(key=lambda x: x[0], reverse=True)
        seen_keys: set = set()
        items: List[TrackMeta] = []
        for _sc, entry, src_tag in scored:
            m = _parse_ytdlp_entry_to_meta(entry, source_tag=src_tag)
            if m is None:
                continue
            dedupe_k = f"{m.artist.lower().strip()}||{m.title.lower().strip()}"
            if dedupe_k in seen_keys or m.path in seen_keys:
                continue
            seen_keys.add(dedupe_k)
            seen_keys.add(m.path)
            items.append(m)
            if len(items) >= 20:
                break
        return items

    def _dedupe_ranked_metas(self, scored_metas: List[Tuple[int, TrackMeta]]) -> List[TrackMeta]:
        scored_metas.sort(key=lambda x: x[0], reverse=True)
        seen: set = set()
        out: List[TrackMeta] = []
        for _sc, m in scored_metas:
            dk = f"{m.artist.lower().strip()}||{m.title.lower().strip()}"
            if dk in seen or m.path in seen:
                continue
            seen.add(dk)
            seen.add(m.path)
            out.append(m)
            if len(out) >= 30:
                break
        return out

    def run(self) -> None:
        if not self.query:
            return
        from concurrent.futures import ThreadPoolExecutor

        # 1) ПАРАЛЛЕЛЬНЫЙ поиск сразу по 3 музыкальным базам за ~0.3 сек:
        #    iTunes RU (включая Jubilee и русских артистов) + iTunes US + Deezer API
        combined_scored: List[Tuple[int, TrackMeta]] = []
        with ThreadPoolExecutor(max_workers=3) as pool:
            f_it_ru = pool.submit(_search_itunes_catalog, self.query, 25, 4, "RU")
            f_it_us = pool.submit(_search_itunes_catalog, self.query, 25, 4, "US")
            f_dz = pool.submit(_search_deezer_catalog, self.query, 25, 4)
            for fut in (f_it_ru, f_it_us, f_dz):
                try:
                    res = fut.result(timeout=5)
                    if res:
                        combined_scored.extend(res)
                except Exception:
                    continue

        merged = self._dedupe_ranked_metas(combined_scored)
        if len(merged) >= 5:
            self.resultsReady.emit(self.query, merged)
            return

        # 2) Фолбэк для редких / андеграундных артистов: параллельно YouTube Music (songs) + SoundCloud
        extra_scored: List[Tuple[int, TrackMeta]] = list(combined_scored)

        def _fetch_sc_fallback() -> List[Tuple[int, TrackMeta]]:
            out_sc: List[Tuple[int, TrackMeta]] = []
            try:
                import yt_dlp  # type: ignore
                for _sc, e, src_tag in self._run_ytdlp_query(yt_dlp, f"scsearch10:{self.query}", "soundcloud"):
                    dur = float(e.get("duration") or 0.0)
                    if _is_junk_song_title(str(e.get("title") or ""), self.query, dur):
                        continue
                    m = _parse_ytdlp_entry_to_meta(e, source_tag=src_tag)
                    if m is not None:
                        out_sc.append((_score_ytmusic_song(m.title, m.artist, m.album, dur, self.query, is_song_source=True), m))
            except Exception:
                pass
            return out_sc

        with ThreadPoolExecutor(max_workers=2) as pool2:
            f_ytm = pool2.submit(
                lambda: _search_ytmusic_via_lib(self.query, limit=20) or _search_ytmusic_inner_api(self.query, limit=20, timeout_sec=4)
            )
            f_sc = pool2.submit(_fetch_sc_fallback)
            for fut in (f_ytm, f_sc):
                try:
                    res = fut.result(timeout=6)
                    if res:
                        extra_scored.extend(res)
                except Exception:
                    continue

        merged_all = self._dedupe_ranked_metas(extra_scored)
        if merged_all:
            self.resultsReady.emit(self.query, merged_all)
            return

        # 3) Запасной вариант: быстрый in-process yt_dlp со строгим фильтром 12 мин и мусорных заголовков
        module_available = False
        last_err = ""
        try:
            import yt_dlp  # type: ignore
            module_available = True
            raw_scored = self._run_ytdlp_query(yt_dlp, f"ytsearch15:{self.query} audio", "youtube")
            filtered_metas: List[Tuple[int, TrackMeta]] = []
            for _sc, e, src_tag in raw_scored:
                dur = float(e.get("duration") or 0.0)
                if _is_junk_song_title(str(e.get("title") or ""), self.query, dur):
                    continue
                m = _parse_ytdlp_entry_to_meta(e, source_tag=src_tag)
                if m is not None:
                    filtered_metas.append((_score_ytmusic_song(m.title, m.artist, m.album, dur, self.query, is_song_source=False), m))
            if filtered_metas:
                self.resultsReady.emit(self.query, self._dedupe_ranked_metas(filtered_metas))
                return
        except ImportError:
            module_available = False
        except Exception as mod_exc:
            last_err = str(mod_exc)

        cmd = _find_ytdlp_cli()
        if not cmd:
            if module_available:
                self.searchError.emit(last_err or "По запросу ничего не найдено в YouTube Music", False)
            else:
                self.searchError.emit("Выполняется фоновая установка yt-dlp...", True)
            return
        try:
            proc = subprocess.run(
                cmd + [f"ytsearch15:{self.query} audio", "--dump-single-json", "--flat-playlist", "--no-warnings", "--quiet", "--socket-timeout", "6"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=14,
                **_silent_subprocess_kwargs(),
            )
            filtered_cli: List[Tuple[int, TrackMeta]] = []
            out_txt = (proc.stdout or "").strip()
            if out_txt.startswith("{"):
                try:
                    data = json.loads(out_txt)
                    for e in (data.get("entries") or []):
                        if not isinstance(e, dict):
                            continue
                        dur = float(e.get("duration") or 0.0)
                        if _is_junk_song_title(str(e.get("title") or ""), self.query, dur):
                            continue
                        m = _parse_ytdlp_entry_to_meta(e, source_tag="youtube")
                        if m is not None:
                            filtered_cli.append((_score_ytmusic_song(m.title, m.artist, m.album, dur, self.query, is_song_source=False), m))
                except Exception:
                    pass
            items = self._dedupe_ranked_metas(filtered_cli)
            if items or proc.returncode == 0:
                self.resultsReady.emit(self.query, items)
            else:
                err_txt = (proc.stderr or "").strip().splitlines()[-1] if (proc.stderr or "").strip() else "Ошибка выполнения yt-dlp"
                self.searchError.emit(err_txt, False)
        except FileNotFoundError:
            self.searchError.emit("Выполняется фоновая установка yt-dlp...", True)
        except Exception as exc:
            self.searchError.emit(str(exc), False)


class YtDlpStreamUrlThread(QThread):
    """Извлекает прямой аудио-URL по нажатию Play: для Deezer/iTunes находит точную официальную студийную аудиодорожку."""
    urlReady = pyqtSignal(str, str)
    urlError = pyqtSignal(str, str)

    def __init__(
        self,
        track_path: str,
        source_id: str,
        parent=None,
        online_source: str = "youtube",
        artist: str = "",
        title: str = "",
        duration_sec: float = 0.0,
    ) -> None:
        super().__init__(parent)
        self.track_path = track_path
        self.source_id = source_id
        self.online_source = online_source or "youtube"
        self.artist = artist or ""
        self.title = title or ""
        self.duration_sec = float(duration_sec or 0.0)

    def run(self) -> None:
        if self.online_source in ("deezer", "itunes"):
            stream_url = _resolve_catalog_track_stream_url(self.artist, self.title, self.duration_sec, timeout_sec=3)
        else:
            stream_url = _extract_stream_url_fast(self.source_id, self.online_source, timeout_sec=3)
        if stream_url:
            self.urlReady.emit(self.track_path, stream_url)
        else:
            self.urlError.emit(self.track_path, "Не удалось найти точную студийную аудиодорожку")


class YtDlpInstallThread(QThread):
    """Автоматическая установка/обновление yt-dlp (pip из исходников или yt-dlp.exe рядом с плеером)."""
    done = pyqtSignal(bool, str)

    def run(self) -> None:
        try:
            if not getattr(sys, "frozen", False):
                proc = subprocess.run(
                    [sys.executable, "-m", "pip", "install", "-U", "yt-dlp"],
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    timeout=120,
                    **_silent_subprocess_kwargs(),
                )
                if proc.returncode == 0:
                    self.done.emit(True, "yt-dlp успешно установлен / обновлён. Повторите поиск.")
                else:
                    msg = (proc.stderr or proc.stdout or "Ошибка pip").strip().splitlines()[-1]
                    self.done.emit(False, f"Не удалось установить yt-dlp: {msg}")
                return
            # В frozen .exe: обновляем локальный yt-dlp.exe или скачиваем официальный бинарник рядом с плеером
            local_bin = get_app_dir() / ("yt-dlp.exe" if os.name == "nt" else "yt-dlp")
            if local_bin.is_file():
                subprocess.run([str(local_bin), "-U"], capture_output=True, timeout=60, **_silent_subprocess_kwargs())
                self.done.emit(True, "yt-dlp обновлён. Повторите поиск.")
                return
            if os.name == "nt":
                dl_url = "https://github.com/yt-dlp/yt-dlp/releases/latest/download/yt-dlp.exe"
                req = urllib.request.Request(dl_url, headers={"User-Agent": "DopamineSpekPlayer/1.0"})
                with urllib.request.urlopen(req, timeout=60) as resp:
                    local_bin.write_bytes(resp.read())
                self.done.emit(True, "yt-dlp.exe загружен рядом с плеером. Повторите поиск.")
                return
            self.done.emit(False, "Установите пакет yt-dlp командой: pip install -U yt-dlp")
        except Exception as exc:
            self.done.emit(False, f"Ошибка установки yt-dlp: {exc}")

class TelethonInstallThread(QThread):
    """Тихая фоновая установка telethon и qrcode (без окна консоли)."""
    done = pyqtSignal(bool, str)

    def run(self) -> None:
        try:
            if getattr(sys, "frozen", False):
                self.done.emit(False, "В готовом .exe telethon и qrcode должны быть встроены при сборке (добавлены в requirements.txt и build.yml).")
                return
            proc = subprocess.run(
                [sys.executable, "-m", "pip", "install", "-U", "telethon", "qrcode"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=150,
                **_silent_subprocess_kwargs(),
            )
            if proc.returncode == 0:
                self.done.emit(True, "Telethon и QR-модуль успешно установлены. Можно войти по QR-коду.")
            else:
                msg = (proc.stderr or proc.stdout or "Ошибка pip").strip().splitlines()[-1]
                self.done.emit(False, f"Не удалось установить telethon: {msg}")
        except Exception as exc:
            self.done.emit(False, f"Ошибка установки telethon: {exc}")


def _is_telethon_available() -> bool:
    try:
        import telethon  # type: ignore  # noqa: F401
        return True
    except Exception:
        return False


def _qr_encode_matrix_pure(text: str) -> List[List[bool]]:
    """Компактный автономный генератор QR-кода (ISO/IEC 18004, Byte, ECC-L, версии 1–6) для tg://login без внешних библиотек."""
    data = text.encode("utf-8")
    # (version, size, total_data_cw, ec_cw_per_block, num_blocks, align_centers)
    specs = [
        (1, 21, 19, 7, 1, []),
        (2, 25, 34, 10, 1, [6, 18]),
        (3, 29, 55, 15, 1, [6, 22]),
        (4, 33, 80, 20, 1, [6, 26]),
        (5, 37, 108, 26, 1, [6, 30]),
        (6, 41, 136, 18, 2, [6, 34]),
    ]
    chosen = None
    for sp in specs:
        # 4 bits mode + 8 bits len + 8*N data bits <= total_data_cw * 8
        if len(data) <= sp[2] - 2:
            chosen = sp
            break
    if chosen is None:
        raise ValueError("QR payload too long for built-in V1-V6 encoder")
    _ver, size, total_data_cw, ec_cw, num_blocks, aligns = chosen

    # GF(256) с примитивным полиномом 0x11D
    exp = [0] * 512
    log = [0] * 256
    val = 1
    for i in range(255):
        exp[i] = val
        log[val] = i
        val <<= 1
        if val & 0x100:
            val ^= 0x11D
    for i in range(255, 512):
        exp[i] = exp[i - 255]

    def _gf_mul(a: int, b: int) -> int:
        return 0 if (a == 0 or b == 0) else exp[log[a] + log[b]]

    def _poly_mul(p: List[int], q: List[int]) -> List[int]:
        out = [0] * (len(p) + len(q) - 1)
        for i, pi in enumerate(p):
            for j, qj in enumerate(q):
                out[i + j] ^= _gf_mul(pi, qj)
        return out

    def _rs_encode(msg: List[int], n_ec: int) -> List[int]:
        gen = [1]
        for i in range(n_ec):
            gen = _poly_mul(gen, [1, exp[i]])
        buf = list(msg) + [0] * n_ec
        for i in range(len(msg)):
            coef = buf[i]
            if coef != 0:
                for j in range(1, len(gen)):
                    buf[i + j] ^= _gf_mul(gen[j], coef)
        return buf[len(msg):]

    # Кодирование битового потока
    bits: List[int] = []

    def _push(v: int, n: int) -> None:
        for i in range(n - 1, -1, -1):
            bits.append((v >> i) & 1)

    _push(0b0100, 4)  # Byte mode
    _push(len(data), 8)
    for b in data:
        _push(b, 8)
    term_len = min(4, total_data_cw * 8 - len(bits))
    _push(0, term_len)
    while len(bits) % 8 != 0:
        bits.append(0)
    cw: List[int] = []
    for i in range(0, len(bits), 8):
        byte_v = 0
        for b in bits[i:i + 8]:
            byte_v = (byte_v << 1) | b
        cw.append(byte_v)
    pad_seq = (0xEC, 0x11)
    pi = 0
    while len(cw) < total_data_cw:
        cw.append(pad_seq[pi % 2])
        pi += 1

    # Разбиение на блоки + RS ECC + чередование
    blk_sz = total_data_cw // num_blocks
    data_blocks = [cw[i * blk_sz:(i + 1) * blk_sz] for i in range(num_blocks)]
    ecc_blocks = [_rs_encode(b, ec_cw) for b in data_blocks]
    final_cw: List[int] = []
    for i in range(blk_sz):
        for b in data_blocks:
            final_cw.append(b[i])
    for i in range(ec_cw):
        for eb in ecc_blocks:
            final_cw.append(eb[i])

    # Размещение функциональных паттернов
    mod: List[List[Optional[bool]]] = [[None] * size for _ in range(size)]
    is_func = [[False] * size for _ in range(size)]

    def _set_func(r: int, c: int, dark: bool) -> None:
        if 0 <= r < size and 0 <= c < size:
            mod[r][c] = dark
            is_func[r][c] = True

    def _place_finder(r0: int, c0: int) -> None:
        for dr in range(-1, 8):
            for dc in range(-1, 8):
                r, c = r0 + dr, c0 + dc
                if not (0 <= r < size and 0 <= c < size):
                    continue
                if 0 <= dr <= 6 and 0 <= dc <= 6:
                    dark = (dr in (0, 6) or dc in (0, 6) or (2 <= dr <= 4 and 2 <= dc <= 4))
                else:
                    dark = False
                _set_func(r, c, dark)

    _place_finder(0, 0)
    _place_finder(0, size - 7)
    _place_finder(size - 7, 0)

    # Alignment patterns
    for ar in aligns:
        for ac in aligns:
            if (ar == 6 and ac == 6) or (ar == 6 and ac == size - 7) or (ar == size - 7 and ac == 6):
                continue
            for dr in range(-2, 3):
                for dc in range(-2, 3):
                    dark = max(abs(dr), abs(dc)) in (0, 2)
                    _set_func(ar + dr, ac + dc, dark)

    # Timing patterns
    for i in range(8, size - 8):
        _set_func(6, i, (i % 2 == 0))
        _set_func(i, 6, (i % 2 == 0))

    # Reserve format info areas
    for i in range(9):
        if i != 6:
            _set_func(8, i, False)
            _set_func(i, 8, False)
    for i in range(8):
        _set_func(8, size - 1 - i, False)
    for i in range(7):
        _set_func(size - 1 - i, 8, False)

    # Dark module (всегда тёмный модуль на (size - 8, 8) согласно ISO/IEC 18004)
    _set_func(size - 8, 8, True)

    # Заполнение данными (зигзаг снизу вверх)
    data_bits: List[int] = []
    for byte_v in final_cw:
        for b in range(7, -1, -1):
            data_bits.append((byte_v >> b) & 1)
    bit_idx = 0
    upward = True
    c = size - 1
    while c > 0:
        if c == 6:
            c -= 1
        rows = range(size - 1, -1, -1) if upward else range(size)
        for r in rows:
            for dc in (0, -1):
                cc = c + dc
                if not is_func[r][cc]:
                    dark = bool(data_bits[bit_idx]) if bit_idx < len(data_bits) else False
                    bit_idx += 1
                    mod[r][cc] = dark
        upward = not upward
        c -= 2

    def _mask_cond(m: int, r: int, cc: int) -> bool:
        if m == 0: return (r + cc) % 2 == 0
        if m == 1: return r % 2 == 0
        if m == 2: return cc % 3 == 0
        if m == 3: return (r + cc) % 3 == 0
        if m == 4: return ((r // 2) + (cc // 3)) % 2 == 0
        if m == 5: return ((r * cc) % 2 + (r * cc) % 3) == 0
        if m == 6: return (((r * cc) % 2 + (r * cc) % 3) % 2) == 0
        return (((r + cc) % 2 + (r * cc) % 3) % 2) == 0

    def _format_bits_ecc_l(mask_id: int) -> int:
        d = (0b01 << 3) | mask_id  # ECC-L = 01
        v = d << 10
        gen = 0b10100110111
        for i in range(14, 9, -1):
            if (v >> i) & 1:
                v ^= gen << (i - 10)
        return ((d << 10) | v) ^ 0b101010000010010

    def _apply_format(grid: List[List[bool]], mask_id: int) -> None:
        fmt = _format_bits_ecc_l(mask_id)
        for i in range(6):
            grid[8][i] = bool((fmt >> (14 - i)) & 1)
        grid[8][7] = bool((fmt >> 8) & 1)
        grid[8][8] = bool((fmt >> 7) & 1)
        grid[7][8] = bool((fmt >> 6) & 1)
        for i in range(6):
            grid[5 - i][8] = bool((fmt >> (5 - i)) & 1)
        for i in range(7):
            grid[size - 1 - i][8] = bool((fmt >> (14 - i)) & 1)
        for i in range(8):
            grid[8][size - 8 + i] = bool((fmt >> (7 - i)) & 1)
        grid[size - 8][8] = True

    def _penalty(grid: List[List[bool]]) -> int:
        score = 0
        for r in range(size):
            run = 1
            for cc in range(1, size):
                if grid[r][cc] == grid[r][cc - 1]:
                    run += 1
                    if run == 5:
                        score += 3
                    elif run > 5:
                        score += 1
                else:
                    run = 1
        for cc in range(size):
            run = 1
            for r in range(1, size):
                if grid[r][cc] == grid[r - 1][cc]:
                    run += 1
                    if run == 5:
                        score += 3
                    elif run > 5:
                        score += 1
                else:
                    run = 1
        for r in range(size - 1):
            for cc in range(size - 1):
                v = grid[r][cc]
                if v == grid[r][cc + 1] == grid[r + 1][cc] == grid[r + 1][cc + 1]:
                    score += 3
        pat1 = [True, False, True, True, True, False, True, False, False, False, False]
        pat2 = [False, False, False, False, True, False, True, True, True, False, True]
        for r in range(size):
            row = grid[r]
            for cc in range(size - 10):
                sl = row[cc:cc + 11]
                if sl == pat1 or sl == pat2:
                    score += 40
        for cc in range(size):
            col = [grid[r][cc] for r in range(size)]
            for r in range(size - 10):
                sl = col[r:r + 11]
                if sl == pat1 or sl == pat2:
                    score += 40
        dark_cnt = sum(1 for r in range(size) for cc in range(size) if grid[r][cc])
        pct = dark_cnt * 100 // (size * size)
        score += min(abs(pct - 50) // 5, abs(pct - 50 + 4) // 5) * 10
        return score

    best_grid: Optional[List[List[bool]]] = None
    best_score = 10**9
    for m_id in range(8):
        cand = [
            [
                bool(mod[r][cc]) if is_func[r][cc] else (bool(mod[r][cc]) ^ _mask_cond(m_id, r, cc))
                for cc in range(size)
            ]
            for r in range(size)
        ]
        _apply_format(cand, m_id)
        sc = _penalty(cand)
        if sc < best_score:
            best_score = sc
            best_grid = cand
    assert best_grid is not None
    return best_grid


def _render_qr_pixmap(data: str, target_px: int = 232) -> Optional[QPixmap]:
    """Рисует чёткий чёрно-белый QR-код с белой рамкой (сначала qrcode, при отсутствии — встроенный ISO-генератор)."""
    matrix: Optional[List[List[bool]]] = None
    quiet = 4
    try:
        import qrcode  # type: ignore
        qr = qrcode.QRCode(
            version=None,
            error_correction=qrcode.constants.ERROR_CORRECT_L,
            box_size=1,
            border=quiet,
        )
        qr.add_data(data)
        qr.make(fit=True)
        matrix = [[bool(cell) for cell in row] for row in qr.get_matrix()]
        quiet = 0  # уже включена в get_matrix()
    except Exception:
        try:
            matrix = _qr_encode_matrix_pure(data)
            quiet = 4
        except Exception:
            return None
    if not matrix:
        return None
    n = len(matrix)
    total_mods = n + quiet * 2
    mod_px = max(2, target_px // max(1, total_mods))
    draw_sz = total_mods * mod_px
    pm = QPixmap(target_px, target_px)
    pm.fill(QColor("#FFFFFF"))
    painter = QPainter(pm)
    painter.setRenderHint(QPainter.RenderHint.Antialiasing, False)
    painter.setPen(Qt.PenStyle.NoPen)
    painter.setBrush(QColor("#000000"))
    off = (target_px - draw_sz) // 2
    for r, row in enumerate(matrix):
        y = off + (r + quiet) * mod_px
        for c, is_dark in enumerate(row):
            if is_dark:
                painter.drawRect(off + (c + quiet) * mod_px, y, mod_px, mod_px)
    painter.end()
    return pm


_TG_COVER_CACHE: "OrderedDict[str, bytes]" = OrderedDict()
_TG_COVER_LOCK = threading.Lock()


def _fetch_tg_cover_bytes(artist: str, title: str, album: str = "") -> bytes:
    """Подтягивает квадратную обложку альбома по артисту/треку через Deezer API с фолбэком на iTunes API."""
    q_parts = [p.strip() for p in (artist, title or album) if p and p.strip()]
    query = " ".join(q_parts).strip()
    if not query:
        return b""
    ck = query.lower()
    with _TG_COVER_LOCK:
        hit = _TG_COVER_CACHE.get(ck)
        if hit is not None:
            _TG_COVER_CACHE.move_to_end(ck)
            return hit

    headers = {"User-Agent": "DopamineSpekPlayer/1.2"}
    img_url = ""

    # 1) Deezer API
    try:
        u = "https://api.deezer.com/search?" + urllib.parse.urlencode({"q": query, "limit": "1"})
        req = urllib.request.Request(u, headers=headers)
        with urllib.request.urlopen(req, timeout=5) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
        arr = data.get("data") or []
        if arr and isinstance(arr[0], dict):
            alb = arr[0].get("album") or {}
            img_url = str(alb.get("cover_medium") or alb.get("cover_big") or alb.get("cover") or "").strip()
    except Exception:
        pass

    # 2) Фолбэк: iTunes Search API (RU -> US)
    if not img_url:
        for country in ("RU", "US"):
            try:
                u = "https://itunes.apple.com/search?" + urllib.parse.urlencode({
                    "term": query, "media": "music", "entity": "song", "limit": "1", "country": country
                })
                req = urllib.request.Request(u, headers=headers)
                with urllib.request.urlopen(req, timeout=5) as resp:
                    data = json.loads(resp.read().decode("utf-8", errors="replace"))
                arr = data.get("results") or []
                if arr and isinstance(arr[0], dict):
                    raw_art = str(arr[0].get("artworkUrl100") or "").strip()
                    if raw_art:
                        img_url = raw_art.replace("100x100bb", "300x300bb")
                        break
            except Exception:
                continue

    img_bytes = b""
    if img_url:
        try:
            req = urllib.request.Request(img_url, headers=headers)
            with urllib.request.urlopen(req, timeout=6) as resp:
                img_bytes = resp.read()
        except Exception:
            img_bytes = b""

    with _TG_COVER_LOCK:
        _TG_COVER_CACHE[ck] = img_bytes
        _TG_COVER_CACHE.move_to_end(ck)
        while len(_TG_COVER_CACHE) > 250:
            _TG_COVER_CACHE.popitem(last=False)
    return img_bytes


def _parse_tg_bot_item(raw_title: str, raw_desc: str, doc=None) -> dict:
    """Разбирает метаданные результата @DeezerMusicBot (артист, трек, альбом, длительность, качество)."""
    title = (raw_title or "").strip()
    desc = (raw_desc or "").strip()
    artist = ""
    album = ""
    dur_sec = 0
    quality = "320 kbps"

    blob = f"{title} {desc}".lower()
    if "flac" in blob:
        quality = "FLAC"

    # Попытка взять точные поля из DocumentAttributeAudio Telegram
    if doc is not None:
        mime = str(getattr(doc, "mime_type", "") or "").lower()
        if "flac" in mime:
            quality = "FLAC"
        for attr in (getattr(doc, "attributes", None) or []):
            cls_name = type(attr).__name__
            if cls_name == "DocumentAttributeAudio":
                at = str(getattr(attr, "title", "") or "").strip()
                ap = str(getattr(attr, "performer", "") or "").strip()
                ad = int(getattr(attr, "duration", 0) or 0)
                if at:
                    title = at
                if ap:
                    artist = ap
                if ad > 0:
                    dur_sec = ad
            elif cls_name == "DocumentAttributeFilename":
                fn = str(getattr(attr, "file_name", "") or "").lower()
                if fn.endswith(".flac"):
                    quality = "FLAC"

    # Вытаскиваем длительность вида 03:45 из описания или заголовка
    if dur_sec <= 0:
        m_dur = re.search(r"\b(\d{1,2}):(\d{2})\b", f"{desc} {title}")
        if m_dur:
            dur_sec = int(m_dur.group(1)) * 60 + int(m_dur.group(2))

    # Разбор "Artist - Title" / "Artist — Title"
    if not artist:
        for sep in (" — ", " – ", " - "):
            if sep in title:
                p1, p2 = title.split(sep, 1)
                if p1.strip() and p2.strip():
                    artist, title = p1.strip(), p2.strip()
                    break

    # Разбор описания (часто "Artist · Album · 03:45" или "Artist\nAlbum")
    if desc:
        parts = [x.strip() for x in re.split(r"[\n·•|]+", desc) if x.strip()]
        cleaned_parts = []
        for p in parts:
            pl = p.lower()
            if re.fullmatch(r"\d{1,2}:\d{2}", p):
                continue
            if pl in ("flac", "mp3", "320 kbps", "320kbps", "128 kbps", "320 kbps / flac", "@deezermusicbot"):
                continue
            cleaned_parts.append(p)
        if not artist and cleaned_parts:
            artist = cleaned_parts[0]
            if len(cleaned_parts) > 1:
                album = cleaned_parts[1]
        elif cleaned_parts:
            for cp in cleaned_parts:
                if cp.lower() != artist.lower() and cp.lower() != title.lower():
                    album = cp
                    break

    # Чистим возможный суффикс длительности из названия
    title = re.sub(r"\s*[-–—]?\s*\(\d{1,2}:\d{2}\)\s*$", "", title).strip() or "Трек"
    artist = artist or "@DeezerMusicBot"
    dur_str = f"{dur_sec // 60}:{dur_sec % 60:02d}" if dur_sec > 0 else "—"
    return {
        "title": title,
        "artist": artist,
        "album": album,
        "duration_sec": dur_sec,
        "duration_str": dur_str,
        "quality": quality,
        "desc": desc or f"{artist} · {quality}",
    }


class _DeezerTgSignals(QObject):
    statusChanged = pyqtSignal(str, bool)          # (text, is_error)
    authStateChanged = pyqtSignal(bool, str)       # (authorized, display_name)
    codeSent = pyqtSignal(str)                     # info text
    qrUpdated = pyqtSignal(str, int)               # (tg_login_url, expires_in_sec)
    qrNeedsPassword = pyqtSignal(str)              # 2FA prompt after QR scan
    qrExpired = pyqtSignal(str)                    # QR loop stopped / expired
    resultsReady = pyqtSignal(list)                # list of structured dicts
    coverReady = pyqtSignal(str, bytes)            # (cover_key, image_bytes)
    downloadProgress = pyqtSignal(str, int, str)   # (queue_id, percent, status_text)
    downloadFinished = pyqtSignal(str, str, str)   # (queue_id, saved_path, display_title)
    downloadFailed = pyqtSignal(str, str)          # (queue_id, error_text)


class _DeezerTgBackend:
    """Фоновый Telethon-клиент в отдельном потоке с asyncio loop (нулевая нагрузка пока выключен)."""

    BOT_USERNAME = "DeezerMusicBot"

    def __init__(self, session_path: Path, signals: _DeezerTgSignals) -> None:
        self.session_path = session_path
        self.signals = signals
        self._loop = None
        self._thread: Optional[threading.Thread] = None
        self._client = None
        self._api_id: int = 0
        self._api_hash: str = ""
        self._phone: str = ""
        self._phone_code_hash: str = ""
        self._inline_results: list = []
        self._last_bot_msg = None
        self._qr_task = None
        self._dl_queue = None
        self._dl_worker_task = None
        self._ready = threading.Event()

    def _ensure_loop(self) -> None:
        if self._thread and self._thread.is_alive() and self._loop is not None:
            return
        self._ready.clear()

        def _runner() -> None:
            import asyncio
            loop = asyncio.new_event_loop()
            asyncio.set_event_loop(loop)
            self._loop = loop
            self._ready.set()
            try:
                loop.run_forever()
            finally:
                try:
                    pending = asyncio.all_tasks(loop)
                    for t in pending:
                        t.cancel()
                    if pending:
                        loop.run_until_complete(asyncio.gather(*pending, return_exceptions=True))
                except Exception:
                    pass
                loop.close()

        self._thread = threading.Thread(target=_runner, daemon=True)
        self._thread.start()
        self._ready.wait(timeout=5)

    def _submit(self, coro) -> None:
        import asyncio
        self._ensure_loop()
        if self._loop is not None:
            asyncio.run_coroutine_threadsafe(coro, self._loop)

    def stop(self) -> None:
        if self._loop is None:
            return
        try:
            import asyncio
            if self._qr_task is not None and not self._qr_task.done():
                self._loop.call_soon_threadsafe(self._qr_task.cancel)
            if self._dl_worker_task is not None and not self._dl_worker_task.done():
                self._loop.call_soon_threadsafe(self._dl_worker_task.cancel)
            if self._client is not None:
                fut = asyncio.run_coroutine_threadsafe(self._client.disconnect(), self._loop)
                try:
                    fut.result(timeout=2)
                except Exception:
                    pass
            self._loop.call_soon_threadsafe(self._loop.stop)
        except Exception:
            pass

    @staticmethod
    def _format_user_label(me) -> str:
        uname = str(getattr(me, "username", "") or "").strip()
        fname = str(getattr(me, "first_name", "") or "").strip()
        if uname:
            return f"@{uname}"
        if fname:
            return fname
        return "Telegram"

    async def _ensure_client(self, api_id: int, api_hash: str):
        from telethon import TelegramClient  # type: ignore
        if self._client is not None and self._api_id == api_id and self._api_hash == api_hash:
            if not self._client.is_connected():
                await self._client.connect()
            return self._client
        if self._client is not None:
            try:
                await self._client.disconnect()
            except Exception:
                pass
        self._api_id = int(api_id)
        self._api_hash = str(api_hash).strip()
        sess_base = str(self.session_path)
        if sess_base.endswith(".session"):
            sess_base = sess_base[:-8]
        self._client = TelegramClient(sess_base, self._api_id, self._api_hash)
        await self._client.connect()
        return self._client

    def check_session(self, api_id: int, api_hash: str) -> None:
        if not api_id or not api_hash or not _is_telethon_available():
            return
        self._submit(self._coro_check_session(api_id, api_hash))

    async def _coro_check_session(self, api_id: int, api_hash: str) -> None:
        try:
            client = await self._ensure_client(api_id, api_hash)
            if await client.is_user_authorized():
                me = await client.get_me()
                label = self._format_user_label(me)
                self.signals.authStateChanged.emit(True, label)
                self.signals.statusChanged.emit("Сессия Telegram активна. Можно искать и скачивать треки.", False)
            else:
                self.signals.authStateChanged.emit(False, "")
        except Exception as exc:
            self.signals.authStateChanged.emit(False, "")
            self.signals.statusChanged.emit(f"Ошибка проверки сессии: {exc}", True)

    def start_qr_login(self, api_id: int, api_hash: str) -> None:
        self._submit(self._coro_start_qr_login(api_id, api_hash))

    def cancel_qr_login(self) -> None:
        if self._loop is None:
            return
        if self._qr_task is not None and not self._qr_task.done():
            try:
                self._loop.call_soon_threadsafe(self._qr_task.cancel)
            except Exception:
                pass

    async def _coro_start_qr_login(self, api_id: int, api_hash: str) -> None:
        import asyncio
        if self._qr_task is not None and not self._qr_task.done():
            self._qr_task.cancel()
            try:
                await self._qr_task
            except Exception:
                pass
        self._qr_task = asyncio.current_task()
        try:
            from telethon.errors import SessionPasswordNeededError  # type: ignore
            self.signals.statusChanged.emit("Генерация QR-кода входа в Telegram...", False)
            client = await self._ensure_client(api_id, api_hash)
            if await client.is_user_authorized():
                me = await client.get_me()
                self.signals.authStateChanged.emit(True, self._format_user_label(me))
                self.signals.statusChanged.emit("Вы уже подключены к Telegram!", False)
                return

            qr_login = await client.qr_login()
            for attempt in range(12):  # Автообновление токена (~6 минут ожидания)
                try:
                    exp_ts = qr_login.expires.timestamp() if getattr(qr_login, "expires", None) else (time.time() + 30)
                    wait_sec = max(8, min(45, int(exp_ts - time.time())))
                except Exception:
                    wait_sec = 30
                self.signals.qrUpdated.emit(str(qr_login.url), wait_sec)
                self.signals.statusChanged.emit("Отсканируйте QR-код в Telegram: Настройки → Устройства → Подключить устройство.", False)
                try:
                    await qr_login.wait(timeout=wait_sec)
                    me = await client.get_me()
                    label = self._format_user_label(me)
                    self.signals.authStateChanged.emit(True, label)
                    self.signals.statusChanged.emit(f"Подключён: {label}. Сессия tg_deezer.session сохранена.", False)
                    return
                except asyncio.TimeoutError:
                    if attempt < 11:
                        await qr_login.recreate()
                        continue
                    self.signals.qrExpired.emit("Время ожидания QR-кода истекло. Нажмите «Показать QR-код» снова.")
                    return
                except SessionPasswordNeededError:
                    self.signals.qrNeedsPassword.emit("QR-код принят! Введите облачный пароль 2FA и нажмите «Подтвердить 2FA».")
                    self.signals.statusChanged.emit("Включена двухфакторная аутентификация (2FA). Введите облачный пароль.", False)
                    return
        except asyncio.CancelledError:
            return
        except Exception as exc:
            self.signals.qrExpired.emit(f"Не удалось выполнить вход по QR-коду: {exc}")
            self.signals.statusChanged.emit(f"Ошибка QR-входа: {exc}", True)

    def submit_qr_password(self, password: str) -> None:
        self._submit(self._coro_submit_qr_password(password))

    async def _coro_submit_qr_password(self, password: str) -> None:
        try:
            if self._client is None:
                self.signals.statusChanged.emit("Сначала отсканируйте QR-код.", True)
                return
            await self._client.sign_in(password=password.strip())
            me = await self._client.get_me()
            label = self._format_user_label(me)
            self.signals.authStateChanged.emit(True, label)
            self.signals.statusChanged.emit(f"Подключён: {label}. Сессия tg_deezer.session сохранена.", False)
        except Exception as exc:
            self.signals.statusChanged.emit(f"Неверный пароль 2FA или ошибка входа: {exc}", True)

    def send_code(self, api_id: int, api_hash: str, phone: str) -> None:
        self.cancel_qr_login()
        self._submit(self._coro_send_code(api_id, api_hash, phone))

    async def _coro_send_code(self, api_id: int, api_hash: str, phone: str) -> None:
        try:
            self.signals.statusChanged.emit("Отправка кода подтверждения в Telegram...", False)
            client = await self._ensure_client(api_id, api_hash)
            if await client.is_user_authorized():
                me = await client.get_me()
                self.signals.authStateChanged.emit(True, self._format_user_label(me))
                self.signals.statusChanged.emit("Вы уже авторизованы!", False)
                return
            self._phone = phone.strip()
            sent = await client.send_code_request(self._phone)
            self._phone_code_hash = sent.phone_code_hash
            self.signals.codeSent.emit("Код отправлен в приложение Telegram (или SMS). Введите его ниже и нажмите «Войти».")
            self.signals.statusChanged.emit("Код отправлен в Telegram.", False)
        except Exception as exc:
            self.signals.statusChanged.emit(f"Не удалось отправить код: {exc}", True)

    def sign_in(self, code: str, password: str = "") -> None:
        self._submit(self._coro_sign_in(code, password))

    async def _coro_sign_in(self, code: str, password: str) -> None:
        try:
            from telethon.errors import SessionPasswordNeededError  # type: ignore
            if self._client is None:
                self.signals.statusChanged.emit("Сначала нажмите «Отправить код».", True)
                return
            self.signals.statusChanged.emit("Вход в аккаунт Telegram...", False)
            try:
                await self._client.sign_in(phone=self._phone, code=code.strip(), phone_code_hash=self._phone_code_hash)
            except SessionPasswordNeededError:
                if not password.strip():
                    self.signals.statusChanged.emit("Включена двухфакторная аутентификация (2FA). Введите облачный пароль и нажмите «Войти».", True)
                    return
                await self._client.sign_in(password=password.strip())
            me = await self._client.get_me()
            label = self._format_user_label(me)
            self.signals.authStateChanged.emit(True, label)
            self.signals.statusChanged.emit(f"Подключён: {label}. Сессия tg_deezer.session сохранена.", False)
        except Exception as exc:
            self.signals.statusChanged.emit(f"Ошибка входа: {exc}", True)

    def logout(self) -> None:
        self.cancel_qr_login()
        self._submit(self._coro_logout())

    async def _coro_logout(self) -> None:
        try:
            if self._client is not None:
                await self._client.log_out()
                self._client = None
        except Exception:
            pass
        try:
            if self.session_path.exists():
                self.session_path.unlink()
        except Exception:
            pass
        self.signals.authStateChanged.emit(False, "")
        self.signals.statusChanged.emit("Вы вышли из аккаунта Telegram.", False)

    def search(self, query: str) -> None:
        self._submit(self._coro_search(query))

    async def _coro_search(self, query: str) -> None:
        import asyncio
        try:
            if self._client is None or not await self._client.is_user_authorized():
                self.signals.statusChanged.emit("Сначала выполните вход в Telegram.", True)
                return
            q = query.strip()
            self.signals.statusChanged.emit(f"Поиск «{q}» через @{self.BOT_USERNAME}...", False)
            items: List[dict] = []
            # 1) Быстрый inline-поиск @DeezerMusicBot <запрос>
            try:
                inline = await self._client.inline_query(self.BOT_USERNAME, q)
                self._inline_results = list(inline or [])
                for idx, res in enumerate(self._inline_results[:20]):
                    ttl = str(getattr(res, "title", "") or f"Результат {idx + 1}").strip()
                    desc = str(getattr(res, "description", "") or "").strip()
                    doc = getattr(res, "document", None) or getattr(getattr(res, "result", None), "document", None)
                    parsed = _parse_tg_bot_item(ttl, desc, doc=doc)
                    parsed["kind"] = "inline"
                    parsed["idx"] = idx
                    items.append(parsed)
            except Exception:
                self._inline_results = []

            # 2) Fallback: отправка запроса напрямую в чат бота и чтение кнопок клавиатуры
            if not items:
                bot_entity = await self._client.get_entity(self.BOT_USERNAME)
                sent_msg = await self._client.send_message(bot_entity, q)
                reply = None
                for _ in range(18):
                    await asyncio.sleep(0.5)
                    msgs = await self._client.get_messages(bot_entity, limit=4)
                    for m in msgs:
                        if m.id > sent_msg.id and (m.reply_markup or m.audio or m.document):
                            reply = m
                            break
                    if reply is not None:
                        break
                if reply is not None:
                    self._last_bot_msg = reply
                    if reply.reply_markup and hasattr(reply.reply_markup, "rows"):
                        for ri, row in enumerate(reply.reply_markup.rows):
                            for ci, btn in enumerate(row.buttons):
                                btxt = str(getattr(btn, "text", "") or "").strip()
                                if not btxt or btxt in ("<", ">", "<<", ">>", "×", "X", "⬅️", "➡️", "◀️", "▶️"):
                                    continue
                                parsed = _parse_tg_bot_item(btxt, "@DeezerMusicBot")
                                parsed["kind"] = "button"
                                parsed["row"] = ri
                                parsed["col"] = ci
                                items.append(parsed)
                    elif reply.audio or reply.document:
                        doc = reply.audio or reply.document
                        parsed = _parse_tg_bot_item(q, "Готовый аудиофайл", doc=doc)
                        parsed["kind"] = "direct_msg"
                        parsed["msg_id"] = reply.id
                        items.append(parsed)
            self.signals.resultsReady.emit(items)
            if items:
                self.signals.statusChanged.emit(f"Найдено {len(items)} позиций в @{self.BOT_USERNAME}. Нажмите «Скачать» или отметьте галочками.", False)
            else:
                self.signals.statusChanged.emit(f"@{self.BOT_USERNAME} не вернул результатов по запросу «{q}».", True)
        except Exception as exc:
            self.signals.statusChanged.emit(f"Ошибка поиска в @{self.BOT_USERNAME}: {exc}", True)

    def enqueue_download(self, queue_id: str, item: dict, dest_dir: str) -> None:
        self._submit(self._coro_enqueue_download(queue_id, item, dest_dir))

    async def _coro_enqueue_download(self, queue_id: str, item: dict, dest_dir: str) -> None:
        import asyncio
        if self._dl_queue is None:
            self._dl_queue = asyncio.Queue()
        await self._dl_queue.put((queue_id, item, dest_dir))
        if self._dl_worker_task is None or self._dl_worker_task.done():
            self._dl_worker_task = asyncio.create_task(self._coro_download_worker())

    async def _coro_download_worker(self) -> None:
        import asyncio
        while self._dl_queue is not None:
            try:
                queue_id, item, dest_dir = await asyncio.wait_for(self._dl_queue.get(), timeout=30.0)
            except asyncio.TimeoutError:
                return
            except asyncio.CancelledError:
                return
            try:
                await self._coro_download(queue_id, item, dest_dir)
            finally:
                self._dl_queue.task_done()

    async def _wait_for_bot_audio(self, bot_entity, after_id: int, timeout_s: int = 60):
        import asyncio
        elapsed = 0.0
        clicked_quality = False
        while elapsed < timeout_s:
            await asyncio.sleep(0.8)
            elapsed += 0.8
            msgs = await self._client.get_messages(bot_entity, limit=6)
            for m in msgs:
                if m.id <= after_id:
                    continue
                if m.audio or (m.document and str(getattr(m.document, "mime_type", "") or "").startswith("audio")):
                    return m
                if not clicked_quality and m.reply_markup and hasattr(m.reply_markup, "rows"):
                    preferred = None
                    for ri, row in enumerate(m.reply_markup.rows):
                        for ci, btn in enumerate(row.buttons):
                            bt = str(getattr(btn, "text", "") or "").lower()
                            if "flac" in bt:
                                preferred = (m, ri, ci)
                                break
                            if "320" in bt and preferred is None:
                                preferred = (m, ri, ci)
                        if preferred is not None and "flac" in str(getattr(preferred[0].reply_markup.rows[preferred[1]].buttons[preferred[2]], "text", "") or "").lower():
                            break
                    if preferred is not None:
                        clicked_quality = True
                        try:
                            await preferred[0].click(preferred[1], preferred[2])
                        except Exception:
                            pass
        return None

    async def _coro_download(self, queue_id: str, item: dict, dest_dir: str) -> None:
        try:
            target_dir = Path(dest_dir) if dest_dir else (get_app_dir() / "Downloads")
            target_dir.mkdir(parents=True, exist_ok=True)
            title = str(item.get("title") or "Трек")
            artist = str(item.get("artist") or "")
            display_title = f"{artist} — {title}" if (artist and not artist.startswith("@")) else title
            self.signals.downloadProgress.emit(queue_id, 5, "Запрос файла у @DeezerMusicBot...")

            bot_entity = await self._client.get_entity(self.BOT_USERNAME)
            last_msgs = await self._client.get_messages(bot_entity, limit=1)
            after_id = last_msgs[0].id if last_msgs else 0

            audio_msg = None
            kind = item.get("kind")
            if kind == "inline":
                idx = int(item.get("idx", 0))
                if 0 <= idx < len(self._inline_results):
                    res = self._inline_results[idx]
                    await res.click(bot_entity)
                    self.signals.downloadProgress.emit(queue_id, 10, "Ожидание аудиофайла...")
                    audio_msg = await self._wait_for_bot_audio(bot_entity, after_id, timeout_s=65)
            elif kind == "button" and self._last_bot_msg is not None:
                await self._last_bot_msg.click(int(item.get("row", 0)), int(item.get("col", 0)))
                self.signals.downloadProgress.emit(queue_id, 10, "Ожидание аудиофайла...")
                audio_msg = await self._wait_for_bot_audio(bot_entity, after_id, timeout_s=65)
            elif kind == "direct_msg":
                m = await self._client.get_messages(bot_entity, ids=int(item.get("msg_id", 0)))
                if m and (m.audio or m.document):
                    audio_msg = m

            if audio_msg is None:
                msg = f"Тайм-аут ожидания файла «{display_title}» от @{self.BOT_USERNAME}."
                self.signals.downloadFailed.emit(queue_id, msg)
                self.signals.statusChanged.emit(msg, True)
                return

            last_emit = [0.0, -1]

            def _progress_cb(current: int, total: int) -> None:
                now = time.monotonic()
                real_pct = int(min(100, max(0, (current * 100) / max(1, total)))) if total else 50
                bar_pct = int(min(99, max(12, 12 + int(real_pct * 0.87))))
                if (now - last_emit[0]) >= 0.12 or (real_pct - last_emit[1]) >= 3 or real_pct >= 100:
                    last_emit[0] = now
                    last_emit[1] = real_pct
                    self.signals.downloadProgress.emit(queue_id, bar_pct, f"Скачивается {real_pct}%")

            self.signals.downloadProgress.emit(queue_id, 12, "Скачивается 0%")
            saved_path = await self._client.download_media(
                audio_msg, file=str(target_dir), progress_callback=_progress_cb
            )
            if saved_path and os.path.isfile(saved_path):
                self.signals.downloadProgress.emit(queue_id, 100, "Готово · добавлено в «Треки»")
                self.signals.downloadFinished.emit(queue_id, str(os.path.normpath(saved_path)), display_title)
            else:
                msg = "Не удалось сохранить аудиофайл на диск."
                self.signals.downloadFailed.emit(queue_id, msg)
                self.signals.statusChanged.emit(msg, True)
        except Exception as exc:
            msg = f"Ошибка скачивания: {exc}"
            self.signals.downloadFailed.emit(queue_id, msg)
            self.signals.statusChanged.emit(msg, True)


class DeezerTgPanel(QWidget):
    """Вкладка DEEZER TG: вход по QR-коду (или телефону), карточки с обложками и очередь загрузки с прогрессом."""

    def __init__(self, host: "DopamineSpekWindow", parent=None) -> None:
        super().__init__(parent)
        self.host = host
        self._signals = _DeezerTgSignals(self)
        self._signals.statusChanged.connect(self._on_status)
        self._signals.authStateChanged.connect(self._on_auth_state)
        self._signals.codeSent.connect(self._on_code_sent)
        self._signals.qrUpdated.connect(self._on_qr_updated)
        self._signals.qrNeedsPassword.connect(self._on_qr_needs_password)
        self._signals.qrExpired.connect(self._on_qr_expired)
        self._signals.resultsReady.connect(self._on_results_ready)
        self._signals.coverReady.connect(self._on_cover_ready)
        self._signals.downloadProgress.connect(self._on_download_progress)
        self._signals.downloadFinished.connect(self._on_download_finished)
        self._signals.downloadFailed.connect(self._on_download_failed)
        self._backend = _DeezerTgBackend(get_app_dir() / "tg_deezer.session", self._signals)
        self._install_thread: Optional[TelethonInstallThread] = None
        self._authorized: bool = False
        self._session_checked: bool = False
        self._auth_mode: str = "qr"
        self._qr_countdown_left: int = 0
        self._qr_timer = QTimer(self)
        self._qr_timer.setInterval(1000)
        self._qr_timer.timeout.connect(self._on_qr_tick)
        self._cover_labels: Dict[str, List[Tuple[QLabel, int]]] = {}
        self._cover_pixmaps: Dict[str, QPixmap] = {}
        self._selected_items: Dict[str, Tuple[dict, QPushButton, QCheckBox]] = {}
        self._queue_widgets: Dict[str, dict] = {}
        self._queue_seq: int = 0
        self._result_items: List[dict] = []
        self._build_ui()

    def _build_ui(self) -> None:
        root = QVBoxLayout(self)
        root.setContentsMargins(18, 14, 18, 12)
        root.setSpacing(10)

        # ---- Заголовок ----
        hdr = QHBoxLayout()
        title_box = QVBoxLayout()
        title_box.setSpacing(2)
        ttl = QLabel("DEEZER TG — @DeezerMusicBot (320 kbps / FLAC)")
        ttl.setStyleSheet("font-size: 18px; font-weight: 700; color: #F8FAFC; border: none;")
        sub = QLabel("Вход по QR-коду или телефону. Треки сохраняются в локальную папку и сразу появляются в «Треках».")
        sub.setStyleSheet("font-size: 12px; color: #94A3B8; border: none;")
        title_box.addWidget(ttl)
        title_box.addWidget(sub)
        hdr.addLayout(title_box, 1)

        self.auth_badge = QLabel("Не подключён")
        self.auth_badge.setStyleSheet("background: rgba(148,163,184,0.14); color: #CBD5E1; border: 1px solid rgba(148,163,184,0.28); border-radius: 10px; padding: 5px 12px; font-size: 12px; font-weight: 600;")
        hdr.addWidget(self.auth_badge)
        self.logout_btn = QPushButton("Выйти")
        self.logout_btn.setVisible(False)
        self.logout_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.logout_btn.setStyleSheet("QPushButton { background: #1E293B; color: #FCA5A5; border: 1px solid rgba(239,68,68,0.35); border-radius: 8px; padding: 5px 12px; font-size: 12px; font-weight: 600; } QPushButton:hover { background: rgba(239,68,68,0.22); }")
        self.logout_btn.clicked.connect(self._on_logout_clicked)
        hdr.addWidget(self.logout_btn)
        root.addLayout(hdr)

        inp_css = (
            "QLineEdit { background: #0B111E; color: #F1F5F9; border: 1px solid rgba(255,255,255,0.10); "
            "border-radius: 8px; padding: 7px 10px; font-size: 12.5px; }"
            "QLineEdit:focus { border: 1px solid #3B82F6; }"
        )
        btn_pri_css = (
            "QPushButton { background: #2563EB; color: #FFFFFF; border: none; border-radius: 8px; "
            "padding: 7px 16px; font-size: 12.5px; font-weight: 700; }"
            "QPushButton:hover { background: #3B82F6; }"
            "QPushButton:disabled { background: #1E293B; color: #64748B; }"
        )
        btn_sec_css = (
            "QPushButton { background: #1E293B; color: #E2E8F0; border: 1px solid rgba(255,255,255,0.10); "
            "border-radius: 8px; padding: 7px 14px; font-size: 12.5px; font-weight: 600; }"
            "QPushButton:hover { background: #2A3A52; }"
        )

        # ---- Карточка однократного входа (QR-код основной + телефон запасной) ----
        self.login_card = QFrame()
        self.login_card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 12px; }")
        ll = QVBoxLayout(self.login_card)
        ll.setContentsMargins(14, 12, 14, 12)
        ll.setSpacing(10)

        top_auth_row = QHBoxLayout()
        top_auth_row.setSpacing(8)
        lt = QLabel("Однократный вход в Telegram (tg_deezer.session)")
        lt.setStyleSheet("font-size: 13px; font-weight: 700; color: #F8FAFC; border: none;")
        top_auth_row.addWidget(lt, 1)

        self.tab_qr_btn = QPushButton("По QR-коду (основной)")
        self.tab_qr_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.tab_qr_btn.clicked.connect(lambda: self._switch_auth_mode("qr"))
        self.tab_phone_btn = QPushButton("По номеру телефона")
        self.tab_phone_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.tab_phone_btn.clicked.connect(lambda: self._switch_auth_mode("phone"))
        top_auth_row.addWidget(self.tab_qr_btn)
        top_auth_row.addWidget(self.tab_phone_btn)
        ll.addLayout(top_auth_row)

        creds_row = QHBoxLayout()
        creds_row.setSpacing(8)
        self.api_id_edit = QLineEdit()
        self.api_id_edit.setPlaceholderText("API ID (my.telegram.org)")
        self.api_id_edit.setStyleSheet(inp_css)
        self.api_hash_edit = QLineEdit()
        self.api_hash_edit.setPlaceholderText("API Hash (сохраняется на диске)")
        self.api_hash_edit.setEchoMode(QLineEdit.EchoMode.Password)
        self.api_hash_edit.setStyleSheet(inp_css)
        creds_row.addWidget(self.api_id_edit, 1)
        creds_row.addWidget(self.api_hash_edit, 2)
        ll.addLayout(creds_row)

        self.auth_stack = QStackedWidget()
        self.auth_stack.setStyleSheet("background: transparent; border: none;")

        # Page 0: Вход по QR-коду
        qr_page = QWidget()
        qr_lay = QHBoxLayout(qr_page)
        qr_lay.setContentsMargins(0, 2, 0, 0)
        qr_lay.setSpacing(16)

        qr_box = QFrame()
        qr_box.setFixedSize(196, 196)
        qr_box.setStyleSheet("QFrame { background: #FFFFFF; border-radius: 12px; border: 2px solid #E2E8F0; }")
        qr_box_l = QVBoxLayout(qr_box)
        qr_box_l.setContentsMargins(4, 4, 4, 4)
        self.qr_img_lbl = QLabel("Нажмите\n«Показать QR-код»")
        self.qr_img_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.qr_img_lbl.setStyleSheet("color: #475569; font-size: 12px; font-weight: 600; background: #FFFFFF; border: none;")
        qr_box_l.addWidget(self.qr_img_lbl)
        qr_lay.addWidget(qr_box, 0)

        qr_info = QVBoxLayout()
        qr_info.setSpacing(6)
        qr_steps = QLabel(
            "1. Заполните API ID и API Hash (один раз).\n"
            "2. Нажмите «Показать QR-код» и отсканируйте камерой в Telegram:\n"
            "    Настройки → Устройства → Подключить устройство.\n"
            "3. Токен автоматически обновляется каждые ~30 сек."
        )
        qr_steps.setWordWrap(True)
        qr_steps.setStyleSheet("color: #CBD5E1; font-size: 12px; line-height: 1.45; border: none;")
        qr_info.addWidget(qr_steps)

        self.qr_countdown_lbl = QLabel("QR-код ещё не запрошен.")
        self.qr_countdown_lbl.setStyleSheet("color: #60A5FA; font-size: 11.5px; font-weight: 600; border: none;")
        qr_info.addWidget(self.qr_countdown_lbl)

        qr_btn_row = QHBoxLayout()
        qr_btn_row.setSpacing(8)
        self.qr_show_btn = QPushButton("Показать QR-код")
        self.qr_show_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.qr_show_btn.setStyleSheet(btn_pri_css)
        self.qr_show_btn.clicked.connect(self._on_show_qr_clicked)
        qr_btn_row.addWidget(self.qr_show_btn, 0)
        qr_btn_row.addStretch(1)
        qr_info.addLayout(qr_btn_row)

        # Облачный пароль 2FA (показывается только если включён на аккаунте после скана QR)
        self.qr_2fa_box = QWidget()
        self.qr_2fa_box.setVisible(False)
        q2l = QHBoxLayout(self.qr_2fa_box)
        q2l.setContentsMargins(0, 4, 0, 0)
        q2l.setSpacing(8)
        self.qr_pass2fa_edit = QLineEdit()
        self.qr_pass2fa_edit.setPlaceholderText("Облачный пароль 2FA Telegram")
        self.qr_pass2fa_edit.setEchoMode(QLineEdit.EchoMode.Password)
        self.qr_pass2fa_edit.setStyleSheet(inp_css)
        self.qr_pass2fa_edit.returnPressed.connect(self._on_qr_2fa_submit)
        self.qr_2fa_btn = QPushButton("Подтвердить 2FA")
        self.qr_2fa_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.qr_2fa_btn.setStyleSheet(btn_pri_css)
        self.qr_2fa_btn.clicked.connect(self._on_qr_2fa_submit)
        q2l.addWidget(self.qr_pass2fa_edit, 1)
        q2l.addWidget(self.qr_2fa_btn, 0)
        qr_info.addWidget(self.qr_2fa_box)

        qr_info.addStretch(1)
        qr_lay.addLayout(qr_info, 1)
        self.auth_stack.addWidget(qr_page)

        # Page 1: Запасной вход по номеру телефона
        phone_page = QWidget()
        pl = QVBoxLayout(phone_page)
        pl.setContentsMargins(0, 4, 0, 0)
        pl.setSpacing(8)
        prow1 = QHBoxLayout()
        prow1.setSpacing(8)
        self.phone_edit = QLineEdit()
        self.phone_edit.setPlaceholderText("Номер телефона (+79...)")
        self.phone_edit.setStyleSheet(inp_css)
        self.send_code_btn = QPushButton("Отправить код")
        self.send_code_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.send_code_btn.setStyleSheet(btn_sec_css)
        self.send_code_btn.clicked.connect(self._on_send_code)
        prow1.addWidget(self.phone_edit, 1)
        prow1.addWidget(self.send_code_btn, 0)
        pl.addLayout(prow1)

        prow2 = QHBoxLayout()
        prow2.setSpacing(8)
        self.code_edit = QLineEdit()
        self.code_edit.setPlaceholderText("Код из Telegram")
        self.code_edit.setStyleSheet(inp_css)
        self.pass2fa_edit = QLineEdit()
        self.pass2fa_edit.setPlaceholderText("Пароль 2FA (если включён)")
        self.pass2fa_edit.setEchoMode(QLineEdit.EchoMode.Password)
        self.pass2fa_edit.setStyleSheet(inp_css)
        self.signin_btn = QPushButton("Войти")
        self.signin_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.signin_btn.setStyleSheet(btn_pri_css)
        self.signin_btn.clicked.connect(self._on_sign_in)
        prow2.addWidget(self.code_edit, 1)
        prow2.addWidget(self.pass2fa_edit, 1)
        prow2.addWidget(self.signin_btn, 0)
        pl.addLayout(prow2)
        pl.addStretch(1)
        self.auth_stack.addWidget(phone_page)

        ll.addWidget(self.auth_stack)
        root.addWidget(self.login_card)
        self._switch_auth_mode("qr")

        # ---- Строка поиска через @DeezerMusicBot ----
        s_row = QHBoxLayout()
        s_row.setSpacing(8)
        self.search_edit = QLineEdit()
        self.search_edit.setPlaceholderText("Поиск трека или альбома через @DeezerMusicBot (например: Сплин Выхода нет)...")
        self.search_edit.setStyleSheet(inp_css)
        self.search_edit.returnPressed.connect(self._on_search_clicked)
        self.search_btn = QPushButton("Найти")
        self.search_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.search_btn.setStyleSheet(btn_pri_css)
        self.search_btn.clicked.connect(self._on_search_clicked)
        self.dl_selected_btn = QPushButton("Скачать выбранные (0)")
        self.dl_selected_btn.setVisible(False)
        self.dl_selected_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.dl_selected_btn.setStyleSheet(
            "QPushButton { background: #059669; color: #FFFFFF; border: none; border-radius: 8px; "
            "padding: 7px 14px; font-size: 12px; font-weight: 700; }"
            "QPushButton:hover { background: #10B981; }"
        )
        self.dl_selected_btn.clicked.connect(self._on_download_selected)
        s_row.addWidget(self.search_edit, 1)
        s_row.addWidget(self.search_btn, 0)
        s_row.addWidget(self.dl_selected_btn, 0)
        root.addLayout(s_row)

        self.status_lbl = QLabel("Готово. Введите API ID и API Hash, затем нажмите «Показать QR-код» для быстрого входа.")
        self.status_lbl.setWordWrap(True)
        self.status_lbl.setStyleSheet("background: #131C2E; border: 1px solid rgba(59,130,246,0.28); border-radius: 9px; padding: 7px 12px; font-size: 12px; color: #CBD5E1;")
        root.addWidget(self.status_lbl)

        # ---- Двухколоночная рабочая область: Результаты слева + Очередь загрузки справа ----
        split_row = QHBoxLayout()
        split_row.setSpacing(12)

        # Левая колонка: результаты поиска
        res_col = QFrame()
        res_col.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.07); border-radius: 12px; }")
        res_cl = QVBoxLayout(res_col)
        res_cl.setContentsMargins(10, 10, 10, 10)
        res_cl.setSpacing(8)
        res_hdr = QHBoxLayout()
        self.res_hdr_lbl = QLabel("Результаты поиска")
        self.res_hdr_lbl.setStyleSheet("font-size: 13px; font-weight: 700; color: #F8FAFC; border: none;")
        res_hdr.addWidget(self.res_hdr_lbl, 1)
        res_cl.addLayout(res_hdr)

        self.results_scroll = QScrollArea()
        self.results_scroll.setWidgetResizable(True)
        self.results_scroll.setStyleSheet("QScrollArea { background: transparent; border: none; }")
        self.results_container = QWidget()
        self.results_container.setStyleSheet("background: transparent;")
        self.results_layout = QVBoxLayout(self.results_container)
        self.results_layout.setContentsMargins(0, 0, 4, 0)
        self.results_layout.setSpacing(6)
        empty_r = QLabel("Введите исполнителя или песню выше и нажмите «Найти».")
        empty_r.setWordWrap(True)
        empty_r.setStyleSheet("color: #64748B; font-size: 12px; padding: 12px; border: none;")
        self.results_layout.addWidget(empty_r)
        self.results_layout.addStretch(1)
        self.results_scroll.setWidget(self.results_container)
        res_cl.addWidget(self.results_scroll, 1)
        split_row.addWidget(res_col, 3)

        # Правая колонка: Выбранные и загружаемые треки
        q_col = QFrame()
        q_col.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.07); border-radius: 12px; }")
        q_cl = QVBoxLayout(q_col)
        q_cl.setContentsMargins(10, 10, 10, 10)
        q_cl.setSpacing(8)
        q_hdr = QHBoxLayout()
        self.queue_hdr_lbl = QLabel("Выбранные и загружаемые треки (0)")
        self.queue_hdr_lbl.setStyleSheet("font-size: 13px; font-weight: 700; color: #F8FAFC; border: none;")
        self.clear_done_btn = QPushButton("Очистить готовые")
        self.clear_done_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.clear_done_btn.setStyleSheet("QPushButton { background: #1E293B; color: #94A3B8; border: 1px solid rgba(255,255,255,0.08); border-radius: 6px; padding: 3px 9px; font-size: 11px; font-weight: 600; } QPushButton:hover { color: #F8FAFC; background: #2A3A52; }")
        self.clear_done_btn.clicked.connect(self._clear_finished_queue)
        q_hdr.addWidget(self.queue_hdr_lbl, 1)
        q_hdr.addWidget(self.clear_done_btn, 0)
        q_cl.addLayout(q_hdr)

        self.queue_scroll = QScrollArea()
        self.queue_scroll.setWidgetResizable(True)
        self.queue_scroll.setStyleSheet("QScrollArea { background: transparent; border: none; }")
        self.queue_container = QWidget()
        self.queue_container.setStyleSheet("background: transparent;")
        self.queue_layout = QVBoxLayout(self.queue_container)
        self.queue_layout.setContentsMargins(0, 0, 4, 0)
        self.queue_layout.setSpacing(6)
        self.queue_empty_lbl = QLabel("Выбранные треки появятся здесь с обложкой, живым прогрессом в % и статусом добавления в «Треки».")
        self.queue_empty_lbl.setWordWrap(True)
        self.queue_empty_lbl.setStyleSheet("color: #64748B; font-size: 12px; padding: 12px; border: none;")
        self.queue_layout.addWidget(self.queue_empty_lbl)
        self.queue_layout.addStretch(1)
        self.queue_scroll.setWidget(self.queue_container)
        q_cl.addWidget(self.queue_scroll, 1)
        split_row.addWidget(q_col, 2)

        root.addLayout(split_row, 1)

    def _switch_auth_mode(self, mode: str) -> None:
        self._auth_mode = mode
        is_qr = (mode == "qr")
        self.auth_stack.setCurrentIndex(0 if is_qr else 1)
        active_css = "QPushButton { background: #2563EB; color: #FFFFFF; border: none; border-radius: 7px; padding: 4px 11px; font-size: 11.5px; font-weight: 700; }"
        idle_css = "QPushButton { background: #0B111E; color: #94A3B8; border: 1px solid rgba(255,255,255,0.09); border-radius: 7px; padding: 4px 11px; font-size: 11.5px; font-weight: 600; } QPushButton:hover { color: #E2E8F0; }"
        self.tab_qr_btn.setStyleSheet(active_css if is_qr else idle_css)
        self.tab_phone_btn.setStyleSheet(idle_css if is_qr else active_css)
        if not is_qr:
            self._qr_timer.stop()
            self._backend.cancel_qr_login()

    def on_activated(self) -> None:
        self.api_id_edit.setText(str(getattr(self.host, "deezer_tg_api_id", "") or ""))
        self.api_hash_edit.setText(str(getattr(self.host, "deezer_tg_api_hash", "") or ""))
        self.phone_edit.setText(str(getattr(self.host, "deezer_tg_phone", "") or ""))
        if not _is_telethon_available():
            self._start_silent_install()
            return
        if not self._session_checked:
            self._session_checked = True
            raw_id = self.api_id_edit.text().strip()
            api_hash = self.api_hash_edit.text().strip()
            if raw_id.isdigit() and api_hash:
                self._backend.check_session(int(raw_id), api_hash)

    def on_deactivated(self) -> None:
        """Правило нулевой нагрузки: при уходе с вкладки останавливаем ожидание QR-токена."""
        self._qr_timer.stop()
        if not self._authorized:
            self._backend.cancel_qr_login()

    def _start_silent_install(self) -> None:
        if self._install_thread and self._install_thread.isRunning():
            return
        self._on_status("Тихая фоновая установка Telethon и QR-модуля (без консольного окна)...", False)
        th = TelethonInstallThread(self)
        self._install_thread = th

        def _done(ok: bool, msg: str) -> None:
            self._on_status(msg, not ok)
            if ok:
                raw_id = self.api_id_edit.text().strip()
                api_hash = self.api_hash_edit.text().strip()
                if raw_id.isdigit() and api_hash:
                    self._backend.check_session(int(raw_id), api_hash)

        th.done.connect(_done)
        th.start()

    def _save_creds(self) -> None:
        self.host.deezer_tg_api_id = self.api_id_edit.text().strip()
        self.host.deezer_tg_api_hash = self.api_hash_edit.text().strip()
        self.host.deezer_tg_phone = self.phone_edit.text().strip()
        self.host._save_state()

    def _on_show_qr_clicked(self) -> None:
        if not _is_telethon_available():
            self._start_silent_install()
            return
        raw_id = self.api_id_edit.text().strip()
        api_hash = self.api_hash_edit.text().strip()
        if not raw_id.isdigit() or not api_hash:
            self._on_status("Заполните API ID (число) и API Hash с my.telegram.org.", True)
            return
        self._save_creds()
        self.qr_2fa_box.setVisible(False)
        self.qr_show_btn.setText("Обновить QR-код")
        self.qr_countdown_lbl.setText("Генерация QR-кода...")
        self._backend.start_qr_login(int(raw_id), api_hash)

    def _on_qr_updated(self, url: str, expires_sec: int) -> None:
        pm = _render_qr_pixmap(url, target_px=188)
        if pm is not None and not pm.isNull():
            self.qr_img_lbl.setPixmap(pm)
            self.qr_img_lbl.setText("")
        else:
            self.qr_img_lbl.setPixmap(QPixmap())
            self.qr_img_lbl.setText("Ошибка\nрендера QR")
        self._qr_countdown_left = max(1, int(expires_sec or 30))
        self.qr_countdown_lbl.setText(f"Ожидаем сканирования · обновление через {self._qr_countdown_left}с")
        if not self._qr_timer.isActive():
            self._qr_timer.start()

    def _on_qr_tick(self) -> None:
        if self._authorized or not self.isVisible():
            self._qr_timer.stop()
            return
        if self._qr_countdown_left > 0:
            self._qr_countdown_left -= 1
        if self._qr_countdown_left > 0:
            self.qr_countdown_lbl.setText(f"Ожидаем сканирования · обновление через {self._qr_countdown_left}с")
        else:
            self.qr_countdown_lbl.setText("Обновление QR-токена...")

    def _on_qr_needs_password(self, hint: str) -> None:
        self._qr_timer.stop()
        self.qr_countdown_lbl.setText("QR-код принят — требуется пароль 2FA")
        self.qr_2fa_box.setVisible(True)
        self.qr_pass2fa_edit.setFocus()
        self._on_status(hint, False)

    def _on_qr_expired(self, msg: str) -> None:
        self._qr_timer.stop()
        self.qr_countdown_lbl.setText("Нажмите «Показать QR-код» для новой попытки.")
        self._on_status(msg, True)

    def _on_qr_2fa_submit(self) -> None:
        pw = self.qr_pass2fa_edit.text().strip()
        if not pw:
            self._on_status("Введите облачный пароль 2FA.", True)
            return
        self._backend.submit_qr_password(pw)

    def _on_send_code(self) -> None:
        if not _is_telethon_available():
            self._start_silent_install()
            return
        raw_id = self.api_id_edit.text().strip()
        api_hash = self.api_hash_edit.text().strip()
        phone = self.phone_edit.text().strip()
        if not raw_id.isdigit() or not api_hash or not phone:
            self._on_status("Заполните корректно API ID (число), API Hash и номер телефона.", True)
            return
        self._save_creds()
        self._backend.send_code(int(raw_id), api_hash, phone)

    def _on_sign_in(self) -> None:
        code = self.code_edit.text().strip()
        if not code:
            self._on_status("Введите код подтверждения из Telegram.", True)
            return
        self._backend.sign_in(code, self.pass2fa_edit.text())

    def _on_logout_clicked(self) -> None:
        self._qr_timer.stop()
        self._backend.logout()

    def _on_search_clicked(self) -> None:
        if not _is_telethon_available():
            self._start_silent_install()
            return
        q = self.search_edit.text().strip()
        if not q:
            return
        self._backend.search(q)

    def _on_status(self, text: str, is_error: bool) -> None:
        border = "rgba(239,68,68,0.42)" if is_error else "rgba(59,130,246,0.28)"
        color = "#FCA5A5" if is_error else "#CBD5E1"
        self.status_lbl.setStyleSheet(f"background: #131C2E; border: 1px solid {border}; border-radius: 9px; padding: 7px 12px; font-size: 12px; color: {color};")
        self.status_lbl.setText(text)

    def _on_code_sent(self, info: str) -> None:
        self._on_status(info, False)
        self.code_edit.setFocus()

    def _on_auth_state(self, authorized: bool, label: str) -> None:
        self._authorized = bool(authorized)
        if authorized:
            self._qr_timer.stop()
            self.qr_2fa_box.setVisible(False)
        self.login_card.setVisible(not authorized)
        self.logout_btn.setVisible(authorized)
        if authorized:
            self.auth_badge.setText(f"Подключён: {label}")
            self.auth_badge.setStyleSheet("background: rgba(16,185,129,0.16); color: #6EE7B7; border: 1px solid rgba(16,185,129,0.40); border-radius: 10px; padding: 5px 12px; font-size: 12px; font-weight: 700;")
        else:
            self.auth_badge.setText("Не подключён")
            self.auth_badge.setStyleSheet("background: rgba(148,163,184,0.14); color: #CBD5E1; border: 1px solid rgba(148,163,184,0.28); border-radius: 10px; padding: 5px 12px; font-size: 12px; font-weight: 600;")

    @staticmethod
    def _cover_key_for_item(it: dict) -> str:
        return f"{str(it.get('artist') or '').strip().lower()}|{str(it.get('title') or '').strip().lower()}|{str(it.get('album') or '').strip().lower()}"

    def _request_cover(self, it: dict, lbl: QLabel, size: int) -> None:
        ck = self._cover_key_for_item(it)
        cached = self._cover_pixmaps.get(ck)
        if cached is not None and not cached.isNull():
            lbl.setPixmap(make_square_rounded_pixmap(cached, size, 8.0))
            lbl.setText("")
            return
        lst = self._cover_labels.setdefault(ck, [])
        lst.append((lbl, size))
        if len(lst) == 1:
            artist = str(it.get("artist") or "")
            if artist.startswith("@"):
                artist = ""
            title = str(it.get("title") or "")
            album = str(it.get("album") or "")

            def _worker() -> None:
                data = _fetch_tg_cover_bytes(artist, title, album)
                if data:
                    self._signals.coverReady.emit(ck, data)

            threading.Thread(target=_worker, daemon=True).start()

    def _on_cover_ready(self, ck: str, data: bytes) -> None:
        if not data:
            return
        pm = QPixmap()
        if not pm.loadFromData(data):
            return
        self._cover_pixmaps[ck] = pm
        targets = self._cover_labels.get(ck) or []
        alive = []
        for lbl, sz in targets:
            try:
                lbl.setPixmap(make_square_rounded_pixmap(pm, sz, 8.0))
                lbl.setText("")
                alive.append((lbl, sz))
            except RuntimeError:
                pass
        self._cover_labels[ck] = alive

    def _refresh_batch_button(self) -> None:
        cnt = sum(1 for (_it, _b, cb) in self._selected_items.values() if cb.isChecked())
        self.dl_selected_btn.setVisible(cnt > 0)
        self.dl_selected_btn.setText(f"Скачать выбранные ({cnt})")

    def _on_download_selected(self) -> None:
        for key, (it, btn, cb) in list(self._selected_items.items()):
            if cb.isChecked():
                cb.setChecked(False)
                if btn.isEnabled():
                    self._start_download(it, btn)
        self._refresh_batch_button()

    def _on_results_ready(self, items: list) -> None:
        self._result_items = list(items or [])
        self._selected_items.clear()
        self._refresh_batch_button()
        # Очищаем ссылки только на старые виджеты результатов (сохраняя обложки очереди!)
        alive_map: Dict[str, List[Tuple[QLabel, int]]] = {}
        queue_lbl_ids = {id(entry["cover"]) for entry in self._queue_widgets.values()}
        for ck, lst in self._cover_labels.items():
            kept = [(l, s) for (l, s) in lst if id(l) in queue_lbl_ids]
            if kept:
                alive_map[ck] = kept
        self._cover_labels = alive_map

        while self.results_layout.count():
            ch = self.results_layout.takeAt(0)
            if ch.widget():
                ch.widget().deleteLater()

        self.res_hdr_lbl.setText(f"Результаты поиска ({len(self._result_items)})")
        if not self._result_items:
            empty = QLabel("Результатов не найдено.")
            empty.setStyleSheet("color: #64748B; font-size: 12.5px; padding: 12px; border: none;")
            self.results_layout.addWidget(empty)
            self.results_layout.addStretch(1)
            return

        for idx, it in enumerate(self._result_items):
            row = QFrame()
            row.setStyleSheet(
                "QFrame { background: #0B111E; border: 1px solid rgba(255,255,255,0.06); border-radius: 10px; }"
                "QFrame:hover { border-color: rgba(59,130,246,0.38); }"
            )
            rl = QHBoxLayout(row)
            rl.setContentsMargins(10, 8, 10, 8)
            rl.setSpacing(10)

            cb = QCheckBox()
            cb.setCursor(Qt.CursorShape.PointingHandCursor)
            cb.setToolTip("Выбрать для пакетной загрузки")
            cb.stateChanged.connect(lambda _s: self._refresh_batch_button())
            rl.addWidget(cb, 0)

            cov = QLabel("♪")
            cov.setFixedSize(46, 46)
            cov.setAlignment(Qt.AlignmentFlag.AlignCenter)
            cov.setStyleSheet("background: #1E293B; color: #60A5FA; border-radius: 8px; font-size: 18px; font-weight: 700; border: none;")
            rl.addWidget(cov, 0)
            self._request_cover(it, cov, 46)

            info_box = QVBoxLayout()
            info_box.setSpacing(2)
            t_lbl = QLabel(str(it.get("title") or "Трек"))
            t_lbl.setStyleSheet("color: #F8FAFC; font-size: 13px; font-weight: 700; border: none;")
            artist_txt = str(it.get("artist") or "@DeezerMusicBot")
            album_txt = str(it.get("album") or "").strip()
            sub_txt = f"{artist_txt} · {album_txt}" if album_txt else artist_txt
            s_lbl = QLabel(sub_txt)
            s_lbl.setStyleSheet("color: #94A3B8; font-size: 11.5px; border: none;")
            info_box.addWidget(t_lbl)
            info_box.addWidget(s_lbl)
            rl.addLayout(info_box, 1)

            dur_lbl = QLabel(str(it.get("duration_str") or "—"))
            dur_lbl.setStyleSheet("color: #94A3B8; font-family: Consolas, monospace; font-size: 11.5px; border: none;")
            rl.addWidget(dur_lbl, 0)

            qual = str(it.get("quality") or "320 kbps")
            is_flac = "flac" in qual.lower()
            q_badge = QLabel(qual)
            if is_flac:
                q_badge.setStyleSheet("background: rgba(16,185,129,0.16); color: #6EE7B7; border: 1px solid rgba(16,185,129,0.38); border-radius: 6px; padding: 2px 7px; font-size: 10.5px; font-weight: 700;")
            else:
                q_badge.setStyleSheet("background: rgba(59,130,246,0.16); color: #93C5FD; border: 1px solid rgba(59,130,246,0.38); border-radius: 6px; padding: 2px 7px; font-size: 10.5px; font-weight: 700;")
            rl.addWidget(q_badge, 0)

            dl_btn = QPushButton("Скачать")
            dl_btn.setCursor(Qt.CursorShape.PointingHandCursor)
            dl_btn.setStyleSheet(
                "QPushButton { background: #2563EB; color: #FFFFFF; border: none; border-radius: 7px; padding: 6px 12px; font-size: 11.5px; font-weight: 700; }"
                "QPushButton:hover { background: #3B82F6; }"
                "QPushButton:disabled { background: #1E293B; color: #6EE7B7; border: 1px solid rgba(16,185,129,0.30); }"
            )
            dl_btn.clicked.connect(lambda _=False, _item=it, _b=dl_btn: self._start_download(_item, _b))
            rl.addWidget(dl_btn, 0)

            self._selected_items[f"r_{idx}"] = (it, dl_btn, cb)
            self.results_layout.addWidget(row)
        self.results_layout.addStretch(1)

    def _update_queue_header(self) -> None:
        self.queue_hdr_lbl.setText(f"Выбранные и загружаемые треки ({len(self._queue_widgets)})")
        self.queue_empty_lbl.setVisible(len(self._queue_widgets) == 0)

    def _add_queue_card(self, queue_id: str, item: dict, btn: Optional[QPushButton]) -> None:
        card = QFrame()
        card.setStyleSheet("QFrame { background: #0B111E; border: 1px solid rgba(255,255,255,0.07); border-radius: 10px; }")
        cl = QVBoxLayout(card)
        cl.setContentsMargins(9, 8, 9, 8)
        cl.setSpacing(6)

        top = QHBoxLayout()
        top.setSpacing(8)
        cov = QLabel("♪")
        cov.setFixedSize(38, 38)
        cov.setAlignment(Qt.AlignmentFlag.AlignCenter)
        cov.setStyleSheet("background: #1E293B; color: #60A5FA; border-radius: 7px; font-size: 15px; font-weight: 700; border: none;")
        top.addWidget(cov, 0)
        self._request_cover(item, cov, 38)

        meta_box = QVBoxLayout()
        meta_box.setSpacing(1)
        t_lbl = QLabel(str(item.get("title") or "Трек"))
        t_lbl.setStyleSheet("color: #F1F5F9; font-size: 12px; font-weight: 700; border: none;")
        a_lbl = QLabel(str(item.get("artist") or "@DeezerMusicBot"))
        a_lbl.setStyleSheet("color: #94A3B8; font-size: 11px; border: none;")
        meta_box.addWidget(t_lbl)
        meta_box.addWidget(a_lbl)
        top.addLayout(meta_box, 1)

        qual = str(item.get("quality") or "320 kbps")
        qb = QLabel(qual)
        is_flac = "flac" in qual.lower()
        qb.setStyleSheet(
            f"background: {'rgba(16,185,129,0.16)' if is_flac else 'rgba(59,130,246,0.16)'}; "
            f"color: {'#6EE7B7' if is_flac else '#93C5FD'}; "
            "border-radius: 5px; padding: 2px 6px; font-size: 10px; font-weight: 700; border: none;"
        )
        top.addWidget(qb, 0)
        cl.addLayout(top)

        bar = QProgressBar()
        bar.setRange(0, 100)
        bar.setValue(0)
        bar.setTextVisible(False)
        bar.setFixedHeight(6)
        bar.setStyleSheet(
            "QProgressBar { background: #1E293B; border: none; border-radius: 3px; }"
            "QProgressBar::chunk { background: #3B82F6; border-radius: 3px; }"
        )
        cl.addWidget(bar)

        st_lbl = QLabel("В очереди")
        st_lbl.setStyleSheet("color: #93C5FD; font-size: 11px; font-weight: 600; border: none;")
        cl.addWidget(st_lbl)

        self.queue_layout.insertWidget(0, card)
        self._queue_widgets[queue_id] = {
            "card": card,
            "bar": bar,
            "status": st_lbl,
            "cover": cov,
            "btn": btn,
            "done": False,
        }
        self._update_queue_header()

    def _clear_finished_queue(self) -> None:
        to_remove = [qid for qid, info in self._queue_widgets.items() if info.get("done")]
        for qid in to_remove:
            info = self._queue_widgets.pop(qid)
            card = info.get("card")
            if card is not None:
                card.setParent(None)
                card.deleteLater()
        self._update_queue_header()

    def _start_download(self, item: dict, btn: QPushButton) -> None:
        dest = _normalize_folder_path(getattr(self.host, "local_music_folder", "") or "")
        if not dest:
            dest = str(get_app_dir() / "Downloads")
        self._queue_seq += 1
        qid = f"dl_{self._queue_seq}"
        btn.setEnabled(False)
        btn.setText("В очереди")
        self._add_queue_card(qid, item, btn)
        self._backend.enqueue_download(qid, item, dest)

    def _on_download_progress(self, queue_id: str, percent: int, status_text: str) -> None:
        info = self._queue_widgets.get(queue_id)
        if not info:
            return
        info["bar"].setValue(max(0, min(100, int(percent))))
        info["status"].setText(status_text)
        btn = info.get("btn")
        if btn is not None:
            try:
                btn.setText(f"{percent}%" if percent < 100 else "Готово ✓")
            except RuntimeError:
                pass

    def _on_download_finished(self, queue_id: str, saved_path: str, title: str) -> None:
        info = self._queue_widgets.get(queue_id)
        if info:
            info["done"] = True
            info["bar"].setValue(100)
            info["bar"].setStyleSheet(
                "QProgressBar { background: #1E293B; border: none; border-radius: 3px; }"
                "QProgressBar::chunk { background: #10B981; border-radius: 3px; }"
            )
            info["status"].setText("Готово · добавлено в «Треки»")
            info["status"].setStyleSheet("color: #6EE7B7; font-size: 11px; font-weight: 700; border: none;")
            btn = info.get("btn")
            if btn is not None:
                try:
                    btn.setText("Готово ✓")
                except RuntimeError:
                    pass
        self._on_status(f"Скачано и добавлено в «Треки»: {Path(saved_path).name}", False)
        self.host._ingest_downloaded_local_track(saved_path)

    def _on_download_failed(self, queue_id: str, error_text: str) -> None:
        info = self._queue_widgets.get(queue_id)
        if info:
            info["done"] = True
            info["bar"].setStyleSheet(
                "QProgressBar { background: #1E293B; border: none; border-radius: 3px; }"
                "QProgressBar::chunk { background: #EF4444; border-radius: 3px; }"
            )
            info["status"].setText(error_text)
            info["status"].setStyleSheet("color: #FCA5A5; font-size: 11px; font-weight: 600; border: none;")
            btn = info.get("btn")
            if btn is not None:
                try:
                    btn.setEnabled(True)
                    btn.setText("Повторить")
                except RuntimeError:
                    pass

    def shutdown(self) -> None:
        try:
            self._qr_timer.stop()
            self._backend.stop()
        except Exception:
            pass



def _check_ytdlp_update_bg() -> None:
    """Неблокирующая проверка/обновление yt-dlp в фоне при включённом онлайн-режиме."""
    try:
        local_bin = get_app_dir() / ("yt-dlp.exe" if os.name == "nt" else "yt-dlp")
        if getattr(sys, "frozen", False):
            target = str(local_bin) if local_bin.is_file() else shutil.which("yt-dlp")
            if target:
                subprocess.run([target, "-U"], capture_output=True, timeout=35, **_silent_subprocess_kwargs())
        else:
            subprocess.run(
                [sys.executable, "-m", "pip", "install", "-U", "--quiet", "yt-dlp"],
                capture_output=True,
                timeout=45,
                **_silent_subprocess_kwargs(),
            )
    except Exception:
        pass


class _LibrarySyncSignals(QObject):
    synced = pyqtSignal(list)


def _first_str(val, default: str = "") -> str:
    if isinstance(val, list) and val:
        return str(val[0]).strip()
    if val is not None:
        return str(val).strip()
    return default


# Ограниченные LRU-кэши обложек и аватаров (1000 элементов для мгновенного отклика на больших библиотеках)
_LRU_LIMIT = 1000
_META_CACHE: "OrderedDict[Tuple[str, int, int], TrackMeta]" = OrderedDict()
_COVER_BYTES_LRU: "OrderedDict[Tuple[str, int, int], Optional[bytes]]" = OrderedDict()
_COVER_PM_LRU: "OrderedDict[Tuple[str, int, int, int], QPixmap]" = OrderedDict()
_ARTIST_PHOTO_LRU: "OrderedDict[str, QPixmap]" = OrderedDict()
_ARTIST_CARD_SQ_LRU: "OrderedDict[Tuple[str, int], QPixmap]" = OrderedDict()


def _lru_get(cache: OrderedDict, key):
    if key in cache:
        cache.move_to_end(key)
        return True, cache[key]
    return False, None


def _lru_put(cache: OrderedDict, key, val, limit: int = _LRU_LIMIT) -> None:
    cache[key] = val
    cache.move_to_end(key)
    while len(cache) > limit:
        cache.popitem(last=False)


def _file_sig(file_path: str) -> Tuple[str, int, int]:
    norm = os.path.normcase(os.path.abspath(file_path))
    try:
        st = os.stat(file_path)
        return (norm, int(getattr(st, "st_mtime_ns", int(st.st_mtime * 1e9))), int(st.st_size))
    except OSError:
        return (norm, 0, 0)


def _invalidate_file_cache(file_path: str) -> None:
    norm = os.path.normcase(os.path.abspath(file_path))
    for cache in (_META_CACHE, _COVER_BYTES_LRU, _COVER_PM_LRU):
        for k in [kk for kk in list(cache.keys()) if kk[0] == norm]:
            cache.pop(k, None)


def read_track_meta(file_path: str) -> TrackMeta:
    sig = _file_sig(file_path)
    hit, cached = _lru_get(_META_CACHE, sig)
    if hit and cached is not None:
        return cached
    p = Path(file_path)
    size_bytes = sig[2]
    title = p.stem
    artist = "Неизвестный исполнитель"
    album = "Неизвестный альбом"
    album_artist = ""
    year = ""
    genre = ""
    track_number = ""
    comment = ""
    composer = ""
    fmt = p.suffix.lstrip(".").upper() or "AUDIO"
    bitrate_kbps = 0
    sample_rate = 44100
    duration_sec = 0.0

    if mutagen is not None:
        try:
            audio = mutagen.File(file_path, easy=True)
            if audio is not None:
                if audio.tags:
                    title = (_first_str(audio.tags.get("title"), title) or title).strip().strip("\x00") or p.stem
                    artist = (_first_str(audio.tags.get("artist"), artist) or artist).strip() or "Неизвестный исполнитель"
                    album = (_first_str(audio.tags.get("album"), album) or album).strip() or "Неизвестный альбом"
                    album_artist = _first_str(audio.tags.get("albumartist"), "")
                    year = _first_str(audio.tags.get("date"), "")[:4]
                    genre = _first_str(audio.tags.get("genre"), "")
                    track_number = _first_str(audio.tags.get("tracknumber"), "")
                    composer = _first_str(audio.tags.get("composer"), "")
                info = getattr(audio, "info", None)
                if info is not None:
                    duration_sec = float(getattr(info, "length", 0.0) or 0.0)
                    sr = getattr(info, "sample_rate", 44100)
                    sample_rate = int(sr) if sr else 44100
                    br = getattr(info, "bitrate", 0)
                    if br:
                        bitrate_kbps = int(round(br / 1000))
        except Exception:
            pass

        try:
            ext = p.suffix.lower()
            if ext == ".mp3":
                tags = ID3(file_path)
                if not album_artist and "TPE2" in tags:
                    album_artist = str(tags["TPE2"].text[0]).strip()
                if not year and "TDRC" in tags:
                    year = str(tags["TDRC"].text[0]).strip()[:4]
                if not composer and "TCOM" in tags:
                    composer = str(tags["TCOM"].text[0]).strip()
                for t in tags.values():
                    if t.FrameID == "COMM" and t.text:
                        comment = str(t.text[0]).strip()
                        break
            elif ext == ".flac":
                fl = FLAC(file_path)
                if fl.tags:
                    if not album_artist:
                        album_artist = _first_str(fl.tags.get("ALBUMARTIST"), "")
                    if not composer:
                        composer = _first_str(fl.tags.get("COMPOSER"), "")
                    if not comment:
                        comment = _first_str(fl.tags.get("COMMENT"), "")
            elif ext in {".m4a", ".mp4", ".aac"}:
                mp = MP4(file_path)
                if mp.tags:
                    if not album_artist:
                        album_artist = _first_str(mp.tags.get("aART"), "")
                    if not composer:
                        composer = _first_str(mp.tags.get("\xa9wrt"), "")
                    if not comment:
                        comment = _first_str(mp.tags.get("\xa9cmt"), "")
        except Exception:
            pass

    # Углублённая проверка ВСЕХ жанровых и пользовательских тегов на Soundtrack / Soundrack / Саундтрек
    is_soundtrack = _is_soundtrack_token(genre)
    if mutagen is not None and not is_soundtrack:
        try:
            raw_audio = mutagen.File(file_path, easy=False)
            if raw_audio is not None and getattr(raw_audio, "tags", None):
                tags_map = raw_audio.tags
                for k in list(tags_map.keys()):
                    kl = str(k).lower()
                    if kl in ("tcon", "genre", "©gen", "©gen", "soundtrack", "txxx:soundtrack", "txxx:genre") or "soundtrack" in kl or "soundrack" in kl:
                        val = tags_map[k]
                        raw_vals = getattr(val, "text", None)
                        if raw_vals is None:
                            raw_vals = val if isinstance(val, (list, tuple)) else [val]
                        for rv in raw_vals:
                            s_rv = str(rv).strip()
                            if _is_soundtrack_token(s_rv):
                                is_soundtrack = True
                                if not genre:
                                    genre = "Саундтрек"
                                break
                            elif kl == "txxx:soundtrack" and s_rv.lower() in ("1", "true", "yes", "да"):
                                is_soundtrack = True
                                if not genre:
                                    genre = "Саундтрек"
                                break
                    if is_soundtrack:
                        break
        except Exception:
            pass

    if bitrate_kbps == 0 and duration_sec > 0 and size_bytes > 0:
        bitrate_kbps = int(round((size_bytes * 8) / duration_sec / 1000))

    meta = TrackMeta(
        path=file_path,
        title=title,
        artist=artist,
        album=album,
        album_artist=album_artist,
        year=year,
        genre=genre,
        track_number=track_number,
        comment=comment,
        fmt=fmt,
        bitrate_kbps=bitrate_kbps,
        sample_rate=sample_rate,
        size_bytes=size_bytes,
        duration_sec=duration_sec,
        composer=composer,
        is_soundtrack=is_soundtrack,
    )
    _lru_put(_META_CACHE, sig, meta, limit=1200)
    return meta


_ALBUM_COVER_BYTES_CACHE: Dict[str, bytes] = {}


def _draw_vinyl_placeholder(painter: QPainter, rect: QRectF) -> None:
    """Стильный современный плейсхолдер: градиент #131e31 -> #0b1220 и тонкая векторная пластинка."""
    painter.save()
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    grad = QLinearGradient(rect.topLeft(), rect.bottomRight())
    grad.setColorAt(0.0, QColor("#131e31"))
    grad.setColorAt(1.0, QColor("#0b1220"))
    painter.fillRect(rect, grad)
    cx, cy = rect.center().x(), rect.center().y()
    side = min(rect.width(), rect.height())
    r_outer = side * 0.34
    if r_outer >= 6.0:
        # Внешний контур диска
        painter.setBrush(QColor(255, 255, 255, 10))
        painter.setPen(QPen(QColor(148, 163, 184, 72), max(1.0, side * 0.018)))
        painter.drawEllipse(QPointF(cx, cy), r_outer, r_outer)
        # Тонкие дорожки винила
        painter.setBrush(Qt.BrushStyle.NoBrush)
        for frac in (0.76, 0.56):
            painter.setPen(QPen(QColor(148, 163, 184, 38), max(0.7, side * 0.01)))
            painter.drawEllipse(QPointF(cx, cy), r_outer * frac, r_outer * frac)
        # Центральное яблоко и шпиндель
        painter.setBrush(QColor("#1e293b"))
        painter.setPen(QPen(QColor(96, 165, 250, 115), max(0.9, side * 0.014)))
        painter.drawEllipse(QPointF(cx, cy), r_outer * 0.34, r_outer * 0.34)
        painter.setBrush(QColor("#0b1220"))
        painter.setPen(Qt.PenStyle.NoPen)
        painter.drawEllipse(QPointF(cx, cy), max(1.2, r_outer * 0.11), max(1.2, r_outer * 0.11))
    painter.restore()


def extract_cover_bytes(file_path: str) -> Optional[bytes]:
    if not file_path or mutagen is None:
        return None
    sig = _file_sig(file_path)
    hit, cached = _lru_get(_COVER_BYTES_LRU, sig)
    if hit and cached:
        return cached
    data: Optional[bytes] = None
    try:
        ext = Path(file_path).suffix.lower()
        if ext == ".mp3":
            try:
                tags = ID3(file_path)
                for tag in tags.values():
                    if getattr(tag, "FrameID", "") == "APIC" and getattr(tag, "data", None):
                        data = bytes(tag.data)
                        break
            except Exception:
                pass
            if not data:
                audio = mutagen.File(file_path)
                if audio is not None and getattr(audio, "tags", None):
                    for k, v in audio.tags.items():
                        if str(k).startswith("APIC") and getattr(v, "data", None):
                            data = bytes(v.data)
                            break
        elif ext == ".flac":
            audio = FLAC(file_path)
            if audio.pictures:
                data = bytes(audio.pictures[0].data)
        elif ext in {".m4a", ".mp4", ".aac"}:
            audio = MP4(file_path)
            if audio.tags and "covr" in audio.tags and audio.tags["covr"]:
                data = bytes(audio.tags["covr"][0])
        elif ext in {".ogg", ".opus"}:
            import base64
            audio = mutagen.File(file_path)
            if audio is not None and getattr(audio, "tags", None):
                pics = audio.tags.get("metadata_block_picture") or []
                if pics:
                    raw_pic = base64.b64decode(pics[0])
                    if len(raw_pic) > 32:
                        # Skip FLAC PICTURE header safely via Picture()
                        pic_obj = Picture(raw_pic)
                        data = bytes(pic_obj.data)
        else:
            audio = mutagen.File(file_path)
            if audio is not None:
                pics = getattr(audio, "pictures", None)
                if pics:
                    data = bytes(pics[0].data)
                elif getattr(audio, "tags", None):
                    for k, v in audio.tags.items():
                        if "APIC" in str(k).upper() and getattr(v, "data", None):
                            data = bytes(v.data)
                            break
    except Exception:
        pass
    if data:
        _lru_put(_COVER_BYTES_LRU, sig, data, limit=_LRU_LIMIT)
        # Кэшируем обложку для папки альбома, чтобы другие треки без тега могли её подхватить
        parent_key = os.path.normcase(os.path.dirname(os.path.abspath(file_path)))
        if parent_key and parent_key not in _ALBUM_COVER_BYTES_CACHE:
            _ALBUM_COVER_BYTES_CACHE[parent_key] = data
    return data


def _extract_cover_bytes_with_album_fallback(file_path: str, album_peers: Optional[List[str]] = None) -> Optional[bytes]:
    raw = extract_cover_bytes(file_path)
    if raw:
        return raw
    if album_peers:
        for peer in album_peers:
            if peer and peer != file_path:
                pr = extract_cover_bytes(peer)
                if pr:
                    return pr
    if file_path:
        parent_key = os.path.normcase(os.path.dirname(os.path.abspath(file_path)))
        cached_dir = _ALBUM_COVER_BYTES_CACHE.get(parent_key)
        if cached_dir:
            return cached_dir
        try:
            parent_dir = Path(file_path).parent
            if parent_dir.is_dir():
                for name in ("cover.jpg", "cover.png", "folder.jpg", "folder.png", "front.jpg", "album.jpg"):
                    cand = parent_dir / name
                    if cand.exists() and cand.stat().st_size > 1024:
                        raw_f = cand.read_bytes()
                        _ALBUM_COVER_BYTES_CACHE[parent_key] = raw_f
                        return raw_f
        except Exception:
            pass
    return None


def make_cover_pixmap(raw: Optional[bytes], size: int = 44) -> QPixmap:
    if raw:
        pix = QPixmap()
        if pix.loadFromData(raw) and not pix.isNull():
            return pix.scaled(
                size,
                size,
                Qt.AspectRatioMode.KeepAspectRatioByExpanding,
                Qt.TransformationMode.SmoothTransformation,
            )

    fallback = QPixmap(size, size)
    fallback.fill(Qt.GlobalColor.transparent)
    painter = QPainter(fallback)
    _draw_vinyl_placeholder(painter, QRectF(0, 0, size, size))
    painter.end()
    return fallback


def extract_cover_pixmap(file_path: str, size: int = 44, album_peers: Optional[List[str]] = None) -> QPixmap:
    sig = _file_sig(file_path)
    key = (sig[0], sig[1], sig[2], int(size))
    hit, cached = _lru_get(_COVER_PM_LRU, key)
    if hit and cached is not None and not cached.isNull():
        return cached
    raw = _extract_cover_bytes_with_album_fallback(file_path, album_peers=album_peers)
    pm = make_cover_pixmap(raw, size)
    if raw:
        _lru_put(_COVER_PM_LRU, key, pm, limit=_LRU_LIMIT)
    return pm


def detect_image_mime(data: bytes) -> str:
    if data[:8] == b"\x89PNG\r\n\x1a\n":
        return "image/png"
    if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        return "image/webp"
    return "image/jpeg"


def write_track_tags(
    file_path: str,
    fields: Dict[str, str],
    cover_bytes: Optional[bytes],
    remove_cover: bool,
) -> None:
    if mutagen is None:
        raise RuntimeError("Библиотека mutagen не установлена")

    ext = Path(file_path).suffix.lower()
    title = fields.get("title", "").strip()
    artist = fields.get("artist", "").strip()
    album = fields.get("album", "").strip()
    album_artist = fields.get("album_artist", "").strip()
    year = fields.get("year", "").strip()
    genre = fields.get("genre", "").strip()
    track_number = fields.get("track_number", "").strip()
    comment = fields.get("comment", "").strip()
    composer = fields.get("composer", "").strip()

    if ext == ".mp3":
        try:
            tags = ID3(file_path)
        except ID3NoHeaderError:
            tags = ID3()

        def set_frame(frame_id: str, frame_obj):
            tags.delall(frame_id)
            if frame_obj is not None:
                tags.add(frame_obj)

        set_frame("TIT2", TIT2(encoding=3, text=title) if title else None)
        set_frame("TPE1", TPE1(encoding=3, text=artist) if artist else None)
        set_frame("TALB", TALB(encoding=3, text=album) if album else None)
        set_frame("TPE2", TPE2(encoding=3, text=album_artist) if album_artist else None)
        set_frame("TDRC", TDRC(encoding=3, text=year) if year else None)
        set_frame("TCON", TCON(encoding=3, text=genre) if genre else None)
        set_frame("TRCK", TRCK(encoding=3, text=track_number) if track_number else None)
        set_frame("COMM", COMM(encoding=3, lang="eng", desc="", text=comment) if comment else None)
        if composer:
            from mutagen.id3 import TCOM
            set_frame("TCOM", TCOM(encoding=3, text=composer))
        else:
            tags.delall("TCOM")

        if remove_cover:
            tags.delall("APIC")
        elif cover_bytes:
            tags.delall("APIC")
            tags.add(
                APIC(
                    encoding=3,
                    mime=detect_image_mime(cover_bytes),
                    type=3,
                    desc="Cover",
                    data=cover_bytes,
                )
            )
        tags.save(file_path, v2_version=3)

    elif ext == ".flac":
        fl = FLAC(file_path)
        mapping = {
            "title": title,
            "artist": artist,
            "album": album,
            "albumartist": album_artist,
            "date": year,
            "genre": genre,
            "tracknumber": track_number,
            "comment": comment,
            "composer": composer,
        }
        for key, val in mapping.items():
            if val:
                fl[key] = [val]
            elif key in fl:
                del fl[key]

        if remove_cover:
            fl.clear_pictures()
        elif cover_bytes:
            fl.clear_pictures()
            pic = Picture()
            pic.type = 3
            pic.mime = detect_image_mime(cover_bytes)
            pic.desc = "Cover"
            pic.data = cover_bytes
            img = QImage.fromData(cover_bytes)
            if not img.isNull():
                pic.width = img.width()
                pic.height = img.height()
                pic.depth = 24
            fl.add_picture(pic)
        fl.save()

    elif ext in {".m4a", ".mp4", ".aac"}:
        mp = MP4(file_path)
        if mp.tags is None:
            mp.add_tags()
        text_map = {
            "\xa9nam": title,
            "\xa9ART": artist,
            "\xa9alb": album,
            "aART": album_artist,
            "\xa9day": year,
            "\xa9gen": genre,
            "\xa9cmt": comment,
            "\xa9wrt": composer,
        }
        for k, v in text_map.items():
            if v:
                mp.tags[k] = [v]
            elif k in mp.tags:
                del mp.tags[k]
        if track_number:
            try:
                num = int(track_number.split("/")[0])
                tot = int(track_number.split("/")[1]) if "/" in track_number else 0
                mp.tags["trkn"] = [(num, tot)]
            except ValueError:
                pass
        if remove_cover and "covr" in mp.tags:
            del mp.tags["covr"]
        elif cover_bytes:
            mime = detect_image_mime(cover_bytes)
            img_fmt = MP4Cover.FORMAT_PNG if mime == "image/png" else MP4Cover.FORMAT_JPEG
            mp.tags["covr"] = [MP4Cover(cover_bytes, imageformat=img_fmt)]
        mp.save()

    else:
        audio = mutagen.File(file_path, easy=True)
        if audio is None:
            raise RuntimeError("Этот формат не поддерживает запись тегов")
        for key, val in {
            "title": title,
            "artist": artist,
            "album": album,
            "albumartist": album_artist,
            "date": year,
            "genre": genre,
            "tracknumber": track_number,
            "composer": composer,
        }.items():
            if val:
                audio[key] = [val]
        audio.save()


def http_get_json(url: str, timeout: int = 12) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def http_get_bytes(url: str, timeout: int = 15) -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


class UnifiedSearchThread(QThread):
    item_ready = pyqtSignal(dict)
    finished_all = pyqtSignal(int)
    failed = pyqtSignal(str)

    def __init__(self, title: str, artist: str, album: str = ""):
        super().__init__()
        self.title = clean_search_part(title)
        self.artist = "" if artist.strip() == "Неизвестный исполнитель" else clean_search_part(artist)
        self.album = "" if album.strip() == "Неизвестный альбом" else clean_search_part(album)
        self._cancelled = False

    def cancel(self) -> None:
        self._cancelled = True

    def run(self) -> None:
        term = " ".join(p for p in [self.artist, self.title] if p).strip() or self.album
        if not term:
            self.failed.emit("Введите название трека или исполнителя")
            return

        count = 0
        seen = set()
        errors: List[str] = []

        # 1. iTunes Search API (быстрый, отдаёт теги + обложки 1200x1200)
        try:
            url = f"https://itunes.apple.com/search?term={urllib.parse.quote(term)}&media=music&entity=song&limit=12"
            data = http_get_json(url, timeout=12)
            for it in data.get("results", []):
                if self._cancelled or count >= 15:
                    break
                art = str(it.get("artworkUrl100") or "")
                if not art:
                    continue
                t_name = str(it.get("trackName") or self.title)
                a_name = str(it.get("artistName") or self.artist)
                al_name = str(it.get("collectionName") or self.album)
                key = f"{t_name.lower()}::{a_name.lower()}::{al_name.lower()}"
                if key in seen:
                    continue
                seen.add(key)
                thumb_url = art.replace("100x100bb", "400x400bb")
                full_url = art.replace("100x100bb", "1200x1200bb")
                try:
                    thumb_bytes = http_get_bytes(thumb_url, timeout=10)
                except Exception:
                    thumb_bytes = b""
                self.item_ready.emit({
                    "source": "iTunes",
                    "title": t_name,
                    "artist": a_name,
                    "album": al_name,
                    "album_artist": a_name,
                    "year": str(it.get("releaseDate") or "")[:4],
                    "genre": str(it.get("primaryGenreName") or ""),
                    "composer": str(it.get("artistName") or ""),
                    "track_number": str(it.get("trackNumber") or ""),
                    "resolution": "1200×1200",
                    "thumb": thumb_bytes,
                    "url": full_url,
                })
                count += 1
        except Exception as exc:
            errors.append(str(exc))

        # 2. Deezer API (без ключей, отличные обложки 1000x1000 + теги)
        if count < 9 and not self._cancelled:
            try:
                dz_url = f"https://api.deezer.com/search?q={urllib.parse.quote(term)}&limit=8"
                dz = http_get_json(dz_url, timeout=10)
                for it in dz.get("data", []):
                    if self._cancelled or count >= 15:
                        break
                    alb = it.get("album") or {}
                    art_obj = it.get("artist") or {}
                    t_name = str(it.get("title") or self.title)
                    a_name = str(art_obj.get("name") or self.artist)
                    al_name = str(alb.get("title") or self.album)
                    key = f"{t_name.lower()}::{a_name.lower()}::{al_name.lower()}"
                    if key in seen:
                        continue
                    seen.add(key)
                    thumb_url = str(alb.get("cover_medium") or alb.get("cover") or "")
                    full_url = str(alb.get("cover_xl") or alb.get("cover_big") or thumb_url)
                    if not thumb_url:
                        continue
                    try:
                        thumb_bytes = http_get_bytes(thumb_url, timeout=10)
                    except Exception:
                        thumb_bytes = b""
                    self.item_ready.emit({
                        "source": "Deezer",
                        "title": t_name,
                        "artist": a_name,
                        "album": al_name,
                        "album_artist": a_name,
                        "year": "",
                        "genre": "",
                        "composer": a_name,
                        "track_number": "",
                        "resolution": "1000×1000",
                        "thumb": thumb_bytes,
                        "url": full_url,
                    })
                    count += 1
            except Exception as exc:
                errors.append(str(exc))

        # 3. MusicBrainz + Cover Art Archive (запасной источник с мягким запросом)
        if count < 6 and not self._cancelled:
            try:
                mb_url = f"https://musicbrainz.org/ws/2/recording/?query={urllib.parse.quote(term)}&fmt=json&limit=5"
                mb = http_get_json(mb_url, timeout=12)
                for rec in mb.get("recordings", [])[:5]:
                    if self._cancelled or count >= 15:
                        break
                    r_title = str(rec.get("title") or self.title)
                    credits = rec.get("artist-credit") or []
                    r_artist = "".join(
                        (ac.get("name", "") if isinstance(ac, dict) else str(ac))
                        + (ac.get("joinphrase", "") if isinstance(ac, dict) else "")
                        for ac in credits
                    ).strip() or self.artist
                    rels = rec.get("releases") or []
                    first_rel = rels[0] if rels else {}
                    r_album = str(first_rel.get("title") or self.album)
                    r_year = str(first_rel.get("date") or "")[:4]
                    key = f"{r_title.lower()}::{r_artist.lower()}::{r_album.lower()}"
                    if key in seen:
                        continue
                    seen.add(key)
                    thumb_bytes = b""
                    full_url = ""
                    rid = first_rel.get("id")
                    if rid:
                        try:
                            caa = http_get_json(f"https://coverartarchive.org/release/{rid}", timeout=8)
                            imgs = caa.get("images") or []
                            if imgs:
                                thumbs = imgs[0].get("thumbnails") or {}
                                thumb_url = thumbs.get("500") or thumbs.get("small") or imgs[0].get("image") or ""
                                full_url = thumbs.get("1200") or imgs[0].get("image") or thumb_url
                                if thumb_url:
                                    thumb_bytes = http_get_bytes(thumb_url, timeout=10)
                        except Exception:
                            pass
                    self.item_ready.emit({
                        "source": "MusicBrainz",
                        "title": r_title,
                        "artist": r_artist,
                        "album": r_album,
                        "album_artist": r_artist,
                        "year": r_year,
                        "genre": "",
                        "composer": r_artist,
                        "track_number": "",
                        "resolution": "Cover Art" if full_url else "Только теги",
                        "thumb": thumb_bytes,
                        "url": full_url,
                    })
                    count += 1
            except Exception as exc:
                errors.append(str(exc))

        if count == 0 and errors:
            self.failed.emit("Не удалось получить ответ от серверов. Попробуйте упростить запрос.")
        else:
            self.finished_all.emit(count)


class CoverDownloadThread(QThread):
    finished_ok = pyqtSignal(bytes)
    failed = pyqtSignal(str)

    def __init__(self, url: str):
        super().__init__()
        self.url = url

    def run(self) -> None:
        try:
            self.finished_ok.emit(http_get_bytes(self.url, timeout=20))
        except Exception as exc:
            self.failed.emit(str(exc))


class TagAndCoverPickerDialog(QDialog):
    def __init__(self, parent: QWidget, artist: str, album: str, title: str, apply_tags_default: bool = True):
        super().__init__(parent)
        self.setWindowTitle("Выберите обложку и теги")
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.Dialog)
        self.resize(740, 660)
        self.selected_item: Optional[dict] = None
        self.selected_bytes: Optional[bytes] = None
        self.apply_tags: bool = apply_tags_default
        self.cards: List[Tuple[QPushButton, dict]] = []
        self._dl_thread: Optional[CoverDownloadThread] = None
        self.worker: Optional[UnifiedSearchThread] = None

        self.setStyleSheet("""
            QDialog { background-color: #0e1116; color: #eef1f5; }
            QLabel { color: #eef1f5; }
            QLineEdit {
                background-color: #141820; border: 1px solid #262e3a;
                border-radius: 6px; padding: 6px 10px; color: #eef1f5; font-size: 12px;
            }
            QLineEdit:focus { border: 1px solid #1692ff; }
            QCheckBox { color: #dce3ed; font-size: 12px; spacing: 8px; }
            QCheckBox::indicator { width: 16px; height: 16px; border: 1.5px solid #64748b; border-radius: 4px; background-color: #1e293b; }
            QCheckBox::indicator:checked { background-color: #2563eb; border-color: #3b82f6; }
        """)

        lay = QVBoxLayout(self)
        lay.setContentsMargins(20, 16, 20, 16)
        lay.setSpacing(10)

        hdr = QHBoxLayout()
        t_lbl = QLabel("Выберите обложку и теги")
        t_lbl.setStyleSheet("font-size: 19px; font-weight: 700;")
        hdr.addWidget(t_lbl)
        hdr.addStretch()
        self.status_lbl = QLabel("iTunes · Deezer · MusicBrainz")
        self.status_lbl.setStyleSheet("color: #9ba5b4; font-size: 12px;")
        hdr.addWidget(self.status_lbl)
        lay.addLayout(hdr)

        qrow = QHBoxLayout()
        qrow.setSpacing(8)
        self.q_artist = QLineEdit("" if artist == "Неизвестный исполнитель" else artist)
        self.q_artist.setPlaceholderText("Исполнитель")
        self.q_title = QLineEdit(title)
        self.q_title.setPlaceholderText("Название трека")
        retry_btn = QPushButton("Найти")
        retry_btn.setObjectName("DarkBtn")
        retry_btn.clicked.connect(lambda: self._start_search(self.q_title.text(), self.q_artist.text(), ""))
        qrow.addWidget(self.q_artist, 2)
        qrow.addWidget(self.q_title, 3)
        qrow.addWidget(retry_btn)
        lay.addLayout(qrow)

        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setStyleSheet("QScrollArea { border: none; background: transparent; }")
        self.grid_container = QWidget()
        self.grid_layout = QGridLayout(self.grid_container)
        self.grid_layout.setSpacing(12)
        self.grid_layout.setAlignment(Qt.AlignmentFlag.AlignTop | Qt.AlignmentFlag.AlignLeft)
        scroll.setWidget(self.grid_container)
        lay.addWidget(scroll, 1)

        footer = QHBoxLayout()
        self.add_genre_chk = QCheckBox("Добавить жанр")
        self.add_genre_chk.setChecked(False)
        self.apply_tags = True
        self.include_genre = False
        self.add_genre_chk.toggled.connect(lambda c: setattr(self, "include_genre", bool(c)))
        footer.addWidget(self.add_genre_chk)
        footer.addStretch()

        cancel_btn = QPushButton("Отмена")
        cancel_btn.setObjectName("DarkBtn")
        cancel_btn.setMinimumHeight(36)
        cancel_btn.clicked.connect(self.reject)

        self.use_btn = QPushButton("Использовать обложку и теги")
        self.use_btn.setObjectName("BlueBtn")
        self.use_btn.setMinimumHeight(36)
        self.use_btn.setEnabled(False)
        self.use_btn.clicked.connect(self._accept_selected)

        footer.addWidget(cancel_btn)
        footer.addWidget(self.use_btn)
        lay.addLayout(footer)

        self._start_search(title, artist, album)

    def _update_use_btn_text(self, checked: bool) -> None:
        self.apply_tags = True
        self.include_genre = bool(checked)
        self.use_btn.setText("Использовать обложку и теги")

    def _start_search(self, title: str, artist: str, album: str) -> None:
        if self.worker and self.worker.isRunning():
            self.worker.cancel()
            self.worker.wait(250)
        while self.grid_layout.count():
            it = self.grid_layout.takeAt(0)
            w = it.widget()
            if w is not None:
                w.deleteLater()
        self.cards.clear()
        self.selected_item = None
        self.selected_bytes = None
        self.use_btn.setEnabled(False)
        self.status_lbl.setText("Поиск в iTunes / Deezer / MusicBrainz...")

        self.worker = UnifiedSearchThread(title, artist, album)
        self.worker.item_ready.connect(self._add_card)
        self.worker.finished_all.connect(self._on_done)
        self.worker.failed.connect(lambda e: self.status_lbl.setText(e))
        self.worker.start()

    def _add_card(self, item: dict) -> None:
        idx = len(self.cards)
        row, col = divmod(idx, 3)

        card = QPushButton()
        card.setFixedSize(214, 258)
        card.setCursor(Qt.CursorShape.PointingHandCursor)
        card.setStyleSheet(self._card_style(False))

        cl = QVBoxLayout(card)
        cl.setContentsMargins(8, 8, 8, 8)
        cl.setSpacing(4)

        img_lbl = QLabel()
        img_lbl.setFixedSize(198, 174)
        img_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        img_lbl.setStyleSheet("background: #171c24; border-radius: 6px;")
        if item.get("thumb"):
            pix = QPixmap()
            if pix.loadFromData(item["thumb"]):
                img_lbl.setPixmap(
                    pix.scaled(198, 174, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
                )
        else:
            img_lbl.setText("■")
            img_lbl.setStyleSheet("background: #171c24; border-radius: 6px; color: #5c6678; font-size: 32px;")
        cl.addWidget(img_lbl)

        title_l = QLabel(item["title"])
        title_l.setStyleSheet("font-size: 12px; font-weight: 600; color: #eef1f5; background: transparent;")
        cl.addWidget(title_l)

        sub_l = QLabel(f"{item['artist']} · {item['resolution']}")
        sub_l.setStyleSheet("font-size: 11px; color: #9ba5b4; background: transparent;")
        cl.addWidget(sub_l)

        meta_str = " · ".join(x for x in [item["source"], item.get("album", ""), item.get("year", "")] if x)
        meta_l = QLabel(meta_str)
        meta_l.setStyleSheet("font-size: 10px; color: #6d7b91; background: transparent;")
        cl.addWidget(meta_l)

        card.clicked.connect(lambda _, c=card, it=item: self._select_card(c, it))
        self.grid_layout.addWidget(card, row, col)
        self.cards.append((card, item))
        if idx == 0:
            self._select_card(card, item)
        self.status_lbl.setText(f"Найдено вариантов: {len(self.cards)}")

    @staticmethod
    def _card_style(selected: bool) -> str:
        border = "2px solid #1692ff" if selected else "1px solid #232a35"
        bg = "#142030" if selected else "#141820"
        return f"QPushButton {{ background-color: {bg}; border: {border}; border-radius: 9px; text-align: left; }}"

    def _select_card(self, target_card: QPushButton, item: dict) -> None:
        for c, _ in self.cards:
            c.setStyleSheet(self._card_style(c is target_card))
        self.selected_item = item
        self.selected_bytes = item.get("thumb") or None
        self.use_btn.setEnabled(True)

    def _accept_selected(self) -> None:
        if not self.selected_item:
            return
        url = self.selected_item.get("url") or ""
        if not url:
            self.accept()
            return
        self.use_btn.setEnabled(False)
        self.status_lbl.setText("Скачиваю обложку в полном качестве...")
        self._dl_thread = CoverDownloadThread(url)
        self._dl_thread.finished_ok.connect(self._on_dl_ok)
        self._dl_thread.failed.connect(lambda _: self.accept())
        self._dl_thread.start()

    def _on_dl_ok(self, raw: bytes) -> None:
        self.selected_bytes = raw
        self.accept()

    def closeEvent(self, event) -> None:
        if self.worker and self.worker.isRunning():
            self.worker.cancel()
            self.worker.wait(300)
        super().closeEvent(event)

    def _on_done(self, count: int) -> None:
        if count == 0:
            self.status_lbl.setText("Ничего не найдено — попробуйте упростить запрос")
        else:
            self.status_lbl.setText(f"{count} вариантов · iTunes / Deezer / MusicBrainz")


class TagEditorDialog(QDialog):
    def __init__(self, parent: QWidget, meta: TrackMeta):
        super().__init__(parent)
        self.setWindowTitle("Редактор тегов и обложки")
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.Dialog)
        self.resize(520, 720)
        self.meta = meta
        self.pending_cover_bytes: Optional[bytes] = None
        self.remove_cover = False

        self.setStyleSheet("""
            QDialog { background-color: #0e1116; color: #eef1f5; }
            QLineEdit {
                background-color: #141820;
                border: 1px solid #262e3a;
                border-radius: 6px;
                padding: 8px 12px;
                color: #eef1f5;
                font-size: 13px;
            }
            QLineEdit:focus { border: 1px solid #1692ff; }
            QLabel#FieldLbl { color: #8b95a5; font-size: 12px; font-weight: 500; }
        """)

        lay = QVBoxLayout(self)
        lay.setContentsMargins(22, 18, 22, 18)
        lay.setSpacing(12)

        hdr = QLabel("Редактор тегов")
        hdr.setStyleSheet("font-size: 20px; font-weight: 700;")
        lay.addWidget(hdr)

        cover_wrap = QWidget()
        cw_lay = QVBoxLayout(cover_wrap)
        cw_lay.setContentsMargins(0, 0, 0, 0)
        cw_lay.setAlignment(Qt.AlignmentFlag.AlignCenter)

        self.cover_lbl = QLabel()
        self.cover_lbl.setFixedSize(230, 230)
        self.cover_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.cover_lbl.setStyleSheet("background: #171c24; border-radius: 12px;")
        self._current_cover_raw = extract_cover_bytes(meta.path)
        self.cover_lbl.setPixmap(make_cover_pixmap(self._current_cover_raw, 230))
        cw_lay.addWidget(self.cover_lbl, 0, Qt.AlignmentFlag.AlignCenter)

        cover_btns = QHBoxLayout()
        cover_btns.setSpacing(8)
        pick_file_btn = QPushButton("Свой файл")
        pick_file_btn.setObjectName("DarkBtn")
        pick_file_btn.clicked.connect(self._pick_local_cover)

        find_cover_btn = QPushButton("Выбрать обложку")
        find_cover_btn.setObjectName("DarkBtn")
        find_cover_btn.clicked.connect(lambda: self._open_picker(False))

        del_cover_btn = QPushButton("Удалить")
        del_cover_btn.setObjectName("DarkBtn")
        del_cover_btn.clicked.connect(self._clear_cover)

        cover_btns.addWidget(pick_file_btn)
        cover_btns.addWidget(find_cover_btn)
        cover_btns.addWidget(del_cover_btn)
        cw_lay.addLayout(cover_btns)
        lay.addWidget(cover_wrap)

        self.fetch_btn = QPushButton("Загрузить теги и обложки")
        self.fetch_btn.setMinimumHeight(40)
        self.fetch_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.fetch_btn.setStyleSheet(
            "QPushButton { background-color: #3B82F6; color: white; border: none; border-radius: 8px; "
            "font-size: 13px; font-weight: 600; } "
            "QPushButton:hover { background-color: #219bf7; }"
        )
        self.fetch_btn.clicked.connect(lambda: self._open_picker(True))
        lay.addWidget(self.fetch_btn)

        self.info_lbl = QLabel("Метаданные трека")
        self.info_lbl.setStyleSheet("color: #8b95a5; font-size: 12px;")
        lay.addWidget(self.info_lbl)

        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setStyleSheet("QScrollArea { border: none; background: transparent; }")
        form_w = QWidget()
        form = QFormLayout(form_w)
        form.setVerticalSpacing(10)
        form.setHorizontalSpacing(14)

        self.ed_title = QLineEdit(meta.title)
        self.ed_album = QLineEdit("" if meta.album == "Неизвестный альбом" else meta.album)
        self.ed_artist = QLineEdit("" if meta.artist == "Неизвестный исполнитель" else meta.artist)
        self.ed_album_artist = QLineEdit(meta.album_artist)
        self.ed_year = QLineEdit(meta.year)
        self.ed_composer = QLineEdit(getattr(meta, "composer", ""))
        self.ed_genre = QLineEdit(meta.genre)
        self.ed_track = QLineEdit(meta.track_number)
        self.ed_comment = QLineEdit(meta.comment)

        for label_text, widget in [
            ("Название трека", self.ed_title),
            ("Альбом", self.ed_album),
            ("Исполнитель", self.ed_artist),
            ("Исполнитель альбома", self.ed_album_artist),
            ("Год", self.ed_year),
            ("Композитор", self.ed_composer),
            ("Жанр", self.ed_genre),
            ("Номер трека", self.ed_track),
            ("Комментарий", self.ed_comment),
        ]:
            lbl = QLabel(label_text)
            lbl.setObjectName("FieldLbl")
            form.addRow(lbl, widget)

        scroll.setWidget(form_w)
        lay.addWidget(scroll, 1)

        footer = QHBoxLayout()
        footer.addStretch()
        cancel_btn = QPushButton("Отмена")
        cancel_btn.setObjectName("DarkBtn")
        cancel_btn.setMinimumHeight(36)
        cancel_btn.clicked.connect(self.reject)

        save_btn = QPushButton("Сохранить теги")
        save_btn.setObjectName("BlueBtn")
        save_btn.setMinimumHeight(36)
        save_btn.clicked.connect(self.accept)

        footer.addWidget(cancel_btn)
        footer.addWidget(save_btn)
        lay.addLayout(footer)

    def _pick_local_cover(self) -> None:
        fp, _ = QFileDialog.getOpenFileName(
            self,
            "Выберите обложку",
            "",
            "Images (*.jpg *.jpeg *.png *.webp)",
        )
        if not fp:
            return
        try:
            raw = Path(fp).read_bytes()
            self.pending_cover_bytes = raw
            self.remove_cover = False
            self.cover_lbl.setPixmap(make_cover_pixmap(raw, 230))
        except Exception as exc:
            self.info_lbl.setText(f"Не удалось прочитать изображение: {exc}")

    def _clear_cover(self) -> None:
        self.pending_cover_bytes = None
        self.remove_cover = True
        self.cover_lbl.setPixmap(make_cover_pixmap(None, 230))

    def _open_picker(self, apply_tags_default: bool) -> None:
        dlg = TagAndCoverPickerDialog(
            self,
            self.ed_artist.text(),
            self.ed_album.text(),
            self.ed_title.text(),
            apply_tags_default=apply_tags_default,
        )
        if dlg.exec() == QDialog.DialogCode.Accepted and dlg.selected_item:
            it = dlg.selected_item
            if dlg.selected_bytes:
                self.pending_cover_bytes = dlg.selected_bytes
                self.remove_cover = False
                self.cover_lbl.setPixmap(make_cover_pixmap(dlg.selected_bytes, 230))
            if dlg.apply_tags:
                if it.get("title"):
                    self.ed_title.setText(it["title"])
                if it.get("artist"):
                    self.ed_artist.setText(it["artist"])
                if it.get("album"):
                    self.ed_album.setText(it["album"])
                if it.get("album_artist"):
                    self.ed_album_artist.setText(it["album_artist"])
                if it.get("year"):
                    self.ed_year.setText(it["year"])
                if it.get("composer"):
                    self.ed_composer.setText(it["composer"])
                if getattr(dlg, "include_genre", False) and it.get("genre"):
                    self.ed_genre.setText(it["genre"])
                if it.get("track_number"):
                    self.ed_track.setText(it["track_number"])
                self.info_lbl.setText(f"Теги и обложка подтянуты ({it['source']}) — нажмите «Сохранить теги»")
            else:
                self.info_lbl.setText(f"Обложка выбрана ({it['source']}) — нажмите «Сохранить теги»")

    def get_fields(self) -> Dict[str, str]:
        return {
            "title": self.ed_title.text().strip(),
            "album": self.ed_album.text().strip(),
            "artist": self.ed_artist.text().strip(),
            "album_artist": self.ed_album_artist.text().strip(),
            "year": self.ed_year.text().strip(),
            "composer": self.ed_composer.text().strip(),
            "genre": self.ed_genre.text().strip(),
            "track_number": self.ed_track.text().strip(),
            "comment": self.ed_comment.text().strip(),
        }


def decode_audio_mono(file_path: str, target_sr: int = 44100, max_seconds: int = 60) -> Tuple[np.ndarray, int]:
    if imageio_ffmpeg is not None:
        ffmpeg_exe = imageio_ffmpeg.get_ffmpeg_exe()
        cmd = [
            ffmpeg_exe,
            "-v", "error",
            "-i", file_path,
            "-t", str(max_seconds),
            "-ac", "1",
            "-ar", str(target_sr),
            "-f", "s16le",
            "pipe:1",
        ]
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **_silent_subprocess_kwargs())
        if proc.returncode == 0 and len(proc.stdout) > 4096:
            samples = np.frombuffer(proc.stdout, dtype=np.int16).astype(np.float32) / 32768.0
            return samples, target_sr

    if Path(file_path).suffix.lower() == ".wav":
        with wave.open(file_path, "rb") as wf:
            sr = wf.getframerate()
            n_ch = wf.getnchannels()
            n_frames = min(wf.getnframes(), sr * max_seconds)
            raw = wf.readframes(n_frames)
            data = np.frombuffer(raw, dtype=np.int16).astype(np.float32) / 32768.0
            if n_ch > 1:
                data = data.reshape(-1, n_ch).mean(axis=1)
            return data, sr

    raise RuntimeError("Не удалось декодировать аудио для спектрограммы")


def compute_spek_color(norm: float) -> Tuple[int, int, int]:
    v = max(0.0, min(1.0, norm))
    if v < 0.2:
        t = v / 0.2
        return (int(5 + 25 * t), int(8 + 20 * t), int(25 + 110 * t))
    if v < 0.42:
        t = (v - 0.2) / 0.22
        return (int(30 - 15 * t), int(28 + 150 * t), int(135 + 100 * t))
    if v < 0.65:
        t = (v - 0.42) / 0.23
        return (int(15 + 195 * t), int(178 + 55 * t), int(235 - 175 * t))
    if v < 0.85:
        t = (v - 0.65) / 0.20
        return (int(210 + 45 * t), int(233 - 110 * t), int(60 - 40 * t))
    t = (v - 0.85) / 0.15
    return (255, int(123 + 120 * t), int(20 + 210 * t))


def build_quality_report(cutoff_khz: float, meta: TrackMeta) -> Tuple[str, str, str]:
    is_lossless = meta.fmt in {"FLAC", "WAV", "ALAC", "APE"}
    spec_info = f"({meta.fmt} {meta.bitrate_kbps} kbps • {meta.sample_rate} Hz)"

    if is_lossless:
        if cutoff_khz < 18.5:
            return ("fake", "FAKE QUALITY", f"Похоже на транскод из MP3 (срез на {cutoff_khz:.1f} кГц) {spec_info}")
        return ("true", "TRUE QUALITY", f"Честный Lossless (спектр до {cutoff_khz:.1f} кГц) {spec_info}")

    if meta.bitrate_kbps >= 280:
        if cutoff_khz >= 19.3:
            return ("true", "TRUE QUALITY", f"Честные 320 kbps / Lossless (спектр до {cutoff_khz:.1f} кГц) {spec_info}")
        if cutoff_khz < 17.5:
            return ("fake", "FAKE QUALITY", f"Вероятный апскейл из 128 kbps (срез на {cutoff_khz:.1f} кГц) {spec_info}")
        return ("warn", "SUSPECT QUALITY", f"Возможный транскод 192–256 kbps (спектр до {cutoff_khz:.1f} кГц) {spec_info}")

    if cutoff_khz < 16.5:
        return ("fake", "FAKE QUALITY", f"Сильный срез частот на {cutoff_khz:.1f} кГц {spec_info}")
    return ("warn", "MEDIUM QUALITY", f"VBR / средний битрейт (спектр до {cutoff_khz:.1f} кГц) {spec_info}")


class SpekAnalyzeThread(QThread):
    finished_ok = pyqtSignal(str, object)
    failed = pyqtSignal(str, str)

    def __init__(self, meta: TrackMeta, n_fft: int = 2048, max_seconds: int = 60):
        super().__init__()
        self.meta = meta
        self.n_fft = 4096 if int(n_fft) == 4096 else 2048
        self.max_seconds = max(15, min(180, int(max_seconds)))
        self._cancelled = False

    def cancel(self) -> None:
        self._cancelled = True

    def run(self) -> None:
        try:
            target_sr = 44100 if self.meta.sample_rate <= 44100 else 48000
            samples, sr = decode_audio_mono(self.meta.path, target_sr=target_sr, max_seconds=self.max_seconds)
            if self._cancelled:
                return

            n_fft = self.n_fft
            hop = max(512, len(samples) // 320)
            window = np.hanning(n_fft).astype(np.float32)

            frames = []
            for start in range(0, len(samples) - n_fft, hop):
                if self._cancelled:
                    return
                chunk = samples[start : start + n_fft] * window
                mag = np.abs(np.fft.rfft(chunk)) / (n_fft * 0.5)
                db = 20.0 * np.log10(np.maximum(mag, 1e-6))
                frames.append(db)

            if not frames:
                raise RuntimeError("Слишком короткий файл")

            spec = np.stack(frames, axis=0)
            freqs = np.fft.rfftfreq(n_fft, d=1.0 / sr)
            avg_db = np.percentile(spec, 85, axis=0)

            cutoff_khz = min(22.0, sr / 2000.0)
            search_mask = (freqs >= 8000) & (freqs <= min(22000, sr * 0.49))
            search_freqs = freqs[search_mask]
            search_db = avg_db[search_mask]
            noise_floor = np.percentile(search_db[-16:], 50) if len(search_db) >= 16 else -92.0
            threshold = max(-86.0, noise_floor + 8.5)

            for i in range(len(search_freqs) - 1, -1, -1):
                if search_db[i] > threshold:
                    cutoff_khz = float(search_freqs[i] / 1000.0)
                    break

            width = min(320, spec.shape[0])
            height = 240
            rgb = np.zeros((height, width, 3), dtype=np.uint8)
            freq_bins = np.linspace(0, spec.shape[1] - 1, height).astype(int)
            time_bins = np.linspace(0, spec.shape[0] - 1, width).astype(int)
            sub = spec[np.ix_(time_bins, freq_bins)]
            norm_mat = np.clip((sub + 96.0) / 86.0, 0.0, 1.0)

            for x in range(width):
                for y in range(height):
                    rgb[y, x] = compute_spek_color(float(norm_mat[x, height - 1 - y]))

            qimg = QImage(rgb.data, width, height, width * 3, QImage.Format.Format_RGB888).copy()

            log_freqs = np.geomspace(20.0, 20000.0, 128)
            interp_db = np.clip(np.interp(log_freqs, freqs, avg_db), -96.0, 0.0)
            verdict, headline, detail = build_quality_report(cutoff_khz, self.meta)

            payload = {
                "freqs": log_freqs,
                "avg_db": interp_db,
                "frames": spec[np.ix_(np.linspace(0, spec.shape[0] - 1, min(90, spec.shape[0])).astype(int), np.arange(spec.shape[1]))],
                "raw_freqs": freqs,
                "image": qimg,
                "cutoff_khz": cutoff_khz,
                "verdict": verdict,
                "headline": headline,
                "detail": detail,
            }
            if not self._cancelled:
                self.finished_ok.emit(self.meta.path, payload)
        except Exception as exc:
            if not self._cancelled:
                self.failed.emit(self.meta.path, str(exc))


class SpectrumWidget(QWidget):
    """Чистая гладкая заливка волны без грубой многослойной обводки."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setMinimumSize(460, 320)
        self.mode = "spectrum"
        self.data: Optional[dict] = None
        self.current_curve = np.full(128, -92.0, dtype=np.float32)
        self.anim_step = 0
        self.is_playing = False
        self.status_text = "Выберите трек во вкладке «ТРЕКИ», чтобы увидеть спектрограмму"

        self.anim_timer = QTimer(self)
        self.anim_timer.timeout.connect(self._tick)
        self.anim_timer.start(16)
        self._frame_cursor = 0.0
        self._last_tick = time.perf_counter()

    def set_mode(self, mode: str) -> None:
        self.mode = mode
        self.update()

    def set_playing(self, playing: bool) -> None:
        self.is_playing = playing
        self._last_tick = time.perf_counter()

    def set_loading(self, title: str) -> None:
        self.data = None
        self.status_text = f"Анализирую спектр: {title}..."
        self.update()

    def set_error(self, msg: str) -> None:
        self.data = None
        self.status_text = f"Не удалось построить спектр: {msg}"
        self.update()

    def set_analysis(self, payload: dict) -> None:
        self.data = payload
        self.current_curve = payload["avg_db"].copy().astype(np.float32)
        self.anim_step = 0
        self._frame_cursor = 0.0
        self._norm_xs = (np.log10(payload["freqs"]) - math.log10(20.0)) / (math.log10(20000.0) - math.log10(20.0))
        self._interp_frames = [
            np.clip(np.interp(payload["freqs"], payload["raw_freqs"], fr), -96.0, 0.0).astype(np.float32)
            for fr in payload["frames"]
        ]
        self.update()

    def _tick(self) -> None:
        if self.mode != "spectrum" or self.data is None:
            return
        now = time.perf_counter()
        dt = min(0.05, max(0.004, now - self._last_tick))
        self._last_tick = now
        if self.is_playing and getattr(self, "_interp_frames", None):
            frames = self._interp_frames
            self._frame_cursor = (self._frame_cursor + dt * 16.0) % len(frames)
            i0 = int(self._frame_cursor)
            i1 = (i0 + 1) % len(frames)
            frac = self._frame_cursor - i0
            target = frames[i0] * (1.0 - frac) + frames[i1] * frac
            alpha = 1.0 - math.exp(-22.0 * dt)
            self.current_curve = self.current_curve + (target - self.current_curve) * alpha
        else:
            alpha = 1.0 - math.exp(-10.0 * dt)
            self.current_curve = self.current_curve + (self.data["avg_db"] - self.current_curve) * alpha
        self.update()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)

        w, h = self.width(), self.height()
        grad = QLinearGradient(0, 0, w, h)
        grad.setColorAt(0.0, QColor("#181c20"))
        grad.setColorAt(0.6, QColor("#1f2226"))
        grad.setColorAt(1.0, QColor("#2a2625"))
        p.fillRect(self.rect(), grad)

        left, right, top, bottom = 46, 18, 16, 28
        plot_w = max(10, w - left - right)
        plot_h = max(10, h - top - bottom)

        grid_pen = QPen(QColor(255, 255, 255, 28), 1)
        p.setFont(QFont("Consolas", 9))
        for db in [0, -12, -24, -36, -48, -60, -72, -84, -96]:
            y = top + ((0 - db) / 96.0) * plot_h
            p.setPen(grid_pen)
            p.drawLine(QPointF(left, y), QPointF(left + plot_w, y))
            p.setPen(QColor(186, 198, 212, 185))
            p.drawText(4, int(y - 8), left - 12, 16, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter, str(db))

        hz_ticks = [
            (20, "20"), (50, "50"), (100, "100"), (200, "200"),
            (500, "500"), (1000, "1k"), (2000, "2k"), (5000, "5k"),
            (10000, "10k"), (20000, "20k"),
        ]
        log_min, log_max = math.log10(20.0), math.log10(20000.0)
        for hz, label in hz_ticks:
            x = left + ((math.log10(hz) - log_min) / (log_max - log_min)) * plot_w
            p.setPen(grid_pen)
            p.drawLine(QPointF(x, top), QPointF(x, top + plot_h))
            p.setPen(QColor(186, 198, 212, 185))
            p.drawText(int(x - 18), int(top + plot_h + 6), 36, 18, Qt.AlignmentFlag.AlignCenter, label)

        if self.data is None:
            p.setPen(QColor("#9aa6b5"))
            p.setFont(QFont("Segoe UI", 11))
            p.drawText(left, top, plot_w, plot_h, Qt.AlignmentFlag.AlignCenter, self.status_text)
            p.end()
            return

        if self.mode == "real":
            img: QImage = self.data["image"]
            scaled = img.scaled(int(plot_w), int(plot_h), Qt.AspectRatioMode.IgnoreAspectRatio, Qt.TransformationMode.SmoothTransformation)
            p.drawImage(int(left), int(top), scaled)
            if getattr(self, "show_cutoff", True):
                cutoff_hz = max(20.0, min(20000.0, self.data["cutoff_khz"] * 1000.0))
                cutoff_y = top + (1.0 - (cutoff_hz / 22050.0)) * plot_h
                p.setPen(QPen(QColor(255, 255, 255, 210), 1.2, Qt.PenStyle.DashLine))
                p.drawLine(QPointF(left, cutoff_y), QPointF(left + plot_w, cutoff_y))
            p.end()
            return

        norm_xs = getattr(self, "_norm_xs", None)
        if norm_xs is None:
            freqs = self.data["freqs"]
            norm_xs = (np.log10(freqs) - log_min) / (log_max - log_min)
        xs = left + norm_xs * plot_w
        smooth = np.convolve(np.pad(self.current_curve, 2, mode="edge"), [0.12, 0.22, 0.32, 0.22, 0.12], mode="valid")
        pts = [(float(xs[i]), top + ((0.0 - float(smooth[i])) / 96.0) * plot_h) for i in range(len(smooth))]

        wave_path = QPainterPath()
        wave_path.moveTo(pts[0][0], pts[0][1])
        for i in range(1, len(pts) - 1):
            mx = (pts[i][0] + pts[i + 1][0]) * 0.5
            my = (pts[i][1] + pts[i + 1][1]) * 0.5
            wave_path.quadTo(pts[i][0], pts[i][1], mx, my)
        wave_path.lineTo(pts[-1][0], pts[-1][1])

        fill_path = QPainterPath(wave_path)
        fill_path.lineTo(left + plot_w, top + plot_h)
        fill_path.lineTo(left, top + plot_h)
        fill_path.closeSubpath()

        fill_grad = QLinearGradient(0, top + plot_h * 0.35, 0, top + plot_h)
        fill_grad.setColorAt(0.0, QColor(24, 174, 245, 165))
        fill_grad.setColorAt(0.55, QColor(18, 128, 200, 92))
        fill_grad.setColorAt(1.0, QColor(14, 72, 118, 18))
        p.fillPath(fill_path, fill_grad)

        p.setPen(QPen(QColor(84, 204, 255, 185), 1.15))
        p.drawPath(wave_path)
        p.end()


class MinimalSeekSlider(QSlider):
    seekRequested = pyqtSignal(int)

    def __init__(self, orientation=Qt.Orientation.Horizontal, parent=None):
        super().__init__(orientation, parent)
        self._dragging = False
        self._hovered = False
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setMouseTracking(True)

    def _value_from_x(self, x: float) -> int:
        pad = 2.0
        w = max(1.0, self.width() - pad * 2.0)
        ratio = max(0.0, min(1.0, (x - pad) / w))
        return int(round(self.minimum() + ratio * (self.maximum() - self.minimum())))

    def enterEvent(self, event) -> None:
        self._hovered = True
        self.update()
        super().enterEvent(event)

    def leaveEvent(self, event) -> None:
        self._hovered = False
        self.update()
        super().leaveEvent(event)

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            self._dragging = True
            val = self._value_from_x(event.position().x())
            self.setValue(val)
            self.update()
            event.accept()
            return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event) -> None:
        if self._dragging and (event.buttons() & Qt.MouseButton.LeftButton):
            val = self._value_from_x(event.position().x())
            self.setValue(val)
            self.update()
            event.accept()
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton and self._dragging:
            val = self._value_from_x(event.position().x())
            self.setValue(val)
            self._dragging = False
            self.seekRequested.emit(val)
            self.update()
            event.accept()
            return
        super().mouseReleaseEvent(event)

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)

        pad = 2.0
        cy = self.height() * 0.5
        track_h = 3.0 if (self._hovered or self._dragging) else 2.0
        track_w = max(1.0, self.width() - pad * 2.0)

        rng = max(1, self.maximum() - self.minimum())
        ratio = max(0.0, min(1.0, (self.value() - self.minimum()) / rng))
        fill_w = track_w * ratio
        hx = pad + fill_w

        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#202630"))
        p.drawRoundedRect(QRectF(pad, cy - track_h * 0.5, track_w, track_h), 1.0, 1.0)

        if fill_w > 0.5:
            p.setBrush(QColor("#1e9cff"))
            p.drawRoundedRect(QRectF(pad, cy - track_h * 0.5, fill_w, track_h), 1.0, 1.0)

        if self._hovered or self._dragging:
            p.setBrush(QColor("#ffffff"))
            p.drawEllipse(QPointF(hx, cy), 4.0, 4.0)

        p.end()


# ==============================================================================
# Lossless MP3 Cutter & Auto Silence Removal (mp3DirectCut Engine)
# ==============================================================================

_MP3_BITRATES_V1_L1 = [0, 32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448, 0]
_MP3_BITRATES_V1_L2 = [0, 32, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384, 0]
_MP3_BITRATES_V1_L3 = [0, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 0]
_MP3_BITRATES_V2_L1 = [0, 32, 48, 56, 64, 80, 96, 112, 128, 144, 160, 176, 192, 224, 256, 0]
_MP3_BITRATES_V2_L23 = [0, 8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144, 160, 0]

_MP3_SAMPLERATES = {
    3: [44100, 48000, 32000, 0],  # MPEG 1
    2: [22050, 24000, 16000, 0],  # MPEG 2
    0: [11025, 12000, 8000, 0],   # MPEG 2.5
}


def _mp3_id3v2_end(data: bytes) -> int:
    if len(data) < 10 or data[:3] != b"ID3":
        return 0
    flags = data[5]
    size = (
        ((data[6] & 0x7F) << 21)
        | ((data[7] & 0x7F) << 14)
        | ((data[8] & 0x7F) << 7)
        | (data[9] & 0x7F)
    )
    end = 10 + size + (10 if (flags & 0x10) else 0)
    return min(len(data), end)


def _mp3_id3v1_start(data: bytes) -> int:
    if len(data) >= 128 and data[-128:-125] == b"TAG":
        return len(data) - 128
    return len(data)


def _parse_mp3_frame_header(data: bytes, pos: int) -> Optional[Tuple[int, float]]:
    if pos + 4 > len(data):
        return None
    b0, b1, b2 = data[pos], data[pos + 1], data[pos + 2]
    if b0 != 0xFF or (b1 & 0xE0) != 0xE0:
        return None
    ver_id = (b1 >> 3) & 0x03
    layer_id = (b1 >> 1) & 0x03
    br_idx = (b2 >> 4) & 0x0F
    sr_idx = (b2 >> 2) & 0x03
    pad = (b2 >> 1) & 0x01
    if ver_id == 1 or layer_id == 0 or br_idx in (0, 15) or sr_idx == 3:
        return None
    sr = _MP3_SAMPLERATES[ver_id][sr_idx]
    if sr <= 0:
        return None
    if ver_id == 3:  # MPEG 1
        if layer_id == 3:
            br = _MP3_BITRATES_V1_L1[br_idx] * 1000
            samples = 384
            flen = int((12 * br // sr + pad) * 4)
        elif layer_id == 2:
            br = _MP3_BITRATES_V1_L2[br_idx] * 1000
            samples = 1152
            flen = int(144 * br // sr + pad)
        else:
            br = _MP3_BITRATES_V1_L3[br_idx] * 1000
            samples = 1152
            flen = int(144 * br // sr + pad)
    else:  # MPEG 2 / 2.5
        if layer_id == 3:
            br = _MP3_BITRATES_V2_L1[br_idx] * 1000
            samples = 384
            flen = int((12 * br // sr + pad) * 4)
        elif layer_id == 2:
            br = _MP3_BITRATES_V2_L23[br_idx] * 1000
            samples = 1152
            flen = int(144 * br // sr + pad)
        else:
            br = _MP3_BITRATES_V2_L23[br_idx] * 1000
            samples = 576
            flen = int(72 * br // sr + pad)
    if flen < 24 or pos + flen > len(data):
        return None
    return flen, samples / float(sr)


def _is_xing_or_vbri_frame(frame: bytes) -> bool:
    head = frame[:80]
    return b"Xing" in head or b"Info" in head or b"VBRI" in head


def parse_mp3_frames(data: bytes) -> Tuple[bytes, List[Tuple[int, int, float, float]], bytes]:
    start = _mp3_id3v2_end(data)
    end = _mp3_id3v1_start(data)
    id3v2 = data[:start]
    id3v1 = data[end:]

    pos = start
    frames: List[Tuple[int, int, float, float]] = []
    t = 0.0
    first_audio_checked = False
    while pos + 4 <= end:
        parsed = _parse_mp3_frame_header(data, pos)
        if parsed is None:
            nxt = data.find(b"\xFF", pos + 1, end)
            if nxt == -1:
                break
            pos = nxt
            continue
        flen, dur = parsed
        if pos + flen > end:
            break
        if not frames and not first_audio_checked:
            first_audio_checked = True
            if _is_xing_or_vbri_frame(data[pos:pos + flen]):
                pos += flen
                continue
        # Confirm sync with next frame when starting out to dodge false ID3/garbage sync bytes
        if not frames and pos + flen + 4 <= end:
            if _parse_mp3_frame_header(data, pos + flen) is None:
                nxt = data.find(b"\xFF", pos + 1, end)
                if nxt == -1:
                    break
                pos = nxt
                continue
        frames.append((pos, flen, t, t + dur))
        t += dur
        pos += flen
    return id3v2, frames, id3v1


def merge_ranges(ranges: List[Tuple[float, float]], eps: float = 0.002) -> List[Tuple[float, float]]:
    clean = sorted([(max(0.0, a), max(0.0, b)) for a, b in ranges if b - a > eps])
    if not clean:
        return []
    out = [clean[0]]
    for a, b in clean[1:]:
        pa, pb = out[-1]
        if a <= pb + eps:
            out[-1] = (pa, max(pb, b))
        else:
            out.append((a, b))
    return out


def invert_cut_ranges(total_sec: float, cut_ranges: List[Tuple[float, float]]) -> List[Tuple[float, float]]:
    cuts = merge_ranges([(max(0.0, a), min(total_sec, b)) for a, b in cut_ranges])
    if not cuts:
        return [(0.0, total_sec)]
    keep: List[Tuple[float, float]] = []
    cur = 0.0
    for a, b in cuts:
        if a - cur > 0.005:
            keep.append((cur, a))
        cur = max(cur, b)
    if total_sec - cur > 0.005:
        keep.append((cur, total_sec))
    return keep


_DISC_SUFFIX_RE = re.compile(
    r"\s*(?:[\(\[\{]\s*(?:disc|disk|cd|диск)\s*(?:\d+|one|two|three|four|i{1,3}|iv)\s*[\)\]\}]"
    r"|(?:[-–—,:]+\s*)?(?:disc|disk|cd|диск)\s*(?:\d+|one|two|three|four)\b)\s*$",
    flags=re.IGNORECASE,
)


def _strip_disc_suffix(album: str) -> str:
    """Убирает суффиксы Disc 1 / Disk 2 / CD1 / Disc One / (CD 2) с конца названия альбома."""
    raw = (album or "").strip()
    if not raw:
        return ""
    cleaned = raw
    for _ in range(2):
        nxt = _DISC_SUFFIX_RE.sub("", cleaned).strip(" -–—,:()[]")
        if nxt == cleaned:
            break
        cleaned = nxt
    return cleaned or raw


def _extract_disc_number(album: str) -> int:
    raw = (album or "").strip()
    m = _DISC_SUFFIX_RE.search(raw)
    if not m:
        return 1
    seg = m.group(0).lower()
    m_num = re.search(r"\d+", seg)
    if m_num:
        return max(1, int(m_num.group(0)))
    word_map = {"one": 1, "two": 2, "three": 3, "four": 4, "iii": 3, "ii": 2, "iv": 4, "i": 1}
    for w, n in word_map.items():
        if re.search(rf"\b{w}\b", seg):
            return n
    return 1


def _track_sort_key(t: "TrackMeta") -> Tuple[int, int, str]:
    disc_n = _extract_disc_number(t.album)
    tn_raw = str(t.track_number or "").split("/")[0].strip()
    m_tr = re.search(r"\d+", tn_raw)
    tr_n = int(m_tr.group(0)) if m_tr else 9999
    return (disc_n, tr_n, (t.title or "").lower())


def make_album_key(artist: str, album: str) -> str:
    a = _split_primary_artist(artist or "Неизвестный исполнитель").strip().lower()
    al = _strip_disc_suffix(album or "").strip().lower()
    return f"{a}||{al}"


def rating_palette(score: int) -> Tuple[str, str, str]:
    """Returns (text_hex, bg_rgba, border_rgba) for 1-10 rating."""
    if score <= 0:
        return "#8f9aab", "rgba(255,255,255,0.04)", "#2b3342"
    if score <= 4:
        return "#EF4444", "rgba(239,68,68,0.16)", "rgba(239,68,68,0.55)"
    if score <= 6:
        return "#F59E0B", "rgba(245,158,11,0.16)", "rgba(245,158,11,0.55)"
    return "#22C55E", "rgba(34,197,94,0.16)", "rgba(34,197,94,0.55)"


def measure_track_rms_gain(path: str, target_lufs: float = -14.0) -> float:
    """EBU R128 / K-weighted LUFS оценка громкости трека к цели -14 LUFS с защитой от клиппинга."""
    try:
        samples, sr = decode_audio_mono(path, target_sr=16000, max_seconds=180)
        if samples.size == 0 or sr <= 0:
            return 1.0
        x = np.asarray(samples, dtype=np.float64)
        # Упрощённый K-weighting фильтр (high-shelf усиление ВЧ + отсечка инфрабаса)
        alpha_hp = math.exp(-2.0 * math.pi * 60.0 / float(sr))
        hp = np.empty_like(x)
        hp[0] = x[0]
        for i in range(1, min(x.size, 16000 * 60)):
            hp[i] = alpha_hp * (hp[i - 1] + x[i] - x[i - 1])
        if x.size > 16000 * 60:
            hp = x
        else:
            x = hp
        block_len = max(256, int(sr * 0.400))
        hop_len = max(128, int(sr * 0.100))
        energies: List[float] = []
        pos = 0
        while pos + block_len <= x.size:
            seg = x[pos:pos + block_len]
            ms = float(np.mean(seg * seg))
            if ms > 1e-9:
                l_blk = -0.691 + 10.0 * math.log10(ms)
                if l_blk > -70.0:  # absolute gate
                    energies.append(ms)
            pos += hop_len
        if not energies:
            ms_all = float(np.mean(x * x) + 1e-12)
            lufs = -0.691 + 10.0 * math.log10(ms_all)
        else:
            arr_e = np.array(energies, dtype=np.float64)
            ungated_l = -0.691 + 10.0 * math.log10(float(np.mean(arr_e)))
            rel_thr = 10.0 ** (((ungated_l - 10.0) + 0.691) / 10.0)
            gated = arr_e[arr_e >= rel_thr]
            mean_e = float(np.mean(gated)) if gated.size > 0 else float(np.mean(arr_e))
            lufs = -0.691 + 10.0 * math.log10(max(1e-12, mean_e))
        peak = float(np.max(np.abs(samples)) + 1e-9)
        delta_db = max(-9.0, min(9.0, target_lufs - lufs))
        gain = 10.0 ** (delta_db / 20.0)
        # Защита от клиппинга (True Peak <= -1.0 dBFS ≈ 0.891)
        max_safe_gain = 0.891 / peak
        if gain > max_safe_gain:
            gain = max_safe_gain
        return max(0.35, min(2.2, float(gain)))
    except Exception:
        return 1.0


class NormalizerGainThread(QThread):
    measured = pyqtSignal(str, float)

    def __init__(self, path: str, target_db: float):
        super().__init__()
        self.path = path
        self.target_db = target_db

    def run(self) -> None:
        gain = measure_track_rms_gain(self.path, self.target_db)
        self.measured.emit(self.path, gain)


def _find_quiet_frame_index(
    frames: List[Tuple[int, int, float, float]],
    target_sec: float,
    samples: Optional[np.ndarray],
    sr: int,
    radius: int = 2,
) -> int:
    if not frames:
        return 0
    best_idx = 0
    best_dist = float("inf")
    for idx, (_off, _flen, fs, fe) in enumerate(frames):
        d = abs(0.5 * (fs + fe) - target_sec)
        if d < best_dist:
            best_dist = d
            best_idx = idx
    if samples is None or samples.size == 0 or sr <= 0:
        return best_idx
    lo = max(0, best_idx - radius)
    hi = min(len(frames) - 1, best_idx + radius)
    quiet_idx = best_idx
    quiet_energy = float("inf")
    for idx in range(lo, hi + 1):
        t = frames[idx][2]
        c = int(round(t * sr))
        s0 = max(0, c - 48)
        s1 = min(samples.size, c + 48)
        if s1 > s0:
            e = float(np.mean(np.abs(samples[s0:s1])))
            if e < quiet_energy:
                quiet_energy = e
                quiet_idx = idx
    return quiet_idx


def slice_mp3_lossless(
    src_path: str,
    keep_ranges: List[Tuple[float, float]],
    out_path: str,
    samples: Optional[np.ndarray] = None,
    sr: int = 0,
) -> int:
    data = Path(src_path).read_bytes()
    id3v2, frames, id3v1 = parse_mp3_frames(data)
    if not frames:
        raise RuntimeError("Не удалось разобрать MPEG-фреймы MP3-файла.")
    keeps = merge_ranges(keep_ranges)
    if not keeps:
        raise RuntimeError("После обрезки не осталось аудиоданных.")
    total_mp3_dur = frames[-1][3]
    selected_indices: List[bool] = [False] * len(frames)
    for ka, kb in keeps:
        i0 = 0 if ka <= 0.015 else _find_quiet_frame_index(frames, ka, samples, sr, radius=2)
        i1 = len(frames) - 1 if kb >= total_mp3_dur - 0.015 else _find_quiet_frame_index(frames, kb, samples, sr, radius=2)
        if i1 >= i0:
            for idx in range(i0, i1 + 1):
                selected_indices[idx] = True
    kept_chunks = [data[off:off + flen] for idx, (off, flen, _fs, _fe) in enumerate(frames) if selected_indices[idx]]
    frame_count = len(kept_chunks)
    if frame_count == 0:
        raise RuntimeError("Выбранный участок пуст.")
    with open(out_path, "wb") as f:
        if id3v2:
            f.write(id3v2)
        for chunk in kept_chunks:
            f.write(chunk)
        if id3v1:
            f.write(id3v1)
    return frame_count


def copy_tags_and_cover(src_path: str, dst_path: str) -> None:
    if mutagen is None:
        return
    try:
        meta = read_track_meta(src_path)
        cover = extract_cover_bytes(src_path)
        fields = {
            "title": meta.title,
            "artist": meta.artist,
            "album": meta.album,
            "album_artist": meta.album_artist,
            "genre": meta.genre,
            "year": meta.year,
            "track_number": meta.track_number,
            "comment": meta.comment,
        }
        write_track_tags(dst_path, fields, cover, False)
    except Exception:
        pass


def snap_declick_sec(samples: np.ndarray, sr: int, target_sec: float, window_ms: float = 15.0) -> float:
    if samples.size == 0 or sr <= 0:
        return max(0.0, target_sec)
    total = samples.size / float(sr)
    t = max(0.0, min(total, target_sec))
    center = int(round(t * sr))
    rad = max(16, int(sr * window_ms / 1000.0))
    lo = max(1, center - rad)
    hi = min(samples.size - 1, center + rad)
    if hi <= lo:
        return t
    seg = samples[lo:hi]
    prev = samples[lo - 1:hi - 1]
    zc_mask = ((prev <= 0.0) & (seg >= 0.0)) | ((prev >= 0.0) & (seg <= 0.0))
    zc_indices = np.nonzero(zc_mask)[0]
    if zc_indices.size > 0:
        # Pick the zero-crossing with smallest local energy
        best_i = int(zc_indices[0])
        best_score = float("inf")
        for idx in zc_indices[::max(1, zc_indices.size // 64)]:
            g = lo + int(idx)
            s0 = max(0, g - 8)
            s1 = min(samples.size, g + 8)
            energy = float(np.mean(np.abs(samples[s0:s1])))
            if energy < best_score:
                best_score = energy
                best_i = int(idx)
        return (lo + best_i) / float(sr)
    min_i = int(np.argmin(np.abs(seg)))
    return (lo + min_i) / float(sr)


def detect_silence_ranges(
    samples: np.ndarray,
    sr: int,
    threshold_db: float = -38.0,
    min_silence_ms: int = 220,
    keep_pad_ms: int = 18,
) -> List[Tuple[float, float]]:
    if samples.size == 0 or sr <= 0:
        return []
    total_sec = samples.size / float(sr)
    hop = max(64, int(sr * 0.01))
    win = max(hop, int(sr * 0.02))
    thr = 10.0 ** (threshold_db / 20.0)
    n_hops = max(1, (samples.size - win) // hop + 1)
    silent = np.zeros(n_hops, dtype=bool)
    for i in range(n_hops):
        s = i * hop
        seg = samples[s:s + win]
        rms = float(np.sqrt(np.mean(seg * seg) + 1e-12))
        silent[i] = rms < thr

    raw_cuts: List[Tuple[float, float]] = []
    min_sec = min_silence_ms / 1000.0
    pad_sec = keep_pad_ms / 1000.0
    in_run = False
    run_start = 0
    for i in range(n_hops):
        if silent[i] and not in_run:
            in_run = True
            run_start = i
        elif not silent[i] and in_run:
            in_run = False
            t0 = run_start * hop / float(sr)
            t1 = i * hop / float(sr)
            if t1 - t0 >= min_sec:
                c0 = 0.0 if run_start == 0 else t0 + pad_sec
                c1 = max(c0, t1 - pad_sec)
                if c1 - c0 > 0.03:
                    raw_cuts.append((c0, c1))
    if in_run:
        t0 = run_start * hop / float(sr)
        t1 = total_sec
        if t1 - t0 >= min_sec:
            c0 = 0.0 if run_start == 0 else t0 + pad_sec
            if total_sec - c0 > 0.03:
                raw_cuts.append((c0, total_sec))

    snapped: List[Tuple[float, float]] = []
    for a, b in raw_cuts:
        sa = 0.0 if a <= 0.005 else snap_declick_sec(samples, sr, a, 14.0)
        sb = total_sec if b >= total_sec - 0.005 else snap_declick_sec(samples, sr, b, 14.0)
        if sb - sa > 0.02:
            snapped.append((sa, sb))
    return merge_ranges(snapped)


def _export_wav_with_declick(src_path: str, keep_ranges: List[Tuple[float, float]], out_path: str) -> None:
    with wave.open(src_path, "rb") as w:
        params = w.getparams()
        raw = w.readframes(params.nframes)
    sr = params.framerate
    nch = params.nchannels
    sw = params.sampwidth
    if sw not in (2, 1):
        raise RuntimeError("Поддерживается только PCM WAV 8/16-бит.")
    dtype = np.int16 if sw == 2 else np.uint8
    arr = np.frombuffer(raw, dtype=dtype).reshape(-1, nch).astype(np.float32)
    fade_n = max(4, int(sr * 0.0015))  # 1.5ms micro-declick (zero audible fade-in)
    chunks = []
    for a, b in merge_ranges(keep_ranges):
        i0 = max(0, min(arr.shape[0], int(round(a * sr))))
        i1 = max(i0, min(arr.shape[0], int(round(b * sr))))
        if i1 <= i0:
            continue
        seg = arr[i0:i1].copy()
        fn = min(fade_n, seg.shape[0] // 2)
        if fn > 1:
            ramp = np.linspace(0.0, 1.0, fn, dtype=np.float32).reshape(-1, 1)
            if sw == 2:
                seg[:fn] *= ramp
                seg[-fn:] *= ramp[::-1]
            else:
                seg[:fn] = 128.0 + (seg[:fn] - 128.0) * ramp
                seg[-fn:] = 128.0 + (seg[-fn:] - 128.0) * ramp[::-1]
        chunks.append(seg)
    if not chunks:
        raise RuntimeError("После обрезки не осталось аудиоданных.")
    merged = np.concatenate(chunks, axis=0)
    out_arr = np.clip(merged, -32768, 32767).astype(np.int16) if sw == 2 else np.clip(merged, 0, 255).astype(np.uint8)
    with wave.open(out_path, "wb") as wo:
        wo.setparams(params)
        wo.writeframes(out_arr.tobytes())


def export_cut_audio(
    src_path: str,
    keep_ranges: List[Tuple[float, float]],
    out_path: str,
    samples: Optional[np.ndarray] = None,
    sr: int = 0,
) -> None:
    ext = Path(src_path).suffix.lower()
    if ext == ".mp3":
        slice_mp3_lossless(src_path, keep_ranges, out_path, samples=samples, sr=sr)
        return
    if ext == ".wav":
        _export_wav_with_declick(src_path, keep_ranges, out_path)
        return
    if imageio_ffmpeg is None:
        raise RuntimeError("Для этого формата нужен imageio-ffmpeg. MP3 обрезается напрямую без перекодирования.")
    ffmpeg = imageio_ffmpeg.get_ffmpeg_exe()
    keeps = merge_ranges(keep_ranges)
    if not keeps:
        raise RuntimeError("После обрезки не осталось аудиоданных.")
    tmp_dir = tempfile.mkdtemp(prefix="dcut_")
    try:
        parts: List[str] = []
        for idx, (a, b) in enumerate(keeps):
            part = os.path.join(tmp_dir, f"part_{idx:03d}{ext}")
            cmd = [
                ffmpeg, "-y", "-hide_banner", "-loglevel", "error",
                "-ss", f"{a:.4f}", "-to", f"{b:.4f}",
                "-i", src_path, "-c", "copy", part,
            ]
            res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **_silent_subprocess_kwargs())
            if res.returncode != 0 or not os.path.exists(part):
                raise RuntimeError(res.stderr.decode("utf-8", errors="ignore") or "Ошибка ffmpeg -c copy")
            parts.append(part)
        if len(parts) == 1:
            shutil.copy2(parts[0], out_path)
        else:
            list_txt = os.path.join(tmp_dir, "concat.txt")
            with open(list_txt, "w", encoding="utf-8") as f:
                for p in parts:
                    esc = p.replace("'", "'\\''")
                    f.write(f"file '{esc}'\n")
            cmd = [
                ffmpeg, "-y", "-hide_banner", "-loglevel", "error",
                "-f", "concat", "-safe", "0", "-i", list_txt, "-c", "copy", out_path,
            ]
            res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **_silent_subprocess_kwargs())
            if res.returncode != 0:
                raise RuntimeError(res.stderr.decode("utf-8", errors="ignore") or "Ошибка склейки ffmpeg")
        copy_tags_and_cover(src_path, out_path)
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def _compute_waveform_peaks(samples: np.ndarray, bins: int = 2400) -> np.ndarray:
    if samples.size == 0:
        return np.zeros(0, dtype=np.float32)
    n = samples.size
    b = max(64, min(bins, n))
    stride = n / float(b)
    peaks = np.zeros(b, dtype=np.float32)
    for i in range(b):
        s0 = int(i * stride)
        s1 = max(s0 + 1, min(n, int((i + 1) * stride)))
        peaks[i] = float(np.max(np.abs(samples[s0:s1])))
    mx = float(np.max(peaks)) if peaks.size else 1.0
    if mx > 1e-6:
        peaks = np.clip(peaks / mx, 0.0, 1.0)
    return peaks


class DirectCutLoadThread(QThread):
    loaded = pyqtSignal(str, object, int, object, float)
    failed = pyqtSignal(str, str)

    def __init__(self, path: str):
        super().__init__()
        self.path = path
        self._cancelled = False

    def cancel(self) -> None:
        self._cancelled = True

    def run(self) -> None:
        try:
            # Decode full track mono at 11025 Hz for fast waveform + accurate silence/zero-crossing detection
            samples, sr = decode_audio_mono(self.path, target_sr=11025, max_seconds=1800)
            if self._cancelled:
                return
            peaks = _compute_waveform_peaks(samples, bins=2600)
            dur = samples.size / float(sr) if sr > 0 else 0.0
            self.loaded.emit(self.path, samples, sr, peaks, dur)
        except Exception as exc:
            if not self._cancelled:
                self.failed.emit(self.path, str(exc))


class DirectCutWaveformWidget(QWidget):
    selectionChanged = pyqtSignal(float, float)
    selectionsChanged = pyqtSignal(int)
    viewChanged = pyqtSignal(float, float)  # (zoom, scroll_frac)
    seekRequested = pyqtSignal(float)  # LMB click/drag seeks & plays audio at sec

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setMinimumHeight(240)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)
        self.setCursor(Qt.CursorShape.IBeamCursor)
        self.setMouseTracking(True)
        self.setFocusPolicy(Qt.FocusPolicy.StrongFocus)

        self.peaks: np.ndarray = np.zeros(0, dtype=np.float32)
        self.total_dur: float = 0.0
        self.keep_ranges: List[Tuple[float, float]] = []
        self.selections: List[List[float]] = []  # Multi-region [[start, end], ...]
        self.active_sel_idx: int = -1
        self.zoom: float = 1.0
        self.scroll_frac: float = 0.0
        self.playhead_sec: float = -1.0
        self.status_message: str = ""
        self._drag_mode: str = ""  # "", "new", "left", "right"
        self._drag_anchor: float = 0.0
        self._drag_idx: int = -1
        self._wave_cache: Optional[QPixmap] = None
        self._wave_cache_sig = None
        self._pending_seek_sec: Optional[float] = None
        self._ringtone_drag_seek_sec: Optional[float] = None
        self._seek_debounce_timer = QTimer(self)
        self._seek_debounce_timer.setSingleShot(True)
        self._seek_debounce_timer.setInterval(140)
        self._seek_debounce_timer.timeout.connect(self._flush_debounced_seek)

    def _schedule_debounced_seek(self, sec: float) -> None:
        self._pending_seek_sec = float(sec)
        self._seek_debounce_timer.start(140)

    def _flush_debounced_seek(self) -> None:
        if self._pending_seek_sec is not None:
            target = self._pending_seek_sec
            self._pending_seek_sec = None
            self.seekRequested.emit(target)

    @property
    def sel_start(self) -> float:
        if 0 <= self.active_sel_idx < len(self.selections):
            return self.selections[self.active_sel_idx][0]
        if self.selections:
            return self.selections[-1][0]
        return 0.0

    @property
    def sel_end(self) -> float:
        if 0 <= self.active_sel_idx < len(self.selections):
            return self.selections[self.active_sel_idx][1]
        if self.selections:
            return self.selections[-1][1]
        return self.effective_duration()

    def visible_duration(self) -> float:
        return self.effective_duration() / max(1.0, self.zoom)

    def effective_duration(self) -> float:
        if not self.keep_ranges:
            return 0.0
        return sum(max(0.0, b - a) for a, b in self.keep_ranges)

    def _map_edited_to_source(self, ed_t: float) -> float:
        acc = 0.0
        for a, b in self.keep_ranges:
            seg = max(0.0, b - a)
            if ed_t <= acc + seg:
                return a + (ed_t - acc)
            acc += seg
        return self.keep_ranges[-1][1] if self.keep_ranges else 0.0

    def _view_span(self) -> Tuple[float, float]:
        eff = self.effective_duration()
        if eff <= 0:
            return 0.0, 1.0
        vis = eff / max(1.0, self.zoom)
        max_start = max(0.0, eff - vis)
        start = max(0.0, min(max_start, self.scroll_frac * max_start))
        return start, start + vis

    def _x_to_sec(self, x: float) -> float:
        v0, v1 = self._view_span()
        frac = max(0.0, min(1.0, x / max(1.0, float(self.width()))))
        return v0 + frac * (v1 - v0)

    def _sec_to_x(self, sec: float) -> float:
        v0, v1 = self._view_span()
        span = max(1e-6, v1 - v0)
        return ((sec - v0) / span) * float(self.width())

    def _emit_sel(self) -> None:
        self.selectionChanged.emit(self.sel_start, self.sel_end)
        self.selectionsChanged.emit(len(self.selections))

    def set_data(self, peaks: np.ndarray, total_dur: float, keep_ranges: List[Tuple[float, float]]) -> None:
        self.peaks = peaks
        self.total_dur = total_dur
        self.keep_ranges = list(keep_ranges)
        self.selections = []
        self.active_sel_idx = -1
        self.zoom = 1.0
        self.scroll_frac = 0.0
        self.status_message = ""
        self.viewChanged.emit(self.zoom, self.scroll_frac)
        self._emit_sel()
        self.update()

    def set_keep_ranges(self, keep_ranges: List[Tuple[float, float]], clamp_sel: bool = True) -> None:
        self.keep_ranges = list(keep_ranges)
        eff = self.effective_duration()
        if clamp_sel:
            self.selections = [
                [max(0.0, min(eff, s[0])), max(0.0, min(eff, s[1]))]
                for s in self.selections
                if min(eff, s[1]) - max(0.0, s[0]) > 0.015
            ]
            self.active_sel_idx = len(self.selections) - 1
            self._emit_sel()
        self.viewChanged.emit(self.zoom, self.scroll_frac)
        self.update()

    def clear_selections(self) -> None:
        self.selections = []
        self.active_sel_idx = -1
        self._emit_sel()
        self.update()

    def set_selection(self, s: float, e: float) -> None:
        eff = self.effective_duration()
        a, b = max(0.0, min(eff, min(s, e))), max(0.0, min(eff, max(s, e)))
        if 0 <= self.active_sel_idx < len(self.selections):
            self.selections[self.active_sel_idx] = [a, b]
        else:
            self.selections.append([a, b])
            self.active_sel_idx = len(self.selections) - 1
        self._emit_sel()
        self.update()

    def set_zoom(self, zoom: float, anchor_sec: Optional[float] = None) -> None:
        eff = self.effective_duration()
        old_v0, old_v1 = self._view_span()
        old_vis = max(1e-6, old_v1 - old_v0)
        new_zoom = max(1.0, min(32.0, zoom))
        self.zoom = new_zoom
        if new_zoom <= 1.001 or eff <= 0:
            self.scroll_frac = 0.0
        elif anchor_sec is not None:
            rel = max(0.0, min(1.0, (anchor_sec - old_v0) / old_vis))
            new_vis = eff / new_zoom
            new_start = anchor_sec - rel * new_vis
            max_start = max(1e-6, eff - new_vis)
            self.scroll_frac = max(0.0, min(1.0, new_start / max_start))
        self.viewChanged.emit(self.zoom, self.scroll_frac)
        self.update()

    def set_scroll_frac(self, frac: float) -> None:
        self.scroll_frac = max(0.0, min(1.0, frac))
        self.viewChanged.emit(self.zoom, self.scroll_frac)
        self.update()

    def _hit_edge(self, x: float) -> Tuple[int, str]:
        tol = 7.0
        for idx in range(len(self.selections) - 1, -1, -1):
            a, b = self.selections[idx]
            if abs(x - self._sec_to_x(a)) <= tol:
                return idx, "left"
            if abs(x - self._sec_to_x(b)) <= tol:
                return idx, "right"
        return -1, ""

    def mousePressEvent(self, event) -> None:
        if self.effective_duration() <= 0:
            return
        x = event.position().x()
        sec = self._x_to_sec(x)
        if event.button() == Qt.MouseButton.RightButton:
            self.setFocus()
            if getattr(self, "ringtone_locked", False):
                # В режиме рингтона 30 с: ПКМ ставит Begin (End = Begin + 30 с); при перетаскивании звук перемещается ОДИН раз при отпускании мыши (без заиканий)
                eff = self.effective_duration()
                rlen = min(30.0, eff)
                ns = max(0.0, min(eff - rlen, sec))
                self.selections = [[ns, ns + rlen]]
                self.active_sel_idx = 0
                self._drag_mode = "move_ringtone"
                self._drag_anchor = 0.0
                self.playhead_sec = ns
                self._ringtone_drag_seek_sec = ns
                self._seek_debounce_timer.stop()
                self._pending_seek_sec = None
                self._emit_sel()
                self.update()
                return
            # ПКМ — выделить границы обрезки или тянуть край
            edge_idx, edge_side = self._hit_edge(x)
            if edge_idx >= 0:
                self._drag_mode = edge_side
                self._drag_idx = edge_idx
                self.active_sel_idx = edge_idx
                self._emit_sel()
                self.update()
                return
            self._drag_mode = "new"
            self._drag_anchor = sec
            self.selections = [[sec, sec]]
            self._drag_idx = 0
            self.active_sel_idx = 0
            self._emit_sel()
            self.update()
            return

        if event.button() == Qt.MouseButton.LeftButton:
            self.setFocus()
            if getattr(self, "ringtone_locked", False) and self.selections:
                # В режиме рингтона 30 с: ЛКМ — плавная перемотка без щелчков (один чистый переход при отпускании мыши)
                a, b = self.selections[0]
                target = max(a, min(b, sec))
                self._drag_mode = "seek_ringtone"
                self.playhead_sec = target
                self._ringtone_drag_seek_sec = target
                self._seek_debounce_timer.stop()
                self._pending_seek_sec = None
                self.update()
                return
            edge_idx, edge_side = self._hit_edge(x)
            if edge_idx >= 0:
                self._drag_mode = edge_side
                self._drag_idx = edge_idx
                self.active_sel_idx = edge_idx
                self._emit_sel()
                self.update()
                return
            # ЛКМ — плавно двигаем курсор, звук переходит на новую позицию при отпускании (без треска)
            self._drag_mode = "seek"
            self.playhead_sec = sec
            self._ringtone_drag_seek_sec = sec
            self._seek_debounce_timer.stop()
            self._pending_seek_sec = None
            self.update()

    def mouseMoveEvent(self, event) -> None:
        if self.effective_duration() <= 0:
            return
        x = event.position().x()
        cur = self._x_to_sec(x)
        if self._drag_mode == "move_ringtone" and self.selections and (event.buttons() & Qt.MouseButton.RightButton):
            eff = self.effective_duration()
            rlen = min(30.0, eff)
            ns = max(0.0, min(eff - rlen, cur - self._drag_anchor))
            self.selections[0] = [ns, ns + rlen]
            self.playhead_sec = ns
            self._ringtone_drag_seek_sec = ns
            self._emit_sel()
            self.update()
            return
        if self._drag_mode == "seek_ringtone" and self.selections and (event.buttons() & Qt.MouseButton.LeftButton):
            a, b = self.selections[0]
            target = max(a, min(b, cur))
            self.playhead_sec = target
            self._ringtone_drag_seek_sec = target
            self.update()
            return
        if self._drag_mode == "seek" and (event.buttons() & Qt.MouseButton.LeftButton):
            self.playhead_sec = cur
            self._ringtone_drag_seek_sec = cur
            self.update()
        elif self._drag_mode == "new" and 0 <= self._drag_idx < len(self.selections):
            if getattr(self, "ringtone_locked", False):
                eff = self.effective_duration()
                rlen = min(30.0, eff)
                ns = max(0.0, min(eff - rlen, cur))
                self.selections[self._drag_idx] = [ns, ns + rlen]
            else:
                self.selections[self._drag_idx] = [min(self._drag_anchor, cur), max(self._drag_anchor, cur)]
            self._emit_sel()
            self.update()
        elif self._drag_mode == "left" and 0 <= self._drag_idx < len(self.selections):
            if getattr(self, "ringtone_locked", False):
                eff = self.effective_duration()
                rlen = min(30.0, eff)
                ns = max(0.0, min(eff - rlen, cur))
                self.selections[self._drag_idx] = [ns, ns + rlen]
                self.playhead_sec = ns
                self._ringtone_drag_seek_sec = ns
            else:
                end = self.selections[self._drag_idx][1]
                self.selections[self._drag_idx][0] = max(0.0, min(end, cur))
            self._emit_sel()
            self.update()
        elif self._drag_mode == "right" and 0 <= self._drag_idx < len(self.selections):
            if getattr(self, "ringtone_locked", False):
                eff = self.effective_duration()
                rlen = min(30.0, eff)
                ns = max(0.0, min(eff - rlen, cur - rlen))
                self.selections[self._drag_idx] = [ns, ns + rlen]
                self.playhead_sec = ns
                self._ringtone_drag_seek_sec = ns
            else:
                start = self.selections[self._drag_idx][0]
                self.selections[self._drag_idx][1] = max(start, min(self.effective_duration(), cur))
            self._emit_sel()
            self.update()
        else:
            if getattr(self, "ringtone_locked", False) and self.selections and self.selections[0][0] <= cur <= self.selections[0][1]:
                self.setCursor(Qt.CursorShape.PointingHandCursor)
            else:
                edge_idx, _ = self._hit_edge(x)
                self.setCursor(Qt.CursorShape.SizeHorCursor if edge_idx >= 0 else Qt.CursorShape.PointingHandCursor)

    def mouseReleaseEvent(self, event) -> None:
        if event.button() in (Qt.MouseButton.LeftButton, Qt.MouseButton.RightButton) and self._drag_mode:
            if self._drag_mode in ("move_ringtone", "seek_ringtone", "seek", "left", "right") and self._ringtone_drag_seek_sec is not None:
                target = self._ringtone_drag_seek_sec
                self._ringtone_drag_seek_sec = None
                self._seek_debounce_timer.stop()
                self._pending_seek_sec = None
                self.seekRequested.emit(target)
            elif self._seek_debounce_timer.isActive():
                self._seek_debounce_timer.stop()
                self._flush_debounced_seek()
            if self._drag_mode == "new" and 0 <= self._drag_idx < len(self.selections):
                a, b = self.selections[self._drag_idx]
                if b - a < 0.05:
                    self.selections.pop(self._drag_idx)
                    self.active_sel_idx = len(self.selections) - 1
                    self._emit_sel()
            self._drag_mode = ""
            self._drag_idx = -1
            self.update()

    def keyPressEvent(self, event) -> None:
        if event.key() == Qt.Key.Key_Escape:
            self.clear_selections()
            event.accept()
            return
        super().keyPressEvent(event)

    def wheelEvent(self, event) -> None:
        if self.effective_duration() <= 0:
            super().wheelEvent(event)
            return
        delta = event.angleDelta().y() or event.angleDelta().x()
        if delta == 0:
            return
        if event.modifiers() & Qt.KeyboardModifier.ShiftModifier:
            if self.zoom > 1.01:
                step = -0.08 if delta > 0 else 0.08
                self.set_scroll_frac(self.scroll_frac + step)
            event.accept()
            return
        anchor = self._x_to_sec(event.position().x())
        factor = 1.25 if delta > 0 else 0.8
        self.set_zoom(self.zoom * factor, anchor_sec=anchor)
        event.accept()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        w, h = self.width(), self.height()
        p.fillRect(0, 0, w, h, QColor("#090e1a"))

        if self.peaks.size == 0 or self.effective_duration() <= 0:
            p.setPen(QColor("#6e829f"))
            msg = self.status_message or "Выберите трек или нажмите правой кнопкой → «Обрезать / убрать тишину...»"
            p.drawText(self.rect(), Qt.AlignmentFlag.AlignCenter, msg)
            p.end()
            return

        cy = h * 0.5
        amp_h = h * 0.43

        dpr = float(self.devicePixelRatioF()) if hasattr(self, "devicePixelRatioF") else 1.0
        # IMPORTANT: Do NOT include selections in base waveform cache signature so dragging stays 60+ FPS!
        sig = (
            w, h, round(dpr, 2), id(self.peaks), int(self.peaks.size),
            round(self.total_dur, 4), tuple(self.keep_ranges),
            round(self.zoom, 4), round(self.scroll_frac, 5),
        )
        ruler_h = 24
        wave_top = ruler_h
        wave_h = max(40, h - ruler_h)
        wave_cy = wave_top + wave_h * 0.5
        wave_amp = wave_h * 0.42
        if self._wave_cache is None or self._wave_cache_sig != sig:
            pm = QPixmap(max(1, int(w * dpr)), max(1, int(h * dpr)))
            pm.setDevicePixelRatio(dpr)
            pm.fill(QColor("#131C2E"))
            cp = QPainter(pm)
            v0, v1 = self._view_span()
            span = max(1e-6, v1 - v0)

            # Time ruler + subtle vertical gridlines
            cp.fillRect(QRectF(0, 0, w, ruler_h), QColor(11, 14, 20, 130))
            cp.setFont(QFont("Consolas", 8))
            tick_step = 30.0 if span > 120 else (15.0 if span > 45 else (5.0 if span > 15 else 1.0))
            first_tick = int(v0 // tick_step) * tick_step
            t_val = first_tick
            while t_val <= v1 + tick_step:
                if v0 <= t_val <= v1:
                    tx = self._sec_to_x(t_val)
                    cp.setPen(QPen(QColor(255, 255, 255, 16), 1.0))
                    cp.drawLine(QPointF(tx, ruler_h), QPointF(tx, h))
                    cp.setPen(QColor(148, 163, 184, 185))
                    mm = int(t_val // 60)
                    ss = int(t_val % 60)
                    cp.drawText(QRectF(tx + 4, 4, 48, 16), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, f"{mm}:{ss:02d}")
                t_val += tick_step
            cp.setPen(QPen(QColor(255, 255, 255, 20), 1.0))
            cp.drawLine(QPointF(0, ruler_h), QPointF(w, ruler_h))

            n_peaks = self.peaks.size
            src_dur = max(1e-6, self.total_dur)
            step_px = 2 if w > 900 else 1
            blue_outer = []
            blue_inner = []
            for px in range(0, w, step_px):
                ed_t0 = v0 + (px / float(w)) * span
                ed_t1 = v0 + ((px + step_px) / float(w)) * span
                src_t0 = self._map_edited_to_source(ed_t0)
                src_t1 = self._map_edited_to_source(ed_t1)
                i0 = max(0, min(n_peaks - 1, int((src_t0 / src_dur) * n_peaks)))
                i1 = max(i0 + 1, min(n_peaks, int((src_t1 / src_dur) * n_peaks) + 1))
                val = float(self.peaks[i0:i1].max())
                bh = max(1.0, val * wave_amp)
                blue_outer.append(QLineF(px, wave_cy - bh, px, wave_cy + bh))
                blue_inner.append(QLineF(px, wave_cy - bh * 0.45, px, wave_cy + bh * 0.45))
            if blue_outer:
                cp.setPen(QPen(QColor("#3B82F6"), 1.0))
                cp.drawLines(blue_outer)
                cp.setPen(QPen(QColor("#60A5FA"), 1.0))
                cp.drawLines(blue_inner)

            cp.setPen(QPen(QColor(255, 255, 255, 22), 1.0))
            cp.drawLine(QPointF(0, wave_cy), QPointF(w, wave_cy))
            cp.end()
            self._wave_cache = pm
            self._wave_cache_sig = sig

        p.drawPixmap(0, 0, self._wave_cache)

        # Dynamic warm amber selection overlay + pill drag handles (60+ FPS, zero waveform redraw!)
        for sa, sb in self.selections[:1]:
            sx0 = self._sec_to_x(sa)
            sx1 = self._sec_to_x(sb)
            col = QColor("#F59E0B")
            if sx1 > sx0 + 1.0:
                p.fillRect(QRectF(max(0.0, sx0), wave_top, min(float(w), sx1) - max(0.0, sx0), wave_h), QColor(245, 158, 11, 70))
            p.setPen(QPen(col, 2.0))
            if -4 <= sx0 <= w + 4:
                p.drawLine(QPointF(sx0, wave_top), QPointF(sx0, h))
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(col)
                p.drawRoundedRect(QRectF(sx0 - 4.0, wave_cy - 22.0, 8.0, 44.0), 4.0, 4.0)
                p.setPen(QPen(col, 2.0))
            if -4 <= sx1 <= w + 4:
                p.drawLine(QPointF(sx1, wave_top), QPointF(sx1, h))
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(col)
                p.drawRoundedRect(QRectF(sx1 - 4.0, wave_cy - 22.0, 8.0, 44.0), 4.0, 4.0)

        if self.playhead_sec >= 0:
            phx = self._sec_to_x(self.playhead_sec)
            if 0 <= phx <= w:
                p.setPen(QPen(QColor("#FFFFFF"), 1.5))
                p.drawLine(QPointF(phx, wave_top), QPointF(phx, h))
        p.end()


class DirectCutPanel(QWidget):
    replaceOriginalRequested = pyqtSignal(str, str)  # (orig_path, temp_cut_path)
    saveModeChanged = pyqtSignal(str)  # "ask" | "replace" | "copy"

    def __init__(self, get_save_mode=None, parent=None):
        super().__init__(parent)
        # Scope background strictly to DirectCutRoot so it NEVER overrides child #BlueBtn styles!
        self.setObjectName("DirectCutRoot")
        self.setStyleSheet("#DirectCutRoot { background-color: #090c14; }")
        self._get_save_mode = get_save_mode or (lambda: "ask")

        self.current_meta: Optional[TrackMeta] = None
        self.samples: np.ndarray = np.zeros(0, dtype=np.float32)
        self.sr: int = 11025
        self.total_dur: float = 0.0
        self.keep_ranges: List[Tuple[float, float]] = []
        self.undo_stack: List[List[Tuple[float, float]]] = []
        self.load_thread: Optional[DirectCutLoadThread] = None
        self._has_edits = False

        # Dedicated preview player (skips cut ranges + reliable seek on media load)
        self.preview_audio = QAudioOutput()
        self.preview_audio.setVolume(0.80)
        self.preview_player = QMediaPlayer()
        self.preview_player.setAudioOutput(self.preview_audio)
        self.preview_player.positionChanged.connect(self._on_preview_pos)
        self.preview_player.mediaStatusChanged.connect(self._on_preview_media_status)
        self.preview_player.playbackStateChanged.connect(self._on_preview_state_changed)
        self._preview_end_ms = 0
        self._preview_playing = False
        self._preview_mode = "selection"  # "selection" | "all"
        self._pending_preview_start_ms: Optional[int] = None
        self._preview_source_path: str = ""
        self._preview_pop_token: int = 0
        self._on_preview_started = None

        self._build_ui()

        sc_del = QShortcut(QKeySequence(Qt.Key.Key_Delete), self)
        sc_del.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
        sc_del.activated.connect(self._delete_selection)

        sc_undo = QShortcut(QKeySequence.StandardKey.Undo, self)
        sc_undo.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
        sc_undo.activated.connect(self._undo)

        sc_esc = QShortcut(QKeySequence(Qt.Key.Key_Escape), self)
        sc_esc.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
        sc_esc.activated.connect(self.wave.clear_selections)

    def _build_ui(self) -> None:
        lay = QVBoxLayout(self)
        lay.setContentsMargins(10, 8, 10, 8)
        lay.setSpacing(6)

        top = QHBoxLayout()
        top.setSpacing(8)

        self.header_lbl = QLabel("DirectCut — выберите трек")
        self.header_lbl.setStyleSheet("color: #2979FF; font-size: 13px; font-weight: 600;")
        self.header_lbl.setMinimumWidth(220)
        top.addWidget(self.header_lbl, 2)

        self.btn_cut_silence = QPushButton("Вырезать тишину")
        self.btn_cut_silence.setObjectName("BlueBtn")
        self.btn_cut_silence.setFixedHeight(32)
        self.btn_cut_silence.setStyleSheet(
            "QPushButton { background-color: #1E88E5; color: #ffffff; border: 1px solid #60B8FF; "
            "border-radius: 7px; font-weight: 700; padding: 0 14px; }"
            "QPushButton:hover { background-color: #2979FF; }"
            "QPushButton:pressed { background-color: #1565C0; }"
            "QPushButton:disabled { background-color: #1c222e; color: #64748b; border-color: #283142; }"
        )
        self.btn_cut_silence.setToolTip("Автопоиск и вырезка всей тишины (начало, паузы, конец) без кликов и без fade-in")
        self.btn_cut_silence.clicked.connect(self._auto_cut_silence)

        self.btn_zoom_out = QPushButton("Зум -")
        self.btn_zoom_out.setObjectName("DarkBtn")
        self.btn_zoom_out.setFixedHeight(30)
        self.btn_zoom_out.clicked.connect(lambda: self._adjust_zoom(0.7))

        self.btn_zoom_in = QPushButton("Зум +")
        self.btn_zoom_in.setObjectName("DarkBtn")
        self.btn_zoom_in.setFixedHeight(30)
        self.btn_zoom_in.clicked.connect(lambda: self._adjust_zoom(1.4))

        self.btn_zoom_100 = QPushButton("100%")
        self.btn_zoom_100.setObjectName("DarkBtn")
        self.btn_zoom_100.setFixedHeight(30)
        self.btn_zoom_100.clicked.connect(lambda: self.wave.set_zoom(1.0))

        self.btn_clear_marks = QPushButton("Снять выделения")
        self.btn_clear_marks.setObjectName("DarkBtn")
        self.btn_clear_marks.setFixedHeight(30)
        self.btn_clear_marks.clicked.connect(lambda: self.wave.clear_selections())

        self.btn_ringtone = QPushButton("Сделать рингтон 30 с")
        self.btn_ringtone.setCheckable(True)
        self.btn_ringtone.setFixedHeight(32)
        self.btn_ringtone.setCursor(Qt.CursorShape.PointingHandCursor)
        self.btn_ringtone.setStyleSheet(
            "QPushButton { background-color: #1A2232; color: #FBBF24; border: 1px solid rgba(245,158,11,0.45); "
            "border-radius: 7px; font-weight: 600; padding: 0 12px; }"
            "QPushButton:hover { background-color: #2B2415; }"
            "QPushButton:checked { background-color: #F59E0B; color: #0B111E; border: 1px solid #FDE68A; font-weight: 700; }"
        )
        self.btn_ringtone.setToolTip("Включить фиксированное 30-секундное окно для сохранения рингтона")
        self.btn_ringtone.toggled.connect(self._on_ringtone_mode_toggled)

        for btn in [self.btn_cut_silence, self.btn_ringtone, self.btn_zoom_out, self.btn_zoom_in, self.btn_zoom_100, self.btn_clear_marks]:
            top.addWidget(btn, 1)

        lay.addLayout(top)

        hint = QLabel("ЛКМ — перемотать (в рингтоне: внутри 30 с)  ·  ПКМ — выделить область / в рингтоне: старт 30 с и играть  ·  Колесо — зум  ·  Delete — вырезать  ·  Esc — снять")
        hint.setStyleSheet("color: #6e7d94; font-size: 11px;")
        lay.addWidget(hint)

        self.wave = DirectCutWaveformWidget()
        self.wave.selectionChanged.connect(self._on_wave_selection_changed)
        self.wave.selectionsChanged.connect(self._on_selections_count_changed)
        self.wave.viewChanged.connect(self._on_view_changed)
        self.wave.seekRequested.connect(self._seek_and_play_from)
        lay.addWidget(self.wave, 1)

        self.pan_bar = QScrollBar(Qt.Orientation.Horizontal)
        self.pan_bar.setRange(0, 1000)
        self.pan_bar.setVisible(False)
        self.pan_bar.valueChanged.connect(lambda v: self.wave.set_scroll_frac(v / 1000.0))
        lay.addWidget(self.pan_bar)

        bot = QHBoxLayout()
        bot.setSpacing(8)

        pill_qss = (
            "QPushButton { background: rgba(255,255,255,0.06); border: 1px solid rgba(255,255,255,0.08); "
            "border-radius: 15px; color: #E5E7EB; padding: 0 14px; font-size: 12px; }"
            "QPushButton:hover { background: rgba(255,255,255,0.12); color: #FFFFFF; }"
        )
        spin_qss = (
            "QDoubleSpinBox { background: #0B111E; border: 1px solid rgba(255,255,255,0.08); "
            "border-radius: 15px; color: #E5E7EB; padding: 0 12px; }"
        )
        self.btn_set_begin = QPushButton("[ Set Begin")
        self.btn_set_begin.setStyleSheet(pill_qss)
        self.btn_set_begin.setFixedHeight(30)
        self.btn_set_begin.clicked.connect(self._set_begin_from_playhead)

        self.btn_set_end = QPushButton("Set End ]")
        self.btn_set_end.setStyleSheet(pill_qss)
        self.btn_set_end.setFixedHeight(30)
        self.btn_set_end.clicked.connect(self._set_end_from_playhead)

        self.spin_begin = QDoubleSpinBox()
        self.spin_begin.setPrefix("Begin: ")
        self.spin_begin.setSuffix(" s")
        self.spin_begin.setDecimals(3)
        self.spin_begin.setSingleStep(0.1)
        self.spin_begin.setRange(0.0, 36000.0)
        self.spin_begin.setFixedHeight(30)
        self.spin_begin.setStyleSheet(spin_qss)
        self.spin_begin.valueChanged.connect(self._on_spin_changed)

        self.spin_end = QDoubleSpinBox()
        self.spin_end.setPrefix("End: ")
        self.spin_end.setSuffix(" s")
        self.spin_end.setDecimals(3)
        self.spin_end.setSingleStep(0.1)
        self.spin_end.setRange(0.0, 36000.0)
        self.spin_end.setFixedHeight(30)
        self.spin_end.setStyleSheet(spin_qss)
        self.spin_end.valueChanged.connect(self._on_spin_changed)

        self.btn_play_all = QPushButton("▶ Слушать")
        self.btn_play_all.setStyleSheet(pill_qss)
        self.btn_play_all.setFixedHeight(30)
        self.btn_play_all.setToolTip("Прослушать текущий результат обрезки (с пропуском вырезанных фрагментов)")
        self.btn_play_all.clicked.connect(lambda: self._start_preview("all"))

        self.btn_play_sel = QPushButton("Play Selection")
        self.btn_play_sel.setStyleSheet(pill_qss)
        self.btn_play_sel.setFixedHeight(30)
        self.btn_play_sel.clicked.connect(self._toggle_play_selection)

        self.preview_vol = MinimalSeekSlider(Qt.Orientation.Horizontal)
        self.preview_vol.setRange(0, 100)
        self.preview_vol.setValue(80)
        self.preview_vol.setFixedSize(72, 16)
        self.preview_vol.setToolTip("Громкость предпрослушивания")
        self.preview_vol.valueChanged.connect(lambda v: self.preview_audio.setVolume(max(0.0, min(1.0, v / 100.0))))
        self.preview_vol.seekRequested.connect(lambda v: self.preview_audio.setVolume(max(0.0, min(1.0, v / 100.0))))

        self.btn_delete = QPushButton("Delete (Вырезать)")
        self.btn_delete.setStyleSheet(pill_qss)
        self.btn_delete.setFixedHeight(30)
        self.btn_delete.clicked.connect(self._delete_selection)

        self.btn_save = QPushButton("Сохранить")
        self.btn_save.setStyleSheet(
            "QPushButton { background: #2563EB; "
            "border: none; border-radius: 15px; color: #FFFFFF; padding: 0 16px; font-weight: 600; font-size: 12px; }"
            "QPushButton:hover { background: #3B82F6; }"
        )
        self.btn_save.setFixedHeight(30)
        self.btn_save.clicked.connect(self._on_save_clicked)

        for w in [
            self.btn_set_begin, self.btn_set_end,
            self.spin_begin, self.spin_end,
            self.btn_play_all, self.btn_play_sel,
            self.btn_delete, self.btn_save,
        ]:
            bot.addWidget(w, 1)

        lay.addLayout(bot)

    def _on_view_changed(self, zoom: float, scroll_frac: float) -> None:
        show = zoom > 1.01
        self.pan_bar.setVisible(show)
        self.btn_zoom_100.setText(f"{int(round(zoom * 100))}%")
        if show:
            self.pan_bar.blockSignals(True)
            self.pan_bar.setValue(int(round(scroll_frac * 1000)))
            self.pan_bar.blockSignals(False)

    def _on_selections_count_changed(self, count: int) -> None:
        if count > 0:
            self.btn_delete.setText(f"Delete ({count})")
        else:
            self.btn_delete.setText("Delete (Вырезать)")

    def _sync_preview_buttons(self) -> None:
        is_active = bool(self._preview_playing) or (self.preview_player.playbackState() == QMediaPlayer.PlaybackState.PlayingState)
        if not is_active:
            self.btn_play_sel.setText("Play Selection")
            if hasattr(self, "btn_play_all"):
                self.btn_play_all.setText("▶ Слушать")
            return
        if self._preview_mode == "selection" and not getattr(self.wave, "ringtone_locked", False):
            self.btn_play_sel.setText("■ Stop")
            if hasattr(self, "btn_play_all"):
                self.btn_play_all.setText("▶ Слушать")
        else:
            self.btn_play_sel.setText("Play Selection")
            if hasattr(self, "btn_play_all"):
                self.btn_play_all.setText("⏹ Стоп")

    def _on_preview_state_changed(self, state) -> None:
        if state == QMediaPlayer.PlaybackState.PausedState:
            self._preview_playing = False
        elif state == QMediaPlayer.PlaybackState.StoppedState and self._pending_preview_start_ms is None:
            self._preview_playing = False
        elif state == QMediaPlayer.PlaybackState.PlayingState:
            self._preview_playing = True
        self._sync_preview_buttons()

    def stop_preview(self) -> None:
        self._preview_playing = False
        self._pending_preview_start_ms = None
        self.preview_player.stop()
        self.wave.playhead_sec = -1.0
        self._sync_preview_buttons()
        self.wave.update()

    def release_file(self) -> None:
        self.stop_preview()
        self.preview_player.setSource(QUrl())

    def load_track(self, meta: TrackMeta, force: bool = False) -> None:
        if not force and self.current_meta and self.current_meta.path == meta.path:
            return
        self.stop_preview()
        self.current_meta = meta
        self._has_edits = False
        self.undo_stack.clear()
        self.header_lbl.setText(f"mp3DirectCut — {meta.artist} - {meta.title}")
        self.wave.status_message = "Загрузка аудиоволны..."
        self.wave.peaks = np.zeros(0, dtype=np.float32)
        self.wave.update()
        if self.load_thread and self.load_thread.isRunning():
            self.load_thread.cancel()
            self.load_thread.wait(250)
        self.load_thread = DirectCutLoadThread(meta.path)
        self.load_thread.loaded.connect(self._on_loaded)
        self.load_thread.failed.connect(self._on_failed)
        self.load_thread.start()

    def _on_loaded(self, path: str, samples: object, sr: int, peaks: object, dur: float) -> None:
        if not self.current_meta or self.current_meta.path != path:
            return
        self.samples = samples  # type: ignore
        self.sr = sr
        self.total_dur = dur
        self.keep_ranges = [(0.0, dur)]
        self.undo_stack.clear()
        self._has_edits = False
        self.wave.set_data(peaks, dur, self.keep_ranges)  # type: ignore
        self._sync_spins(0.0, dur)
        self.header_lbl.setText(f"mp3DirectCut — {self.current_meta.artist} - {self.current_meta.title}")

    def _on_failed(self, path: str, err: str) -> None:
        if not self.current_meta or self.current_meta.path != path:
            return
        self.wave.status_message = f"Ошибка загрузки: {err}"
        self.wave.update()

    def _sync_spins(self, a: float, b: float) -> None:
        self.spin_begin.blockSignals(True)
        self.spin_end.blockSignals(True)
        eff = max(0.0, self.wave.effective_duration())
        self.spin_begin.setMaximum(eff)
        self.spin_end.setMaximum(eff)
        self.spin_begin.setValue(max(0.0, min(eff, a)))
        self.spin_end.setValue(max(0.0, min(eff, b)))
        self.spin_begin.blockSignals(False)
        self.spin_end.blockSignals(False)

    def _on_wave_selection_changed(self, a: float, b: float) -> None:
        self._sync_spins(a, b)

    def _on_spin_changed(self) -> None:
        a = self.spin_begin.value()
        b = self.spin_end.value()
        if b < a:
            a, b = b, a
        self.wave.set_selection(a, b)

    def _adjust_zoom(self, factor: float) -> None:
        v0, v1 = self.wave._view_span()
        self.wave.set_zoom(self.wave.zoom * factor, anchor_sec=0.5 * (v0 + v1))

    def _set_begin_from_playhead(self) -> None:
        t = self.wave.playhead_sec if self.wave.playhead_sec >= 0 else 0.0
        self.wave.set_selection(t, max(t, self.wave.sel_end))

    def _set_end_from_playhead(self) -> None:
        eff = self.wave.effective_duration()
        t = self.wave.playhead_sec if self.wave.playhead_sec >= 0 else eff
        self.wave.set_selection(min(t, self.wave.sel_start), t)

    def _start_preview(self, mode: str = "all") -> None:
        if not self.current_meta:
            return
        # Если сейчас играет тот же режим или нажата кнопка «■ Стоп» — реально останавливаем звук и возвращаем курсор на Begin
        if self._preview_playing and (self._preview_mode == mode or getattr(self, "_preview_trigger_btn", "") == mode):
            ring_reset_sec = self.wave.sel_start if (getattr(self.wave, "ringtone_locked", False) and self.wave.selections) else -1.0
            self.stop_preview()
            if ring_reset_sec >= 0.0:
                self.wave.playhead_sec = ring_reset_sec
                self.wave.update()
            return
        if callable(self._on_preview_started):
            try:
                self._on_preview_started()
            except Exception:
                pass
        self._preview_trigger_btn = mode
        ringtone_active = getattr(self.wave, "ringtone_locked", False) and bool(self.wave.selections)
        if (mode == "selection" and self.wave.selections) or (mode == "all" and ringtone_active):
            src_a = self.wave._map_edited_to_source(self.wave.sel_start)
            src_b = self.wave._map_edited_to_source(self.wave.sel_end)
            self._preview_mode = "selection" if mode == "selection" else "ringtone_loop"
        else:
            src_a = self.keep_ranges[0][0] if self.keep_ranges else 0.0
            src_b = self.keep_ranges[-1][1] if self.keep_ranges else self.total_dur
            self._preview_mode = mode
        if src_b - src_a < 0.05:
            src_a = self.keep_ranges[0][0] if self.keep_ranges else 0.0
            src_b = self.keep_ranges[-1][1] if self.keep_ranges else self.total_dur
        self._preview_start_ms = int(max(0.0, src_a) * 1000)
        self._preview_end_ms = int(src_b * 1000)
        start_ms = self._preview_start_ms
        src_path = self.current_meta.path
        if self._preview_source_path != src_path or not self.preview_player.source().isValid():
            self._preview_source_path = src_path
            self._pending_preview_start_ms = start_ms
            self.preview_audio.setVolume(0.0)
            self.preview_player.setSource(QUrl.fromLocalFile(src_path))
        else:
            self._pending_preview_start_ms = None
            self._silent_preview_seek(start_ms, ensure_playing=True)
        self._preview_playing = True
        self._sync_preview_buttons()

    def _silent_preview_seek(self, pos_ms: int, ensure_playing: bool = True) -> None:
        """Плавная перемотка DirectCut без щелчков и треска (mute 0.0 -> setPosition -> плавный возврат)."""
        self._preview_pop_token = getattr(self, "_preview_pop_token", 0) + 1
        tok = self._preview_pop_token
        self.preview_audio.setVolume(0.0)
        self.preview_player.setPosition(max(0, int(pos_ms)))
        if ensure_playing and self.preview_player.playbackState() != QMediaPlayer.PlaybackState.PlayingState:
            self.preview_player.play()
        QTimer.singleShot(32, lambda t=tok: self._restore_preview_volume(t))

    def _restore_preview_volume(self, token: int) -> None:
        if token != getattr(self, "_preview_pop_token", 0):
            return
        self.preview_audio.setVolume(0.42)
        QTimer.singleShot(28, lambda t=token: self.preview_audio.setVolume(0.80) if t == getattr(self, "_preview_pop_token", 0) else None)

    def _on_preview_media_status(self, status) -> None:
        if (
            self._pending_preview_start_ms is not None
            and status in (QMediaPlayer.MediaStatus.LoadedMedia, QMediaPlayer.MediaStatus.BufferedMedia)
        ):
            pos_ms = self._pending_preview_start_ms
            self._pending_preview_start_ms = None
            self._silent_preview_seek(pos_ms, ensure_playing=bool(self._preview_playing))
        elif status == QMediaPlayer.MediaStatus.EndOfMedia and self._preview_playing:
            self.stop_preview()

    def _seek_and_play_from(self, ed_sec: float) -> None:
        if not self.current_meta:
            return
        if getattr(self.wave, "ringtone_locked", False) and self.wave.selections:
            s0, s1 = self.wave.selections[0]
            src_t = self.wave._map_edited_to_source(max(s0, min(s1, ed_sec)))
            src_end = self.wave._map_edited_to_source(s1)
            self._preview_start_ms = int(max(0.0, self.wave._map_edited_to_source(s0)) * 1000)
            self._preview_mode = "ringtone_loop"
            self._preview_trigger_btn = "all"
        else:
            src_t = self.wave._map_edited_to_source(max(0.0, ed_sec))
            src_end = self.keep_ranges[-1][1] if self.keep_ranges else self.total_dur
            self._preview_mode = "all"
            self._preview_trigger_btn = "all"
        self._preview_end_ms = int(src_end * 1000)
        start_ms = int(src_t * 1000)
        src_path = self.current_meta.path
        now_t = time.perf_counter()
        self._preview_playing = True
        if self._preview_source_path != src_path or not self.preview_player.source().isValid():
            if callable(self._on_preview_started):
                try:
                    self._on_preview_started()
                except Exception:
                    pass
            self._preview_source_path = src_path
            self._pending_preview_start_ms = start_ms
            self._last_dc_seek_t = now_t
            self.preview_audio.setVolume(0.0)
            self.preview_player.setSource(QUrl.fromLocalFile(src_path))
        else:
            self._pending_preview_start_ms = None
            if (
                self.preview_player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
                and abs(int(self.preview_player.position() or 0) - start_ms) < 85
            ):
                self._sync_preview_buttons()
                return
            self._last_dc_seek_t = now_t
            if self.preview_player.playbackState() != QMediaPlayer.PlaybackState.PlayingState and callable(self._on_preview_started):
                try:
                    self._on_preview_started()
                except Exception:
                    pass
            self._silent_preview_seek(start_ms, ensure_playing=True)
        self._sync_preview_buttons()

    def _toggle_play_selection(self) -> None:
        self._start_preview("selection")

    def _on_preview_pos(self, pos_ms: int) -> None:
        if not self._preview_playing or self._pending_preview_start_ms is not None:
            return
        if pos_ms >= self._preview_end_ms and self._preview_end_ms > 0:
            if self._preview_mode == "ringtone_loop" and getattr(self.wave, "ringtone_locked", False):
                loop_ms = int(getattr(self, "_preview_start_ms", 0) or 0)
                self._silent_preview_seek(loop_ms, ensure_playing=True)
                return
            self.stop_preview()
            return
        src_t = pos_ms / 1000.0
        # Skip deleted (cut) segments so user hears the actual edited result
        acc = 0.0
        ed_t = -1.0
        next_keep_start: Optional[float] = None
        for a, b in self.keep_ranges:
            if a - 0.015 <= src_t <= b + 0.015:
                ed_t = acc + max(0.0, src_t - a)
                break
            if src_t < a and next_keep_start is None:
                next_keep_start = a
            acc += (b - a)
        if ed_t < 0:
            if next_keep_start is not None and int(next_keep_start * 1000) < self._preview_end_ms:
                self.preview_player.setPosition(int(next_keep_start * 1000))
            else:
                self.stop_preview()
            return
        self.wave.playhead_sec = ed_t
        self.wave.update()

    def _map_edited_range_to_source_cuts(self, ed_a: float, ed_b: float) -> List[Tuple[float, float]]:
        cuts: List[Tuple[float, float]] = []
        acc = 0.0
        for a, b in self.keep_ranges:
            seg = b - a
            seg_e0, seg_e1 = acc, acc + seg
            ov0 = max(ed_a, seg_e0)
            ov1 = min(ed_b, seg_e1)
            if ov1 - ov0 > 0.005:
                sa = a + (ov0 - seg_e0)
                sb = a + (ov1 - seg_e0)
                sa = 0.0 if sa <= 0.01 else snap_declick_sec(self.samples, self.sr, sa, 14.0)
                sb = self.total_dur if sb >= self.total_dur - 0.01 else snap_declick_sec(self.samples, self.sr, sb, 14.0)
                if sb - sa > 0.005:
                    cuts.append((sa, sb))
            acc += seg
        return cuts

    def _subtract_cuts_from_keeps(self, cuts: List[Tuple[float, float]]) -> List[Tuple[float, float]]:
        if not cuts:
            return list(self.keep_ranges)
        res = list(self.keep_ranges)
        for ca, cb in merge_ranges(cuts):
            nxt: List[Tuple[float, float]] = []
            for ka, kb in res:
                if cb <= ka or ca >= kb:
                    nxt.append((ka, kb))
                else:
                    if ca - ka > 0.01:
                        nxt.append((ka, ca))
                    if kb - cb > 0.01:
                        nxt.append((cb, kb))
            res = nxt
        return merge_ranges(res)

    def _delete_selection(self) -> None:
        if not self.current_meta or not self.keep_ranges or not self.wave.selections:
            return
        all_cuts: List[Tuple[float, float]] = []
        for sa, sb in self.wave.selections:
            if sb - sa >= 0.02:
                all_cuts.extend(self._map_edited_range_to_source_cuts(sa, sb))
        if not all_cuts:
            return
        new_keeps = self._subtract_cuts_from_keeps(all_cuts)
        if not new_keeps:
            dark_message_box(self, "Нельзя вырезать всё", "Должен остаться хотя бы небольшой фрагмент трека.")
            return
        self.undo_stack.append(list(self.keep_ranges))
        self.keep_ranges = new_keeps
        self._has_edits = True
        removed = sum(cb - ca for ca, cb in merge_ranges(all_cuts))
        self.wave.clear_selections()
        self.wave.set_keep_ranges(self.keep_ranges, clamp_sel=True)
        self._sync_spins(0.0, self.wave.effective_duration())
        self.header_lbl.setText(
            f"mp3DirectCut — {self.current_meta.artist} - {self.current_meta.title}  (вырезано {removed:.2f} с · Ctrl+Z отмена)"
        )

    def _undo(self) -> None:
        if not self.undo_stack or not self.current_meta:
            return
        self.keep_ranges = self.undo_stack.pop()
        self._has_edits = len(self.undo_stack) > 0
        self.wave.clear_selections()
        self.wave.set_keep_ranges(self.keep_ranges, clamp_sel=True)
        self._sync_spins(0.0, self.wave.effective_duration())
        self.header_lbl.setText(f"mp3DirectCut — {self.current_meta.artist} - {self.current_meta.title}")

    def _auto_cut_silence(self) -> None:
        if not self.current_meta or self.samples.size == 0:
            return
        # Scan ENTIRE track for silence (start, internal pauses, trailing silence)
        cuts = detect_silence_ranges(self.samples, self.sr, threshold_db=-38.0, min_silence_ms=220, keep_pad_ms=18)
        if not cuts:
            dark_message_box(self, "Тишина не найдена", "В этом треке не обнаружено пауз или тишины.")
            return
        new_keeps = invert_cut_ranges(self.total_dur, cuts)
        if not new_keeps:
            dark_message_box(self, "Слишком тихий трек", "Автопоиск отметил весь трек как тишину. Отменено.")
            return
        self.undo_stack.append(list(self.keep_ranges))
        self.keep_ranges = new_keeps
        self._has_edits = True
        self.wave.clear_selections()
        self.wave.set_keep_ranges(self.keep_ranges, clamp_sel=True)
        self._sync_spins(0.0, self.wave.effective_duration())
        removed = sum(b - a for a, b in cuts)
        self.header_lbl.setText(
            f"mp3DirectCut — {self.current_meta.artist} - {self.current_meta.title}  (убрано пауз: {len(cuts)}, −{removed:.2f} с)"
        )
        self._prompt_save(
            save_edited=True,
            info_text=(
                f"Найдено участков тишины по всему треку: {len(cuts)} (всего −{removed:.2f} с).\n"
                "Границы автоматически привязаны к тихому переходу через ноль (без кликов и без fade-in)."
            ),
        )

    def _on_ringtone_mode_toggled(self, checked: bool) -> None:
        self.wave.ringtone_locked = bool(checked)
        if checked:
            eff = self.wave.effective_duration() or self.total_dur
            if eff <= 0:
                self.btn_ringtone.blockSignals(True)
                self.btn_ringtone.setChecked(False)
                self.btn_ringtone.blockSignals(False)
                self.wave.ringtone_locked = False
                dark_message_box(self, "Рингтон", "Сначала загрузите трек в DirectCut.")
                return
            ring_len = min(30.0, eff)
            anchor = self.wave.playhead_sec if self.wave.playhead_sec >= 0 else 0.0
            s0 = max(0.0, min(eff - ring_len, anchor))
            s1 = min(eff, s0 + ring_len)
            self.wave.selections = [[s0, s1]]
            self.wave.active_sel_idx = 0
            self.wave.selectionsChanged.emit(1)
            self._sync_spins(s0, s1)
            self.btn_save.setText("Сохранить рингтон")
            self.wave.update()
        else:
            self.btn_save.setText("Сохранить")
            self.wave.update()

    def _on_save_clicked(self) -> None:
        if getattr(self.wave, "ringtone_locked", False) and self.wave.selections and self.current_meta:
            s0, s1 = self.wave.selections[0]
            arr = self.samples.mean(axis=1) if self.samples.ndim > 1 else self.samples
            s0_src = snap_declick_sec(arr, self.sr, self.wave._map_edited_to_source(s0), 15.0)
            s1_src = snap_declick_sec(arr, self.sr, min(self.total_dur, self.wave._map_edited_to_source(s1)), 15.0)
            src = self.current_meta.path
            ext = Path(src).suffix.lower() or ".mp3"
            default_out = str(Path(src).with_name(f"{Path(src).stem}_ringtone{ext}"))
            out_path, _ = QFileDialog.getSaveFileName(self, "Сохранить рингтон 30 с", default_out, f"Audio (*{ext});;All (*.*)")
            if not out_path:
                return
            try:
                export_cut_audio(src, [(s0_src, s1_src)], out_path, samples=self.samples, sr=self.sr)
                dark_message_box(self, "Рингтон готов", f"Сохранено ({s0:.1f}–{s1:.1f} с):\n{out_path}")
            except Exception as exc:
                dark_message_box(self, "Ошибка сохранения рингтона", str(exc))
            return
        self._prompt_save(save_edited=True)

    def _create_auto_ringtone(self) -> None:
        self.btn_ringtone.setChecked(True)

    def _prompt_save(self, save_edited: bool = True, info_text: str = "") -> None:
        if not self.current_meta:
            return
        target_keeps = list(self.keep_ranges) if save_edited else list(self.keep_ranges)
        src = self.current_meta.path
        ext = Path(src).suffix.lower()
        mode_note = (
            "Без перекодирования (потеря качества 0%), теги и обложка сохраняются."
            if ext == ".mp3"
            else "С сохранением тегов и обложки, без слышимого fade-in."
        )

        saved_mode = self._get_save_mode()
        choice = ""
        if saved_mode in ("replace", "copy"):
            choice = saved_mode
        else:
            body = f"{info_text}\n\n" if info_text else ""
            body += f"Файл: {Path(src).name}\n{mode_note}\n\nВыберите действие:"
            choice, remember = dark_directcut_save_dialog(self, body)
            if not choice:
                return
            if remember:
                self.saveModeChanged.emit(choice)

        if choice == "copy":
            default_out = str(Path(src).with_name(f"{Path(src).stem}_cut{ext}"))
            out_path, _ = QFileDialog.getSaveFileName(self, "Сохранить копию", default_out, f"Audio (*{ext});;All (*.*)")
            if not out_path:
                return
            try:
                export_cut_audio(src, target_keeps, out_path, samples=self.samples, sr=self.sr)
                dark_message_box(self, "Готово", f"Файл сохранён:\n{out_path}")
            except Exception as exc:
                dark_message_box(self, "Ошибка сохранения", str(exc))
            return

        if choice == "replace":
            self.release_file()
            tmp_path = str(Path(src).with_name(f".{Path(src).stem}.tmp_cut{ext}"))
            try:
                export_cut_audio(src, target_keeps, tmp_path, samples=self.samples, sr=self.sr)
            except Exception as exc:
                if os.path.exists(tmp_path):
                    try:
                        os.remove(tmp_path)
                    except OSError:
                        pass
                dark_message_box(self, "Ошибка обработки", str(exc))
                return
            self.replaceOriginalRequested.emit(src, tmp_path)


class TransportIconButton(QPushButton):
    def __init__(self, icon_kind: str, size: int = 34, parent=None):
        super().__init__(parent)
        self._kind = icon_kind
        self._active = False
        self._dimmed = False
        self._badge = ""
        self._hovered = False
        self.setFixedSize(size, size)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.setFlat(True)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setAutoFillBackground(False)
        self.setStyleSheet(
            "QPushButton, QPushButton:hover, QPushButton:pressed, QPushButton:focus, QPushButton:checked "
            "{ background: transparent; border: none; outline: none; padding: 0px; }"
        )

    def set_kind(self, kind: str) -> None:
        self._kind = kind
        self.update()

    def set_active(self, active: bool) -> None:
        self._active = active
        self.update()

    def set_dimmed(self, dimmed: bool) -> None:
        self._dimmed = dimmed
        self.update()

    def set_badge(self, text: str) -> None:
        self._badge = text
        self.update()

    def enterEvent(self, event) -> None:
        self._hovered = True
        self.update()
        super().enterEvent(event)

    def leaveEvent(self, event) -> None:
        self._hovered = False
        self.update()
        super().leaveEvent(event)

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        cx, cy = w * 0.5, h * 0.5

        if self._kind in {"play", "pause"}:
            is_playing = self._kind == "pause"
            bg_c = QColor("#FFFFFF") if self._hovered else QColor("#F3F4F6")
            fg = QColor("#0B111E")
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(bg_c)
            p.drawEllipse(QPointF(cx, cy), min(w, h) * 0.5 - 1.5, min(w, h) * 0.5 - 1.5)

            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            if self._kind == "play":
                tri = QPolygonF([
                    QPointF(cx - 3.2, cy - 5.8),
                    QPointF(cx - 3.2, cy + 5.8),
                    QPointF(cx + 5.4, cy),
                ])
                p.drawPolygon(tri)
            else:
                p.drawRoundedRect(QRectF(cx - 4.2, cy - 5.6, 2.8, 11.2), 0.8, 0.8)
                p.drawRoundedRect(QRectF(cx + 1.4, cy - 5.6, 2.8, 11.2), 0.8, 0.8)
            p.end()
            return

        if self._active:
            fg = QColor("#3B82F6")
        elif self._hovered:
            fg = QColor("#ffffff")
        elif self._dimmed:
            fg = QColor("#64748B")
            p.setOpacity(0.48)
        else:
            fg = QColor("#8f9aab")

        if self._kind == "prev":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            p.drawRoundedRect(QRectF(cx - 6.8, cy - 5.2, 1.6, 10.4), 0.5, 0.5)
            p.drawPolygon(QPolygonF([QPointF(cx + 5.8, cy - 5.2), QPointF(cx + 5.8, cy + 5.2), QPointF(cx - 3.5, cy)]))

        elif self._kind == "next":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            p.drawPolygon(QPolygonF([QPointF(cx - 5.8, cy - 5.2), QPointF(cx - 5.8, cy + 5.2), QPointF(cx + 3.5, cy)]))
            p.drawRoundedRect(QRectF(cx + 5.2, cy - 5.2, 1.6, 10.4), 0.5, 0.5)

        elif self._kind in {"repeat", "repeat_off"}:
            p.setPen(QPen(fg, 1.35, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p1 = QPainterPath()
            p1.moveTo(cx - 6.0, cy + 0.5)
            p1.lineTo(cx - 6.0, cy - 2.2)
            p1.quadTo(cx - 6.0, cy - 4.2, cx - 3.8, cy - 4.2)
            p1.lineTo(cx + 5.5, cy - 4.2)
            p.drawPath(p1)
            p.drawLine(QPointF(cx + 3.3, cy - 6.4), QPointF(cx + 5.7, cy - 4.2))
            p.drawLine(QPointF(cx + 3.3, cy - 2.0), QPointF(cx + 5.7, cy - 4.2))
            p2 = QPainterPath()
            p2.moveTo(cx + 6.0, cy - 0.5)
            p2.lineTo(cx + 6.0, cy + 2.2)
            p2.quadTo(cx + 6.0, cy + 4.2, cx + 3.8, cy + 4.2)
            p2.lineTo(cx - 5.5, cy + 4.2)
            p.drawPath(p2)
            p.drawLine(QPointF(cx - 3.3, cy + 2.0), QPointF(cx - 5.7, cy + 4.2))
            p.drawLine(QPointF(cx - 3.3, cy + 6.4), QPointF(cx - 5.7, cy + 4.2))

            if self._kind == "repeat_off":
                p.setPen(QPen(fg, 1.7, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
                p.drawLine(QPointF(cx - 7.0, cy - 6.8), QPointF(cx + 7.0, cy + 6.8))
            elif self._badge:
                badge_w = 13.0 if len(self._badge) <= 1 else 16.0
                badge_rect = QRectF(w - badge_w - 1.0, 1.5, badge_w, 11.5)
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(QColor("#1e9cff") if self._active else QColor("#364050"))
                p.drawRoundedRect(badge_rect, 5.0, 5.0)
                p.setPen(QColor("#ffffff"))
                bf = QFont("Segoe UI", 7)
                bf.setBold(True)
                p.setFont(bf)
                p.drawText(badge_rect, Qt.AlignmentFlag.AlignCenter, self._badge)
            elif self._active:
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(fg)
                p.drawEllipse(QPointF(cx, cy + 9.0), 1.6, 1.6)

        elif self._kind == "sequential":
            # Crisp down arrow icon: play strictly top-to-bottom
            p.setPen(QPen(fg, 1.7, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.drawLine(QPointF(cx, cy - 6.0), QPointF(cx, cy + 5.6))
            p.drawLine(QPointF(cx - 4.4, cy + 1.4), QPointF(cx, cy + 6.0))
            p.drawLine(QPointF(cx + 4.4, cy + 1.4), QPointF(cx, cy + 6.0))
            if self._active:
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(fg)
                p.drawEllipse(QPointF(cx, cy + 9.2), 1.5, 1.5)

        elif self._kind == "shuffle":
            p.setPen(QPen(fg, 1.35, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p1 = QPainterPath()
            p1.moveTo(cx - 6.2, cy - 3.8)
            p1.lineTo(cx - 2.2, cy - 3.8)
            p1.lineTo(cx + 2.4, cy + 3.8)
            p1.lineTo(cx + 5.8, cy + 3.8)
            p.drawPath(p1)
            p2 = QPainterPath()
            p2.moveTo(cx - 6.2, cy + 3.8)
            p2.lineTo(cx - 2.2, cy + 3.8)
            p2.lineTo(cx + 2.4, cy - 3.8)
            p2.lineTo(cx + 5.8, cy - 3.8)
            p.drawPath(p2)
            p.drawLine(QPointF(cx + 3.8, cy - 5.8), QPointF(cx + 6.0, cy - 3.8))
            p.drawLine(QPointF(cx + 3.8, cy - 1.8), QPointF(cx + 6.0, cy - 3.8))
            p.drawLine(QPointF(cx + 3.8, cy + 1.8), QPointF(cx + 6.0, cy + 3.8))
            p.drawLine(QPointF(cx + 3.8, cy + 5.8), QPointF(cx + 6.0, cy + 3.8))
            if self._active:
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(fg)
                p.drawEllipse(QPointF(cx, cy + 9.0), 1.6, 1.6)

        elif self._kind in {"volume", "mute"}:
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            p.drawPolygon(QPolygonF([
                QPointF(cx - 6.2, cy - 2.2),
                QPointF(cx - 3.4, cy - 2.2),
                QPointF(cx + 0.4, cy - 5.5),
                QPointF(cx + 0.4, cy + 5.5),
                QPointF(cx - 3.4, cy + 2.2),
                QPointF(cx - 6.2, cy + 2.2),
            ]))
            p.setPen(QPen(fg, 1.3, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            p.setBrush(Qt.BrushStyle.NoBrush)
            if self._kind == "volume":
                p.drawArc(QRectF(cx - 1.2, cy - 3.2, 4.6, 6.4), -60 * 16, 120 * 16)
                p.drawArc(QRectF(cx - 0.8, cy - 5.5, 7.8, 11.0), -60 * 16, 120 * 16)
            else:
                p.drawLine(QPointF(cx + 2.8, cy - 2.6), QPointF(cx + 6.4, cy + 2.6))
                p.drawLine(QPointF(cx + 6.4, cy - 2.6), QPointF(cx + 2.8, cy + 2.6))

        p.end()


class NavTabButton(QPushButton):
    contextMenuRequested = pyqtSignal(str, QPoint)

    def __init__(self, tab_key: str, label: str, parent=None):
        super().__init__(label, parent)
        self.tab_key = tab_key
        self._press_pos: Optional[QPoint] = None
        self.setObjectName("NavTab")
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.customContextMenuRequested.connect(
            lambda pos: self.contextMenuRequested.emit(self.tab_key, self.mapToGlobal(pos))
        )

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            self._press_pos = event.position().toPoint()
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event) -> None:
        if (
            self._press_pos is not None
            and (event.buttons() & Qt.MouseButton.LeftButton)
            and (event.position().toPoint() - self._press_pos).manhattanLength()
            >= QApplication.startDragDistance()
        ):
            self._press_pos = None
            drag = QDrag(self)
            mime = QMimeData()
            mime.setData(MIME_TAB, self.tab_key.encode("utf-8"))
            drag.setMimeData(mime)
            drag.exec(Qt.DropAction.MoveAction)
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event) -> None:
        self._press_pos = None
        super().mouseReleaseEvent(event)


class DraggableNavBar(QWidget):
    tabClicked = pyqtSignal(str)
    tabOrderChanged = pyqtSignal(list)
    addSectionClicked = pyqtSignal()
    tabContextMenu = pyqtSignal(str, QPoint)

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setAcceptDrops(True)
        self.lay = QHBoxLayout(self)
        self.lay.setContentsMargins(0, 0, 0, 0)
        self.lay.setSpacing(4)

        self.buttons: Dict[str, NavTabButton] = {}
        self.order: List[str] = []
        self.active_key = "tracks"

        self.add_btn = QPushButton("+")
        self.add_btn.setObjectName("AddTabBtn")
        self.add_btn.setToolTip("Создать свой раздел с выбранной папкой")
        self.add_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.add_btn.setFixedSize(28, 28)
        self.add_btn.clicked.connect(self.addSectionClicked.emit)

    def rebuild(self, items: List[Tuple[str, str]], active_key: str) -> None:
        self.active_key = active_key
        while self.lay.count():
            it = self.lay.takeAt(0)
            w = it.widget()
            if w is not None and w is not self.add_btn:
                w.deleteLater()

        self.buttons.clear()
        self.order = [k for k, _ in items]

        for key, label in items:
            btn = NavTabButton(key, label.upper())
            btn.setSizePolicy(QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Fixed)
            btn.setProperty("active", key == active_key)
            btn.clicked.connect(lambda _, k=key: self.tabClicked.emit(k))
            btn.contextMenuRequested.connect(self.tabContextMenu.emit)
            self.buttons[key] = btn
            self.lay.addWidget(btn, 0)

        self.lay.addSpacing(6)
        self.lay.addWidget(self.add_btn, 0)
        self.lay.addStretch(1)

    def set_active(self, active_key: str) -> None:
        self.active_key = active_key
        for k, btn in self.buttons.items():
            want = (k == active_key)
            if bool(btn.property("active")) != want:
                btn.setProperty("active", want)
                btn.style().unpolish(btn)
                btn.style().polish(btn)

    def dragEnterEvent(self, event) -> None:
        if event.mimeData().hasFormat(MIME_TAB):
            event.acceptProposedAction()

    def dragMoveEvent(self, event) -> None:
        if event.mimeData().hasFormat(MIME_TAB):
            event.acceptProposedAction()

    def dropEvent(self, event) -> None:
        if not event.mimeData().hasFormat(MIME_TAB):
            return
        src_key = bytes(event.mimeData().data(MIME_TAB)).decode("utf-8")
        if src_key not in self.order:
            return

        drop_x = event.position().x()
        target_key: Optional[str] = None
        for key, btn in self.buttons.items():
            if btn.geometry().contains(int(drop_x), btn.geometry().center().y()):
                target_key = key
                break

        if target_key and target_key != src_key:
            # Прямой обмен (swap) позиций вкладок при наложении друг на друга
            new_order = list(self.order)
            i_src = new_order.index(src_key)
            i_dst = new_order.index(target_key)
            new_order[i_src], new_order[i_dst] = new_order[i_dst], new_order[i_src]
        else:
            new_order = [k for k in self.order if k != src_key]
            insert_idx = len(new_order)
            for i, key in enumerate(new_order):
                btn = self.buttons.get(key)
                if btn and drop_x < btn.geometry().center().x():
                    insert_idx = i
                    break
            new_order.insert(insert_idx, src_key)

        if new_order != self.order:
            self.order = new_order
            self.tabOrderChanged.emit(new_order)
        event.acceptProposedAction()


class TrackTableWidget(QTableWidget):
    rowReordered = pyqtSignal(str, str)

    def __init__(self, get_paths_for_rows, parent=None):
        super().__init__(parent)
        self._get_paths_for_rows = get_paths_for_rows
        self.allow_internal_reorder = False
        self.setDragEnabled(True)
        self.setAcceptDrops(True)
        self.setDragDropMode(QAbstractItemView.DragDropMode.DragDrop)
        self.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.setShowGrid(False)
        self._hover_row: int = -1
        self.setMouseTracking(True)
        self.viewport().setMouseTracking(True)

    def mouseMoveEvent(self, event) -> None:
        idx = self.indexAt(event.position().toPoint())
        nr = idx.row() if idx.isValid() else -1
        if nr != self._hover_row:
            self._hover_row = nr
            self.viewport().update()
        super().mouseMoveEvent(event)

    def leaveEvent(self, event) -> None:
        if self._hover_row != -1:
            self._hover_row = -1
            self.viewport().update()
        super().leaveEvent(event)

    def paintEvent(self, event) -> None:
        if 0 <= self._hover_row < self.rowCount():
            first_idx = self.model().index(self._hover_row, 0)
            vrect = self.visualRect(first_idx)
            if vrect.isValid():
                p = QPainter(self.viewport())
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(QColor(255, 255, 255, 13))
                p.drawRect(0, vrect.top(), self.viewport().width(), vrect.height())
                p.end()
        super().paintEvent(event)

    def startDrag(self, supportedActions) -> None:
        rows = sorted({idx.row() for idx in self.selectionModel().selectedRows()})
        paths = self._get_paths_for_rows(rows)
        if not paths:
            return
        drag = QDrag(self)
        mime = QMimeData()
        mime.setData(MIME_TRACKS, json.dumps(paths, ensure_ascii=False).encode("utf-8"))
        mime.setText("\n".join(paths))
        drag.setMimeData(mime)
        drag.exec(Qt.DropAction.CopyAction | Qt.DropAction.MoveAction)

    def dragEnterEvent(self, event) -> None:
        if self.allow_internal_reorder and event.source() is self and event.mimeData().hasFormat(MIME_TRACKS):
            event.acceptProposedAction()
        else:
            event.ignore()

    def dragMoveEvent(self, event) -> None:
        if self.allow_internal_reorder and event.source() is self and event.mimeData().hasFormat(MIME_TRACKS):
            event.acceptProposedAction()
        else:
            event.ignore()

    def dropEvent(self, event) -> None:
        if not (self.allow_internal_reorder and event.source() is self and event.mimeData().hasFormat(MIME_TRACKS)):
            event.ignore()
            return
        try:
            paths = json.loads(bytes(event.mimeData().data(MIME_TRACKS)).decode("utf-8"))
        except Exception:
            paths = []
        target_row = self.indexAt(event.position().toPoint()).row()
        if paths and target_row >= 0:
            target_paths = self._get_paths_for_rows([target_row])
            if target_paths and paths[0] != target_paths[0]:
                self.rowReordered.emit(paths[0], target_paths[0])
        event.acceptProposedAction()


class QueueItemWidget(QWidget):
    incRepeat = pyqtSignal(str)
    decRepeat = pyqtSignal(str)
    removeClicked = pyqtSignal(str)

    def __init__(self, idx: int, meta: TrackMeta, repeat_cnt: int, is_playing: bool, repeat_step: int, parent=None):
        super().__init__(parent)
        self.path = meta.path
        self.setAttribute(Qt.WidgetAttribute.WA_StyledBackground, True)
        bg = "rgba(59, 130, 246, 0.18)" if is_playing else "rgba(255, 255, 255, 0.04)"
        bd = "rgba(59, 130, 246, 0.40)" if is_playing else "transparent"
        self.setStyleSheet(
            f"QueueItemWidget {{ background-color: {bg}; border: 1px solid {bd}; border-radius: 10px; }}"
            "QueueItemWidget:hover { background-color: rgba(255, 255, 255, 0.08); }"
        )

        outer = QVBoxLayout(self)
        outer.setContentsMargins(8, 6, 6, 6)
        outer.setSpacing(2)

        row1 = QHBoxLayout()
        row1.setContentsMargins(0, 0, 0, 0)
        row1.setSpacing(4)

        title_lbl = QLabel()
        title_lbl.setStyleSheet(
            f"font-size: 12px; font-weight: 600; color: {'#4eb6ff' if is_playing else '#eef1f5'}; background: transparent; border: none;"
        )
        fm1 = QFontMetrics(title_lbl.font())
        title_lbl.setText(fm1.elidedText(f"{idx + 1}. {meta.title}", Qt.TextElideMode.ElideRight, 178))
        title_lbl.setToolTip(f"{meta.title} — {meta.artist}")
        row1.addWidget(title_lbl, 1)

        btn_x = QPushButton("×")
        btn_x.setFixedSize(18, 18)
        btn_x.setCursor(Qt.CursorShape.PointingHandCursor)
        btn_x.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        btn_x.setStyleSheet(
            "QPushButton { background: transparent; border: none; color: #7e8999; font-size: 13px; padding: 0; }"
            "QPushButton:hover { color: #ff5c6c; }"
        )
        btn_x.clicked.connect(lambda: self.removeClicked.emit(self.path))
        row1.addWidget(btn_x)
        outer.addLayout(row1)

        artist_lbl = QLabel()
        artist_lbl.setStyleSheet("font-size: 11px; color: #8b95a5; background: transparent; border: none;")
        fm2 = QFontMetrics(artist_lbl.font())
        artist_lbl.setText(fm2.elidedText(meta.artist, Qt.TextElideMode.ElideRight, 200))
        outer.addWidget(artist_lbl)

        row3 = QHBoxLayout()
        row3.setContentsMargins(0, 2, 0, 0)
        row3.setSpacing(4)

        extra = max(0, repeat_cnt - 1)
        if is_playing and extra > 0:
            rep_text = f"↻ Репит {max(0, repeat_step - 1)}/{extra}"
        else:
            rep_text = f"↻ Репит {extra}"
        rep_color = "#1e9cff" if extra > 0 else "#8d98a8"
        rep_lbl = QLabel(rep_text)
        rep_lbl.setStyleSheet(
            f"font-size: 11px; font-weight: {'600' if extra > 0 else '400'}; color: {rep_color}; background: transparent; border: none;"
        )
        row3.addWidget(rep_lbl, 1)

        btn_style = (
            "QPushButton { background: #1e2430; border: 1px solid #2b3342; border-radius: 3px; "
            "color: #cdd6e3; font-size: 11px; font-weight: 600; padding: 0; }"
            "QPushButton:hover { background: #273142; border-color: #1e9cff; color: #ffffff; }"
        )
        btn_minus = QPushButton("−")
        btn_minus.setFixedSize(20, 18)
        btn_minus.setCursor(Qt.CursorShape.PointingHandCursor)
        btn_minus.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        btn_minus.setStyleSheet(btn_style)
        btn_minus.clicked.connect(lambda: self.decRepeat.emit(self.path))

        btn_plus = QPushButton("+")
        btn_plus.setFixedSize(20, 18)
        btn_plus.setCursor(Qt.CursorShape.PointingHandCursor)
        btn_plus.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        btn_plus.setStyleSheet(btn_style)
        btn_plus.clicked.connect(lambda: self.incRepeat.emit(self.path))

        row3.addWidget(btn_minus)
        row3.addWidget(btn_plus)
        outer.addLayout(row3)


class PlaylistQueueWidget(QListWidget):
    tracksDropped = pyqtSignal(list, int)
    externalUrlsDropped = pyqtSignal(list, int)
    queueReordered = pyqtSignal()
    deleteSelectedRequested = pyqtSignal()

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setAcceptDrops(True)
        self.setDragEnabled(True)
        self.setDropIndicatorShown(True)
        self.setDragDropMode(QAbstractItemView.DragDropMode.DragDrop)
        self.setDefaultDropAction(Qt.DropAction.MoveAction)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setSpacing(4)
        self.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
        self.setStyleSheet(
            "QListWidget { background-color: #101318; border: none; outline: none; }"
            "QListWidget::item { background: transparent; border: none; padding: 0px; }"
            "QListWidget::item:selected { background: rgba(30, 156, 255, 0.10); border-radius: 5px; }"
        )

        self._empty_lbl = QLabel(
            "Перетащите треки сюда. Повторный сброс трека увеличит количество его повторов.\n\n"
            "Сброшенный альбом добавит все свои треки в очередь.\n\n"
            "Репиты работают в плейлисте отдельно от кнопки Play.",
            self.viewport(),
        )
        self._empty_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self._empty_lbl.setWordWrap(True)
        self._empty_lbl.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        self._empty_lbl.setStyleSheet(
            "color: #6f7a8b; font-size: 12px; background: transparent; padding: 14px;"
        )
        self.update_empty_hint()

    def update_empty_hint(self) -> None:
        self._empty_lbl.setVisible(self.count() == 0)
        self._empty_lbl.setGeometry(self.viewport().rect().adjusted(8, 8, -8, -8))

    def resizeEvent(self, event) -> None:
        super().resizeEvent(event)
        self._empty_lbl.setGeometry(self.viewport().rect().adjusted(8, 8, -8, -8))
        vw = max(120, self.viewport().width() - 4)
        for i in range(self.count()):
            it = self.item(i)
            it.setSizeHint(QSize(vw, 68))

    def keyPressEvent(self, event) -> None:
        if event.key() in (Qt.Key.Key_Delete, Qt.Key.Key_Backspace):
            self.deleteSelectedRequested.emit()
            event.accept()
            return
        super().keyPressEvent(event)

    def dragEnterEvent(self, event) -> None:
        md = event.mimeData()
        if md.hasFormat(MIME_TRACKS) or md.hasUrls() or event.source() is self:
            event.acceptProposedAction()
        else:
            super().dragEnterEvent(event)

    def dragMoveEvent(self, event) -> None:
        md = event.mimeData()
        if md.hasFormat(MIME_TRACKS) or md.hasUrls() or event.source() is self:
            event.acceptProposedAction()
        else:
            super().dragMoveEvent(event)

    def dropEvent(self, event) -> None:
        md = event.mimeData()
        row = self.indexAt(event.position().toPoint()).row()
        if md.hasFormat(MIME_TRACKS):
            try:
                paths = json.loads(bytes(md.data(MIME_TRACKS)).decode("utf-8"))
            except Exception:
                paths = []
            if paths:
                self.tracksDropped.emit(paths, row)
            event.acceptProposedAction()
            return
        if md.hasUrls():
            local_paths = [u.toLocalFile() for u in md.urls() if u.isLocalFile() and u.toLocalFile()]
            if local_paths:
                self.externalUrlsDropped.emit(local_paths, row)
            event.acceptProposedAction()
            return
        super().dropEvent(event)
        if event.source() is self:
            self.queueReordered.emit()


class CustomSectionDialog(DarkModalDialog):
    def __init__(self, parent: QWidget, name: str = "", folder: str = ""):
        super().__init__(parent, title="Свой раздел по папке", min_w=480)
        self.resize(500, 250)

        lbl_f = QLabel("Папка:")
        lbl_f.setStyleSheet("color: #94A3B8; font-size: 12px;")
        self.body_lay.addWidget(lbl_f)

        self.ed_folder = QLineEdit(folder)
        self.ed_folder.setPlaceholderText("Укажите путь к папке...")
        browse_btn = QPushButton("Обзор...")
        browse_btn.setObjectName("ModalSecondary")
        browse_btn.clicked.connect(self._browse)
        fp_row = QHBoxLayout()
        fp_row.setSpacing(8)
        fp_row.addWidget(self.ed_folder, 1)
        fp_row.addWidget(browse_btn)
        self.body_lay.addLayout(fp_row)

        lbl_n = QLabel("Название раздела:")
        lbl_n.setStyleSheet("color: #94A3B8; font-size: 12px; padding-top: 4px;")
        self.body_lay.addWidget(lbl_n)
        self.ed_name = QLineEdit(name)
        self.ed_name.setPlaceholderText("Например: Саундтреки")
        self.body_lay.addWidget(self.ed_name)

        btns = QHBoxLayout()
        btns.setSpacing(8)
        btns.addStretch()
        cancel_btn = QPushButton("Отмена")
        cancel_btn.setObjectName("ModalSecondary")
        cancel_btn.clicked.connect(self.reject)
        ok_btn = QPushButton("Сохранить")
        ok_btn.setObjectName("ModalPrimary")
        ok_btn.clicked.connect(self._try_accept)
        btns.addWidget(cancel_btn)
        btns.addWidget(ok_btn)
        self.body_lay.addLayout(btns)

    def _browse(self) -> None:
        folder = QFileDialog.getExistingDirectory(self, "Выберите папку для раздела", self.ed_folder.text())
        if folder:
            self.ed_folder.setText(folder)
            if not self.ed_name.text().strip():
                self.ed_name.setText(Path(folder).name)

    def _try_accept(self) -> None:
        folder = self.ed_folder.text().strip()
        if not folder or not os.path.isdir(folder):
            dark_message_box(self, "Папка не найдена", "Укажите существующий путь к папке.")
            return
        if not self.ed_name.text().strip():
            self.ed_name.setText(Path(folder).name)
        self.accept()

    def get_values(self) -> Tuple[str, str]:
        return self.ed_name.text().strip(), os.path.normpath(self.ed_folder.text().strip())


class RatingButton(QPushButton):
    ratingChanged = pyqtSignal(int)  # 0 = cleared, 1..10 = rating

    def __init__(
        self,
        score: int = 0,
        label_prefix: str = "",
        fixed_w: int = 44,
        fixed_h: int = 28,
        parent=None,
        empty_label: str = "",
    ):
        super().__init__(parent)
        self._score = score
        self._prefix = label_prefix
        self._empty_label = empty_label
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.setFixedHeight(fixed_h)
        if fixed_w > 0:
            self.setMinimumWidth(fixed_w)
        self.clicked.connect(self._open_picker)
        self.set_score(score)

    def set_score(self, score: int) -> None:
        self._score = max(0, min(10, int(score)))
        fg, bg, bd = rating_palette(self._score)
        if self._score > 0:
            self.setText(f"{self._prefix}★ {self._score}" if self._prefix else f"★ {self._score}")
        else:
            if self._empty_label:
                self.setText(self._empty_label)
            else:
                self.setText(f"{self._prefix}★ —" if self._prefix else "★")
        self.setStyleSheet(
            f"QPushButton {{ background: {bg}; color: {fg}; border: none; outline: none; "
            "border-radius: 7px; font-weight: 600; font-size: 12px; padding: 0 10px; }"
            f"QPushButton:hover {{ background: {bd}; color: #FFFFFF; }}"
        )

    def _open_picker(self) -> None:
        dlg = QDialog(self, Qt.WindowType.Popup | Qt.WindowType.FramelessWindowHint | Qt.WindowType.NoDropShadowWindowHint)
        dlg.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        dlg.setAttribute(Qt.WidgetAttribute.WA_StyledBackground, False)
        outer = QVBoxLayout(dlg)
        outer.setContentsMargins(0, 0, 0, 0)
        card = QFrame(dlg)
        card.setStyleSheet(
            "QFrame { background-color: #162235; color: #f8fafc; border: 1px solid #26364d; border-radius: 12px; }"
        )
        outer.addWidget(card)
        lay = QVBoxLayout(card)
        lay.setContentsMargins(12, 10, 12, 10)
        lay.setSpacing(8)
        grid = QGridLayout()
        grid.setSpacing(6)
        for n in range(1, 11):
            fg, p_bg, p_bd = rating_palette(n)
            b = QPushButton(str(n))
            b.setFixedSize(34, 30)
            b.setFocusPolicy(Qt.FocusPolicy.NoFocus)
            b.setCursor(Qt.CursorShape.PointingHandCursor)
            is_sel = n == self._score
            pill_bg = fg if is_sel else p_bg
            pill_fg = "#FFFFFF" if is_sel else fg
            b.setStyleSheet(
                f"QPushButton {{ background: {pill_bg}; color: {pill_fg}; border: none; outline: none; "
                "border-radius: 8px; font-weight: 700; font-size: 12.5px; }"
                f"QPushButton:hover {{ background: {fg}; color: #FFFFFF; }}"
            )
            b.clicked.connect(lambda _=False, val=n: (self.set_score(val), self.ratingChanged.emit(val), dlg.accept()))
            grid.addWidget(b, (n - 1) // 5, (n - 1) % 5)
        lay.addLayout(grid)
        if self._score > 0:
            rm = QPushButton("Сбросить оценку")
            rm.setFocusPolicy(Qt.FocusPolicy.NoFocus)
            rm.setCursor(Qt.CursorShape.PointingHandCursor)
            rm.setStyleSheet(
                "QPushButton { background: rgba(255,255,255,0.05); color: #94A3B8; border: none; outline: none; "
                "border-radius: 7px; font-size: 11.5px; font-weight: 500; padding: 5px 8px; }"
                "QPushButton:hover { color: #FFFFFF; background: rgba(239,68,68,0.28); }"
            )
            rm.clicked.connect(lambda: (self.set_score(0), self.ratingChanged.emit(0), dlg.accept()))
            lay.addWidget(rm)
        dlg.adjustSize()
        # Всегда открываем ровно ПОД кнопкой оценки, чтобы не перекрывать заголовок
        pos = self.mapToGlobal(QPoint(0, self.height() + 6))
        scr = QApplication.screenAt(pos) or QApplication.primaryScreen()
        if scr is not None:
            geo = scr.availableGeometry()
            if pos.y() + dlg.height() > geo.bottom() - 8:
                pos.setY(self.mapToGlobal(QPoint(0, -dlg.height() - 6)).y())
            if pos.x() + dlg.width() > geo.right() - 8:
                pos.setX(geo.right() - dlg.width() - 8)
        dlg.move(pos)
        dlg.exec()


class MiniPlayerWindow(QDialog):
    def __init__(self, host: "DopamineSpekWindow"):
        super().__init__(host, Qt.WindowType.Window | Qt.WindowType.WindowStaysOnTopHint)
        self.host = host
        self.setWindowTitle("Dopamine Мини-плеер")
        self.resize(360, 460)
        self.setMinimumSize(280, 240)
        self.setStyleSheet("""
            QDialog { background-color: #0b0e13; color: #eef1f5; }
            QLabel { background: transparent; }
        """)

        lay = QVBoxLayout(self)
        lay.setContentsMargins(12, 10, 12, 6)
        lay.setSpacing(8)

        # Header: cover + title + artist + rating
        head = QHBoxLayout()
        head.setSpacing(10)
        self.cover_lbl = QLabel()
        self.cover_lbl.setFixedSize(48, 48)
        self.cover_lbl.setStyleSheet("background: #171c25; border-radius: 4px;")
        head.addWidget(self.cover_lbl)

        self._raw_title = "Выберите трек"
        self._raw_artist = ""
        meta_col = QVBoxLayout()
        meta_col.setSpacing(2)
        self.title_lbl = QLabel("Выберите трек")
        self.title_lbl.setMinimumWidth(0)
        self.title_lbl.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
        self.title_lbl.setStyleSheet("font-size: 13px; font-weight: 600; color: #ffffff;")
        self.artist_lbl = QLabel("")
        self.artist_lbl.setMinimumWidth(0)
        self.artist_lbl.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
        self.artist_lbl.setStyleSheet("font-size: 11px; color: #8b95a5;")
        meta_col.addWidget(self.title_lbl)
        meta_col.addWidget(self.artist_lbl)
        head.addLayout(meta_col, 1)

        self.rating_btn = RatingButton(0, "", 38, 28)
        self.rating_btn.ratingChanged.connect(self.host._on_current_rating_changed)
        head.addWidget(self.rating_btn)
        lay.addLayout(head)

        # Seek slider + time
        self.seek_slider = MinimalSeekSlider(Qt.Orientation.Horizontal)
        self.seek_slider.setRange(0, 1000)
        self.seek_slider.setFixedHeight(12)
        self.seek_slider.seekRequested.connect(self.host._seek_to)
        lay.addWidget(self.seek_slider)

        ctrl = QGridLayout()
        ctrl.setContentsMargins(0, 0, 0, 0)
        ctrl.setHorizontalSpacing(6)
        ctrl.setColumnStretch(0, 1)
        ctrl.setColumnStretch(1, 0)
        ctrl.setColumnStretch(2, 1)

        self.time_lbl = QLabel("0:00 / 0:00")
        self.time_lbl.setStyleSheet("font-family: Consolas, monospace; font-size: 11px; color: #9ba5b4;")
        ctrl.addWidget(self.time_lbl, 0, 0, Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)

        mid_btns = QHBoxLayout()
        mid_btns.setContentsMargins(0, 0, 0, 0)
        mid_btns.setSpacing(6)
        self.prev_btn = TransportIconButton("prev", 30)
        self.play_btn = TransportIconButton("play", 34)
        self.next_btn = TransportIconButton("next", 30)
        self.prev_btn.clicked.connect(self.host._prev_track)
        self.play_btn.clicked.connect(self.host._toggle_play)
        self.next_btn.clicked.connect(self.host._next_track)
        for b in [self.prev_btn, self.play_btn, self.next_btn]:
            mid_btns.addWidget(b)
        ctrl.addLayout(mid_btns, 0, 1, Qt.AlignmentFlag.AlignCenter)

        self.vol_slider = MinimalSeekSlider(Qt.Orientation.Horizontal)
        self.vol_slider.setRange(0, 100)
        self.vol_slider.setFixedSize(72, 12)
        self.vol_slider.valueChanged.connect(self.host._on_mini_volume_changed)
        self.vol_slider.seekRequested.connect(self.host._on_mini_volume_changed)
        self.vol_slider.installEventFilter(self)
        ctrl.addWidget(self.vol_slider, 0, 2, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        lay.addLayout(ctrl)

        # Editable Playlist queue
        q_head = QHBoxLayout()
        q_title = QLabel("Playlist")
        q_title.setStyleSheet("font-size: 12px; font-weight: 600; color: #dce3ed;")
        q_head.addWidget(q_title)
        q_head.addStretch()
        clr_btn = QPushButton("Очистить")
        clr_btn.setStyleSheet(
            "QPushButton { background: transparent; color: #8b95a5; border: none; font-size: 11px; }"
            "QPushButton:hover { color: #ef4444; }"
        )
        clr_btn.clicked.connect(self.host._clear_queue)
        q_head.addWidget(clr_btn)
        lay.addLayout(q_head)

        self.queue_list = PlaylistQueueWidget()
        self.queue_list.itemClicked.connect(self._on_item_clicked)
        self.queue_list.tracksDropped.connect(self.host._on_tracks_dropped_to_queue)
        self.queue_list.queueReordered.connect(self._sync_order_to_host)
        self.queue_list.deleteSelectedRequested.connect(self._delete_selected)
        self.queue_list.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.queue_list.customContextMenuRequested.connect(self._on_context_menu)
        lay.addWidget(self.queue_list, 1)

        grip_row = QHBoxLayout()
        grip_row.setContentsMargins(0, 0, 0, 0)
        grip_hint = QLabel("Потяните за угол или край для изменения размера")
        grip_hint.setStyleSheet("font-size: 10px; color: #546173;")
        grip_row.addWidget(grip_hint)
        grip_row.addStretch()
        grip_row.addWidget(QSizeGrip(self))
        lay.addLayout(grip_row)

    def _on_item_clicked(self, item: QListWidgetItem) -> None:
        path = item.data(Qt.ItemDataRole.UserRole)
        if not path:
            return
        meta = next((t for t in self.host.queue if t.path == path), None)
        if meta is not None:
            self.host._play_track(meta, "queue")

    def _sync_order_to_host(self) -> None:
        by_path = {t.path: t for t in self.host.queue}
        new_q: List[TrackMeta] = []
        for i in range(self.queue_list.count()):
            p = self.queue_list.item(i).data(Qt.ItemDataRole.UserRole)
            if p in by_path:
                new_q.append(by_path[p])
        self.host.queue = new_q
        self.host._refresh_queue_widget()

    def _delete_selected(self) -> None:
        item = self.queue_list.currentItem()
        if item is not None:
            path = item.data(Qt.ItemDataRole.UserRole)
            if path:
                self.host._remove_from_queue(path)

    def _on_context_menu(self, pos: QPoint) -> None:
        item = self.queue_list.itemAt(pos)
        if item is None:
            return
        path = item.data(Qt.ItemDataRole.UserRole)
        menu = make_dark_menu(self)
        act_inc = QAction("Репит +1", self)
        act_dec = QAction("Репит -1", self)
        act_artist = QAction("Перейти к исполнителю", self)
        act_rm = QAction("Убрать из Playlist", self)
        menu.addAction(act_inc)
        menu.addAction(act_dec)
        menu.addSeparator()
        menu.addAction(act_artist)
        menu.addSeparator()
        menu.addAction(act_rm)
        chosen = menu.exec(self.queue_list.viewport().mapToGlobal(pos))
        if chosen is act_inc:
            self.host._inc_queue_repeat(path)
        elif chosen is act_dec:
            self.host._dec_queue_repeat(path)
        elif chosen is act_artist:
            t = next((x for x in self.host.tracks if x.path == path), None)
            if t and getattr(t, "artist", ""):
                self.host._open_artist_page(t.artist)
                if hasattr(self.host, "_restore_from_mini"):
                    self.host._restore_from_mini()
        elif chosen is act_rm:
            self.host._remove_from_queue(path)

    def eventFilter(self, obj, event) -> bool:
        if obj is self.vol_slider and event.type() == QEvent.Type.Wheel:
            delta = 5 if event.angleDelta().y() > 0 else -5
            nv = max(0, min(100, self.host.vol_slider.value() + delta))
            self.host.vol_slider.setValue(nv)
            event.accept()
            return True
        return super().eventFilter(obj, event)

    def _update_elided_texts(self) -> None:
        avail = max(100, self.width() - 130)
        self.title_lbl.setToolTip(self._raw_title)
        self.artist_lbl.setToolTip(self._raw_artist)
        self.title_lbl.setText(QFontMetrics(self.title_lbl.font()).elidedText(self._raw_title, Qt.TextElideMode.ElideRight, avail))
        self.artist_lbl.setText(QFontMetrics(self.artist_lbl.font()).elidedText(self._raw_artist, Qt.TextElideMode.ElideRight, avail))

    def resizeEvent(self, event) -> None:
        super().resizeEvent(event)
        self._update_elided_texts()

    def sync_from_host(self) -> None:
        h = self.host
        self._raw_title = getattr(h, "_raw_now_title", h.now_title.text()) or "Выберите трек"
        self._raw_artist = getattr(h, "_raw_now_artist", h.now_artist.text()) or ""
        self._update_elided_texts()
        pm = h.now_cover.pixmap()
        if pm is not None and not pm.isNull():
            self.cover_lbl.setPixmap(
                pm.scaled(48, 48, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
            )
        cur_score = h.track_ratings.get(h.current_playing_path, 0) if h.current_playing_path else 0
        self.rating_btn.set_score(cur_score)
        playing = h.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
        self.play_btn.set_kind("pause" if playing else "play")
        self.vol_slider.blockSignals(True)
        self.vol_slider.setValue(h.vol_slider.value())
        self.vol_slider.blockSignals(False)
        self.time_lbl.setText(h.time_label.text())
        self.refresh_queue()

    def refresh_queue(self) -> None:
        h = self.host
        self.queue_list.clear()
        vw = max(120, self.queue_list.viewport().width() - 4)
        for idx, t in enumerate(h.queue):
            cnt = h.queue_repeat_counts.get(t.path, 1)
            is_playing = h.play_source == "queue" and h.current_playing_path == t.path
            it = QListWidgetItem()
            it.setData(Qt.ItemDataRole.UserRole, t.path)
            it.setSizeHint(QSize(vw, 68))
            card = QueueItemWidget(idx, t, cnt, is_playing, h.playing_repeat_step)
            card.incRepeat.connect(h._inc_queue_repeat)
            card.decRepeat.connect(h._dec_queue_repeat)
            card.removeClicked.connect(h._remove_from_queue)
            self.queue_list.addItem(it)
            self.queue_list.setItemWidget(it, card)
        self.queue_list.update_empty_hint()


class _AppleMiniIconBtn(QPushButton):
    """Crisp Apple Music Mini Player vector icon button (matches reference screenshot)."""

    def __init__(self, kind: str, size: int = 26, parent=None):
        super().__init__(parent)
        self._kind = kind
        self._active = False
        self._hovered = False
        self._dimmed = False
        self._badge = ""
        self.setFixedSize(size, size)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.setFlat(True)
        self.setStyleSheet("QPushButton { background: transparent; border: none; padding: 0; }")

    def set_kind(self, kind: str) -> None:
        self._kind = kind
        self.update()

    def set_active(self, active: bool) -> None:
        self._active = active
        self.update()

    def set_dimmed(self, dimmed: bool) -> None:
        self._dimmed = bool(dimmed)
        self.setCursor(Qt.CursorShape.ArrowCursor if self._dimmed else Qt.CursorShape.PointingHandCursor)
        self.update()

    def set_badge(self, text: str) -> None:
        self._badge = text
        self.update()

    def enterEvent(self, event) -> None:
        self._hovered = True
        self.update()
        super().enterEvent(event)

    def leaveEvent(self, event) -> None:
        self._hovered = False
        self.update()
        super().leaveEvent(event)

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        cx, cy = w * 0.5, h * 0.5
        if self._active and self._kind in {"lyrics", "queue"}:
            p.setPen(QPen(QColor(255, 255, 255, 195), 1.2))
            p.setBrush(QColor(255, 255, 255, 22))
            p.drawRoundedRect(QRectF(1.5, 1.5, w - 3, h - 3), 6, 6)
        elif self._hovered:
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(255, 255, 255, 22))
            p.drawRoundedRect(QRectF(1.5, 1.5, w - 3, h - 3), 6, 6)

        if self._dimmed:
            fg = QColor(148, 163, 184, 122)
        elif self._active and self._kind in {"shuffle", "repeat", "sequential"}:
            fg = QColor("#3B82F6")
        else:
            fg = QColor("#FFFFFF") if (self._active or self._hovered or self._kind in {"play", "pause", "prev", "next"}) else QColor("#B4B4BC")

        if self._kind == "play":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            p.drawPolygon(QPolygonF([QPointF(cx - 4.5, cy - 7.5), QPointF(cx - 4.5, cy + 7.5), QPointF(cx + 6.5, cy)]))
        elif self._kind == "pause":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            p.drawRoundedRect(QRectF(cx - 5.2, cy - 7.2, 3.6, 14.4), 1.0, 1.0)
            p.drawRoundedRect(QRectF(cx + 1.6, cy - 7.2, 3.6, 14.4), 1.0, 1.0)
        elif self._kind == "prev":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            p.drawPolygon(QPolygonF([QPointF(cx - 7.0, cy), QPointF(cx - 0.5, cy - 5.0), QPointF(cx - 0.5, cy + 5.0)]))
            p.drawPolygon(QPolygonF([QPointF(cx - 0.5, cy), QPointF(cx + 6.2, cy - 5.0), QPointF(cx + 6.2, cy + 5.0)]))
        elif self._kind == "next":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            p.drawPolygon(QPolygonF([QPointF(cx + 7.0, cy), QPointF(cx + 0.5, cy - 5.0), QPointF(cx + 0.5, cy + 5.0)]))
            p.drawPolygon(QPolygonF([QPointF(cx + 0.5, cy), QPointF(cx - 6.2, cy - 5.0), QPointF(cx - 6.2, cy + 5.0)]))
        elif self._kind == "shuffle":
            p.setPen(QPen(fg, 1.35, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p1 = QPainterPath()
            p1.moveTo(cx - 5.8, cy - 3.6); p1.lineTo(cx - 1.8, cy - 3.6); p1.lineTo(cx + 2.0, cy + 3.6); p1.lineTo(cx + 5.6, cy + 3.6)
            p.drawPath(p1)
            p2 = QPainterPath()
            p2.moveTo(cx - 5.8, cy + 3.6); p2.lineTo(cx - 1.8, cy + 3.6); p2.lineTo(cx + 2.0, cy - 3.6); p2.lineTo(cx + 5.6, cy - 3.6)
            p.drawPath(p2)
            p.drawLine(QPointF(cx + 3.8, cy - 5.4), QPointF(cx + 5.8, cy - 3.6))
            p.drawLine(QPointF(cx + 3.8, cy - 1.8), QPointF(cx + 5.8, cy - 3.6))
            p.drawLine(QPointF(cx + 3.8, cy + 1.8), QPointF(cx + 5.8, cy + 3.6))
            p.drawLine(QPointF(cx + 3.8, cy + 5.4), QPointF(cx + 5.8, cy + 3.6))
        elif self._kind == "sequential":
            p.setPen(QPen(fg, 1.35, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawLine(QPointF(cx - 4.5, cy - 4.2), QPointF(cx + 0.5, cy - 4.2))
            p.drawLine(QPointF(cx - 4.5, cy), QPointF(cx - 0.5, cy))
            p.drawLine(QPointF(cx - 4.5, cy + 4.2), QPointF(cx - 0.5, cy + 4.2))
            p.drawLine(QPointF(cx + 3.8, cy - 4.5), QPointF(cx + 3.8, cy + 4.5))
            p.drawLine(QPointF(cx + 1.5, cy + 2.0), QPointF(cx + 3.8, cy + 4.5))
            p.drawLine(QPointF(cx + 6.1, cy + 2.0), QPointF(cx + 3.8, cy + 4.5))
        elif self._kind == "repeat":
            p.setPen(QPen(fg, 1.35, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawRoundedRect(QRectF(cx - 5.8, cy - 4.0, 11.6, 8.0), 3.0, 3.0)
            if self._badge and not self._dimmed:
                bw = 13.0 if len(self._badge) <= 1 else 17.0
                br = QRectF(w - bw, 0.5, bw, 11.0)
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(QColor("#3B82F6"))
                p.drawRoundedRect(br, 5.5, 5.5)
                bf = QFont(self.font())
                bf.setPixelSize(8)
                bf.setBold(True)
                p.setFont(bf)
                p.setPen(QColor("#FFFFFF"))
                p.drawText(br, Qt.AlignmentFlag.AlignCenter, self._badge)
        elif self._kind == "volume":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            p.drawPolygon(QPolygonF([QPointF(cx - 5.5, cy - 2.3), QPointF(cx - 2.6, cy - 2.3), QPointF(cx + 0.8, cy - 5.2), QPointF(cx + 0.8, cy + 5.2), QPointF(cx - 2.6, cy + 2.3), QPointF(cx - 5.5, cy + 2.3)]))
            p.setPen(QPen(fg, 1.25, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawArc(QRectF(cx - 0.8, cy - 3.2, 4.4, 6.4), -60 * 16, 120 * 16)
            p.drawArc(QRectF(cx - 1.5, cy - 5.6, 7.6, 11.2), -55 * 16, 110 * 16)
        elif self._kind == "more":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            for dx in (-4.8, 0.0, 4.8):
                p.drawEllipse(QPointF(cx + dx, cy), 1.4, 1.4)
        elif self._kind == "lyrics":
            p.setPen(QPen(fg, 1.3))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawRoundedRect(QRectF(cx - 6.0, cy - 5.2, 12.0, 9.2), 2.5, 2.5)
            p.drawLine(QPointF(cx - 2.8, cy - 1.4), QPointF(cx - 1.0, cy - 1.4))
            p.drawLine(QPointF(cx + 1.0, cy - 1.4), QPointF(cx + 2.8, cy - 1.4))
        elif self._kind == "queue":
            p.setPen(QPen(fg, 1.4, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            for dy in (-4.0, 0.0, 4.0):
                p.drawLine(QPointF(cx - 5.5, cy + dy), QPointF(cx + 1.8, cy + dy))
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor("#E11D48"))
            p.drawRoundedRect(QRectF(cx + 2.8, cy - 4.4, 4.6, 8.8), 1.2, 1.2)
        p.end()


class _AppleMiniProgressBar(QWidget):
    """Minimal Apple Music pill progress bar."""
    seekRequested = pyqtSignal(int)

    def __init__(self, parent=None):
        super().__init__(parent)
        self._value = 0  # 0..1000
        self.setFixedHeight(10)
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def setValue(self, v: int) -> None:
        self._value = max(0, min(1000, int(v)))
        self.update()

    def _emit_at(self, x: float) -> None:
        ratio = max(0.0, min(1.0, x / max(1.0, float(self.width()))))
        self.seekRequested.emit(int(round(ratio * 1000)))

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            self._emit_at(event.position().x())

    def mouseMoveEvent(self, event) -> None:
        if event.buttons() & Qt.MouseButton.LeftButton:
            self._emit_at(event.position().x())

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        y = self.height() * 0.5 - 1.5
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(255, 255, 255, 58))
        p.drawRoundedRect(QRectF(0, y, self.width(), 3.0), 1.5, 1.5)
        fw = (self._value / 1000.0) * self.width()
        if fw > 0:
            p.setBrush(QColor("#F8FAFC"))
            p.drawRoundedRect(QRectF(0, y, fw, 3.0), 1.5, 1.5)
        p.end()


class PiPCoverWindow(QDialog):
    """Exact Apple Music 3-mode always-on-top Mini Player matching reference screenshot."""

    def __init__(self, host: "DopamineSpekWindow"):
        super().__init__(None)
        self.host = host
        self.setWindowFlags(
            Qt.WindowType.Window
            | Qt.WindowType.FramelessWindowHint
            | Qt.WindowType.WindowMinimizeButtonHint
            | Qt.WindowType.WindowStaysOnTopHint
        )
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self._mode = "cover"  # "bar" | "cover" | "lyrics" | "queue"
        self._drag_offset: Optional[QPoint] = None
        self._resize_edges: str = ""
        self._resize_start_pos: Optional[QPoint] = None
        self._resize_start_geo: Optional[QRect] = None
        self._cover_pm: Optional[QPixmap] = None
        self._cover_path: str = ""
        self._last_lyrics_sig = None
        self.setMouseTracking(True)
        self._timer = QTimer(self)
        self._timer.setInterval(350)
        self._timer.timeout.connect(self._tick_progress)
        self._timer.start()

        # Inner rounded dark card
        outer = QVBoxLayout(self)
        outer.setContentsMargins(0, 0, 0, 0)
        self.card = QFrame(self)
        self.card.setObjectName("AppleMiniCard")
        self.card.setStyleSheet(
            "QFrame#AppleMiniCard { background-color: #131C2E; border: 1px solid rgba(255,255,255,0.10); border-radius: 14px; }"
            "QFrame#AppleMiniCard:hover { border: 1px solid rgba(37,99,235,0.55); }"
        )
        outer.addWidget(self.card)

        self.card_lay = QVBoxLayout(self.card)
        self.card_lay.setContentsMargins(0, 0, 0, 0)
        self.card_lay.setSpacing(0)

        # ---- Expanded Top Panel: Lyrics OR Queue (Mode 3, left side of screenshot) ----
        self.expanded_panel = QFrame(self.card)
        self.expanded_panel.setStyleSheet("background: transparent; border: none;")
        el = QVBoxLayout(self.expanded_panel)
        el.setContentsMargins(18, 22, 18, 8)
        el.setSpacing(10)

        self.lyrics_scroll = QScrollArea()
        self.lyrics_scroll.setWidgetResizable(True)
        self.lyrics_scroll.setStyleSheet("QScrollArea { border: none; background: transparent; }")
        self.lyrics_inner = QWidget()
        self.lyrics_inner.setStyleSheet("background: transparent;")
        self.lyrics_lines_lay = QVBoxLayout(self.lyrics_inner)
        self.lyrics_lines_lay.setContentsMargins(0, 0, 0, 0)
        self.lyrics_lines_lay.setSpacing(14)
        self.lyrics_scroll.setWidget(self.lyrics_inner)
        el.addWidget(self.lyrics_scroll, 1)

        self.lyrics_edit_btn = QPushButton("Редактировать текст")
        self.lyrics_edit_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.lyrics_edit_btn.setStyleSheet(
            "QPushButton { background: rgba(255,255,255,0.06); color: #94a3b8; border: 1px solid rgba(255,255,255,0.08); "
            "border-radius: 6px; padding: 4px 10px; font-size: 11px; }"
            "QPushButton:hover { color: #ffffff; background: rgba(255,255,255,0.12); }"
        )
        self.lyrics_edit_btn.clicked.connect(self._edit_lyrics_offline)
        el.addWidget(self.lyrics_edit_btn, 0, Qt.AlignmentFlag.AlignRight)

        self.queue_hdr_row = QFrame()
        self.queue_hdr_row.setStyleSheet("background: transparent; border: none;")
        qhl = QHBoxLayout(self.queue_hdr_row)
        qhl.setContentsMargins(0, 0, 0, 6)
        q_title = QLabel("Очередь воспроизведения")
        q_title.setStyleSheet("color: #F3F4F6; font-size: 13px; font-weight: 600; background: transparent;")
        q_close = QPushButton("×")
        q_close.setFixedSize(24, 24)
        q_close.setCursor(Qt.CursorShape.PointingHandCursor)
        q_close.setStyleSheet(
            "QPushButton { background: transparent; color: #94A3B8; border: none; border-radius: 12px; font-size: 16px; }"
            "QPushButton:hover { background: rgba(255,255,255,0.10); color: #FFFFFF; }"
        )
        q_close.clicked.connect(lambda: self.set_mode("cover"))
        qhl.addWidget(q_title, 1)
        qhl.addWidget(q_close)
        el.addWidget(self.queue_hdr_row)

        class _MiniQueueDropList(QListWidget):
            urlsDropped = pyqtSignal(list)

            def __init__(self, parent=None):
                super().__init__(parent)
                self.setAcceptDrops(True)

            def dragEnterEvent(self, event):
                if event.mimeData().hasUrls() or event.mimeData().hasFormat(MIME_TRACKS) or event.source() is self:
                    event.acceptProposedAction()
                else:
                    super().dragEnterEvent(event)

            def dragMoveEvent(self, event):
                if event.mimeData().hasUrls() or event.mimeData().hasFormat(MIME_TRACKS) or event.source() is self:
                    event.acceptProposedAction()
                else:
                    super().dragMoveEvent(event)

            def dropEvent(self, event):
                md = event.mimeData()
                if md.hasUrls():
                    local_paths = [u.toLocalFile() for u in md.urls() if u.isLocalFile() and u.toLocalFile()]
                    if local_paths:
                        self.urlsDropped.emit(local_paths)
                    event.acceptProposedAction()
                    return
                if md.hasFormat(MIME_TRACKS):
                    try:
                        paths = json.loads(bytes(md.data(MIME_TRACKS)).decode("utf-8"))
                    except Exception:
                        paths = []
                    if paths:
                        self.urlsDropped.emit(paths)
                    event.acceptProposedAction()
                    return
                super().dropEvent(event)

        self.mini_queue_list = _MiniQueueDropList(self)
        self.mini_queue_list.urlsDropped.connect(lambda ps: self.host._on_external_urls_dropped_to_queue(ps, -1))
        self.mini_queue_list.setDragDropMode(QAbstractItemView.DragDropMode.DragDrop)
        self.mini_queue_list.setSpacing(6)
        self.mini_queue_list.setStyleSheet(
            "QListWidget { background: transparent; border: none; outline: none; }"
            "QListWidget::item { background: transparent; border: none; padding: 0; margin: 0; }"
            "QListWidget::item:selected { background: transparent; border: none; }"
            "QListWidget::item:hover { background: transparent; border: none; }"
        )
        self.mini_queue_list.itemClicked.connect(self._on_queue_item_play)
        el.addWidget(self.mini_queue_list, 1)
        self.expanded_panel.hide()
        self.card_lay.addWidget(self.expanded_panel, 1)

        # ---- Full Square Cover Area (Mode 2, top-right of screenshot) ----
        self.cover_frame = QFrame(self.card)
        self.cover_frame.setStyleSheet("background: transparent; border: none;")
        cf_lay = QVBoxLayout(self.cover_frame)
        cf_lay.setContentsMargins(0, 0, 0, 0)
        cf_lay.setSpacing(0)
        self.cover_lbl = _MiniCoverCanvas(self.cover_frame)
        self.cover_lbl.setMinimumSize(180, 140)
        cf_lay.addWidget(self.cover_lbl, 1)

        self.cover_top_bar = QFrame(self.cover_frame)
        self.cover_top_bar.setStyleSheet("background: transparent; border: none;")
        ctb = QHBoxLayout(self.cover_top_bar)
        ctb.setContentsMargins(8, 8, 10, 0)
        ctb.setSpacing(6)
        ctb.addStretch(1)
        self.collapse_btn = QPushButton("—")
        self.collapse_btn.setFixedSize(22, 22)
        self.collapse_btn.setToolTip("Свернуть в панель задач")
        self.collapse_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.collapse_btn.setStyleSheet("QPushButton { background: rgba(18,18,20,165); color: #e4e4e7; border: none; border-radius: 11px; font-size: 11px; font-weight: 700; } QPushButton:hover { background: rgba(255,255,255,0.22); }")
        self.collapse_btn.clicked.connect(self.showMinimized)
        self.top_restore_btn = QPushButton("⤢")
        self.top_restore_btn.setFixedSize(22, 22)
        self.top_restore_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.top_restore_btn.setToolTip("Вернуться в плеер")
        self.top_restore_btn.setStyleSheet("QPushButton { background: rgba(11,14,20,190); color: #e5e7eb; border: none; border-radius: 11px; font-size: 12px; } QPushButton:hover { background: rgba(59,130,246,0.75); }")
        self.top_restore_btn.clicked.connect(self._restore_main)
        self.close_btn = QPushButton("×")
        self.close_btn.setFixedSize(22, 22)
        self.close_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.close_btn.setToolTip("Закрыть плеер")
        self.close_btn.setStyleSheet("QPushButton { background: rgba(11,14,20,190); color: #e5e7eb; border: none; border-radius: 11px; font-size: 14px; } QPushButton:hover { background: rgba(239,68,68,0.85); color: #ffffff; }")
        self.close_btn.clicked.connect(self._close_mini_and_quit)
        ctb.addWidget(self.collapse_btn)
        ctb.addWidget(self.top_restore_btn)
        ctb.addWidget(self.close_btn)
        self.card_lay.addWidget(self.cover_frame, 1)

        # ---- Bottom Frosted Control Strip (shared by ALL 3 modes) ----
        self.ctrl_bar = QFrame(self.card)
        self.ctrl_bar.setStyleSheet(
            "QFrame { background: rgba(22, 22, 25, 232); border: none; border-bottom-left-radius: 13px; border-bottom-right-radius: 13px; }"
        )
        cl = QVBoxLayout(self.ctrl_bar)
        cl.setContentsMargins(10, 10, 10, 10)
        cl.setSpacing(7)

        info_row = QHBoxLayout()
        info_row.setSpacing(10)
        self.mini_thumb = QLabel()
        self.mini_thumb.setFixedSize(44, 44)
        self.mini_thumb.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.mini_thumb.setStyleSheet("background: #202024; color: #71717a; border-radius: 6px; font-size: 18px;")
        info_row.addWidget(self.mini_thumb)

        self._raw_title = "—"
        self._raw_sub = ""
        self.txt_col = QVBoxLayout()
        self.txt_col.setSpacing(2)
        self.txt_col.setAlignment(Qt.AlignmentFlag.AlignVCenter)
        self.title_lbl = QLabel("—")
        self.title_lbl.setMinimumWidth(0)
        self.title_lbl.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
        self.title_lbl.setStyleSheet("color: #ffffff; font-size: 13px; font-weight: 700; background: transparent;")
        self.sub_lbl = QLabel("")
        self.sub_lbl.setMinimumWidth(0)
        self.sub_lbl.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
        self.sub_lbl.setStyleSheet("color: #a1a1aa; font-size: 11px; background: transparent;")
        self.txt_col.addWidget(self.title_lbl)
        self.txt_col.addWidget(self.sub_lbl)
        info_row.addLayout(self.txt_col, 1)

        self.restore_btn = QPushButton("⤢")
        self.restore_btn.setFixedSize(22, 22)
        self.restore_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.restore_btn.setToolTip("Развернуть плеер")
        self.restore_btn.setStyleSheet("QPushButton { background: transparent; color: #d4d4d8; border: none; border-radius: 6px; font-size: 13px; } QPushButton:hover { color: #ffffff; background: rgba(255,255,255,0.14); }")
        self.restore_btn.clicked.connect(self._restore_main)
        info_row.addWidget(self.restore_btn)
        self.bar_close_btn = QPushButton("×")
        self.bar_close_btn.setFixedSize(22, 22)
        self.bar_close_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.bar_close_btn.setToolTip("Закрыть плеер")
        self.bar_close_btn.setStyleSheet("QPushButton { background: transparent; color: #d4d4d8; border: none; border-radius: 6px; font-size: 14px; } QPushButton:hover { color: #ffffff; background: rgba(239,68,68,0.75); }")
        self.bar_close_btn.clicked.connect(self._close_mini_and_quit)
        info_row.addWidget(self.bar_close_btn)
        cl.addLayout(info_row)
        self.lyrics_scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.mini_queue_list.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)

        # Hidden rating button hook kept synced with host
        self.rating_btn = RatingButton(0, "", 32, 22)
        self.rating_btn.ratingChanged.connect(host._on_current_rating_changed)
        self.rating_btn.hide()

        # Thin progress row: elapsed  ━━━━─────  -remaining
        prog_row = QHBoxLayout()
        prog_row.setSpacing(8)
        self.elapsed_lbl = QLabel("0:00")
        self.elapsed_lbl.setStyleSheet("color: #a1a1aa; font-family: Consolas, monospace; font-size: 10px; background: transparent;")
        self.prog_slider = _AppleMiniProgressBar()
        self.prog_slider.seekRequested.connect(self._on_seek)
        self.remain_lbl = QLabel("-0:00")
        self.remain_lbl.setStyleSheet("color: #a1a1aa; font-family: Consolas, monospace; font-size: 10px; background: transparent;")
        prog_row.addWidget(self.elapsed_lbl)
        prog_row.addWidget(self.prog_slider, 1)
        prog_row.addWidget(self.remain_lbl)
        cl.addLayout(prog_row)

        # Железная центровка нижнего ряда мини-плеера (Play/Pause строго под серединой обложки) через QGridLayout (1 : 0 : 1)
        btn_wrap = QWidget(self.ctrl_bar)
        btn_wrap.setStyleSheet("background: transparent; border: none;")
        btn_wrap.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
        btn_grid = QGridLayout(btn_wrap)
        btn_grid.setContentsMargins(0, 0, 0, 0)
        btn_grid.setHorizontalSpacing(6)
        btn_grid.setColumnStretch(0, 1)
        btn_grid.setColumnStretch(1, 0)
        btn_grid.setColumnStretch(2, 1)
        btn_grid.setColumnMinimumWidth(0, 128)
        btn_grid.setColumnMinimumWidth(2, 128)

        left_mini_btns = QHBoxLayout()
        left_mini_btns.setContentsMargins(0, 0, 0, 0)
        left_mini_btns.setSpacing(6)
        left_mini_btns.addStretch(1)
        right_mini_btns = QHBoxLayout()
        right_mini_btns.setContentsMargins(0, 0, 0, 0)
        right_mini_btns.setSpacing(6)
        self.vol_btn = _AppleMiniIconBtn("volume", 26)
        self.vol_btn.setToolTip("Громкость (крутите колёсико мыши или нажмите)")
        self.vol_btn.installEventFilter(self)
        self.vol_btn.clicked.connect(self._open_volume_popup)
        self.more_btn = _AppleMiniIconBtn("more", 24)
        self.more_btn.clicked.connect(self._open_more_menu)
        self.more_btn.hide()
        self.rep_off_btn = TransportIconButton("repeat_off", 26)
        self.rep_off_btn.setToolTip("Выключить повтор")
        self.rep_off_btn.clicked.connect(self._on_mini_repeat_off)
        self.rep_btn = TransportIconButton("repeat", 26)
        self.rep_btn.setToolTip("Повтор трека (на 10-е нажатие ввод числа)")
        self.rep_btn.clicked.connect(self._on_mini_bump_repeat)
        self.prev_btn = _AppleMiniIconBtn("prev", 26)
        self.prev_btn.clicked.connect(host._prev_track)
        self.play_btn = TransportIconButton("play", 36)
        self.play_btn.clicked.connect(host._toggle_play)
        self.next_btn = _AppleMiniIconBtn("next", 26)
        self.next_btn.clicked.connect(lambda: host._next_track(False))
        self.shuf_btn = _AppleMiniIconBtn("shuffle" if host.shuffle_enabled else "sequential", 26)
        self.shuf_btn.setToolTip("Случайный порядок (Shuffle) — нажмите для режима по порядку вниз (↓)")
        self.shuf_btn.clicked.connect(self._on_mini_toggle_shuffle)
        self.order_btn = self.shuf_btn
        self.lyr_btn = _AppleMiniIconBtn("lyrics", 26)
        self.lyr_btn.setToolTip("Синхронизированный текст песни (Lyrics)")
        self.lyr_btn.clicked.connect(lambda: self.set_mode("cover" if self._mode == "lyrics" else "lyrics"))
        self.lyr_btn.setVisible(bool(getattr(host, "auto_lyrics_enabled", False)))
        self.que_btn = _AppleMiniIconBtn("queue", 26)
        self.que_btn.clicked.connect(lambda: self.set_mode("cover" if self._mode == "queue" else "queue"))

        for w_btn in (self.vol_btn, self.rep_off_btn, self.rep_btn, self.prev_btn):
            left_mini_btns.addWidget(w_btn, 0, Qt.AlignmentFlag.AlignCenter)
        btn_grid.addLayout(left_mini_btns, 0, 0, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        btn_grid.addWidget(self.play_btn, 0, 1, Qt.AlignmentFlag.AlignCenter)
        for w_btn in (self.next_btn, self.shuf_btn, self.que_btn, self.lyr_btn):
            right_mini_btns.addWidget(w_btn, 0, Qt.AlignmentFlag.AlignCenter)
        right_mini_btns.addStretch(1)
        btn_grid.addLayout(right_mini_btns, 0, 2, Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
        cl.addWidget(btn_wrap)

        self.card_lay.addWidget(self.ctrl_bar, 0)
        self.lyrics_overlay_mini = LyricsOverlayWidget(
            host,
            compact=True,
            on_close=lambda: self.set_mode("cover"),
            parent=self.card,
        )
        self.lyrics_overlay_mini.hide()
        self.card_lay.addWidget(self.lyrics_overlay_mini, 1)
        self.set_mode("cover")

    def _on_mini_set_sequential(self) -> None:
        self.host._set_sequential_mode()
        self.sync_from_host()

    def _on_mini_toggle_shuffle(self) -> None:
        self.host._toggle_shuffle()
        self.sync_from_host()

    def _on_mini_repeat_off(self) -> None:
        self.host._disable_repeat()
        self.sync_from_host()

    def _on_mini_bump_repeat(self) -> None:
        self.host._bump_repeat()
        self.sync_from_host()

    def showEvent(self, event) -> None:
        super().showEvent(event)
        self.sync_from_host()

    def set_mode(self, mode: str) -> None:
        self._mode = mode
        self.lyr_btn.set_active(mode == "lyrics")
        self.que_btn.set_active(mode == "queue")
        if hasattr(self, "bar_close_btn"):
            self.bar_close_btn.setVisible(mode != "cover")
        if hasattr(self, "restore_btn"):
            self.restore_btn.setVisible(mode != "cover")
        if mode == "bar":
            # Промежуточный пустой квадрат убран — сворачиваем напрямую в панель задач
            self.showMinimized()
            return
        elif mode == "lyrics":
            self.cover_frame.hide()
            self.expanded_panel.hide()
            self.ctrl_bar.hide()
            if hasattr(self, "lyrics_overlay_mini"):
                self.lyrics_overlay_mini.show()
                self.lyrics_overlay_mini.sync_from_host()
            self.setMinimumSize(720, 440)
            self.setMaximumSize(16777215, 16777215)
            self.resize(860, 520)
            if self.host.auto_lyrics_enabled:
                self.host._ensure_lyrics_loaded_for_current(force_online=False)
        elif mode == "queue":
            if hasattr(self, "lyrics_overlay_mini"):
                self.lyrics_overlay_mini.hide()
            self.ctrl_bar.show()
            self.cover_frame.hide()
            self.expanded_panel.show()
            self.queue_hdr_row.show()
            self.lyrics_scroll.hide()
            self.lyrics_edit_btn.hide()
            self.mini_queue_list.show()
            self.mini_thumb.show()
            self.title_lbl.setAlignment(Qt.AlignmentFlag.AlignLeft)
            self.sub_lbl.setAlignment(Qt.AlignmentFlag.AlignLeft)
            self.restore_btn.hide()
            self.bar_close_btn.hide()
            self.ctrl_bar.setStyleSheet("QFrame { background: #131C2E; border: none; border-bottom-left-radius: 13px; border-bottom-right-radius: 13px; }")
            self.setMinimumSize(324, 360)
            self.setMaximumSize(16777215, 16777215)
            self.resize(336, 500)
            self._rebuild_queue()
        else:  # "cover"
            if hasattr(self, "lyrics_overlay_mini"):
                self.lyrics_overlay_mini.hide()
            self.ctrl_bar.show()
            self.expanded_panel.hide()
            self.cover_frame.show()
            self.mini_thumb.hide()
            self.title_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
            self.sub_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
            self.restore_btn.hide()
            self.ctrl_bar.setStyleSheet(
                "QFrame { background: qlineargradient(x1:0, y1:0, x2:0, y2:1, stop:0 rgba(19,28,46,210), stop:1 rgba(11,17,30,250)); "
                "border: none; border-bottom-left-radius: 13px; border-bottom-right-radius: 13px; }"
            )
            self.setMinimumSize(324, 380)
            self.setMaximumSize(16777215, 16777215)
            self.resize(336, 444)
            self.cover_top_bar.setGeometry(0, 0, self.width(), 34)
            self.cover_top_bar.raise_()
        self._update_cover_pixmap()

    def _show_volume_pill(self, vol: int) -> None:
        # Всплывающая плашка «Громкость XX%» поверх обложки отключена
        return

    def _step_host_volume(self, delta: int) -> None:
        nv = max(0, min(100, self.host.vol_slider.value() + delta))
        self.host.vol_slider.setValue(nv)
        if getattr(self, "_active_vol_slider", None) is not None:
            try:
                self._active_vol_slider.blockSignals(True)
                self._active_vol_slider.setValue(nv)
                self._active_vol_slider.blockSignals(False)
            except RuntimeError:
                pass
        if getattr(self, "_active_vol_pct_lbl", None) is not None:
            try:
                self._active_vol_pct_lbl.setText(f"{nv}%")
            except RuntimeError:
                pass

    def eventFilter(self, obj, event) -> bool:
        if event.type() == QEvent.Type.Wheel and obj in (
            getattr(self, "vol_btn", None),
            getattr(self, "_active_vol_dlg", None),
            getattr(self, "_active_vol_card", None),
            getattr(self, "_active_vol_slider", None),
            getattr(self, "_active_vol_pct_lbl", None),
        ):
            delta = 5 if event.angleDelta().y() > 0 else -5
            self._step_host_volume(delta)
            event.accept()
            return True
        return super().eventFilter(obj, event)

    def _update_elided_texts(self) -> None:
        if self._mode == "cover":
            avail = max(140, self.width() - 36)
        else:
            avail = max(110, self.width() - 144)
        raw_t = getattr(self, "_raw_title", "—")
        raw_s = getattr(self, "_raw_sub", "")
        self.title_lbl.setToolTip(raw_t)
        self.sub_lbl.setToolTip(raw_s)
        self.title_lbl.setText(QFontMetrics(self.title_lbl.font()).elidedText(raw_t, Qt.TextElideMode.ElideRight, avail))
        self.sub_lbl.setText(QFontMetrics(self.sub_lbl.font()).elidedText(raw_s, Qt.TextElideMode.ElideRight, avail))

    def _open_volume_popup(self) -> None:
        owner = self

        class _VolWheelPopup(QDialog):
            def wheelEvent(self, event) -> None:
                delta = 5 if event.angleDelta().y() > 0 else -5
                owner._step_host_volume(delta)
                event.accept()

        class _VolWheelCard(QFrame):
            def wheelEvent(self, event) -> None:
                delta = 5 if event.angleDelta().y() > 0 else -5
                owner._step_host_volume(delta)
                event.accept()

        class _VolWheelSlider(QSlider):
            def wheelEvent(self, event) -> None:
                delta = 5 if event.angleDelta().y() > 0 else -5
                owner._step_host_volume(delta)
                event.accept()

        class _VolWheelLabel(QLabel):
            def wheelEvent(self, event) -> None:
                delta = 5 if event.angleDelta().y() > 0 else -5
                owner._step_host_volume(delta)
                event.accept()

        dlg = _VolWheelPopup(self, Qt.WindowType.Popup | Qt.WindowType.FramelessWindowHint | Qt.WindowType.NoDropShadowWindowHint)
        dlg.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        dlg.setMouseTracking(True)
        outer = QVBoxLayout(dlg)
        outer.setContentsMargins(0, 0, 0, 0)
        card = _VolWheelCard(dlg)
        card.setAttribute(Qt.WidgetAttribute.WA_StyledBackground, True)
        card.setMouseTracking(True)
        card.setStyleSheet(
            "QFrame { background-color: #162235; border: 1px solid #26364d; border-radius: 12px; }"
            "QLabel { color: #f8fafc; font-size: 11px; font-weight: 700; border: none; background: transparent; }"
        )
        outer.addWidget(card)
        lay = QHBoxLayout(card)
        lay.setContentsMargins(14, 12, 14, 12)
        lay.setSpacing(10)
        sl = _VolWheelSlider(Qt.Orientation.Horizontal)
        sl.setRange(0, 100)
        cur_v = self.host.vol_slider.value()
        sl.setValue(cur_v)
        sl.setFixedWidth(124)
        pct_lbl = _VolWheelLabel(f"{cur_v}%")
        pct_lbl.setFixedWidth(34)
        pct_lbl.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        def _on_val(val: int) -> None:
            self.host.vol_slider.setValue(val)
            pct_lbl.setText(f"{val}%")
        sl.valueChanged.connect(_on_val)
        dlg.installEventFilter(self)
        card.installEventFilter(self)
        sl.installEventFilter(self)
        pct_lbl.installEventFilter(self)
        self._active_vol_dlg = dlg
        self._active_vol_card = card
        self._active_vol_slider = sl
        self._active_vol_pct_lbl = pct_lbl
        lay.addWidget(sl)
        lay.addWidget(pct_lbl)
        dlg.adjustSize()
        dlg.move(self.vol_btn.mapToGlobal(QPoint(max(-20, (self.vol_btn.width() - dlg.width()) // 2), -dlg.height() - 8)))
        dlg.exec()
        self._active_vol_dlg = None
        self._active_vol_card = None
        self._active_vol_slider = None
        self._active_vol_pct_lbl = None

    def _open_more_menu(self, global_pos: Optional[QPoint] = None) -> None:
        h = self.host
        menu = make_dark_menu(self)
        act_open = QAction("Развернуть плеер", menu)
        menu.addAction(act_open)
        rate_sub = menu.addMenu("Оценка трека (1–10)")
        rate_sub.setWindowFlags(
            rate_sub.windowFlags() | Qt.WindowType.FramelessWindowHint | Qt.WindowType.NoDropShadowWindowHint
        )
        rate_sub.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        rate_sub.setStyleSheet(menu.styleSheet())
        rate_acts = {}
        for n in range(1, 11):
            a = QAction(f"★ {n}", rate_sub)
            rate_sub.addAction(a)
            rate_acts[a] = n
        act_pl = QAction("Добавить в Playlist", menu)
        act_lyr = QAction("Редактировать текст трека...", menu)
        act_artist = QAction("Перейти к исполнителю", menu)
        menu.addAction(act_pl)
        menu.addAction(act_artist)
        menu.addAction(act_lyr)
        pos = global_pos if global_pos is not None else self.mapToGlobal(QPoint(self.width() // 2 - 90, self.height() + 4))
        chosen = menu.exec(pos)
        if chosen is act_open:
            self._restore_main()
        elif chosen in rate_acts and h.current_playing_path:
            h._on_current_rating_changed(rate_acts[chosen])
        elif chosen is act_pl and h.current_playing_path:
            h._add_tracks_to_queue([h.current_playing_path], -1)
        elif chosen is act_artist and h.current_playing_path:
            meta = next((t for t in h.tracks if t.path == h.current_playing_path), None)
            if meta:
                self._restore_main()
                h._open_artist_page(meta.album_artist or meta.artist)
        elif chosen is act_lyr:
            self._edit_lyrics_offline()

    def contextMenuEvent(self, event) -> None:
        self._open_more_menu(event.globalPos())
        event.accept()

    def _edit_lyrics_offline(self) -> None:
        h = self.host
        if not h.current_playing_path:
            return
        cur = h.lyrics_map.get(h.current_playing_path, "")
        txt, ok = dark_get_multiline(self, "Текст трека (офлайн)", "Текст:", cur)
        if ok:
            h.lyrics_map[h.current_playing_path] = txt
            h._save_state()
            self._rebuild_lyrics(force=True)

    def _rebuild_lyrics(self, force: bool = False) -> None:
        p = self.host.current_playing_path
        raw = (self.host.lyrics_map.get(p, "") if p else "").strip()
        lines = [ln for ln in raw.splitlines() if ln.strip()]
        dur = max(1, self.host.player.duration())
        pos = max(0, self.host.player.position())
        active_idx = min(len(lines) - 1, int((pos / dur) * len(lines))) if lines else -1
        sig = (p, raw, active_idx)
        if not force and getattr(self, "_last_lyrics_sig", None) == sig:
            return
        self._last_lyrics_sig = sig
        while self.lyrics_lines_lay.count():
            it = self.lyrics_lines_lay.takeAt(0)
            if it.widget():
                it.widget().deleteLater()
        if not raw:
            lbl = QLabel("Текст пока не добавлен.\nНажмите «Редактировать текст» ниже,\nчтобы сохранить его офлайн.")
            lbl.setStyleSheet("color: #71717a; font-size: 14px; font-weight: 500; background: transparent;")
            self.lyrics_lines_lay.addWidget(lbl)
            self.lyrics_lines_lay.addStretch(1)
            return
        for idx, line in enumerate(lines):
            lbl = QLabel(line)
            lbl.setWordWrap(True)
            if idx == active_idx:
                lbl.setStyleSheet("color: #FFFFFF; font-size: 20px; font-weight: 700; background: transparent;")
            elif idx < active_idx:
                lbl.setStyleSheet("color: rgba(255,255,255,0.42); font-size: 17px; font-weight: 600; background: transparent;")
            else:
                alpha = max(0.18, 0.48 - (idx - active_idx) * 0.08)
                lbl.setStyleSheet(f"color: rgba(255,255,255,{alpha:.2f}); font-size: 17px; font-weight: 600; background: transparent;")
            self.lyrics_lines_lay.addWidget(lbl)
        self.lyrics_lines_lay.addStretch(1)

    def _on_seek(self, val: int) -> None:
        dur = self.host.player.duration()
        if dur > 0:
            pos = int(dur * val / 1000)
            self.prog_slider.setValue(val)
            self.elapsed_lbl.setText(f"{pos // 60000}:{(pos // 1000) % 60:02d}")
            self.remain_lbl.setText(f"{dur // 60000}:{(dur // 1000) % 60:02d}")
            self.host._seek_lock_until = time.perf_counter() + 0.14
            self.host.player.setPosition(pos)

    def _tick_progress(self) -> None:
        if not self.isVisible() or time.perf_counter() < getattr(self.host, "_seek_lock_until", 0.0):
            return
        pos = max(0, self.host.player.position())
        dur = max(0, self.host.player.duration())
        if dur > 0:
            self.prog_slider.setValue(int(min(1000, pos * 1000 / dur)))
            self.elapsed_lbl.setText(f"{pos // 60000}:{(pos // 1000) % 60:02d}")
            self.remain_lbl.setText(f"{dur // 60000}:{(dur // 1000) % 60:02d}")
        if self._mode == "lyrics":
            if hasattr(self, "lyrics_overlay_mini"):
                self.lyrics_overlay_mini.update_progress(pos, dur)
            else:
                self._rebuild_lyrics()

    def _rebuild_queue(self) -> None:
        self.mini_queue_list.clear()
        self.mini_queue_list.setSpacing(2)
        vw = max(220, self.mini_queue_list.viewport().width() - 6)
        for t in self.host.queue:
            is_cur = (self.host.play_source == "queue" and self.host.current_playing_path == t.path)
            it = QListWidgetItem()
            it.setData(Qt.ItemDataRole.UserRole, t.path)
            it.setSizeHint(QSize(vw, 52))
            card = QFrame()
            bg = "#1E2D47" if is_cur else "transparent"
            card.setStyleSheet(
                f"QFrame {{ background-color: {bg}; border: none; border-radius: 8px; }}"
                "QFrame:hover { background-color: rgba(255,255,255,0.06); }"
            )
            cl = QHBoxLayout(card)
            cl.setContentsMargins(8, 6, 8, 6)
            cl.setSpacing(5)
            meta_col = QVBoxLayout()
            meta_col.setSpacing(1)
            tl = QLabel(t.title)
            tl.setMinimumWidth(0)
            tl.setStyleSheet(f"color: {'#FFFFFF' if is_cur else '#F1F5F9'}; font-size: 12.5px; font-weight: 600; background: transparent; border: none;")
            al = QLabel(t.artist)
            al.setMinimumWidth(0)
            al.setStyleSheet("color: #94A3B8; font-size: 11px; background: transparent; border: none;")
            meta_col.addWidget(tl)
            meta_col.addWidget(al)
            cl.addLayout(meta_col, 1)
            rat = self.host.track_ratings.get(t.path, 0)
            star_lbl = QLabel(f"★{rat}" if rat > 0 else "☆")
            star_lbl.setStyleSheet(
                f"color: {'#FBBF24' if rat > 0 else '#64748B'}; font-size: 11px; font-weight: 600; background: transparent; border: none;"
            )
            cl.addWidget(star_lbl, 0)
            if is_cur:
                pl_dot = QLabel("▶")
                pl_dot.setStyleSheet("color: #60A5FA; font-size: 9.5px; background: transparent; border: none;")
                cl.addWidget(pl_dot, 0)
            dur_lbl = QLabel(format_time_sec(t.duration_sec))
            dur_lbl.setFixedWidth(34)
            dur_lbl.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
            dur_lbl.setStyleSheet("color: #94A3B8; font-family: Consolas, monospace; font-size: 10.5px; background: transparent; border: none;")
            cl.addWidget(dur_lbl, 0)
            self.mini_queue_list.addItem(it)
            self.mini_queue_list.setItemWidget(it, card)

    def _on_queue_item_play(self, item: QListWidgetItem) -> None:
        path = item.data(Qt.ItemDataRole.UserRole)
        if not path:
            return
        for t in self.host.queue:
            if t.path == path:
                self.host._play_track(t, "queue")
                break

    def resizeEvent(self, event) -> None:
        super().resizeEvent(event)
        if self._mode == "cover":
            self.cover_top_bar.setGeometry(0, 0, self.width(), 34)
            self.cover_top_bar.raise_()
        self._update_elided_texts()
        self._update_cover_pixmap()

    def _hit_edges(self, pos: QPoint) -> str:
        m = 12
        edges = ""
        if pos.y() <= m: edges += "t"
        elif pos.y() >= self.height() - m: edges += "b"
        if pos.x() <= m: edges += "l"
        elif pos.x() >= self.width() - m: edges += "r"
        return edges

    def _cursor_for_edges(self, edges: str):
        if edges in ("tl", "br"): return Qt.CursorShape.SizeFDiagCursor
        if edges in ("tr", "bl"): return Qt.CursorShape.SizeBDiagCursor
        if edges in ("l", "r"): return Qt.CursorShape.SizeHorCursor
        if edges in ("t", "b"): return Qt.CursorShape.SizeVerCursor
        return Qt.CursorShape.ArrowCursor

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            edges = self._hit_edges(event.position().toPoint())
            if edges:
                self._resize_edges = edges
                self._resize_start_pos = event.globalPosition().toPoint()
                self._resize_start_geo = self.geometry()
                self._drag_offset = None
            else:
                self._resize_edges = ""
                self._drag_offset = event.globalPosition().toPoint() - self.frameGeometry().topLeft()
            event.accept()

    def mouseMoveEvent(self, event) -> None:
        gpos = event.globalPosition().toPoint()
        if self._resize_edges and self._resize_start_pos is not None and self._resize_start_geo is not None and (event.buttons() & Qt.MouseButton.LeftButton):
            dx = gpos.x() - self._resize_start_pos.x()
            dy = gpos.y() - self._resize_start_pos.y()
            g = QRect(self._resize_start_geo)
            min_w, min_h = self.minimumWidth(), self.minimumHeight()
            if "r" in self._resize_edges: g.setRight(max(g.left() + min_w - 1, g.right() + dx))
            if "b" in self._resize_edges: g.setBottom(max(g.top() + min_h - 1, g.bottom() + dy))
            if "l" in self._resize_edges: g.setLeft(min(g.right() - min_w + 1, g.left() + dx))
            if "t" in self._resize_edges: g.setTop(min(g.bottom() - min_h + 1, g.top() + dy))
            self.setGeometry(g)
            event.accept()
            return
        if self._drag_offset is not None and event.buttons() & Qt.MouseButton.LeftButton:
            self.move(gpos - self._drag_offset)
            event.accept()
            return
        self.setCursor(self._cursor_for_edges(self._hit_edges(event.position().toPoint())))

    def mouseReleaseEvent(self, event) -> None:
        self._drag_offset = None
        self._resize_edges = ""
        self._resize_start_pos = None
        self._resize_start_geo = None

    def mouseDoubleClickEvent(self, event) -> None:
        # Двойной клик сбрасывает мини-плеер к полному стандартному размеру (НЕ закрывает его)
        if self._mode == "cover":
            self.resize(336, 444)
        else:
            self.resize(336, 520)
        event.accept()

    def _restore_main(self) -> None:
        self.hide()
        if hasattr(self.host, "_hide_mini_players"):
            self.host._hide_mini_players()
        self.host.showNormal()
        self.host.raise_()
        self.host.activateWindow()

    def _close_mini_and_quit(self) -> None:
        self.hide()
        try:
            self.host.player.stop()
            self.host._save_state()
        except Exception:
            pass
        QApplication.quit()

    def _update_cover_pixmap(self) -> None:
        if self._cover_pm and not self._cover_pm.isNull():
            self.cover_lbl.set_pixmap(self._cover_pm)
            tsz = 48 if self._mode in ("queue", "lyrics") else 44
            self.mini_thumb.setFixedSize(tsz, tsz)
            self.mini_thumb.setPixmap(make_square_rounded_pixmap(self._cover_pm, tsz, 6.0))
            self.mini_thumb.setText("")
        else:
            self.cover_lbl.set_pixmap(None)
            self.mini_thumb.setPixmap(make_cover_pixmap(None, 44))
            self.mini_thumb.setText("")

    def sync_from_host(self) -> None:
        h = self.host
        meta = next((t for t in h.tracks if t.path == h.current_playing_path), None)
        self._raw_title = meta.title if meta else (getattr(h, "_raw_now_title", h.now_title.text()) or "—")
        if meta:
            sub = f"{meta.artist} — {meta.album}" if meta.album else meta.artist
        else:
            sub = getattr(h, "_raw_now_artist", h.now_artist.text()) or ""
        self._raw_sub = sub
        self._update_elided_texts()
        p = h.current_playing_path
        if p != getattr(self, "_cover_path", ""):
            self._cover_path = p
            if p and meta:
                _ak_p = make_album_key(meta.album_artist or meta.artist, meta.album)
                _peers_p = [t.path for t in h.tracks if make_album_key(t.album_artist or t.artist, t.album) == _ak_p]
                hd_pm = extract_cover_pixmap(p, 800, album_peers=_peers_p)
            elif p:
                hd_pm = extract_cover_pixmap(p, 800)
            else:
                hd_pm = None
            self._cover_pm = hd_pm if (hd_pm and not hd_pm.isNull()) else None
        self._update_cover_pixmap()
        playing = h.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
        self.play_btn.set_kind("pause" if playing else "play")
        in_queue = h.play_source == "queue"
        if hasattr(self, "shuf_btn"):
            self.shuf_btn.set_kind("shuffle" if h.shuffle_enabled else "sequential")
            self.shuf_btn.set_active(True)
            self.shuf_btn.set_dimmed(False)
            self.shuf_btn.setToolTip(
                "Случайный порядок (Shuffle) — нажмите для режима по порядку вниз (↓)"
                if h.shuffle_enabled
                else "По порядку вниз (↓) — нажмите для включения Shuffle"
            )
        rep_badge = "∞" if h.repeat_target == -1 else (str(h.repeat_target) if h.repeat_target > 0 else "")
        rep_on = h.repeat_target != 0
        self.rep_btn.set_active(rep_on)
        self.rep_btn.set_dimmed(not rep_on)
        self.rep_btn.set_badge(rep_badge if not in_queue or rep_on else "")
        if hasattr(self, "rep_off_btn"):
            self.rep_off_btn.set_active(not rep_on)
            self.rep_off_btn.set_dimmed(rep_on)
        cur_score = h.track_ratings.get(h.current_playing_path, 0) if h.current_playing_path else 0
        self.rating_btn.set_score(cur_score)
        if self._mode == "queue":
            self._rebuild_queue()
        elif self._mode == "lyrics":
            if hasattr(self, "lyrics_overlay_mini"):
                self.lyrics_overlay_mini.sync_from_host()
            else:
                self._rebuild_lyrics()




class StatsDotMatrixWidget(QWidget):
    """Интерактивная матрица активности за 4 недели: наведение и клик по дню."""
    dayClicked = pyqtSignal(str)

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setMinimumHeight(144)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self._weeks: List[List[float]] = [[0.0] * 7 for _ in range(4)]
        self._selected_iso: str = ""
        self._hover_iso: str = ""

    def _cell_date(self, wk_i: int, d_idx: int):
        today = datetime.now().date()
        mon_this = today - timedelta(days=today.weekday())
        return mon_this - timedelta(days=(3 - wk_i) * 7) + timedelta(days=d_idx)

    def set_data(self, weeks: List[List[float]]) -> None:
        self._weeks = weeks
        self.update()

    def _hit_cell(self, pos: QPoint):
        w, h = self.width(), self.height()
        left_pad, top_pad = 36, 22
        cell_w = max(22, (w - left_pad - 16) / 7.0)
        cell_h = max(22, (h - top_pad - 10) / 4.0)
        if pos.x() < left_pad or pos.y() < top_pad:
            return None
        d_idx = int((pos.x() - left_pad) // cell_w)
        wk_i = int((pos.y() - top_pad) // cell_h)
        if 0 <= wk_i < 4 and 0 <= d_idx < 7:
            return wk_i, d_idx
        return None

    def mouseMoveEvent(self, event) -> None:
        hit = self._hit_cell(event.position().toPoint())
        if hit:
            wk_i, d_idx = hit
            dt = self._cell_date(wk_i, d_idx)
            iso = dt.isoformat()
            mins = int(round(self._weeks[wk_i][d_idx] / 60.0))
            self.setToolTip(f"{dt.strftime('%d.%m.%Y')} · {mins} мин (нажмите для деталей)")
            if iso != self._hover_iso:
                self._hover_iso = iso
                self.update()
        elif self._hover_iso:
            self._hover_iso = ""
            self.update()

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            hit = self._hit_cell(event.position().toPoint())
            if hit:
                iso = self._cell_date(hit[0], hit[1]).isoformat()
                self._selected_iso = "" if self._selected_iso == iso else iso
                self.dayClicked.emit(self._selected_iso)
                self.update()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        p.fillRect(self.rect(), QColor("#131C2E"))
        days = ["ПН", "ВТ", "СР", "ЧТ", "ПТ", "СБ", "ВС"]
        max_v = max((v for wk in self._weeks for v in wk), default=0.0) or 1.0
        left_pad, top_pad = 36, 22
        cell_w = max(22, (w - left_pad - 16) / 7.0)
        cell_h = max(22, (h - top_pad - 10) / 4.0)

        p.setFont(QFont("Segoe UI", 9))
        p.setPen(QColor("#6B7280"))
        for d_idx, lbl in enumerate(days):
            cx = left_pad + d_idx * cell_w + cell_w * 0.5
            p.drawText(QRectF(cx - 16, 4, 32, 14), Qt.AlignmentFlag.AlignCenter, lbl)

        for wk_i, wk in enumerate(self._weeks):
            cy = top_pad + wk_i * cell_h + cell_h * 0.5
            p.setPen(QColor("#4B5563"))
            p.drawText(QRectF(4, cy - 8, 28, 16), Qt.AlignmentFlag.AlignCenter, f"Н-{4 - wk_i}")
            for d_idx, val in enumerate(wk):
                cx = left_pad + d_idx * cell_w + cell_w * 0.5
                iso = self._cell_date(wk_i, d_idx).isoformat()
                if iso == self._selected_iso or iso == self._hover_iso:
                    p.setPen(QPen(QColor("#3B82F6") if iso == self._selected_iso else QColor(255, 255, 255, 70), 1.5))
                    p.setBrush(QColor(59, 130, 246, 36) if iso == self._selected_iso else QColor(255, 255, 255, 16))
                    p.drawRoundedRect(QRectF(cx - 15, cy - 13, 30, 26), 8, 8)
                p.setPen(Qt.PenStyle.NoPen)
                if val <= 0:
                    p.setBrush(QColor(255, 255, 255, 24))
                    p.drawEllipse(QPointF(cx, cy), 3.0, 3.0)
                else:
                    ratio = min(1.0, val / max_v)
                    r = 4.5 + ratio * 7.5
                    p.setBrush(QColor(59, 130, 246, int(125 + ratio * 130)))
                    p.drawEllipse(QPointF(cx, cy), r, r)
        p.end()


class StatsGenresDonutWidget(QWidget):
    """Roon-style SVG-like Donut chart for top genres."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setMinimumHeight(180)
        self._items: List[Tuple[str, float]] = []

    def set_data(self, items: List[Tuple[str, float]]) -> None:
        self._items = items[:6]
        self.update()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.fillRect(self.rect(), QColor("#131C2E"))
        colors = ["#2979FF", "#34D399", "#F59E0B", "#A78BFA", "#F43F5E", "#38BDF8"]
        total = sum(v for _, v in self._items)
        sz = min(132, self.height() - 28)
        cx = 16 + sz * 0.5
        cy = self.height() * 0.5
        rect = QRectF(cx - sz * 0.5, cy - sz * 0.5, sz, sz)

        if total <= 0:
            p.setPen(QPen(QColor(255, 255, 255, 24), 16))
            p.drawEllipse(rect)
            p.setPen(QColor("#64748b"))
            p.setFont(QFont("Segoe UI", 9))
            p.drawText(rect, Qt.AlignmentFlag.AlignCenter, "Нет данных")
            p.end()
            return

        start_angle = 90 * 16
        for i, (_, val) in enumerate(self._items):
            span = int(round(-(val / total) * 360 * 16))
            p.setPen(QPen(QColor(colors[i % len(colors)]), 18, Qt.PenStyle.SolidLine, Qt.PenCapStyle.FlatCap))
            p.drawArc(rect, start_angle, span)
            start_angle += span

        p.setPen(QColor("#e2e8f0"))
        p.setFont(QFont("Segoe UI", 10, QFont.Weight.Bold))
        p.drawText(rect, Qt.AlignmentFlag.AlignCenter, f"{len(self._items)}\nжанр.")

        lx = int(cx + sz * 0.5 + 24)
        ly = 24
        p.setFont(QFont("Segoe UI", 9))
        for i, (label, val) in enumerate(self._items):
            pct = int(round((val / total) * 100))
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(colors[i % len(colors)]))
            p.drawEllipse(QPointF(lx + 4, ly + 7), 4, 4)
            p.setPen(QColor("#cbd5e1"))
            p.drawText(QRectF(lx + 14, ly - 1, max(80, self.width() - lx - 22), 18), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, f"{label} ({pct}%)")
            ly += 22
        p.end()


class StatsListeningClockWidget(QWidget):
    """Last.fm Pro style 24-hour radial Listening Clock."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setMinimumSize(210, 210)
        self._hours: List[int] = [0] * 24

    def set_data(self, hours: List[int]) -> None:
        self._hours = hours if len(hours) == 24 else [0] * 24
        self.update()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.fillRect(self.rect(), QColor("#131C2E"))
        w, h = self.width(), self.height()
        cx, cy = w * 0.5, h * 0.5
        max_r = min(w, h) * 0.44
        inner_r = max_r * 0.36
        max_v = max(self._hours) or 1

        for hr in range(24):
            a_deg = 90 - hr * 15
            span_deg = -14.2
            outer = QRectF(cx - max_r, cy - max_r, max_r * 2, max_r * 2)
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor("#1c2029"))
            path_bg = QPainterPath()
            path_bg.moveTo(cx, cy)
            path_bg.arcTo(outer, a_deg, span_deg)
            path_bg.closeSubpath()
            p.drawPath(path_bg)

            val = self._hours[hr]
            if val > 0:
                val_r = inner_r + (val / max_v) * (max_r - inner_r)
                vr = QRectF(cx - val_r, cy - val_r, val_r * 2, val_r * 2)
                path_v = QPainterPath()
                path_v.moveTo(cx, cy)
                path_v.arcTo(vr, a_deg, span_deg)
                path_v.closeSubpath()
                p.setBrush(QColor("#2979FF" if val == max_v else "#1E88E5"))
                p.drawPath(path_v)

        p.setBrush(QColor("#0E1015"))
        p.setPen(QPen(QColor(255, 255, 255, 20), 1))
        p.drawEllipse(QPointF(cx, cy), inner_r, inner_r)

        p.setPen(QColor("#94a3b8"))
        p.setFont(QFont("Consolas", 8))
        p.drawText(QRectF(cx - 12, cy - inner_r + 4, 24, 14), Qt.AlignmentFlag.AlignCenter, "00")
        p.drawText(QRectF(cx + inner_r - 22, cy - 7, 18, 14), Qt.AlignmentFlag.AlignCenter, "06")
        p.drawText(QRectF(cx - 12, cy + inner_r - 18, 24, 14), Qt.AlignmentFlag.AlignCenter, "12")
        p.drawText(QRectF(cx - inner_r + 4, cy - 7, 18, 14), Qt.AlignmentFlag.AlignCenter, "18")
        p.end()


class _DecadeTooltipPopup(QFrame):
    """Стильная карточка-попап со списком треков десятилетия и мини-обложками 28×28."""

    def __init__(self, parent=None):
        super().__init__(parent, Qt.WindowType.ToolTip | Qt.WindowType.FramelessWindowHint | Qt.WindowType.NoDropShadowWindowHint)
        self.setAttribute(Qt.WidgetAttribute.WA_ShowWithoutActivating, True)
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setAttribute(Qt.WidgetAttribute.WA_StyledBackground, True)
        self.setStyleSheet(
            "QFrame { background-color: #0f172a; border: 1px solid #26364d; border-radius: 12px; }"
        )
        self._lay = QVBoxLayout(self)
        self._lay.setContentsMargins(12, 10, 12, 10)
        self._lay.setSpacing(6)
        self._title = QLabel("", self)
        self._title.setStyleSheet("color: #6EE7B7; font-size: 12px; font-weight: 700; border: none; background: transparent;")
        self._lay.addWidget(self._title)
        self._items_box = QWidget(self)
        self._items_box.setStyleSheet("background: transparent; border: none;")
        self._items_lay = QVBoxLayout(self._items_box)
        self._items_lay.setContentsMargins(0, 0, 0, 0)
        self._items_lay.setSpacing(5)
        self._lay.addWidget(self._items_box)
        self._last_sig = None

    def show_above(self, global_anchor: QPoint, title: str, entries: List[dict]) -> None:
        sig = (title, tuple((e.get("path", ""), e.get("title", "")) for e in entries[:6]))
        if sig != self._last_sig:
            self._last_sig = sig
            self._title.setText(title)
            while self._items_lay.count():
                it = self._items_lay.takeAt(0)
                if it.widget():
                    it.widget().deleteLater()
            if not entries:
                emp = QLabel("Нет прослушиваний", self._items_box)
                emp.setStyleSheet("color: #94A3B8; font-size: 11px; border: none; background: transparent;")
                self._items_lay.addWidget(emp)
            else:
                for e in entries[:6]:
                    row = QWidget(self._items_box)
                    row.setFixedHeight(46)
                    row.setStyleSheet("background: transparent; border: none;")
                    rl = QHBoxLayout(row)
                    rl.setContentsMargins(0, 4, 0, 4)
                    rl.setSpacing(10)
                    cov = QLabel(row)
                    cov.setFixedSize(34, 34)
                    cov.setStyleSheet("background: #182235; border: none; border-radius: 6px;")
                    pm = e.get("pixmap")
                    if pm is None and e.get("path"):
                        pm = extract_cover_pixmap(e["path"], 68)
                    cov.setPixmap(make_square_rounded_pixmap(pm, 34, 6.0))
                    rl.addWidget(cov, 0, Qt.AlignmentFlag.AlignVCenter)
                    col = QVBoxLayout()
                    col.setContentsMargins(0, 0, 0, 0)
                    col.setSpacing(1)
                    col.setAlignment(Qt.AlignmentFlag.AlignVCenter)
                    tl = QLabel(str(e.get("title", "")), row)
                    tl.setStyleSheet("color: #F8FAFC; font-size: 11.5px; font-weight: 600; border: none; background: transparent;")
                    sub_txt = f"{e.get('artist', '')} ({e.get('year', '')})".strip()
                    sl = QLabel(sub_txt, row)
                    sl.setStyleSheet("color: #94A3B8; font-size: 10.5px; border: none; background: transparent;")
                    col.addWidget(tl)
                    col.addWidget(sl)
                    rl.addLayout(col, 1)
                    dur_s = float(e.get("duration", 0.0) or 0.0)
                    if dur_s > 0:
                        dl = QLabel(format_time_sec(dur_s), row)
                        dl.setStyleSheet("color: #94A3B8; font-family: Consolas, monospace; font-size: 10.5px; border: none; background: transparent;")
                        rl.addWidget(dl, 0, Qt.AlignmentFlag.AlignVCenter)
                    self._items_lay.addWidget(row)
                if len(entries) > 6:
                    more = QLabel(f"… и ещё {len(entries) - 6}", self._items_box)
                    more.setStyleSheet("color: #64748B; font-size: 10.5px; border: none; background: transparent;")
                    self._items_lay.addWidget(more)
            self.setFixedWidth(316)
            self.adjustSize()
        scr = QApplication.screenAt(global_anchor) or QApplication.primaryScreen()
        geo = scr.availableGeometry() if scr else QRect(0, 0, 1920, 1040)
        # Прижимаем попап к правому краю виджета с защитой от выхода за пределы экрана
        x = max(geo.left() + 8, min(geo.right() - self.width() - 8, global_anchor.x() - self.width()))
        y = global_anchor.y() - self.height() - 10
        if y < geo.top() + 8:
            y = min(geo.bottom() - self.height() - 8, global_anchor.y() + 18)
        self.move(x, y)
        self.show()


class _BadgeTipPopup(QLabel):
    """Немигающий прозрачный для мыши тултип над бейджем изменения оценки."""

    def __init__(self, text: str, parent=None):
        super().__init__(text, parent, Qt.WindowType.ToolTip | Qt.WindowType.FramelessWindowHint | Qt.WindowType.NoDropShadowWindowHint)
        self.setAttribute(Qt.WidgetAttribute.WA_ShowWithoutActivating, True)
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        self.setAttribute(Qt.WidgetAttribute.WA_StyledBackground, True)
        self.setStyleSheet(
            "QLabel { background-color: #0f172a; color: #f8fafc; border: 1px solid #26364d; "
            "border-radius: 7px; padding: 4px 9px; font-size: 11px; font-weight: 500; }"
        )
        self.adjustSize()


class _RatingChangeBadge(QFrame):
    """Фиксированный по ширине немигающий бейдж '★ 9 → ★ 8 ×' с датой при наведении."""
    deleteRequested = pyqtSignal()

    def __init__(self, old_score: int, new_score: int, changed_at_ts: int, parent=None):
        super().__init__(parent)
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setAttribute(Qt.WidgetAttribute.WA_Hover, True)
        self.setFixedSize(102, 24)
        if changed_at_ts > 0:
            dt_str = datetime.fromtimestamp(changed_at_ts).strftime("%d.%m.%Y в %H:%M")
            self._tip_text = f"Изменено: {dt_str}"
        else:
            self._tip_text = "Оценка была изменена"
        self._tip_popup = _BadgeTipPopup(self._tip_text, self)
        self.setStyleSheet(
            "QFrame { background: rgba(16,185,129,0.16); border: none; border-radius: 12px; }"
            "QFrame:hover { background: rgba(16,185,129,0.28); }"
        )
        lay = QHBoxLayout(self)
        lay.setContentsMargins(9, 0, 5, 0)
        lay.setSpacing(4)
        lbl = QLabel(f"★ {old_score} → ★ {new_score}")
        lbl.setStyleSheet("color: #6EE7B7; font-size: 11px; font-weight: 700; border: none; background: transparent;")
        lbl.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        lay.addWidget(lbl, 1, Qt.AlignmentFlag.AlignCenter)
        self._x_btn = QPushButton("×")
        self._x_btn.setFixedSize(16, 16)
        self._x_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self._x_btn.setStyleSheet(
            "QPushButton { background: transparent; color: rgba(226,232,240,0.55); border: none; border-radius: 8px; font-size: 12px; font-weight: 700; padding: 0; }"
            "QPushButton:hover { background: rgba(239,68,68,0.85); color: #FFFFFF; }"
        )
        self._x_btn.clicked.connect(lambda: self.deleteRequested.emit())
        lay.addWidget(self._x_btn, 0)

    def enterEvent(self, event) -> None:
        self._x_btn.setStyleSheet(
            "QPushButton { background: rgba(255,255,255,0.14); color: #FFFFFF; border: none; border-radius: 8px; font-size: 12px; font-weight: 700; padding: 0; }"
            "QPushButton:hover { background: rgba(239,68,68,0.90); color: #FFFFFF; }"
        )
        pos = self.mapToGlobal(QPoint(self.width() // 2 - self._tip_popup.width() // 2, -self._tip_popup.height() - 6))
        self._tip_popup.move(pos)
        self._tip_popup.show()
        super().enterEvent(event)

    def leaveEvent(self, event) -> None:
        self._x_btn.setStyleSheet(
            "QPushButton { background: transparent; color: rgba(226,232,240,0.55); border: none; border-radius: 8px; font-size: 12px; font-weight: 700; padding: 0; }"
            "QPushButton:hover { background: rgba(239,68,68,0.85); color: #FFFFFF; }"
        )
        self._tip_popup.hide()
        super().leaveEvent(event)

    def hideEvent(self, event) -> None:
        self._tip_popup.hide()
        super().hideEvent(event)

    def closeEvent(self, event) -> None:
        self._tip_popup.hide()
        self._tip_popup.deleteLater()
        super().closeEvent(event)

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            self._tip_popup.hide()
            self.deleteRequested.emit()
            event.accept()
            return
        super().mousePressEvent(event)


class StatsDecadesWidget(QWidget):
    """Last.fm Pro style segmented emerald decade bars with rich cover popup & click-to-play."""
    trackClicked = pyqtSignal(str)

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setMinimumHeight(196)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self._decades: List[Tuple[str, int]] = []
        self._decade_items: Dict[str, List[dict]] = {}
        self._hover_idx: int = -1
        self._popup = _DecadeTooltipPopup()

    def set_data(self, decades: List[Tuple[str, int]], items_map: Optional[Dict[str, list]] = None) -> None:
        self._decades = decades
        self._decade_items = items_map or {}
        self.update()

    def leaveEvent(self, event) -> None:
        self._hover_idx = -1
        self._popup.hide()
        self.update()
        super().leaveEvent(event)

    def hideEvent(self, event) -> None:
        self._popup.hide()
        super().hideEvent(event)

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton and 0 <= self._hover_idx < len(self._decades):
            label, _val = self._decades[self._hover_idx]
            entries = self._decade_items.get(label, [])
            if entries and isinstance(entries[0], dict) and entries[0].get("path"):
                self.trackClicked.emit(entries[0]["path"])
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event) -> None:
        if not self._decades:
            return
        row_h = max(18, (self.height() - 16) / max(1, len(self._decades)))
        y = event.position().y() - 8
        idx = int(y // row_h)
        if 0 <= idx < len(self._decades):
            if idx != self._hover_idx:
                self._hover_idx = idx
                self.update()
            label, val = self._decades[idx]
            entries = self._decade_items.get(label, [])
            norm_entries: List[dict] = []
            for e in entries:
                if isinstance(e, dict):
                    norm_entries.append(e)
                else:
                    norm_entries.append({"title": str(e), "artist": "", "year": "", "path": "", "duration": 0.0})
            row_top_y = int(8 + idx * row_h)
            anchor = self.mapToGlobal(QPoint(self.width() - 6, row_top_y))
            self._popup.show_above(anchor, f"{label} • {plural_plays(val)}", norm_entries)
        else:
            if self._hover_idx != -1:
                self._hover_idx = -1
                self.update()
            self._popup.hide()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.fillRect(self.rect(), QColor("#131C2E"))
        if not self._decades:
            p.end()
            return
        max_v = max((v for _, v in self._decades), default=0) or 1
        row_h = max(18, (self.height() - 16) / max(1, len(self._decades)))
        bar_x = 76
        bar_w = max(100, self.width() - bar_x - 42)
        segs = 28
        seg_step = bar_w / segs

        p.setFont(QFont("Segoe UI", 9))
        for i, (label, val) in enumerate(self._decades):
            y = 8 + i * row_h
            if i == self._hover_idx:
                p.fillRect(QRectF(2, y, self.width() - 4, row_h - 3), QColor(37, 99, 235, 38))
            p.setPen(QColor("#F8FAFC") if i == self._hover_idx else QColor("#94a3b8"))
            p.drawText(QRectF(8, y, 62, row_h - 4), Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter, label)
            p.fillRect(QRectF(bar_x, y + 2, bar_w, row_h - 8), QColor("#1b1f28"))
            filled = int(round((val / max_v) * segs)) if val > 0 else 0
            for s in range(filled):
                alpha = 150 + int((s / max(1, segs)) * 105)
                p.fillRect(QRectF(bar_x + s * seg_step + 1, y + 3, max(2, seg_step - 2.5), row_h - 10), QColor(52, 211, 153, alpha))
            p.setPen(QColor("#CBD5E1") if i == self._hover_idx else QColor("#64748b"))
            p.drawText(QRectF(bar_x + bar_w + 6, y, 30, row_h - 4), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, str(val))
        p.end()


class _CollageTileWidget(QLabel):
    """Перетаскиваемая плитка превью коллажа (меняет элементы местами)."""
    swapped = pyqtSignal(int, int)

    def __init__(
        self,
        idx: int,
        title: str,
        subtitle: str,
        pm: Optional[QPixmap],
        show_labels: bool,
        rating: int = 0,
        plays: int = 0,
        show_plays: bool = True,
        parent=None,
    ):
        super().__init__(parent)
        self.idx = idx
        self._title = title
        self._subtitle = subtitle
        self._pm = pm
        self._show_labels = show_labels
        self._rating = rating
        self._plays = int(plays or 0)
        self._show_plays = bool(show_plays)
        self._drag_start: Optional[QPoint] = None
        self._drop_hover = False
        self.setAcceptDrops(True)
        self.setCursor(Qt.CursorShape.OpenHandCursor)
        self.setMinimumSize(64, 64)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)
        self.setToolTip(f"{idx + 1}. {title} — {subtitle}\nПеретащите на другую плитку, чтобы поменять местами")

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            self._drag_start = event.position().toPoint()
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event) -> None:
        if (
            self._drag_start is not None
            and (event.buttons() & Qt.MouseButton.LeftButton)
            and (event.position().toPoint() - self._drag_start).manhattanLength() > 6
        ):
            self._drag_start = None
            drag = QDrag(self)
            mime = QMimeData()
            mime.setData("application/x-dopamine-collage-idx", str(self.idx).encode("utf-8"))
            drag.setMimeData(mime)
            if self._pm and not self._pm.isNull():
                drag.setPixmap(self._pm.scaled(72, 72, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation))
            drag.exec(Qt.DropAction.MoveAction)
            return
        super().mouseMoveEvent(event)

    def dragEnterEvent(self, event) -> None:
        if event.mimeData().hasFormat("application/x-dopamine-collage-idx"):
            self._drop_hover = True
            self.update()
            event.acceptProposedAction()

    def dragLeaveEvent(self, event) -> None:
        self._drop_hover = False
        self.update()
        super().dragLeaveEvent(event)

    def dropEvent(self, event) -> None:
        self._drop_hover = False
        self.update()
        if event.mimeData().hasFormat("application/x-dopamine-collage-idx"):
            try:
                src_idx = int(bytes(event.mimeData().data("application/x-dopamine-collage-idx")).decode("utf-8"))
                if src_idx != self.idx:
                    self.swapped.emit(src_idx, self.idx)
            except Exception:
                pass
            event.acceptProposedAction()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        clip = QPainterPath()
        clip.addRoundedRect(QRectF(0, 0, w, h), 6.0, 6.0)
        p.setClipPath(clip)
        if self._pm and not self._pm.isNull():
            sc = self._pm.scaled(w, h, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
            p.drawPixmap(0, 0, sc.copy(max(0, (sc.width() - w) // 2), max(0, (sc.height() - h) // 2), w, h))
        else:
            _draw_vinyl_placeholder(p, QRectF(0, 0, w, h))
            p.setPen(QColor("#64748B"))
            p.setFont(QFont("Segoe UI", max(12, w // 4)))
            p.drawText(QRectF(0, 0, w, h), Qt.AlignmentFlag.AlignCenter, "■")

        if (self._show_labels or self._show_plays) and w >= 64:
            scrim = QLinearGradient(0, h - 32, 0, h)
            scrim.setColorAt(0.0, QColor(11, 17, 30, 0))
            scrim.setColorAt(1.0, QColor(11, 17, 30, 232))
            p.fillRect(QRectF(0, h - 32, w, 32), scrim)
            tf = QFont("Segoe UI", 7)
            tf.setBold(True)
            p.setFont(tf)
            if self._show_labels:
                p.setPen(QColor("#FFFFFF"))
                title_w = max(24, w - (42 if self._show_plays and self._plays > 0 else 10))
                el_t = QFontMetrics(tf).elidedText(self._title, Qt.TextElideMode.ElideRight, title_w)
                p.drawText(QRectF(5, h - 19, title_w, 14), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, el_t)
                if self._rating > 0:
                    p.setPen(QColor("#FBBF24"))
                    p.fillRect(QRectF(4, 4, 34, 15), QColor(11, 17, 30, 185))
                    p.drawText(QRectF(4, 4, 34, 15), Qt.AlignmentFlag.AlignCenter, f"★ {self._rating}")
            if self._show_plays and self._plays > 0:
                p.setPen(QColor("#E2E8F0"))
                p.drawText(QRectF(w - 38, h - 19, 33, 14), Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter, f"▸ {self._plays}")

        p.setClipping(False)
        bd = QColor("#2563EB") if self._drop_hover else QColor(255, 255, 255, 20)
        p.setPen(QPen(bd, 2.0 if self._drop_hover else 1.0))
        p.drawRoundedRect(QRectF(0.75, 0.75, w - 1.5, h - 1.5), 6.0, 6.0)
        p.end()


class StatsPanel(QWidget):
    """Единый экран статистики (#0B111E / #131C2E / #2563EB) + интерактивный коллаж альбомов и треков."""

    def __init__(self, host: "DopamineSpekWindow"):
        super().__init__()
        self.host = host
        self._period = "all"  # "week" | "month" | "all"
        self._day_filter = "all"  # "all" | "rated"
        self._selected_iso_day = ""
        self._collage_mode = "albums"  # "albums" | "tracks"
        self._collage_order_albums: List[str] = []
        self._collage_order_tracks: List[str] = []
        self.setStyleSheet("background-color: #0B111E;")

        outer = QVBoxLayout(self)
        outer.setContentsMargins(0, 0, 0, 0)
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setStyleSheet("QScrollArea { border: none; background: #0B111E; }")
        body = QWidget()
        body.setStyleSheet("background: #0B111E;")
        self.lay = QVBoxLayout(body)
        self.lay.setContentsMargins(20, 16, 20, 20)
        self.lay.setSpacing(14)
        scroll.setWidget(body)
        outer.addWidget(scroll)

        # Header + period switcher
        hdr = QHBoxLayout()
        t_lbl = QLabel("Статистика прослушиваний")
        t_lbl.setStyleSheet("font-size: 20px; font-weight: 700; color: #F8FAFC;")
        hdr.addWidget(t_lbl)
        hdr.addStretch(1)
        self.period_btns: Dict[str, QPushButton] = {}
        for key, label in [("week", "Неделя"), ("month", "Месяц"), ("all", "Всё время")]:
            b = QPushButton(label)
            b.setObjectName("ScaleBtn")
            b.setCursor(Qt.CursorShape.PointingHandCursor)
            b.clicked.connect(lambda _=False, k=key: self._set_period(k))
            self.period_btns[key] = b
            hdr.addWidget(b)
        self.lay.addLayout(hdr)

        # 3 ключевые карточки метрик (Блок 5)
        kpi_row = QHBoxLayout()
        kpi_row.setSpacing(12)

        kpi_style = "QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px; }"
        k1 = QFrame()
        k1.setStyleSheet(kpi_style)
        k1l = QVBoxLayout(k1)
        k1l.setContentsMargins(16, 12, 16, 12)
        k1l.setSpacing(3)
        k1_t = QLabel("ВСЕГО ПРОСЛУШАНО")
        k1_t.setStyleSheet("font-size: 10.5px; font-weight: 700; color: #94A3B8; letter-spacing: 0.6px; border: none;")
        self.kpi_minutes_lbl = QLabel("0 мин")
        self.kpi_minutes_lbl.setStyleSheet("font-size: 24px; font-weight: 800; color: #F8FAFC; border: none;")
        self.kpi_hours_sub = QLabel("0ч 00м за период")
        self.kpi_hours_sub.setStyleSheet("font-size: 11.5px; color: #94A3B8; border: none;")
        k1l.addWidget(k1_t)
        k1l.addWidget(self.kpi_minutes_lbl)
        k1l.addWidget(self.kpi_hours_sub)
        kpi_row.addWidget(k1, 1)

        k2 = QFrame()
        k2.setStyleSheet(kpi_style)
        k2l = QVBoxLayout(k2)
        k2l.setContentsMargins(16, 12, 16, 12)
        k2l.setSpacing(3)
        k2_t = QLabel("САМАЯ ДЛИННАЯ СЕРИЯ")
        k2_t.setStyleSheet("font-size: 10.5px; font-weight: 700; color: #94A3B8; letter-spacing: 0.6px; border: none;")
        self.kpi_streak_lbl = QLabel("0 дней")
        self.kpi_streak_lbl.setStyleSheet("font-size: 24px; font-weight: 800; color: #f8fafc; border: none;")
        self.kpi_streak_sub = QLabel("Дней подряд с прослушиваниями")
        self.kpi_streak_sub.setStyleSheet("font-size: 11.5px; color: #94A3B8; border: none;")
        k2l.addWidget(k2_t)
        k2l.addWidget(self.kpi_streak_lbl)
        k2l.addWidget(self.kpi_streak_sub)
        kpi_row.addWidget(k2, 1)

        k3 = QFrame()
        k3.setStyleSheet(kpi_style)
        k3l = QVBoxLayout(k3)
        k3l.setContentsMargins(16, 12, 16, 12)
        k3l.setSpacing(3)
        k3_t = QLabel("СЕАНСЫ (> 30 МИН ПАУЗА)")
        k3_t.setStyleSheet("font-size: 10.5px; font-weight: 700; color: #94A3B8; letter-spacing: 0.6px; border: none;")
        self.kpi_sessions_lbl = QLabel("Всего: 0")
        self.kpi_sessions_lbl.setStyleSheet("font-size: 20px; font-weight: 800; color: #F8FAFC; border: none;")
        self.kpi_sessions_sub = QLabel("Ср. длительность: 0 мин · Самый долгий: 0 мин")
        self.kpi_sessions_sub.setStyleSheet("font-size: 11.5px; color: #94A3B8; border: none;")
        k3l.addWidget(k3_t)
        k3l.addWidget(self.kpi_sessions_lbl)
        k3l.addWidget(self.kpi_sessions_sub)
        kpi_row.addWidget(k3, 1)

        self.lay.addLayout(kpi_row)

        # Block 1: Summary + 4-week dot matrix (Monday–Sunday)
        b1 = QFrame()
        b1.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px; }")
        b1l = QVBoxLayout(b1)
        b1l.setContentsMargins(18, 14, 18, 14)
        b1l.setSpacing(6)
        self.summary_lbl = QLabel("0ч 00м")
        self.summary_lbl.setStyleSheet("font-size: 28px; font-weight: 700; color: #FFFFFF; border: none;")
        self.summary_sub = QLabel("0 прослушиваний · 0 альбомов")
        self.summary_sub.setStyleSheet("font-size: 12px; color: #94A3B8; border: none;")
        b1l.addWidget(self.summary_lbl)
        b1l.addWidget(self.summary_sub)
        self.dot_matrix = StatsDotMatrixWidget()
        self.dot_matrix.dayClicked.connect(self._on_day_clicked)
        b1l.addWidget(self.dot_matrix)
        self.lay.addWidget(b1)

        # Block 2: Day activity with covers, chained rating-change badges & filter pills
        self.day_detail_box = QFrame()
        self.day_detail_box.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px; }")
        self.day_detail_lay = QVBoxLayout(self.day_detail_box)
        self.day_detail_lay.setContentsMargins(16, 12, 16, 12)
        self.day_detail_lay.setSpacing(8)
        self.lay.addWidget(self.day_detail_box)

        # Block 3: 3 equal-height cards (Genres Donut + 24h Clock + Decades)
        row2 = QHBoxLayout()
        row2.setSpacing(12)

        g_card = QFrame()
        g_card.setMinimumHeight(268)
        g_card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px; }")
        gl = QVBoxLayout(g_card)
        gl.setContentsMargins(16, 14, 16, 14)
        gt = QLabel("Жанры")
        gt.setStyleSheet("font-size: 13.5px; font-weight: 600; color: #E2E8F0; border: none;")
        gl.addWidget(gt)
        self.genres_donut = StatsGenresDonutWidget()
        gl.addWidget(self.genres_donut, 1)
        row2.addWidget(g_card, 1)

        c_card = QFrame()
        c_card.setMinimumHeight(268)
        c_card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px; }")
        cl = QVBoxLayout(c_card)
        cl.setContentsMargins(16, 14, 16, 14)
        ct = QLabel("Часы активности (24ч)")
        ct.setStyleSheet("font-size: 13.5px; font-weight: 600; color: #E2E8F0; border: none;")
        cl.addWidget(ct)
        self.clock_widget = StatsListeningClockWidget()
        cl.addWidget(self.clock_widget, 1, Qt.AlignmentFlag.AlignCenter)
        self.busiest_lbl = QLabel("Пиковый час: —")
        self.busiest_lbl.setStyleSheet("font-size: 11.5px; color: #94A3B8; border: none;")
        cl.addWidget(self.busiest_lbl)
        row2.addWidget(c_card, 1)

        d_card = QFrame()
        d_card.setMinimumHeight(268)
        d_card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px; }")
        dl = QVBoxLayout(d_card)
        dl.setContentsMargins(16, 14, 16, 14)
        dt = QLabel("Музыка по десятилетиям")
        dt.setStyleSheet("font-size: 13.5px; font-weight: 600; color: #E2E8F0; border: none;")
        dl.addWidget(dt)
        self.decades_widget = StatsDecadesWidget()
        self.decades_widget.trackClicked.connect(lambda p: self.host._play_path_if_exists(p) if hasattr(self.host, "_play_path_if_exists") else None)
        dl.addWidget(self.decades_widget, 1)
        row2.addWidget(d_card, 1)

        self.lay.addLayout(row2)

        # Block 4: Top Tracks/Albums (fixed index/playcount alignment) + Interactive Collage (Albums & Tracks, drag-to-swap!)
        row3 = QHBoxLayout()
        row3.setSpacing(12)

        a_card = QFrame()
        a_card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px; }")
        al = QVBoxLayout(a_card)
        al.setContentsMargins(16, 14, 16, 14)
        al.setSpacing(10)
        at = QLabel("Топ треков и альбомов")
        at.setStyleSheet("font-size: 13.5px; font-weight: 600; color: #F3F4F6; border: none;")
        al.addWidget(at)
        self.top_list_host = QWidget()
        self.top_list_host.setStyleSheet("background: transparent; border: none;")
        self.top_list_lay = QVBoxLayout(self.top_list_host)
        self.top_list_lay.setContentsMargins(0, 0, 0, 0)
        self.top_list_lay.setSpacing(6)
        al.addWidget(self.top_list_host)
        al.addStretch(1)
        row3.addWidget(a_card, 1)

        col_card = QFrame()
        col_card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px; }")
        coll = QVBoxLayout(col_card)
        coll.setContentsMargins(16, 14, 16, 14)
        coll.setSpacing(10)
        col_hdr = QHBoxLayout()
        colt = QLabel("Коллаж (перетащите, чтобы поменять местами)")
        colt.setStyleSheet("font-size: 13.5px; font-weight: 600; color: #F3F4F6; border: none;")
        col_hdr.addWidget(colt, 1)
        self.btn_col_albums = QPushButton("Альбомы")
        self.btn_col_albums.setObjectName("ScaleBtn")
        self.btn_col_albums.clicked.connect(lambda: self._set_collage_mode("albums"))
        self.btn_col_tracks = QPushButton("Треки")
        self.btn_col_tracks.setObjectName("ScaleBtn")
        self.btn_col_tracks.clicked.connect(lambda: self._set_collage_mode("tracks"))
        col_hdr.addWidget(self.btn_col_albums)
        col_hdr.addWidget(self.btn_col_tracks)
        coll.addLayout(col_hdr)

        ctrl_row = QHBoxLayout()
        ctrl_row.setSpacing(8)
        self.collage_size_combo = DarkDropdown()
        self.collage_size_combo.addItems(["3 × 3", "4 × 4", "5 × 5"])
        self.collage_size_combo.setMinimumWidth(88)
        self.collage_size_combo.currentIndexChanged.connect(lambda _i: self._rebuild_collage_preview())
        ctrl_row.addWidget(self.collage_size_combo)
        chk_col = QVBoxLayout()
        chk_col.setSpacing(3)
        self.collage_labels_chk = QCheckBox("Названия и оценки")
        self.collage_labels_chk.setChecked(True)
        self.collage_labels_chk.setStyleSheet("color: #CBD5E1; border: none; font-size: 11.5px;")
        self.collage_labels_chk.toggled.connect(lambda _c: self._rebuild_collage_preview())
        self.collage_plays_chk = QCheckBox("Показывать прослушивания")
        self.collage_plays_chk.setChecked(True)
        self.collage_plays_chk.setStyleSheet("color: #CBD5E1; border: none; font-size: 11.5px;")
        self.collage_plays_chk.toggled.connect(lambda _c: self._rebuild_collage_preview())
        chk_col.addWidget(self.collage_labels_chk)
        chk_col.addWidget(self.collage_plays_chk)
        ctrl_row.addLayout(chk_col)
        ctrl_row.addStretch(1)
        screen_btn = QPushButton("Для сторис")
        screen_btn.setObjectName("DarkBtn")
        screen_btn.clicked.connect(self._open_collage_screenshot_view)
        ctrl_row.addWidget(screen_btn)
        exp_btn = QPushButton("Скачать PNG")
        exp_btn.setObjectName("BlueBtn")
        exp_btn.clicked.connect(self._export_collage_png)
        ctrl_row.addWidget(exp_btn)
        coll.addLayout(ctrl_row)

        self.collage_preview_host = QWidget()
        self.collage_preview_host.setStyleSheet("background: transparent; border: none;")
        self.collage_preview_grid = QGridLayout(self.collage_preview_host)
        self.collage_preview_grid.setContentsMargins(0, 4, 0, 0)
        self.collage_preview_grid.setSpacing(6)
        coll.addWidget(self.collage_preview_host)
        coll.addStretch(1)
        row3.addWidget(col_card, 1)

        self.lay.addLayout(row3)
        self.lay.addStretch(1)

        self.disco_stats_card = QFrame()
        self.disco_stats_card.setObjectName("StatsCard")
        self.disco_stats_card.setStyleSheet(
            "QFrame#StatsCard { background: #131C2E; border: 1px solid rgba(255,255,255,0.06); border-radius: 14px; }"
        )
        dsc_l = QVBoxLayout(self.disco_stats_card)
        dsc_l.setContentsMargins(16, 14, 16, 14)
        dsc_l.setSpacing(10)
        dsc_hdr = QHBoxLayout()
        dsc_t = QLabel("ДИСКОГРАФИИ")
        dsc_t.setStyleSheet("font-size: 11px; font-weight: 700; color: #94A3B8; letter-spacing: 0.6px; border: none;")
        self.dsc_counter_lbl = QLabel("Завершено дискографий: 0 из 0")
        self.dsc_counter_lbl.setStyleSheet("font-size: 13.5px; font-weight: 600; color: #E2E8F0; letter-spacing: 0.2px; border: none; margin-left: 12px;")
        dsc_open = QPushButton("Открыть раздел →")
        dsc_open.setObjectName("DarkBtn")
        dsc_open.setCursor(Qt.CursorShape.PointingHandCursor)
        dsc_open.clicked.connect(lambda: self.host._switch_view("discographies"))
        dsc_hdr.addWidget(dsc_t)
        dsc_hdr.addWidget(self.dsc_counter_lbl)
        dsc_hdr.addStretch(1)
        dsc_hdr.addWidget(dsc_open)
        dsc_l.addLayout(dsc_hdr)
        self.disco_stats_lay = QVBoxLayout()
        self.disco_stats_lay.setSpacing(6)
        dsc_l.addLayout(self.disco_stats_lay)
        self.lay.addWidget(self.disco_stats_card)

        reset_row = QHBoxLayout()
        reset_row.addStretch(1)
        reset_btn = QPushButton("Сбросить статистику")
        reset_btn.setStyleSheet(
            "QPushButton { background: rgba(239,68,68,0.14); color: #F87171; border: 1px solid rgba(239,68,68,0.25); "
            "border-radius: 8px; padding: 8px 18px; font-size: 12.5px; font-weight: 600; }"
            "QPushButton:hover { background: rgba(239,68,68,0.25); color: #FECACA; }"
        )
        reset_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        reset_btn.clicked.connect(self._reset_stats)
        reset_row.addWidget(reset_btn)
        self.lay.addLayout(reset_row)

    def _set_period(self, p: str) -> None:
        self._period = p
        self.refresh()

    def _set_collage_mode(self, mode: str) -> None:
        self._collage_mode = mode
        for key, btn in [("albums", self.btn_col_albums), ("tracks", self.btn_col_tracks)]:
            btn.setProperty("active", key == mode)
            btn.style().unpolish(btn)
            btn.style().polish(btn)
        self._rebuild_collage_preview()

    def _load_play_counts_map(self) -> Tuple[Dict[str, int], Dict[str, int]]:
        track_plays: Dict[str, int] = {}
        tag_plays: Dict[str, int] = {}
        album_plays: Dict[str, int] = {}
        try:
            conn = sqlite3.connect(str(self.host._stats_db_path))
            rows = conn.execute("SELECT track_path, artist, album, title FROM play_events").fetchall()
            conn.close()
            by_path = {t.path: t for t in self.host.tracks}
            for tp, art, alb, ttl in rows:
                if tp:
                    track_plays[tp] = track_plays.get(tp, 0) + 1
                tk = make_track_tag_key(art or "", alb or "", ttl or "")
                if tk != "||":
                    tag_plays[tk] = tag_plays.get(tk, 0) + 1
                if alb:
                    meta = by_path.get(tp)
                    ak = make_album_key((meta.album_artist or meta.artist) if meta else (art or ""), alb)
                    album_plays[ak] = album_plays.get(ak, 0) + 1
            for t in self.host.tracks:
                tk = make_track_tag_key(t.artist, t.album, t.title)
                if tag_plays.get(tk, 0) > track_plays.get(t.path, 0):
                    track_plays[t.path] = tag_plays[tk]
        except Exception:
            pass
        return track_plays, album_plays

    def _get_collage_items(self) -> List[Dict[str, object]]:
        by_path = {t.path: t for t in self.host.tracks}
        track_plays, album_plays = self._load_play_counts_map()
        if self._collage_mode == "tracks":
            keys = [p for p in self._collage_order_tracks if p in by_path]
            for t in self.host.tracks:
                if t.path not in keys:
                    keys.append(t.path)
            self._collage_order_tracks = keys
            return [
                {
                    "key": p,
                    "title": by_path[p].title,
                    "subtitle": by_path[p].artist,
                    "cov_path": p,
                    "rating": int(self.host.track_ratings.get(p, 0) or 0),
                    "plays": int(track_plays.get(p, 0)),
                }
                for p in keys
            ]
        else:
            seen: Dict[str, TrackMeta] = {}
            alb_tracks_map: Dict[str, List[TrackMeta]] = {}
            for t in self.host.tracks:
                k = make_album_key(t.album_artist or t.artist, t.album)
                if k not in seen:
                    seen[k] = t
                alb_tracks_map.setdefault(k, []).append(t)
            keys = [k for k in self._collage_order_albums if k in seen]
            for k in seen:
                if k not in keys:
                    keys.append(k)
            self._collage_order_albums = keys
            out: List[Dict[str, object]] = []
            for k in keys:
                rat = int(self.host.album_ratings.get(k, 0) or 0)
                if rat <= 0:
                    tr_rats = [int(self.host.track_ratings.get(tt.path, 0)) for tt in alb_tracks_map.get(k, []) if self.host.track_ratings.get(tt.path, 0) > 0]
                    if tr_rats:
                        rat = int(round(sum(tr_rats) / len(tr_rats)))
                out.append({
                    "key": k,
                    "title": seen[k].album or seen[k].title,
                    "subtitle": seen[k].album_artist or seen[k].artist,
                    "cov_path": seen[k].path,
                    "rating": rat,
                    "plays": int(album_plays.get(k, 0)),
                })
            return out

    def _on_collage_swap(self, src_idx: int, dst_idx: int) -> None:
        order = self._collage_order_tracks if self._collage_mode == "tracks" else self._collage_order_albums
        if 0 <= src_idx < len(order) and 0 <= dst_idx < len(order):
            order[src_idx], order[dst_idx] = order[dst_idx], order[src_idx]
            self._rebuild_collage_preview()

    def _get_hq_cover(self, path: str, size: int = 480) -> Optional[QPixmap]:
        """Всегда грузит полноразмерную обложку (не 76px миниатюру из таблицы), чтобы коллаж был чётким."""
        cache = getattr(self, "_hq_collage_cache", None)
        if cache is None:
            cache = {}
            self._hq_collage_cache = cache
        key = (path, size)
        if key in cache:
            return cache[key]
        raw = extract_cover_bytes(path) if path else None
        pm: Optional[QPixmap] = None
        if raw:
            tmp = QPixmap()
            if tmp.loadFromData(raw) and not tmp.isNull():
                pm = tmp.scaled(size, size, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
                sx = max(0, (pm.width() - size) // 2)
                sy = max(0, (pm.height() - size) // 2)
                pm = pm.copy(sx, sy, size, size)
        if pm is None:
            pm = extract_cover_pixmap(path, size) if path else None
        cache[key] = pm
        return pm

    def _rebuild_collage_preview(self) -> None:
        for key, btn in [("albums", self.btn_col_albums), ("tracks", self.btn_col_tracks)]:
            btn.setProperty("active", key == self._collage_mode)
            btn.style().unpolish(btn)
            btn.style().polish(btn)
        while self.collage_preview_grid.count():
            it = self.collage_preview_grid.takeAt(0)
            if it.widget():
                it.widget().deleteLater()
        dim = self.collage_size_combo.currentIndex() + 3
        items = self._get_collage_items()
        show_labels = self.collage_labels_chk.isChecked()
        show_plays = self.collage_plays_chk.isChecked() if hasattr(self, "collage_plays_chk") else True
        tile_sz = 112 if dim == 3 else (82 if dim == 4 else 66)
        for idx in range(dim * dim):
            r, c = divmod(idx, dim)
            if idx < len(items):
                it = items[idx]
                cp = str(it["cov_path"])
                pm = self._get_hq_cover(cp, 360)
                w = _CollageTileWidget(
                    idx,
                    str(it["title"]),
                    str(it["subtitle"]),
                    pm,
                    show_labels,
                    int(it["rating"]),
                    plays=int(it.get("plays", 0)),
                    show_plays=show_plays,
                )
                w.setFixedSize(tile_sz, tile_sz)
                w.swapped.connect(self._on_collage_swap)
                self.collage_preview_grid.addWidget(w, r, c)
            else:
                empty = QLabel()
                empty.setFixedSize(tile_sz, tile_sz)
                empty.setStyleSheet("background: #182235; border: 1px dashed rgba(255,255,255,0.08); border-radius: 6px;")
                self.collage_preview_grid.addWidget(empty, r, c)

    def _render_collage_pixmap(self, dim: int) -> QPixmap:
        cell = 360
        footer_h = 64
        pm = QPixmap(dim * cell, dim * cell + footer_h)
        pm.fill(QColor("#0B111E"))
        p = QPainter(pm)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        items = self._get_collage_items()
        show_labels = self.collage_labels_chk.isChecked()
        show_plays = self.collage_plays_chk.isChecked() if hasattr(self, "collage_plays_chk") else True
        for idx in range(dim * dim):
            r, c = divmod(idx, dim)
            x, y = c * cell, r * cell
            if idx < len(items):
                it = items[idx]
                cp = str(it["cov_path"])
                cov = self._get_hq_cover(cp, cell)
                if cov and not cov.isNull():
                    sc = cov.scaled(cell, cell, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
                    p.drawPixmap(x, y, cell, cell, sc.copy(max(0, (sc.width() - cell) // 2), max(0, (sc.height() - cell) // 2), cell, cell))
                else:
                    p.fillRect(x, y, cell, cell, QColor("#182235"))
                plays = int(it.get("plays", 0))
                if show_labels or (show_plays and plays > 0):
                    p.fillRect(x, y + cell - 54, cell, 54, QColor(11, 17, 30, 215))
                if show_labels:
                    p.setPen(QColor("#FFFFFF"))
                    p.setFont(QFont("Segoe UI", 11, QFont.Weight.Bold))
                    tw = cell - (110 if show_plays and plays > 0 else 20)
                    p.drawText(QRectF(x + 10, y + cell - 46, tw, 22), Qt.AlignmentFlag.AlignLeft, str(it["title"]))
                    p.setPen(QColor("#CBD5E1"))
                    p.setFont(QFont("Segoe UI", 9))
                    p.drawText(QRectF(x + 10, y + cell - 24, tw, 18), Qt.AlignmentFlag.AlignLeft, str(it["subtitle"]))
                    rat = int(it["rating"])
                    if rat > 0:
                        p.fillRect(QRectF(x + 10, y + 10, 62, 28), QColor(11, 17, 30, 195))
                        p.setPen(QColor("#FBBF24"))
                        p.setFont(QFont("Segoe UI", 11, QFont.Weight.Bold))
                        p.drawText(QRectF(x + 10, y + 10, 62, 28), Qt.AlignmentFlag.AlignCenter, f"★ {rat}")
                if show_plays and plays > 0:
                    p.setPen(QColor("#E2E8F0"))
                    p.setFont(QFont("Segoe UI", 10, QFont.Weight.Bold))
                    p.drawText(QRectF(x + cell - 96, y + cell - 36, 86, 22), Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter, f"▸ {plays}")
            else:
                p.fillRect(x, y, cell, cell, QColor("#131C2E"))
        kind_lbl = "Треки" if self._collage_mode == "tracks" else "Альбомы"
        p.setPen(QColor("#E2E8F0"))
        p.setFont(QFont("Segoe UI", 14, QFont.Weight.Bold))
        p.drawText(
            QRectF(20, dim * cell + 16, dim * cell - 40, 32),
            Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter,
            f"Dopamine Spek Player · {kind_lbl} {dim}×{dim} · {datetime.now().strftime('%d.%m.%Y')}",
        )
        p.end()
        return pm

    def _open_collage_screenshot_view(self) -> None:
        dim = self.collage_size_combo.currentIndex() + 3
        pm = self._render_collage_pixmap(dim)
        dlg = DarkModalDialog(self, title="Коллаж для скриншота", min_w=540)
        lbl = QLabel()
        lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        lbl.setPixmap(pm.scaled(520, 560, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation))
        dlg.body_lay.addWidget(lbl)
        br = QHBoxLayout()
        br.addStretch(1)
        b_save = QPushButton("Скачать PNG")
        b_save.setObjectName("ModalPrimary")
        b_save.clicked.connect(lambda: (self._export_collage_png(), dlg.accept()))
        b_close = QPushButton("Закрыть")
        b_close.setObjectName("ModalSecondary")
        b_close.clicked.connect(dlg.accept)
        br.addWidget(b_close)
        br.addWidget(b_save)
        dlg.body_lay.addLayout(br)
        dlg.exec()

    def refresh(self) -> None:
        for k, b in self.period_btns.items():
            b.setProperty("active", k == self._period)
            b.style().unpolish(b)
            b.style().polish(b)

        now_ts = int(time.time())
        if self._period == "all":
            since = 0
        else:
            span = {"week": 7 * 86400, "month": 30 * 86400}.get(self._period, 30 * 86400)
            since = now_ts - span
        rows = []
        all_rows = []
        try:
            conn = sqlite3.connect(str(self.host._stats_db_path))
            all_rows = conn.execute(
                "SELECT track_path, artist, album, title, duration, played_at FROM play_events ORDER BY played_at ASC"
            ).fetchall()
            conn.close()
            all_rows = [r for r in all_rows if not self.host._is_track_skipped(r[0] or "")]
            rows = [r for r in all_rows if int(r[5] or 0) >= since]
        except Exception:
            rows = []
            all_rows = []

        by_path = {t.path: t for t in self.host.tracks}
        total_sec = sum(float(r[4] or 0) for r in rows)
        hrs = int(total_sec // 3600)
        mins = int((total_sec % 3600) // 60)
        total_mins_all = int(round(sum(float(r[4] or 0) for r in all_rows) / 60.0))
        all_hrs = int(sum(float(r[4] or 0) for r in all_rows) // 3600)
        all_mins = int((sum(float(r[4] or 0) for r in all_rows) % 3600) // 60)
        period_mins = int(round(total_sec / 60.0))
        albums_set = {f"{r[1]}|{r[2]}" for r in rows if r[2]}
        self.summary_lbl.setText(f"{hrs}ч {mins:02d}м")
        self.summary_sub.setText(f"{plural_plays(len(rows))} · {plural_albums(len(albums_set))}")

        # Обновляем 3 карточки KPI (минуты, самая длинная серия, сеансы с паузой > 30 мин)
        if hasattr(self, "kpi_minutes_lbl"):
            if self._period == "all":
                self.kpi_minutes_lbl.setText(f"{_format_int_ru(total_mins_all)} мин")
                self.kpi_hours_sub.setText(f"{all_hrs}ч {all_mins:02d}м за всё время")
            else:
                p_lbl = "за неделю" if self._period == "week" else "за месяц"
                self.kpi_minutes_lbl.setText(f"{_format_int_ru(period_mins)} мин")
                self.kpi_hours_sub.setText(f"{hrs}ч {mins:02d}м {p_lbl} · {all_hrs}ч {all_mins:02d}м всего")

        # Самая длинная серия дней подряд (по всем событиям)
        days_sorted = sorted({datetime.fromtimestamp(int(r[5] or 0)).date() for r in all_rows if r[5]})
        longest_streak = 0
        cur_streak = 0
        prev_day = None
        for d in days_sorted:
            if prev_day is not None and (d - prev_day).days == 1:
                cur_streak += 1
            else:
                cur_streak = 1
            if cur_streak > longest_streak:
                longest_streak = cur_streak
            prev_day = d
        if hasattr(self, "kpi_streak_lbl"):
            self.kpi_streak_lbl.setText(f"{longest_streak} дн.")
            self.kpi_streak_sub.setText(f"{longest_streak} дней — Самая длинная серия")

        # Сеансы (новый сеанс при разрыве > 30 мин между треками)
        sorted_period_rows = sorted(rows, key=lambda x: int(x[5] or 0))
        sessions_sec: List[float] = []
        sess_acc = 0.0
        prev_end = -1.0
        for r in sorted_period_rows:
            ts = float(r[5] or 0)
            dur_r = max(10.0, float(r[4] or 180.0))
            if prev_end < 0 or (ts - prev_end) > 1800.0:
                if sess_acc > 0:
                    sessions_sec.append(sess_acc)
                sess_acc = dur_r
            else:
                sess_acc += dur_r
            prev_end = max(prev_end, ts)
        if sess_acc > 0:
            sessions_sec.append(sess_acc)
        if hasattr(self, "kpi_sessions_lbl"):
            cnt_s = len(sessions_sec)
            avg_m = int(round((sum(sessions_sec) / cnt_s) / 60.0)) if cnt_s else 0
            max_m = int(round(max(sessions_sec) / 60.0)) if cnt_s else 0
            self.kpi_sessions_lbl.setText(f"Всего: {cnt_s}")
            self.kpi_sessions_sub.setText(f"Ср. длительность: {avg_m} мин · Самый долгий: {max_m} мин")

        # 4-week Monday–Sunday dot matrix
        weeks = [[0.0] * 7 for _ in range(4)]
        today = datetime.now().date()
        for r in rows:
            dt = datetime.fromtimestamp(int(r[5] or 0)).date()
            diff = (today - dt).days
            if 0 <= diff < 28:
                wk_idx = 3 - (diff // 7)
                weeks[wk_idx][dt.weekday()] += float(r[4] or 60)
        self.dot_matrix.set_data(weeks)

        # Genres donut / clock / decades
        g_counts: Counter = Counter()
        d_counts: Counter = Counter()
        d_items: Dict[str, List[dict]] = {}
        d_seen: Dict[str, set] = {}
        hr_counts = [0] * 24
        alb_counts: Counter = Counter()
        track_counts: Counter = Counter()
        track_meta_map: Dict[str, tuple] = {}
        alb_path_map: Dict[str, str] = {}
        alb_key_map: Dict[str, str] = {}
        for r in rows:
            tp, art, alb, ttl, dur, ts = r
            meta = by_path.get(tp)
            genre = _normalize_genre(meta.genre if meta else "", (alb or (meta.album if meta else "")))
            g_counts[genre] += float(dur or 1)
            yr_str = (meta.year if meta else "") or ""
            m_yr = re.search(r"(19|20)\d{2}", yr_str)
            if m_yr:
                yr = int(m_yr.group(0))
                dec = "До 1960" if yr < 1960 else f"{(yr // 10) * 10}s"
                d_counts[dec] += 1
                dedup_k = os.path.normcase(os.path.abspath(tp)) if tp else f"{ttl}|{art}|{yr}"
                s_set = d_seen.setdefault(dec, set())
                if dedup_k not in s_set:
                    s_set.add(dedup_k)
                    d_items.setdefault(dec, []).append({
                        "path": tp or "",
                        "title": ttl or (os.path.basename(tp) if tp else "Трек"),
                        "artist": art or "Неизвестный",
                        "year": yr,
                        "duration": float(dur or (meta.duration_sec if meta else 0.0)),
                    })
            hr = datetime.fromtimestamp(int(ts or 0)).hour
            hr_counts[hr] += 1
            if tp:
                track_counts[tp] += 1
                track_meta_map[tp] = (ttl or os.path.basename(tp), art or "Неизвестный исполнитель")
            if alb:
                ak = f"{alb} — {art}"
                alb_counts[ak] += 1
                if ak not in alb_path_map and tp:
                    alb_path_map[ak] = tp
                if ak not in alb_key_map:
                    alb_key_map[ak] = make_album_key((meta.album_artist or meta.artist) if meta else art, alb)

        top_genres = g_counts.most_common(6)
        if "Саундтрек" in g_counts and all(g != "Саундтрек" for g, _ in top_genres):
            top_genres = top_genres[:5] + [("Саундтрек", g_counts["Саундтрек"])]
        self.genres_donut.set_data(top_genres)
        self.clock_widget.set_data(hr_counts)
        best_hr = max(range(24), key=lambda x: hr_counts[x]) if any(hr_counts) else -1
        self.busiest_lbl.setText(
            f"Пиковый час: {best_hr:02d}:00 ({hr_counts[best_hr]} просл.)" if best_hr >= 0 else "Пиковый час: —"
        )
        dec_labels = ["До 1960", "1960s", "1970s", "1980s", "1990s", "2000s", "2010s", "2020s"]
        self.decades_widget.set_data([(lbl, d_counts.get(lbl, 0)) for lbl in dec_labels], d_items)

        # Refresh stats lists & day details (block «Недавно добавленные» removed)
        self._refresh_recent_cards()

        # Rebuild middle day panel (default to today if none selected)
        if not self._selected_iso_day:
            self._selected_iso_day = today.isoformat()
        self._render_day_detail(self._selected_iso_day)

        # Rebuild top tracks & albums with fixed non-clipping index & tabular play counts
        while self.top_list_lay.count():
            it = self.top_list_lay.takeAt(0)
            if it.widget():
                it.widget().deleteLater()

        def add_section(sec_title: str, entries: list, is_album_sec: bool = False) -> None:
            hl = QLabel(sec_title)
            hl.setStyleSheet("font-size: 11px; font-weight: 700; color: #94A3B8; border: none; padding-top: 4px; letter-spacing: 0.4px;")
            self.top_list_lay.addWidget(hl)
            for idx, item_tup in enumerate(entries, 1):
                cov_path, main_txt, sub_txt, cnt, target_ref = item_tup
                row_w = _TrackRowFrame(cov_path or "")
                row_w.setFrameShape(QFrame.Shape.NoFrame)
                row_w.setFixedHeight(50)
                row_w.setCursor(Qt.CursorShape.PointingHandCursor)
                row_w.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
                row_w.setStyleSheet(
                    "QFrame { background: rgba(255,255,255,0.03); border: 1px solid rgba(255,255,255,0.05); border-radius: 8px; } "
                    "QFrame:hover { background: rgba(255,255,255,0.07); }"
                )
                if is_album_sec and target_ref:
                    row_w.clicked.connect(lambda kk=target_ref: QTimer.singleShot(0, lambda k0=kk: (setattr(self.host, "selected_album_key", k0), self.host._switch_view("album"))))
                elif target_ref:
                    row_w.clicked.connect(lambda pp=target_ref: QTimer.singleShot(0, lambda p0=pp: self.host._play_path_if_exists(p0)))
                rl = QHBoxLayout(row_w)
                rl.setContentsMargins(8, 6, 12, 6)
                rl.setSpacing(10)

                num = QLabel(str(idx))
                num.setFixedWidth(28)
                num.setAlignment(Qt.AlignmentFlag.AlignCenter)
                num.setStyleSheet(
                    "color: #94A3B8; font-family: Consolas, monospace; font-size: 12.5px; "
                    "font-weight: 700; border: none; background: transparent;"
                )
                rl.addWidget(num, 0)

                cov = QLabel()
                cov.setFixedSize(36, 36)
                cov.setStyleSheet("background: #182235; border-radius: 6px; border: none;")
                if cov_path:
                    pm = self.host.cover_cache.get(cov_path) or extract_cover_pixmap(cov_path, 72)
                    if pm and not pm.isNull():
                        cov.setPixmap(make_square_rounded_pixmap(pm, 36, 6.0))
                rl.addWidget(cov, 0)

                tc = QVBoxLayout()
                tc.setSpacing(1)
                mt = QLabel(main_txt)
                mt.setMinimumWidth(0)
                mt.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
                mt.setStyleSheet("color: #F3F4F6; font-size: 12.5px; font-weight: 600; border: none; background: transparent;")
                tc.addWidget(mt)
                if sub_txt:
                    st = QLabel(sub_txt)
                    st.setMinimumWidth(0)
                    st.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
                    st.setStyleSheet("color: #94A3B8; font-size: 11px; border: none; background: transparent;")
                    tc.addWidget(st)
                rl.addLayout(tc, 1)

                cl = QLabel(f"{cnt} просл.")
                cl.setFixedWidth(84)
                cl.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
                cl.setStyleSheet(
                    "color: #94A3B8; font-family: Consolas, monospace; font-size: 11.5px; "
                    "font-weight: 600; border: none; background: transparent;"
                )
                rl.addWidget(cl, 0)
                self.top_list_lay.addWidget(row_w)

        if not rows:
            empty = QLabel("Запустите воспроизведение треков — статистика соберётся автоматически.")
            empty.setWordWrap(True)
            empty.setStyleSheet("font-size: 12px; color: #94A3B8; border: none; padding: 8px 0;")
            self.top_list_lay.addWidget(empty)
        else:
            top_tr = [(tp, track_meta_map[tp][0], track_meta_map[tp][1], cnt, tp) for tp, cnt in track_counts.most_common(5)]
            if top_tr:
                add_section("ТОП ТРЕКИ", top_tr, is_album_sec=False)
            top_al = [
                (alb_path_map.get(name, ""), name.split(" — ")[0], name.split(" — ")[1] if " — " in name else "", cnt, alb_key_map.get(name, ""))
                for name, cnt in alb_counts.most_common(5)
            ]
            if top_al:
                add_section("ТОП АЛЬБОМЫ", top_al, is_album_sec=True)

        self._rebuild_collage_preview()
        self._refresh_disco_stats_block()

    def _refresh_disco_stats_block(self) -> None:
        if not hasattr(self, "disco_stats_lay"):
            return
        while self.disco_stats_lay.count():
            it = self.disco_stats_lay.takeAt(0)
            if it.widget():
                it.widget().deleteLater()
        prog = self.host._compute_discography_progress()
        if hasattr(self, "dsc_counter_lbl"):
            done_cnt = sum(1 for e in prog if e.get("pct", 0.0) >= 99.9)
            self.dsc_counter_lbl.setText(f"Завершено дискографий: {done_cnt} из {len(prog)}")
        if not prog:
            hint = QLabel("Папки дискографий пока не выбраны — нажмите «Открыть раздел →», чтобы добавить папку и отслеживать % прослушивания.")
            hint.setStyleSheet("color: #64748B; font-size: 12px; border: none; background: transparent;")
            hint.setWordWrap(True)
            self.disco_stats_lay.addWidget(hint)
            return
        for entry in prog[:8]:
            row_w = QWidget()
            row_w.setStyleSheet("background: transparent; border: none;")
            rl = QHBoxLayout(row_w)
            rl.setContentsMargins(0, 2, 0, 2)
            rl.setSpacing(10)
            nl = QLabel(entry["artist"])
            nl.setFixedWidth(180)
            nl.setStyleSheet("color: #E5E7EB; font-size: 12.5px; font-weight: 600; border: none;")
            bar = QProgressBar()
            bar.setRange(0, 100)
            bar.setValue(int(round(entry["pct"])))
            bar.setTextVisible(False)
            bar.setFixedHeight(8)
            bar.setStyleSheet(
                "QProgressBar { background: rgba(255,255,255,0.08); border: none; border-radius: 4px; }"
                "QProgressBar::chunk { background: #2563EB; border-radius: 4px; }"
            )
            pl = QLabel(f"{int(round(entry['pct']))}% ({entry['heard']}/{entry['total']})")
            pl.setFixedWidth(100)
            pl.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
            pl.setStyleSheet("color: #94A3B8; font-family: Consolas, monospace; font-size: 11.5px; border: none;")
            rl.addWidget(nl, 0)
            rl.addWidget(bar, 1)
            rl.addWidget(pl, 0)
            self.disco_stats_lay.addWidget(row_w)

    def _on_day_clicked(self, iso_day: str) -> None:
        self._selected_iso_day = iso_day or datetime.now().date().isoformat()
        self._render_day_detail(self._selected_iso_day)

    def _refresh_recent_cards(self) -> None:
        # Блок «Недавно добавленные» полностью убран из раздела «СТАТИСТИКА»
        return

    def _delete_rating_hist_entry(self, rec_id: int) -> None:
        if rec_id <= 0:
            return
        ans = QMessageBox.question(
            self,
            "Удаление записи",
            "Действительно удалить запись об изменении оценки?",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No,
        )
        if ans != QMessageBox.StandardButton.Yes:
            return
        try:
            conn = sqlite3.connect(str(self.host._stats_db_path))
            conn.execute("DELETE FROM rating_history WHERE id = ?", (rec_id,))
            conn.commit()
            conn.close()
        except Exception:
            pass
        self._refresh_recent_cards()
        if self._selected_iso_day:
            self._render_day_detail(self._selected_iso_day)

    def _render_day_detail(self, iso_day: str) -> None:
        while self.day_detail_lay.count():
            it = self.day_detail_lay.takeAt(0)
            w = it.widget()
            if w is not None:
                w.deleteLater()
            elif it.layout() is not None:
                sub = it.layout()
                while sub.count():
                    si = sub.takeAt(0)
                    if si.widget():
                        si.widget().deleteLater()
        if not iso_day:
            self.day_detail_box.hide()
            return
        try:
            dt = datetime.fromisoformat(iso_day).date()
            start_ts = int(datetime(dt.year, dt.month, dt.day, 0, 0, 0).timestamp())
            end_ts = start_ts + 86400
            conn = sqlite3.connect(str(self.host._stats_db_path))
            plays = conn.execute(
                "SELECT track_path, title, artist, album, duration FROM play_events "
                "WHERE played_at >= ? AND played_at < ? ORDER BY played_at DESC LIMIT 40",
                (start_ts, end_ts),
            ).fetchall()
            ratings = conn.execute(
                "SELECT id, kind, target, old_score, new_score, changed_at FROM rating_history "
                "WHERE changed_at >= ? AND changed_at < ? ORDER BY changed_at ASC, id ASC LIMIT 80",
                (start_ts, end_ts),
            ).fetchall()
            conn.close()
        except Exception:
            plays, ratings = [], []

        hdr_row = QHBoxLayout()
        hdr = QLabel(f"Активность за {iso_day}  ·  прослушано: {len(plays)}  ·  оценено: {len(ratings)}")
        hdr.setStyleSheet("font-size: 13px; font-weight: 600; color: #F1F5F9; border: none; background: transparent;")
        hdr_row.addWidget(hdr, 1)
        for fk, flbl in [
            ("all", "Все"),
            ("tracks", "Треки"),
            ("albums", "Альбомы"),
            ("soundtracks", "Саундтреки"),
            ("discographies", "Дискографии"),
            ("rated", "Оценённые"),
        ]:
            fb = QPushButton(flbl)
            fb.setCursor(Qt.CursorShape.PointingHandCursor)
            active = (self._day_filter == fk)
            fb.setStyleSheet(
                f"QPushButton {{ background: {'#2563EB' if active else 'rgba(255,255,255,0.06)'}; "
                f"color: {'#FFFFFF' if active else '#CBD5E1'}; border: none; "
                "border-radius: 6px; padding: 4px 12px; font-size: 11.5px; font-weight: 600; }"
                "QPushButton:hover { background: " + ("#3B82F6" if active else "rgba(255,255,255,0.12)") + "; }"
            )
            fb.clicked.connect(lambda _=False, k=fk: (setattr(self, "_day_filter", k), self._render_day_detail(iso_day)))
            hdr_row.addWidget(fb)
        self.day_detail_lay.addLayout(hdr_row)

        by_path = {t.path: t for t in self.host.tracks}
        # Собираем ВСЕ изменения оценок цепочкой (старое -> новое) по порядку, НЕ перезаписывая предыдущие!
        track_rating_chain: Dict[str, List[Tuple[int, int, int, int]]] = {}
        album_rating_chain: Dict[str, List[Tuple[int, int, int, int]]] = {}
        for row_id, kind, target, old_s, new_s, ch_ts in ratings:
            tup = (int(row_id or 0), int(old_s or 0), int(new_s or 0), int(ch_ts or 0))
            if kind == "album":
                album_rating_chain.setdefault(target, []).append(tup)
            else:
                track_rating_chain.setdefault(target, []).append(tup)

        def _confirm_delete_rating_change(rec_id: int) -> None:
            self._delete_rating_hist_entry(rec_id)

        def add_day_row(
            cov_path: str,
            title: str,
            sub: str,
            score: int,
            dur_sec: float,
            is_album: bool = False,
            rating_changes: Optional[List[Tuple[int, int, int, int]]] = None,
            album_key: str = "",
            extra_right: str = "",
        ) -> None:
            rf = _TrackRowFrame(cov_path or "")
            rf.setFrameShape(QFrame.Shape.NoFrame)
            rf.setFixedHeight(54)
            rf.setCursor(Qt.CursorShape.PointingHandCursor)
            rf.setStyleSheet(
                "QFrame { background: rgba(255,255,255,0.03); border: none; border-radius: 8px; }"
                "QFrame:hover { background: rgba(255,255,255,0.06); }"
            )
            if is_album and album_key:
                rf.clicked.connect(lambda kk=album_key: QTimer.singleShot(0, lambda k0=kk: (setattr(self.host, "selected_album_key", k0), self.host._switch_view("album"))))
            elif cov_path:
                rf.clicked.connect(lambda pp=cov_path: QTimer.singleShot(0, lambda p0=pp: self.host._play_path_if_exists(p0)))
            rl = QHBoxLayout(rf)
            rl.setContentsMargins(10, 6, 12, 6)
            rl.setSpacing(8)
            cov = QLabel()
            cov.setFixedSize(40, 40)
            cov.setStyleSheet("background: transparent; border: none;")
            if cov_path:
                pm = self._get_hq_cover(cov_path, 80)
                if pm and not pm.isNull():
                    cov.setPixmap(make_square_rounded_pixmap(pm, 40, 6.0))
            else:
                cov.setPixmap(make_square_rounded_pixmap(None, 40, 6.0))
            rl.addWidget(cov, 0)
            col = QVBoxLayout()
            col.setSpacing(1)
            tl = QLabel(title)
            tl.setStyleSheet("color: #F8FAFC; font-size: 12.5px; font-weight: 600; border: none; background: transparent;")
            sl = QLabel(("Альбом · " if is_album else "") + sub)
            sl.setStyleSheet("color: #94A3B8; font-size: 11px; border: none; background: transparent;")
            col.addWidget(tl)
            col.addWidget(sl)
            rl.addLayout(col, 1)

            # Все бейджи изменений оценки в ряд слева от итоговой оценки: [★ 7 → ★ 9 ×] [★ 9 → ★ 5 ×] [★ 5]
            for rid, old_s, new_s, ch_ts in (rating_changes or []):
                if old_s > 0 and old_s != new_s and new_s > 0:
                    chg_badge = _RatingChangeBadge(old_s, new_s, ch_ts)
                    chg_badge.deleteRequested.connect(lambda r_id=rid: _confirm_delete_rating_change(r_id))
                    rl.addWidget(chg_badge, 0)
            if score > 0:
                fg, bg, _bd = rating_palette(score)
                rb = QLabel(f"★ {score}")
                rb.setFixedSize(48, 24)
                rb.setAlignment(Qt.AlignmentFlag.AlignCenter)
                rb.setStyleSheet(
                    f"QLabel {{ background: {bg}; color: {fg}; border: none; "
                    "border-radius: 6px; font-size: 11.5px; font-weight: 700; }}"
                )
                rl.addWidget(rb, 0)
            right_txt = extra_right if extra_right else (format_time_sec(dur_sec) if dur_sec > 0 else "")
            if right_txt:
                dl = QLabel(right_txt)
                dl.setMinimumWidth(44)
                dl.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
                dl.setStyleSheet("color: #94A3B8; font-family: Consolas, monospace; font-size: 11.5px; border: none; background: transparent;")
                rl.addWidget(dl, 0)
            self.day_detail_lay.addWidget(rf)

        shown_any = False
        rendered_tracks = set()
        flt = self._day_filter
        if flt in ("all", "tracks"):
            for tp, ttl, art, alb, dur in plays:
                if tp in rendered_tracks:
                    continue
                rendered_tracks.add(tp)
                ch_list = track_rating_chain.get(tp, [])
                sc = ch_list[-1][2] if ch_list else self.host.track_ratings.get(tp, 0)
                add_day_row(
                    tp,
                    f"{ttl or 'Трек'} — {art or ''}",
                    alb or "Сингл",
                    sc,
                    float(dur or 0),
                    rating_changes=ch_list,
                )
                shown_any = True
                if len(rendered_tracks) >= 15:
                    break

        if flt == "albums":
            alb_groups_day: Dict[str, dict] = {}
            for tp, ttl, art, alb, dur in plays:
                if not alb:
                    continue
                meta = by_path.get(tp)
                ak = make_album_key((meta.album_artist or meta.artist) if meta else (art or ""), alb)
                entry = alb_groups_day.setdefault(ak, {
                    "key": ak,
                    "album": alb,
                    "artist": (meta.album_artist or meta.artist) if meta else (art or ""),
                    "cov": tp,
                    "plays": 0,
                    "dur": 0.0,
                    "tracks": set(),
                })
                entry["plays"] += 1
                entry["dur"] += float(dur or 0)
                entry["tracks"].add(tp)
            for ak, g in alb_groups_day.items():
                ch_list = album_rating_chain.get(ak, [])
                sc = ch_list[-1][2] if ch_list else self.host.album_ratings.get(ak, 0)
                tr_cnt = len(g["tracks"])
                add_day_row(
                    g["cov"],
                    g["album"],
                    f"{g['artist']} · {plural_tracks(tr_cnt)}",
                    sc,
                    g["dur"],
                    is_album=True,
                    rating_changes=ch_list,
                    album_key=ak,
                    extra_right=f"{g['plays']} просл.",
                )
                shown_any = True
            for ak, ch_list in list(album_rating_chain.items()):
                if ak in alb_groups_day or not ch_list:
                    continue
                atr = self.host._album_tracks_for_key(ak)
                cov_p = atr[0].path if atr else ""
                title = atr[0].album if atr else ak.split("||")[-1]
                sub = (atr[0].album_artist or atr[0].artist) if atr else ak.split("||")[0]
                add_day_row(
                    cov_p,
                    title or "Альбом",
                    f"{sub} · {plural_tracks(len(atr))}" if atr else sub,
                    ch_list[-1][2],
                    0.0,
                    is_album=True,
                    rating_changes=ch_list,
                    album_key=ak,
                )
                shown_any = True

        if flt in ("all", "rated"):
            for tp, ch_list in list(track_rating_chain.items()):
                if tp in rendered_tracks or not ch_list:
                    continue
                rendered_tracks.add(tp)
                meta = by_path.get(tp)
                add_day_row(
                    tp,
                    meta.title if meta else os.path.basename(tp),
                    meta.artist if meta else "Оценка трека",
                    ch_list[-1][2],
                    float(meta.duration_sec if meta else 0.0),
                    rating_changes=ch_list,
                )
                shown_any = True

            for ak, ch_list in list(album_rating_chain.items()):
                if not ch_list:
                    continue
                atr = self.host._album_tracks_for_key(ak)
                cov_p = atr[0].path if atr else ""
                title = atr[0].album if atr else ak.split("||")[-1]
                sub = (atr[0].album_artist or atr[0].artist) if atr else ak.split("||")[0]
                add_day_row(
                    cov_p,
                    title or "Альбом",
                    sub or "",
                    ch_list[-1][2],
                    0.0,
                    is_album=True,
                    rating_changes=ch_list,
                    album_key=ak,
                )
                shown_any = True

        if flt == "soundtracks":
            # Строго по тегу genre (Soundtrack / Soundrack / Саундтрек), без угадывания по названию альбома
            st_rows = []
            st_total_sec = 0.0
            try:
                conn_st = sqlite3.connect(str(self.host._stats_db_path))
                all_plays_st = conn_st.execute(
                    "SELECT track_path, title, artist, album, duration FROM play_events ORDER BY played_at DESC LIMIT 2000"
                ).fetchall()
                conn_st.close()
            except Exception:
                all_plays_st = []
            st_groups: Dict[str, dict] = {}
            for tp, ttl, art, alb, dur in all_plays_st:
                meta_st = by_path.get(tp)
                if not meta_st or (not getattr(meta_st, "is_soundtrack", False) and _normalize_genre(meta_st.genre) != "Саундтрек"):
                    continue
                d_val = float(dur or meta_st.duration_sec or 0.0)
                st_total_sec += d_val
                g_entry = st_groups.setdefault(tp, {
                    "path": tp,
                    "title": meta_st.title or ttl or os.path.basename(tp),
                    "artist": meta_st.artist or art or "",
                    "album": meta_st.album or alb or "Саундтрек",
                    "plays": 0,
                    "dur": 0.0,
                })
                g_entry["plays"] += 1
                g_entry["dur"] += d_val
            st_rows = sorted(st_groups.values(), key=lambda x: x["dur"], reverse=True)
            mins_st = int(round(st_total_sec / 60.0))
            st_hdr = QLabel(f"Саундтреки (строго по тегу genre): {len(st_rows)} трек. · общее время: {mins_st // 60} ч {mins_st % 60} мин" if mins_st >= 60 else f"Саундтреки (строго по тегу genre): {len(st_rows)} трек. · общее время: {mins_st} мин")
            st_hdr.setStyleSheet("color: #F8FAFC; font-size: 12px; font-weight: 600; border: none; padding: 2px 0;")
            self.day_detail_lay.addWidget(st_hdr)
            for sr in st_rows[:30]:
                add_day_row(
                    sr["path"],
                    f"{sr['title']} — {sr['artist']}",
                    sr["album"],
                    self.host.track_ratings.get(sr["path"], 0),
                    sr["dur"],
                    extra_right=f"{sr['plays']} просл.",
                )
                shown_any = True

        if flt == "discographies":
            prog_all = self.host._compute_discography_progress()
            completed_discos = [e for e in prog_all if e.get("total", 0) > 0 and e.get("pct", 0.0) >= 99.9]
            dc_hdr = QLabel(f"Завершено дискографий: {len(completed_discos)} из {len(prog_all)}")
            dc_hdr.setStyleSheet(
                f"color: {'#4ADE80' if completed_discos else '#93C5FD'}; font-size: 12.5px; font-weight: 700; border: none; padding: 2px 0;"
            )
            self.day_detail_lay.addWidget(dc_hdr)
            for de in completed_discos:
                first_tr = de["albums"][0]["tracks"][0] if (de.get("albums") and de["albums"][0].get("tracks")) else None
                dc_row = QFrame(self.day_detail_box)
                dc_row.setStyleSheet("QFrame { background: rgba(22,163,74,0.12); border: 1px solid rgba(74,222,128,0.22); border-radius: 8px; }")
                dc_row.setCursor(Qt.CursorShape.PointingHandCursor)
                dc_l = QHBoxLayout(dc_row)
                dc_l.setContentsMargins(12, 8, 12, 8)
                dc_l.setSpacing(10)
                dn = QLabel(de["artist"], dc_row)
                dn.setStyleSheet("color: #F8FAFC; font-size: 13px; font-weight: 700; border: none; background: transparent;")
                ds = QLabel(f"{de['heard']} / {de['total']} треков (без Skip) · 100%", dc_row)
                ds.setStyleSheet("color: #4ADE80; font-family: Consolas, monospace; font-size: 11.5px; font-weight: 600; border: none; background: transparent;")
                dc_l.addWidget(dn, 1)
                dc_l.addWidget(ds, 0)
                dc_row.mousePressEvent = lambda ev, _a=de["artist"]: self.host._open_artist_page(_a) if ev.button() == Qt.MouseButton.LeftButton else None
                self.day_detail_lay.addWidget(dc_row)
                shown_any = True
            if not completed_discos and prog_all:
                in_prog = sorted(prog_all, key=lambda x: x.get("pct", 0.0), reverse=True)[:5]
                hint_ip = QLabel("В процессе (в зачёт идут только строго 100% без Skip):", self.day_detail_box)
                hint_ip.setStyleSheet("color: #94A3B8; font-size: 11.5px; border: none; padding-top: 4px;")
                self.day_detail_lay.addWidget(hint_ip)
                for ip in in_prog:
                    ip_l = QLabel(f"{ip['artist']} — {int(round(ip['pct']))}% ({ip['heard']} / {ip['total']})", self.day_detail_box)
                    ip_l.setStyleSheet("color: #CBD5E1; font-family: Consolas, monospace; font-size: 11.5px; border: none; padding-left: 4px;")
                    self.day_detail_lay.addWidget(ip_l)
                    shown_any = True

        if not shown_any:
            empty_msgs = {
                "all": "В этот день записей о прослушиваниях и оценках нет.",
                "tracks": "В этот день прослушанных треков не было.",
                "albums": "В этот день прослушанных альбомов не было.",
                "rated": "В этот день оценок не было.",
                "soundtracks": "Прослушанных треков с тегом genre = Soundtrack / Саундтрек пока нет.",
                "discographies": "Папки дискографий не добавлены. Откройте вкладку «ДИСКОГРАФИИ».",
            }
            em = QLabel(empty_msgs.get(flt, "Данных за этот день нет."))
            em.setStyleSheet("color: #94A3B8; font-size: 12px; border: none; padding: 6px 0;")
            self.day_detail_lay.addWidget(em)
        self.day_detail_box.show()

    def _reset_stats(self) -> None:
        if not dark_confirm_dialog(
            self,
            "Сбросить статистику",
            "Действительно удалить всю историю прослушиваний и оценок? Это действие нельзя отменить.",
            "Сбросить",
            "Отмена",
        ):
            return
        try:
            conn = sqlite3.connect(str(self.host._stats_db_path))
            conn.execute("DELETE FROM play_events")
            conn.execute("DELETE FROM rating_history")
            conn.commit()
            conn.close()
        except Exception:
            pass
        self._selected_iso_day = ""
        self.refresh()

    def _export_collage_png(self) -> None:
        dim = self.collage_size_combo.currentIndex() + 3
        pm = self._render_collage_pixmap(dim)
        prefix = "tracks_collage" if self._collage_mode == "tracks" else "album_collage"
        out_path, _ = QFileDialog.getSaveFileName(self, "Сохранить коллаж", f"{prefix}_{dim}x{dim}.png", "PNG Image (*.png)")
        if out_path:
            pm.save(out_path, "PNG")


class DopamineSpekWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("Dopamine Spek Player")
        self.resize(1380, 820)
        self.setMinimumSize(1020, 620)

        self.tracks: List[TrackMeta] = []
        self.filtered_tracks: List[TrackMeta] = []
        self.queue: List[TrackMeta] = []
        self.queue_repeat_counts: Dict[str, int] = {}
        self.play_source: str = "library"
        self.playing_repeat_step: int = 1
        self.custom_orders: Dict[str, List[str]] = {}
        self.playlists: Dict[str, dict] = {}
        self.custom_sections: List[Dict[str, str]] = []
        self.tab_order: List[str] = ["tracks", "stats", "discographies", "spek", "directcut", "playlists", "ratings", "listenlater", "settings"]
        self.hidden_tabs: List[str] = []
        self.show_right_info_tabs: bool = False
        self._selected_tab_key: str = "tracks"
        self.sidebar_collapsed: bool = False
        self.sidebar_filter: str = "all"  # "all" | "recent_added" | "recent_played"
        self.grid_category: str = "tracks"  # "tracks" | "artists" | "albums"
        self.lyrics_map: Dict[str, str] = {}
        self.auto_lyrics_enabled: bool = False  # По стандарту выключено (нулевая нагрузка)
        self.lyrics_target_lang: str = "ru"
        self.lyrics_display_mode: str = "original"  # "original" | "translation" | "dual"
        self.lyrics_cache: Dict[str, dict] = {}
        self.lyrics_offset_map: Dict[str, float] = {}
        self._lyrics_inflight: set = set()
        self._trans_inflight: set = set()
        self._track_by_path_idx: Dict[str, TrackMeta] = {}
        self._album_peers_idx: Dict[str, List[str]] = {}
        self._tracks_idx_len: int = -1
        self._last_queue_sig = None
        self._artist_photo_files_idx: Optional[Dict[str, Path]] = None
        self._tab_before_lyrics: str = "tracks"
        self._lyrics_signals = _LyricsSignals(self)
        self._lyrics_signals.lyricsReady.connect(self._on_lyrics_ready)
        self._lyrics_signals.translationReady.connect(self._on_translation_ready)
        self.custom_tags: Dict[str, List[str]] = {}
        self.youtube_links: Dict[str, str] = {}
        self.youtube_checked: Dict[str, str] = {}
        self.youtube_clips_enabled: bool = False  # По умолчанию выключено
        self._yt_thread: Optional[YouTubeSearchThread] = None
        self._artist_photo_cache_dir: Path = Path(ARTIST_PHOTOS_DIR)
        self._artist_photo_cache_dir.mkdir(parents=True, exist_ok=True)
        # Кэш декодированных обложек и фото артистов в оперативной памяти + флаги ленивой перестройки
        self.memory_pixmap_cache: Dict[str, QPixmap] = {}
        self._library_dirty: bool = True
        self._table_dirty: bool = True
        self._last_table_sig = None
        self._artist_albums_map: Dict[str, List[TrackMeta]] = {}
        self._yt_icon_cached: Optional[QIcon] = None
        self._save_lock = threading.Lock()
        self._save_debounce_timer = QTimer(self)
        self._save_debounce_timer.setSingleShot(True)
        self._save_debounce_timer.setInterval(2500)
        self._save_debounce_timer.timeout.connect(self._flush_state_async)
        self._search_debounce_timer = QTimer(self)
        self._search_debounce_timer.setSingleShot(True)
        self._search_debounce_timer.setInterval(180)
        self._search_debounce_timer.timeout.connect(self._on_search_debounced)
        self._active_album_queue: List[TrackMeta] = []
        self._active_album_key: str = ""
        self._last_wall_tick: float = 0.0
        # Сохраняем уже скачанные портреты артистов в artist_photos навсегда (только создаём маркер)
        strict_marker = self._artist_photo_cache_dir / ".v4_strict_portraits"
        if not strict_marker.exists():
            try:
                strict_marker.write_text("deezer+theaudiodb+itunes+mb-wiki-v4", encoding="utf-8")
            except Exception:
                pass
        self._active_artist_queue: List[TrackMeta] = []
        self._listening_progress: Dict[str, dict] = {}
        self._progress_lock = threading.Lock()
        self._last_progress_save_mono: float = 0.0
        self._pending_seek_ms: Optional[int] = None
        self._expanded_disco_albums: set = set()
        QThreadPool.globalInstance().setMaxThreadCount(12)
        self.discography_folders: List[str] = []
        self.discography_singles_folders: List[str] = []
        self.discography_ep_folders: List[str] = []
        self.discography_live_folders: List[str] = []
        self.discography_instrumental_folders: List[str] = []
        self.discography_extras_folders: List[str] = []  # legacy migration holder
        self.local_music_folder: str = ""
        self.online_mode_enabled: bool = False  # По умолчанию выключено (нулевая нагрузка)
        self.deezer_tg_enabled: bool = False    # По умолчанию выключено (нулевая нагрузка)
        self.deezer_tg_api_id: str = ""
        self.deezer_tg_api_hash: str = ""
        self.deezer_tg_phone: str = ""
        self._online_db = OnlineLibraryDB(get_app_dir() / "library.db")
        self._online_search_thread: Optional[YtDlpSearchThread] = None
        self._online_stream_thread: Optional[YtDlpStreamUrlThread] = None
        self._online_install_thread: Optional[YtDlpInstallThread] = None
        self._online_stream_cache: Dict[str, str] = {}
        self._online_search_cache: Dict[str, List[TrackMeta]] = {}
        self._online_saved_ids: set = set()
        self._online_preload_inflight: set = set()
        self._online_search_results: List[TrackMeta] = []
        self._online_search_in_progress: bool = False
        self._online_search_query_last: str = ""
        self._online_cover_dir: Path = get_app_dir() / ".online_covers"
        self._online_cover_inflight: set = set()
        self._online_cover_signals = _OnlineCoverSignals(self)
        self._online_cover_signals.coverReady.connect(self._on_online_cover_ready)
        self._online_update_checked: bool = False
        self._stats_write_lock = threading.Lock()
        self._stats_write_queue: List[tuple] = []
        self._stats_writer_running: bool = False
        self._heard_paths_cache: set = set()
        self._heard_keys_cache: set = set()
        self._heard_cache_loaded: bool = False
        self._disco_progress_cache: Optional[List[dict]] = None
        self._track_by_norm_path_idx: Dict[str, TrackMeta] = {}
        self._albums_by_key_idx: Dict[str, List[TrackMeta]] = {}
        self._artists_by_key_idx: Dict[str, List[TrackMeta]] = {}
        self.track_tag_ratings: Dict[str, int] = {}
        self.stats_collection_enabled: bool = True
        self.lastfm_enabled: bool = False
        self.lastfm_username: str = ""
        self.lastfm_api_key: str = ""
        self.lastfm_api_secret: str = ""
        self.lastfm_session_key: str = ""
        self._lastfm_scrobbled_for_path: str = ""
        self._lastfm_signals = _LastFmSignals(self)
        self._lastfm_signals.authDone.connect(self._on_lastfm_auth_done)
        self._disco_dirty: bool = True
        self._disco_loaded_once: bool = False
        self._raw_now_title: str = "Выберите трек"
        self._raw_now_artist: str = "Добавьте папку или аудиофайлы"
        self._artist_eq_widgets: List[LiveEqualizerWidget] = []
        self._artist_num_widgets: List[Tuple[str, QLabel, LiveEqualizerWidget]] = []
        self._artist_photo_threads: List[ArtistPhotoThread] = []
        self._artist_photo_inflight: set = set()
        self._artist_photo_pool = QThreadPool(self)
        self._artist_photo_pool.setMaxThreadCount(10)
        self._artist_photo_signals = _ArtistPhotoSignals(self)
        self._artist_photo_signals.photoReady.connect(self._on_artist_photo_ready)
        self._artist_photo_signals.finished.connect(lambda n: self._artist_photo_inflight.discard(_artist_photo_key(n)))
        self._artist_card_refs: Dict[str, Any] = {}
        self._artists_card_refs: Dict[str, Any] = {}
        self._albums_card_refs: List[dict] = []
        self._album_card_pm_cache: Dict[str, QPixmap] = {}
        self._view_dirty: Dict[str, bool] = {"tracks": True, "artists": True, "albums": True}
        self._view_sigs: Dict[str, Any] = {"tracks": None, "artists": None, "albums": None}
        self._view_counts: Dict[str, str] = {"tracks": "0 Треков", "artists": "0 Исполнителей", "albums": "0 Альбомов"}
        self._artist_displayed_album_key: str = ""
        self._artist_row_refs: List[dict] = []
        self._stats_dirty: bool = True
        self._stats_loaded_once: bool = False
        self._playlists_dirty: bool = True
        self._ratings_dirty: bool = True
        self._listenlater_dirty: bool = True
        self._spek_loaded_once: bool = False
        self._dc_loaded_once: bool = False
        self._pop_guard_token: int = 0
        self._library_cache_lock = threading.Lock()
        self._library_sync_signals = _LibrarySyncSignals(self)
        self._library_sync_signals.synced.connect(self._on_background_library_synced)
        self._local_scan_signals = _LibrarySyncSignals(self)
        self._local_scan_signals.synced.connect(self._on_bg_folder_scan_finished)
        self._last_played_ts_cache: Dict[str, int] = {}
        self._last_played_ts_dirty: bool = True
        self._placeholder_icons: Dict[int, QIcon] = {}
        self._visible_cover_timer = QTimer(self)
        self._visible_cover_timer.setSingleShot(True)
        self._visible_cover_timer.setInterval(40)
        self._visible_cover_timer.timeout.connect(self._load_visible_table_covers)
        self._last_ui_pos_update: float = 0.0
        self._table_row_by_path: Dict[str, int] = {}
        self._album_card_refs: List[dict] = []
        self._cat_grid_kind: str = ""
        self._cat_grid_scale: str = ""
        self.spek_enabled: bool = True
        self.directcut_enabled: bool = True
        self.remember_prev_track_enabled: bool = False
        self._prev_resume_info: Optional[Tuple[str, str, int]] = None
        self._artist_prev_album_idx: int = 0
        self.tracked_folders: List[str] = []
        self.trash_enabled: bool = False
        self.trash_items: List[Dict[str, str]] = []
        self.listen_later_auto_remove: bool = False
        self._ll_completed_paths: set = set()
        self.stats_threshold_enabled: bool = True  # По умолчанию включено
        self.stats_threshold_mode: str = "percent"  # "percent" | "seconds"
        self.stats_threshold_value: int = 50
        self._play_logged_for_path: str = ""
        self._play_acc_ms: int = 0
        self._last_pos_tick_ms: int = 0
        self.fft_size: int = 2048
        self.max_analyze_seconds: int = 60
        self.show_cutoff_line: bool = True
        self.battle_of_year_enabled: bool = False
        self.youtube_badges_enabled: bool = False
        self.active_tab: str = "tracks"
        self.cover_cache: Dict[str, QPixmap] = {}
        self.current_index = -1
        self.current_playing_path: Optional[str] = None
        self.scale_mode = "medium"
        self.search_scope = "all"
        self.shuffle_enabled = False
        self.repeat_target = 0  # 0 = off, 1..99 = count, -1 = infinite (∞)
        self.last_repeat_target = 1  # Restored when re-enabling repeat from 0
        self.repeat_step = 0
        self.is_muted = False
        self.last_volume = 75
        self._seek_lock_until = 0.0
        self._seek_gen = 0
        self.analyze_thread: Optional[SpekAnalyzeThread] = None
        self.norm_thread: Optional[NormalizerGainThread] = None

        # New persistent state
        self.track_ratings: Dict[str, int] = {}
        self.album_ratings: Dict[str, int] = {}
        self.skipped_tracks: set = set()
        self.listen_later: List[Dict[str, str]] = []  # [{"key", "artist", "album"}]
        self.selected_album_key: Optional[str] = None
        self._selected_track_by_album: Dict[str, str] = {}
        self.normalizer_enabled: bool = False
        self.normalizer_target_db: float = -14.0  # fixed internal target
        self.album_chain_enabled: bool = False
        self.directcut_save_mode: str = "ask"  # "ask" | "replace" | "copy"
        self.loudness_gain_cache: Dict[str, float] = {}
        self._artist_card_refs: Dict[str, _ArtistPosterCard] = {}
        self._folder_sig_cache: Dict[str, tuple] = {}
        self.device_volumes: Dict[str, int] = {}
        self.last_output_id: str = ""
        self.last_session: Dict[str, object] = {}
        self.master_volume: int = 75
        self._pending_restore_pos_ms: Optional[int] = None
        self._pending_restore_autoplay: bool = False
        self.ratings_filter: str = "all"  # "all" | "tracks" | "albums"
        self.mini_player: Optional[MiniPlayerWindow] = None
        self.pip_window: Optional[PiPCoverWindow] = None
        self._fade_timer: Optional[QTimer] = None
        self._fade_step: int = 0
        self._stats_db_path: Path = DATA_FILE.parent / "dopamine_stats.db"
        self._init_stats_db()

        self.media_devices = QMediaDevices(self)
        self.media_devices.audioOutputsChanged.connect(self._on_audio_outputs_changed)

        self.audio_output = QAudioOutput()
        self.last_output_id = bytes(self.audio_output.device().id()).decode("utf-8", errors="ignore")
        self.audio_output.setVolume(0.75)
        self.player = QMediaPlayer()
        self.player.setAudioOutput(self.audio_output)
        self.player.positionChanged.connect(self._on_pos_changed)
        self.player.durationChanged.connect(self._on_dur_changed)
        self.player.mediaStatusChanged.connect(self._on_media_status)
        self.player.playbackStateChanged.connect(self._on_state_changed)

        self._apply_styles()
        self._build_ui()
        self._load_state()
        self._sync_settings_ui()
        self._rebuild_nav()
        self._switch_view(self.active_tab)
        self._refresh_table()
        self._session_save_timer = QTimer(self)
        self._session_save_timer.setInterval(3000)
        self._session_save_timer.timeout.connect(self._save_session_if_playing)
        self._session_save_timer.start()
        self._folder_watch_timer = QTimer(self)
        self._folder_watch_timer.setInterval(3500)
        self._folder_watch_timer.timeout.connect(self._poll_tracked_folders)
        self._folder_watch_timer.start()
        QTimer.singleShot(60, self._preload_artist_photos)
        QTimer.singleShot(80, self._prewarm_tracks_tab)
        QTimer.singleShot(250, self._start_background_library_sync)

    def _prewarm_tracks_tab(self) -> None:
        """Быстро подгружает видимые мини-обложки таблицы без блокирующего чтения 80+ файлов на старте."""
        try:
            if not self.tracks:
                return
            self._schedule_visible_table_covers()
            if hasattr(self, "count_label"):
                self.count_label.setText(self._view_counts.get(self.grid_category, f"{len(self.filtered_tracks)} Треков"))
        except Exception:
            pass

    def _get_cover_placeholder_icon(self, sz: int) -> QIcon:
        ic = self._placeholder_icons.get(sz)
        if ic is None:
            ic = QIcon(make_square_rounded_pixmap(None, sz, 6.0))
            self._placeholder_icons[sz] = ic
        return ic

    def _schedule_visible_table_covers(self) -> None:
        if hasattr(self, "_visible_cover_timer"):
            self._visible_cover_timer.start()

    def _load_visible_table_covers(self) -> None:
        """Лениво подгружает обложки только для строк, реально видимых в viewport таблицы."""
        if not hasattr(self, "table") or self.grid_category != "tracks":
            return
        row_cnt = self.table.rowCount()
        if row_cnt <= 0:
            return
        vp = self.table.viewport()
        vp_h = max(1, vp.height())
        first_r = self.table.rowAt(0)
        if first_r < 0:
            first_r = 0
        last_r = self.table.rowAt(vp_h - 1)
        if last_r < 0:
            last_r = min(row_cnt - 1, first_r + 24)
        start = max(0, first_r - 3)
        end = min(row_cnt - 1, last_r + 3)
        self.table.setUpdatesEnabled(False)
        try:
            for r in range(start, end + 1):
                it = self.table.item(r, 0)
                if it is None or it.data(Qt.ItemDataRole.UserRole + 1):
                    continue
                path = it.data(Qt.ItemDataRole.UserRole)
                if not path:
                    continue
                pm = self.cover_cache.get(path)
                if pm is None:
                    meta_c = self._get_track_by_path(path)
                    if meta_c is not None and getattr(meta_c, "is_online", False):
                        self._schedule_online_cover_download(meta_c)
                        continue
                    pm = extract_cover_pixmap(path, 76)
                    if len(self.cover_cache) >= _LRU_LIMIT:
                        try:
                            self.cover_cache.pop(next(iter(self.cover_cache)))
                        except Exception:
                            pass
                    self.cover_cache[path] = pm
                it.setIcon(QIcon(pm))
                it.setData(Qt.ItemDataRole.UserRole + 1, True)
        finally:
            self.table.setUpdatesEnabled(True)

    def _save_library_cache_async(self, records: Optional[Dict[str, dict]] = None) -> None:
        def _worker(snapshot: Dict[str, dict]) -> None:
            with self._library_cache_lock:
                try:
                    tmp = LIBRARY_CACHE_FILE.with_suffix(".json.tmp")
                    tmp.write_text(json.dumps(snapshot, ensure_ascii=False), encoding="utf-8")
                    os.replace(tmp, LIBRARY_CACHE_FILE)
                except Exception:
                    pass
        if records is None:
            records = {}
            for t in list(self.tracks):
                try:
                    mt = os.path.getmtime(t.path) if os.path.exists(t.path) else 0.0
                except Exception:
                    mt = 0.0
                records[t.path] = _track_meta_to_cache_dict(t, mt)
        threading.Thread(target=_worker, args=(records,), daemon=True).start()

    def _start_background_library_sync(self) -> None:
        """Проверяет новые/изменённые файлы в фоне после мгновенного открытия окна."""
        paths = [t.path for t in self.tracks]
        if not paths:
            return
        cached_map = dict(getattr(self, "_library_cache_mem", {}) or {})

        def _worker() -> None:
            updates: List[Tuple[str, TrackMeta, float]] = []
            new_cache: Dict[str, dict] = {}
            for p in paths:
                if not os.path.exists(p):
                    continue
                try:
                    st = os.stat(p)
                    mtime = float(st.st_mtime)
                    ctime = float(getattr(st, "st_ctime", mtime) or mtime)
                except Exception:
                    mtime, ctime = 0.0, 0.0
                old = cached_map.get(p)
                if (
                    isinstance(old, dict)
                    and abs(float(old.get("mtime") or 0.0) - mtime) < 0.01
                    and int(old.get("size_bytes") or 0) == int(st.st_size if mtime else 0)
                    and old.get("title")
                ):
                    new_cache[p] = old
                    continue
                try:
                    meta = read_track_meta(p)
                    meta.added_time = ctime
                    updates.append((p, meta, mtime))
                    new_cache[p] = _track_meta_to_cache_dict(meta, mtime)
                except Exception:
                    if isinstance(old, dict):
                        new_cache[p] = old
            if new_cache:
                self._save_library_cache_async(new_cache)
            if updates:
                self._library_sync_signals.synced.emit(updates)

        threading.Thread(target=_worker, daemon=True).start()

    def _on_background_library_synced(self, updates: list) -> None:
        if not updates:
            return
        by_path = {t.path: i for i, t in enumerate(self.tracks)}
        changed = False
        for p, meta, _mtime in updates:
            idx = by_path.get(p)
            if idx is not None:
                self.tracks[idx] = meta
                changed = True
            tk = make_track_tag_key(meta.artist, meta.album, meta.title)
            if meta.path not in self.track_ratings and tk in self.track_tag_ratings:
                self.track_ratings[meta.path] = self.track_tag_ratings[tk]
        if changed:
            self._library_dirty = True
            self._table_dirty = True
            self._view_dirty = {"tracks": True, "artists": True, "albums": True}
            self._disco_dirty = True
            self._stats_dirty = True
            if self.active_tab == "tracks":
                self._refresh_table()

    def _apply_styles(self) -> None:
        self.setStyleSheet("""
            QMainWindow, QWidget {
                background-color: #0B111E;
                color: #E5E7EB;
                font-family: "Segoe UI", Arial, sans-serif;
                font-size: 13px;
                outline: none;
            }
            QMainWindow::separator { width: 0; height: 0; }
            QPushButton { outline: none; }
            QPushButton#NavTab {
                background: transparent;
                color: #8F9AAB;
                border: none;
                border-bottom: 2px solid transparent;
                padding: 8px 12px;
                font-size: 11px;
                font-weight: 600;
                letter-spacing: 0.4px;
            }
            QPushButton#NavTab:hover { color: #FFFFFF; }
            QPushButton#NavTab[active="true"] {
                color: #FFFFFF;
                border-bottom: 2px solid #3B82F6;
                padding: 8px 12px;
                font-weight: 600;
            }
            QPushButton#DarkBtn {
                background-color: rgba(255, 255, 255, 0.06);
                color: #E5E7EB;
                border: 1px solid rgba(255, 255, 255, 0.08);
                border-radius: 9px;
                padding: 6px 12px;
            }
            QPushButton#DarkBtn:hover {
                background-color: rgba(255, 255, 255, 0.11);
                color: #FFFFFF;
            }
            QListWidget {
                background-color: #131C2E;
                border: 1px solid rgba(255,255,255,0.07);
                border-radius: 12px;
                padding: 6px;
                outline: none;
            }
            QListWidget::item {
                padding: 9px 12px;
                border-radius: 8px;
                margin: 2px 0;
            }
            QListWidget::item:hover { background-color: rgba(255,255,255,0.06); }
            QListWidget::item:selected { background-color: rgba(59,130,246,0.22); color: #FFFFFF; }
            QPushButton#BlueBtn {
                background: qlineargradient(x1:0, y1:0, x2:1, y2:0, stop:0 #3B82F6, stop:1 #2563EB);
                border: none;
                border-radius: 9px;
                color: #FFFFFF;
                font-weight: 600;
            }
            QPushButton#BlueBtn:hover {
                background: qlineargradient(x1:0, y1:0, x2:1, y2:0, stop:0 #4F92FF, stop:1 #3370F0);
            }
            QPushButton#LogoBtn {
                background-color: #1E88E5;
                color: white;
                border: none;
                border-radius: 7px;
                font-size: 18px;
                font-weight: 700;
                min-width: 40px;
                max-width: 40px;
                min-height: 28px;
                max-height: 28px;
            }
            QPushButton#NavTab {
                background: transparent;
                color: #94a3b8;
                border: none;
                border-bottom: 2px solid transparent;
                border-radius: 6px;
                padding: 7px 11px;
                font-size: 11px;
                font-weight: 600;
                letter-spacing: 0.4px;
            }
            QPushButton#NavTab:hover { color: #ffffff; background: rgba(255,255,255,0.06); }
            QPushButton#NavTab[active="true"] {
                color: #ffffff;
                background: rgba(59, 130, 246, 0.22);
                border-bottom: 2px solid #3b82f6;
            }
            QPushButton#SidebarItem {
                background: transparent;
                color: #94a3b8;
                border: none;
                border-radius: 8px;
                padding: 8px 10px;
                text-align: left;
                font-size: 12.5px;
                font-weight: 500;
            }
            QPushButton#SidebarItem:hover { background: rgba(255,255,255,0.06); color: #f8fafc; }
            QPushButton#SidebarItem[active="true"] { background: rgba(41,121,255,0.18); color: #60b8ff; font-weight: 600; }
            QPushButton#AddTabBtn {
                background: transparent;
                color: #8f9aab;
                border: 1px solid #262c36;
                border-radius: 5px;
                font-size: 16px;
                font-weight: 500;
                padding: 0;
            }
            QPushButton#AddTabBtn:hover {
                color: #ffffff;
                border-color: #1692ff;
                background-color: #142233;
            }
            QLineEdit#SearchBox {
                background-color: #14181f;
                border: 1px solid #252c36;
                border-radius: 4px;
                padding: 5px 10px;
                color: #eef1f5;
                min-width: 210px;
            }
            QPushButton#BlueBtn {
                background-color: #3B82F6;
                color: white;
                border: none;
                border-radius: 4px;
                padding: 7px 14px;
                font-weight: 600;
            }
            QPushButton#BlueBtn:hover { background-color: #219bf7; }
            QPushButton#DarkBtn {
                background-color: #171b22;
                color: #d6dce5;
                border: 1px solid #2a313d;
                border-radius: 4px;
                padding: 6px 12px;
            }
            QPushButton#DarkBtn:hover { background-color: #202630; }
            QPushButton#ScaleBtn {
                background-color: #161a20;
                color: #cbd5e1;
                border: 1px solid #252c36;
                padding: 5px 12px;
                font-size: 12px;
            }
            QPushButton#ScaleBtn[active="true"] {
                background-color: #3B82F6;
                color: white;
                border-color: #0d8df0;
            }
            QPushButton#SpekModeBtn {
                background-color: #1f242c;
                color: #d6dce5;
                border: none;
                border-radius: 4px;
                padding: 6px 14px;
                font-weight: 700;
                font-size: 11px;
            }
            QPushButton#SpekModeBtn[active="true"] {
                background-color: #18b8f5;
                color: white;
            }
            QAbstractItemView, QTableWidget, QListWidget, QPushButton, QScrollArea {
                outline: none;
            }
            QTableWidget {
                background-color: #131C2E;
                border: none;
                gridline-color: transparent;
                selection-background-color: rgba(59, 130, 246, 0.14);
                selection-color: #F8FAFC;
                outline: none;
            }
            QTableWidget::item {
                color: #F1F5F9;
                padding: 0 8px;
                border: none;
                outline: none;
                background-color: transparent;
            }
            QTableWidget::item:focus {
                border: none;
                outline: none;
                background-color: transparent;
            }
            QTableWidget::item:hover {
                background-color: transparent;
                border: none;
            }
            QTableWidget::item:selected {
                background-color: rgba(59, 130, 246, 0.14);
                border: none;
                color: #FFFFFF;
            }
            QHeaderView::section {
                background-color: transparent;
                color: #9CA3AF;
                border: none;
                padding: 8px 8px;
                font-size: 12px;
                font-weight: 600;
                text-align: left;
            }
            QListWidget {
                background-color: #101318;
                border: none;
                outline: none;
            }
            QListWidget::item {
                padding: 6px 8px;
                border-radius: 4px;
                color: #d6dce5;
            }
            QListWidget::item:hover { background-color: #171d26; }
            QListWidget::item:selected {
                background-color: #3B82F6;
                color: #ffffff;
            }
            QMenu {
                background-color: #162235;
                color: #f8fafc;
                border: 1px solid #26364d;
                border-radius: 10px;
                padding: 5px;
            }
            QMenu::item {
                padding: 7px 14px;
                border-radius: 6px;
                color: #f8fafc;
            }
            QMenu::item:selected {
                background-color: rgba(37,99,235,0.34);
                color: #FFFFFF;
            }
            QToolTip {
                background-color: #0f172a;
                color: #f8fafc;
                border: 1px solid #26364d;
                border-radius: 8px;
                padding: 5px 10px;
                font-size: 11px;
            }
            QComboBox {
                background-color: #131C2E;
                color: #E5E7EB;
                border: 1px solid rgba(255,255,255,0.08);
                border-radius: 8px;
                padding: 5px 12px;
                outline: none;
            }
            QComboBox::drop-down { border: none; width: 20px; background: transparent; }
            QComboBox QAbstractItemView {
                background-color: #162235;
                color: #f8fafc;
                border: 1px solid #26364d;
                border-radius: 10px;
                selection-background-color: rgba(37,99,235,0.34);
                selection-color: #FFFFFF;
                outline: none;
                padding: 4px;
            }
            QSpinBox {
                background-color: #131C2E;
                color: #E5E7EB;
                border: 1px solid rgba(255,255,255,0.08);
                border-radius: 8px;
                padding: 5px 10px;
                outline: none;
            }
            QScrollArea, QAbstractScrollArea { border: none; outline: none; }
            QDialog, QMessageBox { background-color: #131C2E; color: #E5E7EB; border-radius: 12px; }
            QScrollBar:vertical { background: transparent; width: 5px; margin: 0; border: none; }
            QScrollBar::handle:vertical { background: rgba(255, 255, 255, 0.15); border-radius: 2px; min-height: 24px; }
            QScrollBar::handle:vertical:hover { background: rgba(255, 255, 255, 0.28); }
            QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical,
            QScrollBar::add-page:vertical, QScrollBar::sub-page:vertical { height: 0; background: transparent; border: none; }
            QScrollBar:horizontal { background: transparent; height: 5px; margin: 0; border: none; }
            QScrollBar::handle:horizontal { background: rgba(255, 255, 255, 0.15); border-radius: 2px; min-width: 24px; }
            QScrollBar::handle:horizontal:hover { background: rgba(255, 255, 255, 0.28); }
            QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal,
            QScrollBar::add-page:horizontal, QScrollBar::sub-page:horizontal { width: 0; background: transparent; border: none; }
        """)

    def _build_ui(self) -> None:
        root = QWidget()
        root.setObjectName("MainRoot")
        root.setStyleSheet(
            "QWidget#MainRoot { background-color: #0B111E; "
            "background: qradialgradient(cx:0.25, cy:0.15, radius:0.65, stop:0 rgba(59,130,246,22), stop:1 #0B111E); }"
        )
        self.setCentralWidget(root)
        main_layout = QVBoxLayout(root)
        main_layout.setContentsMargins(0, 0, 0, 0)
        main_layout.setSpacing(0)

        top_bar = QFrame()
        top_bar.setFixedHeight(48)
        top_bar.setStyleSheet("background-color: #0B111E; border: none;")
        tb = QHBoxLayout(top_bar)
        tb.setContentsMargins(10, 0, 12, 0)
        tb.setSpacing(6)

        logo = QPushButton("d")
        logo.setObjectName("LogoBtn")
        logo.clicked.connect(lambda: self._switch_view("tracks"))
        tb.addWidget(logo)

        self.nav_bar = DraggableNavBar()
        self.nav_bar.tabClicked.connect(self._switch_view)
        self.nav_bar.tabOrderChanged.connect(self._on_tab_order_changed)
        self.nav_bar.addSectionClicked.connect(self._create_custom_section)
        self.nav_bar.tabContextMenu.connect(self._on_tab_context_menu)
        tb.addWidget(self.nav_bar, 1)

        add_files_btn = QPushButton("+ Файлы")
        add_files_btn.setObjectName("DarkBtn")
        add_files_btn.clicked.connect(self._add_files)
        tb.addWidget(add_files_btn)

        self.right_panel_toggle_btn = QPushButton("›")
        self.right_panel_toggle_btn.setFixedSize(22, 26)
        self.right_panel_toggle_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.right_panel_toggle_btn.setToolTip("Показать / скрыть панель Playlist (Enter)")
        self.right_panel_toggle_btn.setStyleSheet(
            "QPushButton { background: transparent; color: #64748b; border: 1px solid transparent; border-radius: 5px; font-size: 14px; font-weight: 600; padding: 0; }"
            "QPushButton:hover { color: #e2e8f0; background: rgba(255,255,255,0.06); }"
        )
        self.right_panel_toggle_btn.clicked.connect(self._toggle_right_panel)
        tb.addWidget(self.right_panel_toggle_btn)

        main_layout.addWidget(top_bar)

        body_row = QHBoxLayout()
        body_row.setContentsMargins(0, 0, 0, 0)
        body_row.setSpacing(0)

        # Пустая левая вертикальная колонка полностью убрана — таблица начинается от левого края окна
        self.sidebar_btns: Dict[str, QPushButton] = {}
        self.sidebar_filter = "all"

        self.tracks_panel = self._create_tracks_panel()
        self.spek_panel = self._create_spek_panel()
        self.playlists_panel = self._create_playlists_panel()
        self.settings_panel = self._create_settings_panel()
        self.directcut_panel = DirectCutPanel(get_save_mode=lambda: self.directcut_save_mode)
        self.directcut_panel._on_preview_started = lambda: self.player.pause() if self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState else None
        self.directcut_panel.replaceOriginalRequested.connect(self._replace_original_cut)
        self.directcut_panel.saveModeChanged.connect(self._set_directcut_save_mode)
        self.ratings_panel = self._create_ratings_panel()
        self.listenlater_panel = self._create_listenlater_panel()
        self.album_panel = self._create_album_panel()
        self.stats_panel = StatsPanel(self)
        self.trash_panel = self._create_trash_panel()
        self.artist_panel = self._create_artist_panel()
        self.selected_artist_name = ""
        self.artist_active_album_idx = 0

        self.stack = QStackedWidget()
        self.stack.addWidget(self.tracks_panel)       # 0
        self.stack.addWidget(self.spek_panel)         # 1
        self.stack.addWidget(self.playlists_panel)    # 2
        self.stack.addWidget(self.settings_panel)     # 3
        self.stack.addWidget(self.directcut_panel)    # 4
        self.stack.addWidget(self.ratings_panel)      # 5
        self.stack.addWidget(self.listenlater_panel)  # 6
        self.stack.addWidget(self.album_panel)        # 7
        self.stack.addWidget(self.stats_panel)        # 8
        self.stack.addWidget(self.trash_panel)        # 9
        self.discographies_panel = self._create_discographies_panel()
        self.lyrics_panel = LyricsOverlayWidget(self, compact=False, on_close=self._close_lyrics_overlay, parent=self)
        self.stack.addWidget(self.artist_panel)       # 10
        self.stack.addWidget(self.discographies_panel)  # 11
        self.stack.addWidget(self.lyrics_panel)       # 12
        self.deezer_tg_panel = DeezerTgPanel(self, self)
        self.stack.addWidget(self.deezer_tg_panel)    # 13
        body_row.addWidget(self.stack, 1)
        if hasattr(self, "right_side_panel"):
            body_row.addWidget(self.right_side_panel)
        main_layout.addLayout(body_row, 1)
        self._right_sc_ret = QShortcut(QKeySequence(Qt.Key.Key_Return), self)
        self._right_sc_ret.setContext(Qt.ShortcutContext.WindowShortcut)
        self._right_sc_ret.activated.connect(self._toggle_right_panel_hotkey)
        self._right_sc_ent = QShortcut(QKeySequence(Qt.Key.Key_Enter), self)
        self._right_sc_ent.setContext(Qt.ShortcutContext.WindowShortcut)
        self._right_sc_ent.activated.connect(self._toggle_right_panel_hotkey)

        bottom = QFrame()
        bottom.setFixedHeight(84)
        bottom.setStyleSheet("QFrame { background-color: #131C2E; border: none; border-top: 1px solid rgba(255,255,255,0.06); }")
        bl = QGridLayout(bottom)
        bl.setContentsMargins(18, 8, 18, 10)
        bl.setHorizontalSpacing(14)
        bl.setColumnStretch(0, 1)
        bl.setColumnStretch(1, 0)
        bl.setColumnStretch(2, 1)
        bl.setColumnMinimumWidth(0, 220)
        bl.setColumnMinimumWidth(2, 220)

        left_zone = QWidget()
        left_zone.setStyleSheet("background: transparent; border: none;")
        left_zone.setMinimumWidth(0)
        left_zone.setMaximumWidth(16777215)
        left_zone.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        ll = QHBoxLayout(left_zone)
        ll.setContentsMargins(0, 0, 0, 0)
        ll.setSpacing(12)
        ll.setAlignment(Qt.AlignmentFlag.AlignVCenter)

        self.now_cover = QLabel()
        self.now_cover.setFixedSize(48, 48)
        self.now_cover.setStyleSheet("background: #162235; border-radius: 8px; border: none;")
        ll.addWidget(self.now_cover, 0, Qt.AlignmentFlag.AlignVCenter)

        title_col = QVBoxLayout()
        title_col.setContentsMargins(0, 0, 0, 0)
        title_col.setSpacing(2)
        title_col.setAlignment(Qt.AlignmentFlag.AlignVCenter)
        self.now_title = QLabel("Выберите трек")
        self.now_title.setMinimumWidth(140)
        self.now_title.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        self.now_title.setStyleSheet("font-size: 13.5px; font-weight: 700; color: #F9FAFB; border: none; background: transparent;")
        self.now_artist = QLabel("Добавьте папку или аудиофайлы")
        self.now_artist.setMinimumWidth(140)
        self.now_artist.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        self.now_artist.setStyleSheet("font-size: 11.5px; color: #9CA3AF; border: none; background: transparent;")
        title_col.addWidget(self.now_title)
        title_col.addWidget(self.now_artist)
        ll.addLayout(title_col, 1)
        bl.addWidget(left_zone, 0, 0, Qt.AlignmentFlag.AlignVCenter)

        center_zone = QWidget()
        center_zone.setStyleSheet("background: transparent; border: none;")
        center_zone.setFixedWidth(480)
        czl = QVBoxLayout(center_zone)
        czl.setContentsMargins(0, 0, 0, 0)
        czl.setSpacing(6)

        ctrl_grid = QGridLayout()
        ctrl_grid.setContentsMargins(0, 0, 0, 0)
        ctrl_grid.setHorizontalSpacing(8)
        ctrl_grid.setColumnStretch(0, 1)
        ctrl_grid.setColumnStretch(1, 0)
        ctrl_grid.setColumnStretch(2, 1)
        left_btns_lay = QHBoxLayout()
        left_btns_lay.setContentsMargins(0, 0, 0, 0)
        left_btns_lay.setSpacing(8)
        left_btns_lay.addStretch(1)
        right_btns_lay = QHBoxLayout()
        right_btns_lay.setContentsMargins(0, 0, 0, 0)
        right_btns_lay.setSpacing(8)
        self.yt_ctrl_btn = QPushButton()
        self.yt_ctrl_btn.setFixedSize(28, 22)
        self.yt_ctrl_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.yt_ctrl_btn.setToolTip("Открыть официальный клип на YouTube")
        self.yt_ctrl_btn.setIcon(QIcon(make_youtube_icon_pixmap(22, 16)))
        self.yt_ctrl_btn.setIconSize(QSize(22, 16))
        self.yt_ctrl_btn.setStyleSheet(
            "QPushButton { background: transparent; border: none; border-radius: 5px; padding: 0; }"
            "QPushButton:hover { background: rgba(239,68,68,0.18); }"
        )
        self.yt_ctrl_btn.clicked.connect(self._open_current_track_youtube)
        self.yt_ctrl_btn.hide()
        self.rating_btn = RatingButton(0, "", 44, 28)
        self.rating_btn.setToolTip("Оценка трека (1–10)")
        self.rating_btn.ratingChanged.connect(self._on_current_rating_changed)
        self.repeat_off_btn = TransportIconButton("repeat_off", 30)
        self.repeat_off_btn.setToolTip("Отключить повтор (только вне Playlist)")
        self.repeat_btn = TransportIconButton("repeat", 30)
        self.repeat_btn.setToolTip("Повтор трека вне Playlist (на 10-е нажатие — ввод числа, 100+ = ∞)")
        self.prev_btn = TransportIconButton("prev", 30)
        self.play_btn = TransportIconButton("play", 38)
        self.next_btn = TransportIconButton("next", 30)
        self.shuf_btn = TransportIconButton("shuffle" if self.shuffle_enabled else "sequential", 30)
        self.shuf_btn.setToolTip(
            "Случайный порядок (Shuffle) — нажмите для режима по порядку вниз (↓)"
            if self.shuffle_enabled
            else "По порядку вниз (↓) — нажмите для включения Shuffle"
        )
        self.shuf_btn.set_active(True)
        self.shuf_btn.set_dimmed(False)
        self.order_btn = self.shuf_btn
        self.repeat_off_btn.clicked.connect(self._disable_repeat)
        self.repeat_btn.clicked.connect(self._bump_repeat)
        self.prev_btn.clicked.connect(self._prev_track)
        self.play_btn.clicked.connect(self._toggle_play)
        self.next_btn.clicked.connect(self._next_track)
        self.shuf_btn.clicked.connect(self._toggle_shuffle)
        # Строго по эталону с математической центровкой Play/Pause над серединой seek bar:
        # [★ | Выкл. повтор | Повтор | Назад]  [Play/Pause]  [Вперёд | 1 кнопка порядка (Shuffle <-> ↓)]
        left_btns_lay.addWidget(self.rating_btn)
        left_btns_lay.addSpacing(2)
        for b in [self.repeat_off_btn, self.repeat_btn, self.prev_btn]:
            left_btns_lay.addWidget(b)
        ctrl_grid.addLayout(left_btns_lay, 0, 0, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        ctrl_grid.addWidget(self.play_btn, 0, 1, Qt.AlignmentFlag.AlignCenter)
        for b in [self.next_btn, self.shuf_btn]:
            right_btns_lay.addWidget(b)
        right_btns_lay.addStretch(1)
        ctrl_grid.addLayout(right_btns_lay, 0, 2, Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
        czl.addLayout(ctrl_grid)

        seek_row = QHBoxLayout()
        seek_row.setSpacing(10)
        self.time_elapsed_lbl = QLabel("0:00")
        self.time_elapsed_lbl.setFixedWidth(38)
        self.time_elapsed_lbl.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.time_elapsed_lbl.setStyleSheet("font-family: Consolas, monospace; font-size: 11px; color: #9CA3AF; border: none;")
        seek_row.addWidget(self.time_elapsed_lbl)

        self.seek_slider = MinimalSeekSlider(Qt.Orientation.Horizontal)
        self.seek_slider.setRange(0, 1000)
        self.seek_slider.setFixedHeight(14)
        self.seek_slider.seekRequested.connect(self._seek_to)
        seek_row.addWidget(self.seek_slider, 1)

        self.time_total_lbl = QLabel("0:00")
        self.time_total_lbl.setFixedWidth(38)
        self.time_total_lbl.setAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
        self.time_total_lbl.setStyleSheet("font-family: Consolas, monospace; font-size: 11px; color: #9CA3AF; border: none;")
        seek_row.addWidget(self.time_total_lbl)
        czl.addLayout(seek_row)

        self.time_label = QLabel("")
        self.time_label.hide()
        bl.addWidget(center_zone, 0, 1, Qt.AlignmentFlag.AlignCenter)
        self._update_repeat_buttons()

        right_zone = QWidget()
        right_zone.setStyleSheet("background: transparent; border: none;")
        right_zone.setMinimumWidth(0)
        right_zone.setMaximumWidth(16777215)
        right_zone.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        rl = QHBoxLayout(right_zone)
        rl.setContentsMargins(0, 0, 0, 0)
        rl.setSpacing(10)
        rl.addStretch(1)

        self.main_lyrics_btn = QPushButton("Текст")
        self.main_lyrics_btn.setCheckable(True)
        self.main_lyrics_btn.setFixedHeight(26)
        self.main_lyrics_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.main_lyrics_btn.setToolTip("Синхронизированный текст песни (Lyrics / Караоке)")
        self.main_lyrics_btn.setStyleSheet(
            "QPushButton { background: transparent; color: #9CA3AF; border: 1px solid rgba(255,255,255,0.10); "
            "border-radius: 6px; padding: 0 10px; font-size: 11.5px; font-weight: 600; }"
            "QPushButton:hover { color: #FFFFFF; background: rgba(255,255,255,0.08); }"
            "QPushButton:checked { background: #2563EB; color: #FFFFFF; border: 1px solid #3B82F6; }"
        )
        self.main_lyrics_btn.clicked.connect(self._toggle_lyrics_overlay)
        self.main_lyrics_btn.setVisible(bool(getattr(self, "auto_lyrics_enabled", False)))
        rl.addWidget(self.main_lyrics_btn)

        self.vol_btn = TransportIconButton("volume", 28)
        self.vol_btn.setToolTip("Громкость (нажмите для Mute или крутите колёсико)")
        self.vol_btn.installEventFilter(self)
        self.vol_btn.clicked.connect(self._toggle_mute)
        rl.addWidget(self.vol_btn)

        self.vol_slider = MinimalSeekSlider(Qt.Orientation.Horizontal)
        self.vol_slider.setRange(0, 100)
        self.vol_slider.setValue(75)
        self.vol_slider.setFixedSize(98, 14)
        self.vol_slider.valueChanged.connect(self._on_volume_changed)
        self.vol_slider.seekRequested.connect(self._on_volume_changed)
        self.vol_slider.installEventFilter(self)
        rl.addWidget(self.vol_slider)
        bl.addWidget(right_zone, 0, 2, Qt.AlignmentFlag.AlignVCenter)

        main_layout.addWidget(bottom)

    def _create_spek_panel(self) -> QWidget:
        panel = QWidget()
        panel.setStyleSheet("background-color: #0B111E;")
        lay = QVBoxLayout(panel)
        lay.setContentsMargins(14, 12, 14, 12)
        lay.setSpacing(10)

        header = QHBoxLayout()
        self.btn_mode_spectrum = QPushButton("SPECTRUM")
        self.btn_mode_spectrum.setObjectName("SpekModeBtn")
        self.btn_mode_spectrum.setProperty("active", True)
        self.btn_mode_spectrum.clicked.connect(lambda: self._set_spek_mode("spectrum"))

        self.btn_mode_real = QPushButton("REAL SPECTRUM")
        self.btn_mode_real.setObjectName("SpekModeBtn")
        self.btn_mode_real.setProperty("active", False)
        self.btn_mode_real.clicked.connect(lambda: self._set_spek_mode("real"))

        header.addWidget(self.btn_mode_spectrum)
        header.addWidget(self.btn_mode_real)
        header.addStretch()

        self.verdict_banner = QLabel("Ожидание трека для проверки качества")
        self.verdict_banner.setStyleSheet(
            "background-color: #202630; color: #dbe2ec; padding: 6px 14px; "
            "border-radius: 4px; font-weight: 700; font-size: 12px;"
        )
        header.addWidget(self.verdict_banner)
        header.addStretch()
        lay.addLayout(header)

        self.spectrum_widget = SpectrumWidget()
        lay.addWidget(self.spectrum_widget, 1)
        return panel

    def _create_tracks_panel(self) -> QWidget:
        wrapper = QWidget()
        outer = QHBoxLayout(wrapper)
        outer.setContentsMargins(0, 0, 0, 0)
        outer.setSpacing(0)

        left = QWidget()
        ll = QVBoxLayout(left)
        ll.setContentsMargins(14, 12, 12, 8)
        ll.setSpacing(10)

        # Dedicated ALWAYS-VISIBLE Search bar row (Title / Artist / Album / Custom Tags)
        search_row = QHBoxLayout()
        search_row.setSpacing(8)
        self.search_input = QLineEdit()
        self.search_input.setObjectName("SearchBox")
        self.search_input.setMinimumWidth(220)
        self.search_input.setPlaceholderText("Поиск по названию, исполнителю, альбому или своим тегам...")
        self.search_input.textChanged.connect(lambda _t: self._search_debounce_timer.start())
        self.search_input.returnPressed.connect(self._on_search_enter)
        search_row.addWidget(self.search_input, 1)

        self.online_search_btn = QPushButton("Найти")
        self.online_search_btn.setObjectName("BlueBtn")
        self.online_search_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.online_search_btn.setFixedHeight(32)
        self.online_search_btn.clicked.connect(self._on_search_enter)
        self.online_search_btn.setVisible(bool(getattr(self, "online_mode_enabled", False)))
        search_row.addWidget(self.online_search_btn, 0)

        self.search_scope_combo = DarkDropdown()
        self.search_scope_combo.addItems(["Всё", "Название", "Исполнитель", "Альбом", "Теги"])
        self.search_scope_combo.setToolTip("Область поиска")
        self.search_scope_combo.setMinimumWidth(132)
        self.search_scope_combo.currentIndexChanged.connect(self._on_search_scope_changed)
        search_row.addWidget(self.search_scope_combo)
        ll.addLayout(search_row)

        # Статус онлайн-поиска (Поиск в сети... / Ошибка / Кнопка установки yt-dlp) — скрыт в локальном режиме
        self.online_status_bar = QFrame()
        self.online_status_bar.setStyleSheet(
            "QFrame { background: #131C2E; border: 1px solid rgba(59,130,246,0.28); border-radius: 9px; }"
        )
        osb_l = QHBoxLayout(self.online_status_bar)
        osb_l.setContentsMargins(12, 7, 10, 7)
        osb_l.setSpacing(10)
        self.online_status_lbl = QLabel("")
        self.online_status_lbl.setWordWrap(True)
        self.online_status_lbl.setStyleSheet("color: #CBD5E1; font-size: 12px; border: none; background: transparent;")
        osb_l.addWidget(self.online_status_lbl, 1)
        self.online_install_btn = QPushButton("Установить / обновить yt-dlp")
        self.online_install_btn.setObjectName("BlueBtn")
        self.online_install_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.online_install_btn.clicked.connect(self._install_or_update_ytdlp_clicked)
        self.online_install_btn.hide()
        osb_l.addWidget(self.online_install_btn, 0)
        self.online_status_bar.hide()
        ll.addWidget(self.online_status_bar)

        toolbar = QHBoxLayout()
        self.count_label = QLabel("0 Треков")
        self.count_label.setStyleSheet("font-size: 13.5px; font-weight: 600; color: #dce3ed;")
        toolbar.addWidget(self.count_label)

        self.section_path_lbl = QLabel("")
        self.section_path_lbl.setStyleSheet("color: #6d798b; font-size: 12px; margin-left: 6px;")
        toolbar.addWidget(self.section_path_lbl)

        self.cat_btns: Dict[str, QPushButton] = {}
        self.cat_combo = DarkDropdown()
        self.cat_combo.addItem("Треки", "tracks")
        self.cat_combo.addItem("Исполнители", "artists")
        self.cat_combo.addItem("Альбомы", "albums")
        self.cat_combo.setMinimumWidth(148)
        self.cat_combo.currentIndexChanged.connect(
            lambda idx: self._set_grid_category(self.cat_combo.itemData(idx) or "tracks")
        )
        toolbar.addWidget(self.cat_combo)

        toolbar.addStretch()

        scale_lbl = QLabel("Масштаб:")
        scale_lbl.setStyleSheet("color: #9ba5b4;")
        toolbar.addWidget(scale_lbl)

        self.scale_btns: Dict[str, QPushButton] = {}
        for key, label in [("small", "Маленький"), ("medium", "Средний"), ("large", "Большой")]:
            b = QPushButton(label)
            b.setObjectName("ScaleBtn")
            b.setProperty("active", key == self.scale_mode)
            b.clicked.connect(lambda _, k=key: self._set_scale(k))
            self.scale_btns[key] = b
            toolbar.addWidget(b)

        self.sort_combo = DarkDropdown()
        self.sort_combo.addItems([
            "Своя сортировка",
            "По названию (А–Я)",
            "По исполнителю",
            "По качеству",
            "По размеру",
            "Недавно добавленные",
            "Недавно прослушанные",
        ])
        self.sort_combo.setCurrentIndex(1)
        self.sort_combo.setMinimumWidth(220)
        self.sort_combo.currentIndexChanged.connect(self._refresh_table)
        toolbar.addWidget(self.sort_combo)
        ll.addLayout(toolbar)

        self.recent_period = "today"
        self.recent_banner = QFrame()
        self.recent_banner.setStyleSheet(
            "QFrame { background: qlineargradient(x1:0, y1:0, x2:1, y2:1, stop:0 rgba(59,130,246,0.28), stop:1 rgba(19,24,34,0.95)); "
            "border: 1px solid rgba(59,130,246,0.26); border-radius: 14px; }"
        )
        rbl = QHBoxLayout(self.recent_banner)
        rbl.setContentsMargins(16, 12, 16, 12)
        rbl.setSpacing(10)
        rb_play = QPushButton("Слушать новинки")
        rb_play.setObjectName("BlueBtn")
        rb_play.clicked.connect(lambda: (self.filtered_tracks and self._play_track(self.filtered_tracks[0], "library")))
        rbl.addWidget(rb_play)
        self.recent_period_btns: Dict[str, QPushButton] = {}
        for pk, plbl in [("today", "Сегодня"), ("week", "За неделю"), ("month", "За месяц")]:
            pb = QPushButton(plbl)
            pb.setCursor(Qt.CursorShape.PointingHandCursor)
            pb.clicked.connect(lambda _=False, k=pk: (setattr(self, "recent_period", k), self._refresh_table()))
            self.recent_period_btns[pk] = pb
            rbl.addWidget(pb)
        rbl.addStretch(1)
        self.recent_banner.hide()
        ll.addWidget(self.recent_banner)

        self.table = TrackTableWidget(self._paths_for_rows)
        self.table.setColumnCount(7)
        self.table.setHorizontalHeaderLabels(["Название", "Исполнитель", "Альбом", "Качество", "Размер", "Клип", "Время"])
        self.table.verticalHeader().setVisible(False)
        self.table.setShowGrid(False)
        self.table.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.table.setTextElideMode(Qt.TextElideMode.ElideRight)
        self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.table.setStyleSheet(
            "QTableWidget { background: transparent; border: none; outline: none; gridline-color: transparent; }"
            "QTableWidget::item { color: #F1F5F9; border: none; outline: none; padding: 0 8px; background-color: transparent; }"
            "QTableWidget::item:focus { border: none; outline: none; background-color: transparent; }"
            "QTableWidget::item:hover { background-color: transparent; border: none; }"
            "QTableWidget::item:selected { background-color: rgba(59, 130, 246, 0.14); border: none; color: #FFFFFF; }"
        )
        hdr = self.table.horizontalHeader()
        hdr.setDefaultAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
        hdr.setStretchLastSection(False)
        hdr.setSectionResizeMode(0, QHeaderView.ResizeMode.Interactive)
        hdr.setSectionResizeMode(1, QHeaderView.ResizeMode.Interactive)
        hdr.setSectionResizeMode(2, QHeaderView.ResizeMode.Interactive)
        hdr.setSectionResizeMode(3, QHeaderView.ResizeMode.Fixed)
        hdr.setSectionResizeMode(4, QHeaderView.ResizeMode.Fixed)
        hdr.setSectionResizeMode(5, QHeaderView.ResizeMode.Fixed)
        hdr.setSectionResizeMode(6, QHeaderView.ResizeMode.Fixed)
        self.table.setColumnWidth(3, 98)
        self.table.setColumnWidth(4, 82)
        self.table.setColumnWidth(5, 50)
        self.table.setColumnWidth(6, 68)
        hdr.setMinimumSectionSize(50)
        self.table.cellDoubleClicked.connect(self._on_row_double_click)
        self.table.cellClicked.connect(self._on_row_click)
        self.table.rowReordered.connect(self._on_track_row_reordered)
        self.table.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.table.customContextMenuRequested.connect(self._on_table_context_menu)
        self.table.verticalScrollBar().valueChanged.connect(self._schedule_visible_table_covers)
        # Единый QStackedWidget: 0=Треки, 1=Исполнители, 2=Альбомы (0 мс переключение без пересоздания!)
        self.view_stack = QStackedWidget()
        self.view_stack.addWidget(self.table)  # 0: Треки

        self.artists_scroll = QScrollArea()
        self.artists_scroll.setWidgetResizable(True)
        self.artists_scroll.setStyleSheet("QScrollArea { border: none; background: transparent; }")
        self.artists_container = QWidget()
        self.artists_grid = QGridLayout(self.artists_container)
        self.artists_grid.setContentsMargins(2, 4, 2, 8)
        self.artists_grid.setSpacing(14)
        self.artists_grid.setAlignment(Qt.AlignmentFlag.AlignTop | Qt.AlignmentFlag.AlignLeft)
        self.artists_scroll.setWidget(self.artists_container)
        self.view_stack.addWidget(self.artists_scroll)  # 1: Исполнители

        self.albums_scroll = QScrollArea()
        self.albums_scroll.setWidgetResizable(True)
        self.albums_scroll.setStyleSheet("QScrollArea { border: none; background: transparent; }")
        self.albums_container = QWidget()
        self.albums_grid = QGridLayout(self.albums_container)
        self.albums_grid.setContentsMargins(2, 4, 2, 8)
        self.albums_grid.setSpacing(14)
        self.albums_grid.setAlignment(Qt.AlignmentFlag.AlignTop | Qt.AlignmentFlag.AlignLeft)
        self.albums_scroll.setWidget(self.albums_container)
        self.view_stack.addWidget(self.albums_scroll)  # 2: Альбомы

        # Совместимые ссылки на активный грид
        self.cat_scroll = self.artists_scroll
        self.cat_container = self.artists_container
        self.cat_grid = self.artists_grid
        ll.addWidget(self.view_stack, 1)

        footer = QHBoxLayout()
        footer.setContentsMargins(4, 2, 4, 0)
        self.summary_size = QLabel("0 MB • 0 min")
        self.summary_size.setStyleSheet("color: #94A3B8; font-family: Consolas, monospace; font-size: 11.5px;")
        self.summary_time = QLabel("")
        self.summary_time.hide()
        footer.addWidget(self.summary_size)
        footer.addStretch()
        ll.addLayout(footer)

        outer.addWidget(left, 1)

        side = QFrame()
        side.setFixedWidth(274)
        side.setStyleSheet("QFrame { background-color: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 12px; }")
        sl = QVBoxLayout(side)
        sl.setContentsMargins(10, 10, 10, 10)
        sl.setSpacing(8)

        self.right_tabs = QTabWidget()
        self.right_tabs.setStyleSheet(
            "QTabWidget::pane { border: none; background: transparent; }"
            "QTabBar::tab { background: transparent; color: #94a3b8; padding: 6px 10px; font-size: 11.5px; font-weight: 600; border-bottom: 2px solid transparent; }"
            "QTabBar::tab:selected { color: #f8fafc; border-bottom: 2px solid #2979FF; }"
        )

        # Tab 1: Playlist queue
        tab_pl = QWidget()
        tpl = QVBoxLayout(tab_pl)
        tpl.setContentsMargins(0, 8, 0, 0)
        tpl.setSpacing(8)
        self.queue_list = PlaylistQueueWidget()
        self.queue_list.itemClicked.connect(self._play_queue_item)
        self.queue_list.tracksDropped.connect(self._on_tracks_dropped_to_queue)
        self.queue_list.externalUrlsDropped.connect(self._on_external_urls_dropped_to_queue)
        self.queue_list.queueReordered.connect(self._sync_queue_from_widget)
        self.queue_list.deleteSelectedRequested.connect(self._delete_selected_queue_item)
        self.queue_list.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.queue_list.customContextMenuRequested.connect(self._on_queue_context_menu)
        tpl.addWidget(self.queue_list, 1)
        btn_row = QHBoxLayout()
        btn_row.setSpacing(8)
        save_btn = QPushButton("Сохранить плейлист")
        save_btn.setObjectName("BlueBtn")
        save_btn.setMinimumHeight(32)
        save_btn.clicked.connect(self._save_playlist)
        clear_btn = QPushButton("Очистить")
        clear_btn.setObjectName("DarkBtn")
        clear_btn.setMinimumHeight(32)
        clear_btn.clicked.connect(self._clear_queue)
        btn_row.addWidget(save_btn, 1)
        btn_row.addWidget(clear_btn, 1)
        tpl.addLayout(btn_row)
        self.right_tabs.addTab(tab_pl, "Playlist")

        # Tab 2: Track info
        tab_info = QWidget()
        til = QVBoxLayout(tab_info)
        til.setContentsMargins(4, 10, 4, 4)
        til.setSpacing(8)
        self.rp_cover = QLabel()
        self.rp_cover.setFixedSize(168, 168)
        self.rp_cover.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.rp_cover.setStyleSheet("background: #181c26; border-radius: 10px; color: #64748b; font-size: 28px;")
        til.addWidget(self.rp_cover, 0, Qt.AlignmentFlag.AlignCenter)
        self.rp_info_lbl = QLabel("Выберите трек")
        self.rp_info_lbl.setWordWrap(True)
        self.rp_info_lbl.setStyleSheet("font-size: 12px; color: #cbd5e1;")
        til.addWidget(self.rp_info_lbl)
        til.addStretch(1)
        self.right_tabs.addTab(tab_info, "О треке")

        # Tab 3: Offline lyrics
        tab_lyr = QWidget()
        tll = QVBoxLayout(tab_lyr)
        tll.setContentsMargins(2, 8, 2, 2)
        tll.setSpacing(6)
        self.rp_lyrics_edit = QTextEdit()
        self.rp_lyrics_edit.setPlaceholderText("Вставьте или напишите текст трека (сохраняется офлайн)...")
        self.rp_lyrics_edit.setStyleSheet(
            "QTextEdit { background: #0B111E; border: 1px solid rgba(255,255,255,0.08); border-radius: 8px; padding: 8px; color: #e2e8f0; font-size: 12px; }"
        )
        tll.addWidget(self.rp_lyrics_edit, 1)
        save_lyr_btn = QPushButton("Сохранить текст")
        save_lyr_btn.setObjectName("BlueBtn")
        save_lyr_btn.clicked.connect(self._save_current_lyrics)
        tll.addWidget(save_lyr_btn)
        self.right_tabs.addTab(tab_lyr, "Текст")
        self._sync_right_tabs()

        sl.addWidget(self.right_tabs, 1)
        self.right_side_panel = side
        return wrapper

    def _create_playlists_panel(self) -> QWidget:
        w = QWidget()
        lay = QVBoxLayout(w)
        lay.setContentsMargins(24, 20, 24, 20)
        title = QLabel("Сохранённые плейлисты")
        title.setStyleSheet("font-size: 20px; font-weight: 600;")
        lay.addWidget(title)
        self.saved_playlists_list = QListWidget()
        self.saved_playlists_list.itemDoubleClicked.connect(self._load_saved_playlist)
        lay.addWidget(self.saved_playlists_list, 1)
        return w

    def _create_trash_panel(self) -> QWidget:
        w = QWidget()
        lay = QVBoxLayout(w)
        lay.setContentsMargins(22, 18, 22, 18)
        lay.setSpacing(12)
        hdr = QHBoxLayout()
        t = QLabel("Корзина (удалённые треки)")
        t.setStyleSheet("font-size: 20px; font-weight: 600; color: #f8fafc;")
        hdr.addWidget(t)
        hdr.addStretch(1)
        clr = QPushButton("Очистить корзину")
        clr.setObjectName("DarkBtn")
        clr.clicked.connect(lambda: (self.trash_items.clear(), self._save_state(), self._refresh_trash_panel()))
        hdr.addWidget(clr)
        lay.addLayout(hdr)
        self.trash_scroll = QScrollArea()
        self.trash_scroll.setWidgetResizable(True)
        self.trash_scroll.setStyleSheet("QScrollArea { border: none; background: transparent; }")
        self.trash_container = QWidget()
        self.trash_layout = QVBoxLayout(self.trash_container)
        self.trash_layout.setContentsMargins(0, 0, 4, 0)
        self.trash_layout.setSpacing(8)
        self.trash_scroll.setWidget(self.trash_container)
        lay.addWidget(self.trash_scroll, 1)
        return w

    def _refresh_trash_panel(self) -> None:
        self._clear_layout(self.trash_layout)
        if not self.trash_items:
            lbl = QLabel("Корзина пуста.")
            lbl.setStyleSheet("color: #64748b; padding: 24px; font-size: 13px;")
            self.trash_layout.addWidget(lbl)
            self.trash_layout.addStretch(1)
            return
        for entry in list(self.trash_items):
            card = QFrame()
            card.setStyleSheet("QFrame { background: #14171F; border: 1px solid rgba(255,255,255,0.06); border-radius: 10px; }")
            cl = QHBoxLayout(card)
            cl.setContentsMargins(12, 10, 12, 10)
            info = QLabel(f"<b>{entry.get('title', '')}</b> — {entry.get('artist', '')}")
            info.setStyleSheet("color: #e2e8f0; border: none;")
            cl.addWidget(info, 1)
            rb = QPushButton("Восстановить")
            rb.setObjectName("BlueBtn")
            p = entry.get("path", "")
            rb.clicked.connect(lambda _=False, path=p: self._restore_from_trash(path))
            db = QPushButton("Удалить")
            db.setObjectName("DarkBtn")
            db.clicked.connect(lambda _=False, path=p: (setattr(self, "trash_items", [x for x in self.trash_items if x.get("path") != path]), self._save_state(), self._refresh_trash_panel()))
            cl.addWidget(rb)
            cl.addWidget(db)
            self.trash_layout.addWidget(card)
        self.trash_layout.addStretch(1)

    def _restore_from_trash(self, path: str) -> None:
        self.trash_items = [x for x in self.trash_items if x.get("path") != path]
        if path and os.path.exists(path) and not any(t.path == path for t in self.tracks):
            self.tracks.append(read_track_meta(path))
        self._save_state()
        self._refresh_trash_panel()
        self._refresh_table()

    def _create_settings_panel(self) -> QWidget:
        outer = QWidget()
        outer_lay = QVBoxLayout(outer)
        outer_lay.setContentsMargins(0, 0, 0, 0)
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setStyleSheet("QScrollArea { border: none; background: #0B111E; }")
        w = QWidget()
        w.setStyleSheet("background: #0B111E;")
        lay = QVBoxLayout(w)
        lay.setContentsMargins(24, 20, 24, 24)
        lay.setSpacing(12)
        scroll.setWidget(w)
        outer_lay.addWidget(scroll)

        lay.setContentsMargins(24, 14, 24, 14)
        lay.setSpacing(8)

        title = QLabel("Настройки")
        title.setStyleSheet("font-size: 20px; font-weight: 700; color: #F9FAFB; border: none;")
        lay.addWidget(title)
        sub = QLabel("Управление плеером, аудио и библиотекой (всё помещается на экране 1920×1080)")
        sub.setStyleSheet("font-size: 12px; color: #9CA3AF; border: none; padding-bottom: 2px;")
        lay.addWidget(sub)

        def make_card(head_txt: str) -> Tuple[QFrame, QVBoxLayout]:
            f = QFrame()
            f.setStyleSheet("QFrame { background-color: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 12px; }")
            fl = QVBoxLayout(f)
            fl.setContentsMargins(14, 10, 14, 10)
            fl.setSpacing(7)
            hl = QLabel(head_txt)
            hl.setStyleSheet("font-size: 13px; font-weight: 600; color: #F3F4F6; border: none;")
            fl.addWidget(hl)
            return f, fl

        def add_switch_row(parent_lay: QVBoxLayout, label_txt: str, slot) -> ToggleSwitch:
            row = QHBoxLayout()
            sw = ToggleSwitch()
            sw.toggled.connect(slot)
            lbl = QLabel(label_txt)
            lbl.setWordWrap(True)
            lbl.setCursor(Qt.CursorShape.PointingHandCursor)
            lbl.setStyleSheet("font-size: 12.5px; color: #D1D5DB; border: none;")
            lbl.mousePressEvent = lambda _e, s=sw: s.toggle()
            row.addWidget(lbl, 1)
            row.addWidget(sw, 0)
            parent_lay.addLayout(row)
            return sw

        cols = QHBoxLayout()
        cols.setSpacing(12)
        left_col = QVBoxLayout()
        left_col.setSpacing(10)
        right_col = QVBoxLayout()
        right_col.setSpacing(10)

        ui_card, uil = make_card("Модули и вкладки")
        self.spek_enabled_checkbox = add_switch_row(
            uil,
            "Включить анализатор SPEK",
            lambda c: setattr(self, "spek_enabled", bool(c)),
        )
        self.directcut_enabled_checkbox = add_switch_row(
            uil,
            "Включить редактор обрезки DirectCut",
            lambda c: setattr(self, "directcut_enabled", bool(c)),
        )
        self.yt_clips_checkbox = add_switch_row(
            uil,
            "Показывать клипы YouTube (поиск официальных видео)\nАвтоматически ищет официальный клип и выводит значок только в колонке «Клип» таблицы треков.",
            self._on_youtube_clips_toggled,
        )
        self.right_info_tabs_checkbox = self.yt_clips_checkbox
        self.yt_badges_checkbox = self.yt_clips_checkbox
        self.trash_checkbox = add_switch_row(
            uil,
            "Внутренняя корзина (вкладка «Корзина»)",
            lambda c: (setattr(self, "trash_enabled", c), self._save_state(), self._rebuild_nav()),
        )
        restore_tabs_btn = QPushButton("Восстановить скрытые разделы")
        restore_tabs_btn.setStyleSheet("QPushButton { background: #1A1E26; color: #E5E7EB; border: 1px solid rgba(255,255,255,0.08); border-radius: 8px; padding: 7px 14px; font-size: 12px; } QPushButton:hover { background: #232833; }")
        restore_tabs_btn.clicked.connect(self._restore_hidden_tabs)
        uil.addWidget(restore_tabs_btn)
        left_col.addWidget(ui_card)

        local_card, locall = make_card("Папка с локальной музыкой")
        lmf_lbl = QLabel("Путь к папке с локальной музыкой")
        lmf_lbl.setStyleSheet("font-size: 11.5px; color: #9CA3AF; border: none;")
        locall.addWidget(lmf_lbl)
        lmf_row = QHBoxLayout()
        lmf_row.setSpacing(8)
        self.local_folder_edit = QLineEdit(self.local_music_folder)
        self.local_folder_edit.setPlaceholderText(r"Путь к папке с локальными треками (например D:\Music)...")
        self.local_folder_edit.setStyleSheet(
            "QLineEdit { background: #0B111E; color: #F1F5F9; border: 1px solid rgba(255,255,255,0.10); "
            "border-radius: 7px; padding: 6px 9px; font-size: 12px; }"
            "QLineEdit:focus { border: 1px solid #3B82F6; }"
        )
        lmf_btn = QPushButton("Обзор...")
        lmf_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        lmf_btn.setStyleSheet(
            "QPushButton { background: #1E293B; color: #E2E8F0; border: 1px solid rgba(255,255,255,0.10); "
            "border-radius: 7px; padding: 6px 12px; font-size: 12px; font-weight: 600; }"
            "QPushButton:hover { background: #2A3A52; }"
        )
        lmf_btn.clicked.connect(self._browse_local_music_folder)
        lmf_row.addWidget(self.local_folder_edit, 1)
        lmf_row.addWidget(lmf_btn, 0)
        locall.addLayout(lmf_row)
        self.local_folder_edit.editingFinished.connect(self._on_local_folder_edited)
        local_hint = QLabel("Независимый локальный источник: треки из этой папки всегда доступны в разделе «Треки» при выключенном онлайн-режиме.")
        local_hint.setWordWrap(True)
        local_hint.setStyleSheet("font-size: 11px; color: #64748B; border: none;")
        locall.addWidget(local_hint)
        left_col.addWidget(local_card)

        online_card, onlinel = make_card("Онлайн-режим (стриминг без рекламы)")
        self.online_mode_checkbox = add_switch_row(
            onlinel,
            "Онлайн-режим (поиск и стриминг студийных треков без рекламы)",
            self._on_online_mode_toggled,
        )
        online_hint = QLabel("По умолчанию выключен (0% нагрузки). При включении тихо проверяет и обновляет yt-dlp в фоне. Кнопка «+ В Треки» сохраняет трек в library.db навсегда.")
        online_hint.setWordWrap(True)
        online_hint.setStyleSheet("font-size: 11px; color: #64748B; border: none;")
        onlinel.addWidget(online_hint)
        left_col.addWidget(online_card)

        tg_card, tgl = make_card("Загрузка через Telegram (@DeezerMusicBot)")
        self.deezer_tg_checkbox = add_switch_row(
            tgl,
            "Загрузка музыки через Telegram (@DeezerMusicBot)",
            self._on_deezer_tg_toggled,
        )
        tg_hint = QLabel("По умолчанию выключено (0% нагрузки). При включении открывает вкладку «DEEZER TG» для скачивания 320 kbps / FLAC прямо в локальную папку.")
        tg_hint.setWordWrap(True)
        tg_hint.setStyleSheet("font-size: 11px; color: #64748B; border: none;")
        tgl.addWidget(tg_hint)
        left_col.addWidget(tg_card)

        pb_card, pbl = make_card("Аудио и воспроизведение")
        self.norm_checkbox = add_switch_row(pbl, "Нормализация громкости", self._on_normalizer_toggled)
        self.album_chain_checkbox = add_switch_row(
            pbl,
            "Цепочка альбомов (после окончания альбома автоматически запускать следующий альбом)",
            self._on_album_chain_toggled,
        )
        self.ll_autoremove_checkbox = add_switch_row(
            pbl,
            "Убирать треки / альбомы из раздела «Слушать позже» при 100% прослушивании",
            lambda c: (setattr(self, "listen_later_auto_remove", c), self._save_state()),
        )
        self.remember_prev_checkbox = add_switch_row(
            pbl,
            "Запоминать последний трек и тайминг, которые играли в плейлисте",
            lambda c: (setattr(self, "remember_prev_track_enabled", bool(c)), self._save_state()),
        )
        dev_lbl = QLabel("Устройство вывода")
        dev_lbl.setStyleSheet("font-size: 11.5px; color: #9CA3AF; border: none;")
        pbl.addWidget(dev_lbl)
        self.output_combo = DarkDropdown()
        self._populate_output_devices()
        self.output_combo.currentIndexChanged.connect(self._on_output_device_selected)
        pbl.addWidget(self.output_combo)
        left_col.addWidget(pb_card)
        left_col.addStretch(1)

        st_card, stl = make_card("Учёт прослушиваний и статистика")
        self.stats_collect_checkbox = add_switch_row(
            stl,
            "Собирать внутреннюю статистику прослушиваний",
            lambda c: (setattr(self, "stats_collection_enabled", bool(c)), self._save_state()),
        )
        thr_row = QHBoxLayout()
        thr_row.setSpacing(10)
        thr_lbl = QLabel("Засчитывать от:")
        thr_lbl.setStyleSheet("font-size: 12px; color: #CBD5E1; border: none;")
        self.thr_mode_combo = DarkDropdown()
        self.thr_mode_combo.addItems(["% от трека", "Секунды"])
        self.thr_mode_combo.setMinimumWidth(130)
        self.thr_mode_combo.currentIndexChanged.connect(lambda idx: (setattr(self, "stats_threshold_mode", "seconds" if idx == 1 else "percent"), self._save_state()))
        self.thr_enabled_checkbox = ToggleSwitch()
        self.thr_enabled_checkbox.setToolTip("Включить / выключить засчитывание трека по порогу")
        self.thr_enabled_checkbox.toggled.connect(self._on_thr_switch_toggled)
        self.thr_val_spin = NoWheelSpinBox()
        self.thr_val_spin.setRange(1, 600)
        self.thr_val_spin.setValue(self.stats_threshold_value)
        self.thr_val_spin.setFixedWidth(84)
        self.thr_val_spin.valueChanged.connect(lambda v: (setattr(self, "stats_threshold_value", int(v)), self._save_state()))
        thr_row.addWidget(thr_lbl)
        thr_row.addWidget(self.thr_mode_combo, 1)
        thr_row.addWidget(self.thr_enabled_checkbox, 0, Qt.AlignmentFlag.AlignVCenter)
        thr_row.addWidget(self.thr_val_spin)
        stl.addLayout(thr_row)
        right_col.addWidget(st_card)

        lfm_card, lfml = make_card("Last.fm Скробблинг")
        lfm_desc = QLabel("Прямое подключение по HTTPS к ws.audioscrobbler.com (десктоп-клиент Last.fm не требуется).")
        lfm_desc.setWordWrap(True)
        lfm_desc.setStyleSheet("font-size: 11.5px; color: #9CA3AF; border: none;")
        lfml.addWidget(lfm_desc)
        _lfm_input_css = (
            "QLineEdit { background: #0B111E; color: #F1F5F9; border: 1px solid rgba(255,255,255,0.10); "
            "border-radius: 7px; padding: 6px 9px; font-size: 12px; }"
            "QLineEdit:focus { border: 1px solid #3B82F6; }"
        )
        self.lastfm_user_edit = QLineEdit(self.lastfm_username)
        self.lastfm_user_edit.setPlaceholderText("Логин Last.fm")
        self.lastfm_user_edit.setStyleSheet(_lfm_input_css)
        self.lastfm_pass_edit = QLineEdit()
        self.lastfm_pass_edit.setPlaceholderText("Пароль (не сохраняется на диск)")
        self.lastfm_pass_edit.setEchoMode(QLineEdit.EchoMode.Password)
        self.lastfm_pass_edit.setStyleSheet(_lfm_input_css)
        self.lastfm_key_edit = QLineEdit(self.lastfm_api_key)
        self.lastfm_key_edit.setPlaceholderText("API Key")
        self.lastfm_key_edit.setStyleSheet(_lfm_input_css)
        self.lastfm_secret_edit = QLineEdit(self.lastfm_api_secret)
        self.lastfm_secret_edit.setPlaceholderText("API Secret")
        self.lastfm_secret_edit.setEchoMode(QLineEdit.EchoMode.Password)
        self.lastfm_secret_edit.setStyleSheet(_lfm_input_css)
        lfm_row1 = QHBoxLayout()
        lfm_row1.setSpacing(8)
        lfm_row1.addWidget(self.lastfm_user_edit, 1)
        lfm_row1.addWidget(self.lastfm_pass_edit, 1)
        lfml.addLayout(lfm_row1)
        lfm_row2 = QHBoxLayout()
        lfm_row2.setSpacing(8)
        lfm_row2.addWidget(self.lastfm_key_edit, 1)
        lfm_row2.addWidget(self.lastfm_secret_edit, 1)
        lfml.addLayout(lfm_row2)
        lfm_act = QHBoxLayout()
        lfm_act.setSpacing(10)
        self.lastfm_connect_btn = QPushButton("Подключить аккаунт")
        self.lastfm_connect_btn.setObjectName("BlueBtn")
        self.lastfm_connect_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.lastfm_connect_btn.clicked.connect(self._lastfm_connect_clicked)
        self.lastfm_status_lbl = QLabel(
            f"Подключён: {self.lastfm_username}" if (self.lastfm_session_key and self.lastfm_username) else "Не подключён"
        )
        self.lastfm_status_lbl.setStyleSheet(
            f"font-size: 11.5px; font-weight: 600; color: {'#4ADE80' if self.lastfm_session_key else '#94A3B8'}; border: none;"
        )
        self.lastfm_status_lbl.setWordWrap(True)
        lfm_act.addWidget(self.lastfm_connect_btn, 0)
        lfm_act.addWidget(self.lastfm_status_lbl, 1)
        lfml.addLayout(lfm_act)
        self.lastfm_enabled_checkbox = add_switch_row(
            lfml,
            "Отправлять прослушивания (скробблить) в Last.fm",
            lambda c: (setattr(self, "lastfm_enabled", bool(c)), self._save_state()),
        )
        right_col.addWidget(lfm_card)

        lyr_card, lyrl = make_card("Текст песни (Lyrics / Караоке)")
        self.auto_lyrics_checkbox = add_switch_row(
            lyrl,
            "Автоматически искать и синхронизировать текст трека",
            lambda c: (setattr(self, "auto_lyrics_enabled", bool(c)), self._save_state()),
        )
        lyr_lang_row = QHBoxLayout()
        lyr_lang_row.setSpacing(8)
        lyr_lang_lbl = QLabel("Язык перевода по умолчанию:")
        lyr_lang_lbl.setStyleSheet("font-size: 12px; color: #CBD5E1; border: none;")
        self.lyrics_lang_combo = DarkDropdown()
        for code, lbl in _LYRICS_LANG_OPTIONS:
            self.lyrics_lang_combo.addItem(lbl, code)
        self.lyrics_lang_combo.setMinimumWidth(140)
        self.lyrics_lang_combo.currentIndexChanged.connect(
            lambda _i: (setattr(self, "lyrics_target_lang", str(self.lyrics_lang_combo.currentData() or "ru")), self._save_state())
        )
        lyr_lang_row.addWidget(lyr_lang_lbl, 1)
        lyr_lang_row.addWidget(self.lyrics_lang_combo, 0)
        lyrl.addLayout(lyr_lang_row)
        right_col.addWidget(lyr_card)

        dc_card, dcl = make_card("DirectCut")
        dc_lbl = QLabel("Сохранение по умолчанию")
        dc_lbl.setStyleSheet("font-size: 11.5px; color: #9CA3AF; border: none;")
        dcl.addWidget(dc_lbl)
        self.dc_save_combo = DarkDropdown()
        self.dc_save_combo.addItems(["Всегда спрашивать", "Заменять оригинальный файл", "Сохранять как копию"])
        self.dc_save_combo.currentIndexChanged.connect(self._on_dc_save_combo_changed)
        dcl.addWidget(self.dc_save_combo)
        right_col.addWidget(dc_card)

        bk_card, bkl = make_card("Резервная копия и библиотека")
        bk_desc = QLabel("Оценки, история, теги, плейлисты и статистика SQLite в одном ZIP.")
        bk_desc.setWordWrap(True)
        bk_desc.setStyleSheet("font-size: 12px; color: #9CA3AF; border: none;")
        bkl.addWidget(bk_desc)
        bk_row = QHBoxLayout()
        bk_row.setSpacing(8)
        btn_exp = QPushButton("Сохранить резервную копию (.zip)")
        btn_exp.setObjectName("BlueBtn")
        btn_exp.clicked.connect(self._export_zip_backup)
        btn_imp = QPushButton("Загрузить резервную копию (.zip)")
        btn_imp.setStyleSheet("QPushButton { background: #1A1E26; color: #E5E7EB; border: 1px solid rgba(255,255,255,0.08); border-radius: 8px; padding: 7px 14px; font-size: 12px; } QPushButton:hover { background: #232833; }")
        btn_imp.clicked.connect(self._import_zip_backup)
        bk_row.addWidget(btn_exp)
        bk_row.addWidget(btn_imp)
        bkl.addLayout(bk_row)
        right_col.addWidget(bk_card)
        right_col.addStretch(1)

        cols.addLayout(left_col, 1)
        cols.addLayout(right_col, 1)
        lay.addLayout(cols)
        lay.addStretch(1)

        # Фиксированная нижняя панель с кнопкой «Применить» — ВСЕГДА видна на любом разрешении экрана
        apply_bar = QFrame()
        apply_bar.setStyleSheet("QFrame { background: #090E1A; border-top: 1px solid rgba(255,255,255,0.08); }")
        apply_row = QHBoxLayout(apply_bar)
        apply_row.setContentsMargins(24, 10, 24, 10)
        apply_row.setSpacing(12)
        self.settings_apply_status = QLabel("")
        self.settings_apply_status.setStyleSheet("color: #34D399; font-size: 12px; font-weight: 600; border: none; background: transparent;")
        apply_row.addStretch(1)
        apply_row.addWidget(self.settings_apply_status)
        apply_btn = QPushButton("Применить")
        apply_btn.setObjectName("BlueBtn")
        apply_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        apply_btn.setMinimumWidth(156)
        apply_btn.setFixedHeight(36)
        apply_btn.setStyleSheet(
            "QPushButton { background: #2563EB; color: #FFFFFF; border: none; border-radius: 8px; "
            "padding: 0 24px; font-size: 13px; font-weight: 600; }"
            "QPushButton:hover { background: #3B82F6; }"
        )
        apply_btn.clicked.connect(self._apply_settings_clicked)
        apply_row.addWidget(apply_btn)
        outer_lay.addWidget(apply_bar, 0)
        return outer

    def _create_ratings_panel(self) -> QWidget:
        w = QWidget()
        lay = QVBoxLayout(w)
        lay.setContentsMargins(20, 16, 20, 16)
        lay.setSpacing(12)

        top = QHBoxLayout()
        title = QLabel("Оценки")
        title.setStyleSheet("font-size: 20px; font-weight: 600;")
        top.addWidget(title)
        top.addStretch()
        self.rat_filter_btns: Dict[str, QPushButton] = {}
        for key, lbl in [("all", "Все"), ("tracks", "Треки"), ("albums", "Альбомы")]:
            b = QPushButton(lbl)
            b.setObjectName("ScaleBtn")
            b.setProperty("active", key == self.ratings_filter)
            b.clicked.connect(lambda _=False, k=key: self._set_ratings_filter(k))
            self.rat_filter_btns[key] = b
            top.addWidget(b)
        lay.addLayout(top)

        self.ratings_sort_combo = DarkDropdown()
        self.ratings_sort_combo.addItem("По оценке (сначала высокие)", "desc")
        self.ratings_sort_combo.addItem("По оценке (сначала низкие)", "asc")
        self.ratings_sort_combo.addItem("По названию (А–Я)", "title")
        self.ratings_sort_combo.setMinimumWidth(220)
        self.ratings_sort_combo.currentIndexChanged.connect(lambda _i: self._refresh_ratings_panel())
        top.addStretch(1)
        top.addWidget(self.ratings_sort_combo)

        self.ratings_scroll = QScrollArea()
        self.ratings_scroll.setWidgetResizable(True)
        self.ratings_scroll.setStyleSheet("QScrollArea { border: none; background: transparent; }")
        self.ratings_container = QWidget()
        self.ratings_layout = QVBoxLayout(self.ratings_container)
        self.ratings_layout.setContentsMargins(0, 0, 4, 0)
        self.ratings_layout.setSpacing(6)
        self.ratings_scroll.setWidget(self.ratings_container)
        lay.addWidget(self.ratings_scroll, 1)
        return w

    def _create_listenlater_panel(self) -> QWidget:
        w = QWidget()
        lay = QVBoxLayout(w)
        lay.setContentsMargins(20, 16, 20, 16)
        lay.setSpacing(12)
        hdr_card = QFrame()
        hdr_card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.06); border-radius: 12px; }")
        hdr_row = QHBoxLayout(hdr_card)
        hdr_row.setContentsMargins(20, 16, 20, 16)
        title = QLabel("Слушать позже")
        title.setStyleSheet("font-size: 20px; font-weight: 600; color: #FFFFFF; border: none; background: transparent;")
        hdr_row.addWidget(title)
        hdr_row.addStretch(1)
        self.ll_back_btn = QPushButton("← Назад")
        self.ll_back_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.ll_back_btn.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.ll_back_btn.setFixedHeight(32)
        self.ll_back_btn.setStyleSheet(
            "QPushButton { background: rgba(255,255,255,0.08); color: #E5E7EB; border: none; "
            "border-radius: 8px; padding: 0 14px; font-size: 12px; font-weight: 500; }"
            "QPushButton:hover { background: rgba(255,255,255,0.16); color: #FFFFFF; }"
        )
        self.ll_back_btn.clicked.connect(lambda: self._switch_view("tracks"))
        hdr_row.addWidget(self.ll_back_btn, 0, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignTop)
        lay.addWidget(hdr_card)

        self.ll_scroll = QScrollArea()
        self.ll_scroll.setWidgetResizable(True)
        self.ll_scroll.setStyleSheet("QScrollArea { border: none; background: transparent; } QScrollArea > QWidget > QWidget { background: transparent; }")
        self.ll_scroll.viewport().setStyleSheet("background: transparent;")
        self.ll_container = QWidget()
        self.ll_container.setStyleSheet("background: transparent;")
        self.ll_layout = QVBoxLayout(self.ll_container)
        self.ll_layout.setContentsMargins(0, 0, 4, 0)
        self.ll_layout.setSpacing(8)
        self.ll_scroll.setWidget(self.ll_container)
        lay.addWidget(self.ll_scroll, 1)
        return w

    def _create_album_panel(self) -> QWidget:
        w = QWidget()
        lay = QVBoxLayout(w)
        lay.setContentsMargins(22, 16, 22, 16)
        lay.setSpacing(14)

        head_card = QFrame()
        head_card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.06); border-radius: 14px; }")
        head = QHBoxLayout(head_card)
        head.setContentsMargins(20, 16, 20, 16)
        head.setSpacing(16)
        self.alb_cover = QLabel()
        self.alb_cover.setFixedSize(172, 172)
        self.alb_cover.setStyleSheet("background: #1C2230; border-radius: 14px; border: 1px solid rgba(255,255,255,0.10);")
        head.addWidget(self.alb_cover)

        info_col = QVBoxLayout()
        info_col.setSpacing(6)
        title_top_row = QHBoxLayout()
        title_top_row.setContentsMargins(0, 0, 0, 0)
        self.alb_title_lbl = QLabel("")
        self.alb_title_lbl.setWordWrap(True)
        self.alb_title_lbl.setStyleSheet("font-size: 22px; font-weight: 700; color: #ffffff; border: none; background: transparent;")
        title_top_row.addWidget(self.alb_title_lbl, 1)
        self.alb_back_btn = QPushButton("← Назад")
        self.alb_back_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.alb_back_btn.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.alb_back_btn.setFixedHeight(32)
        self.alb_back_btn.setStyleSheet(
            "QPushButton { background: rgba(255,255,255,0.08); color: #E5E7EB; border: none; "
            "border-radius: 8px; padding: 0 14px; font-size: 12px; font-weight: 500; }"
            "QPushButton:hover { background: rgba(255,255,255,0.16); color: #FFFFFF; }"
        )
        self.alb_back_btn.clicked.connect(self._go_back_from_detail)
        title_top_row.addWidget(self.alb_back_btn, 0, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignTop)
        info_col.addLayout(title_top_row)

        self.alb_artist_lbl = QLabel("")
        self.alb_artist_lbl.setStyleSheet("font-size: 14px; color: #9ba5b4; border: none; background: transparent;")
        self.alb_count_lbl = QLabel("")
        self.alb_count_lbl.setStyleSheet("font-size: 13px; color: #6e829f; border: none; background: transparent;")
        info_col.addWidget(self.alb_artist_lbl)
        info_col.addWidget(self.alb_count_lbl)

        act_row = QHBoxLayout()
        act_row.setSpacing(8)
        self.alb_play_btn = QPushButton("▶ Слушать альбом")
        self.alb_play_btn.setObjectName("BlueBtn")
        self.alb_play_btn.clicked.connect(self._play_selected_album)
        self.alb_ll_btn = QPushButton("Послушать позже")
        self.alb_ll_btn.setObjectName("DarkBtn")
        self.alb_ll_btn.clicked.connect(self._toggle_selected_album_listen_later)
        self.alb_rating_btn = RatingButton(
            0,
            "Оценка альбома: ",
            156,
            32,
            empty_label="Оценить альбом ★",
        )
        self.alb_rating_btn.ratingChanged.connect(self._on_selected_album_rating_changed)
        act_row.addWidget(self.alb_play_btn)
        act_row.addWidget(self.alb_ll_btn)
        act_row.addWidget(self.alb_rating_btn)
        act_row.addStretch()
        info_col.addLayout(act_row)
        info_col.addStretch()
        head.addLayout(info_col, 1)
        lay.addWidget(head_card)

        self.alb_tracks_scroll = QScrollArea()
        self.alb_tracks_scroll.setWidgetResizable(True)
        self.alb_tracks_scroll.setStyleSheet("QScrollArea { border: none; background: transparent; }")
        self.alb_tracks_container = QWidget()
        self.alb_tracks_layout = QVBoxLayout(self.alb_tracks_container)
        self.alb_tracks_layout.setContentsMargins(0, 0, 4, 0)
        self.alb_tracks_layout.setSpacing(4)
        self.alb_tracks_scroll.setWidget(self.alb_tracks_container)
        lay.addWidget(self.alb_tracks_scroll, 1)
        return w

    def _tab_label_map(self) -> Dict[str, str]:
        labels = {
            "tracks": "ТРЕКИ",
            "stats": "СТАТИСТИКА",
            "discographies": "ДИСКОГРАФИИ",
        }
        if getattr(self, "spek_enabled", True):
            labels["spek"] = "SPEK"
        if getattr(self, "directcut_enabled", True):
            labels["directcut"] = "DIRECTCUT"
        if getattr(self, "deezer_tg_enabled", False):
            labels["deezertg"] = "DEEZER TG"
        labels.update({
            "playlists": "ПЛЕЙЛИСТЫ",
            "ratings": "ОЦЕНКИ",
            "listenlater": "СЛУШАТЬ ПОЗЖЕ",
            "settings": "НАСТРОЙКИ",
        })
        if self.trash_enabled:
            labels["trash"] = "КОРЗИНА"
        for sec in self.custom_sections:
            labels[sec["id"]] = sec["name"]
        return labels

    def _rebuild_nav(self) -> None:
        labels = self._tab_label_map()
        hidden = set(getattr(self, "hidden_tabs", []))
        visible_labels = {k: v for k, v in labels.items() if k not in hidden or k in ("tracks", "settings")}
        valid = [k for k in self.tab_order if k in visible_labels]
        for k in visible_labels:
            if k not in valid:
                valid.append(k)
        items = [(k, visible_labels[k]) for k in valid]
        if self.active_tab not in visible_labels:
            self.active_tab = "tracks"
        self.nav_bar.rebuild(items, self.active_tab)

    def _on_tab_order_changed(self, new_order: List[str]) -> None:
        self.tab_order = new_order
        self._rebuild_nav()
        self._save_state()

    def _find_custom_section(self, tab_key: str) -> Optional[Dict[str, str]]:
        for sec in self.custom_sections:
            if sec["id"] == tab_key:
                return sec
        return None

    def _create_custom_section(self) -> None:
        dlg = CustomSectionDialog(self)
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return
        name, folder = dlg.get_values()
        sec_id = f"sec_{random.randint(100000, 999999)}"
        self.custom_sections.append({"id": sec_id, "name": name, "folder": folder})
        self.tab_order.append(sec_id)
        self._scan_folder_into_library(folder)
        self._save_state()
        self._rebuild_nav()
        self._switch_view(sec_id)

    def _on_tab_context_menu(self, tab_key: str, global_pos: QPoint) -> None:
        sec = self._find_custom_section(tab_key)
        if sec is None:
            return
        menu = make_dark_menu(self)
        act_edit = QAction("Изменить название / папку...", self)
        act_del = QAction("Удалить раздел", self)
        menu.addAction(act_edit)
        menu.addAction(act_del)
        chosen = menu.exec(global_pos)
        if chosen is act_edit:
            dlg = CustomSectionDialog(self, sec["name"], sec["folder"])
            if dlg.exec() == QDialog.DialogCode.Accepted:
                sec["name"], sec["folder"] = dlg.get_values()
                self._scan_folder_into_library(sec["folder"])
                self._save_state()
                self._rebuild_nav()
                if self.active_tab == tab_key:
                    self._refresh_table()
        elif chosen is act_del:
            self.custom_sections = [s for s in self.custom_sections if s["id"] != tab_key]
            self.tab_order = [k for k in self.tab_order if k != tab_key]
            if self.active_tab == tab_key:
                self.active_tab = "tracks"
            self._save_state()
            self._rebuild_nav()
            self._switch_view(self.active_tab)

    def _toggle_sidebar(self) -> None:
        self.sidebar_collapsed = True
        self._save_state()

    def _toggle_right_panel(self) -> None:
        if not hasattr(self, "right_side_panel"):
            return
        vis = not self.right_side_panel.isVisible()
        self.right_side_panel.setVisible(vis)
        if hasattr(self, "right_panel_toggle_btn"):
            self.right_panel_toggle_btn.setText("›" if vis else "‹")
        QTimer.singleShot(0, self._reflow_tracks_and_grids)

    def _toggle_right_panel_hotkey(self) -> None:
        fw = QApplication.focusWidget()
        if isinstance(fw, (QLineEdit, QTextEdit, QPlainTextEdit, QSpinBox)):
            return
        self._toggle_right_panel()

    def _set_sidebar_filter(self, f_key: str) -> None:
        self.sidebar_filter = "all" if self.sidebar_filter == f_key else f_key
        for k, b in self.sidebar_btns.items():
            b.setProperty("active", k == self.sidebar_filter)
            b.style().unpolish(b)
            b.style().polish(b)
        if self.active_tab != "tracks":
            self._switch_view("tracks")
        else:
            self._refresh_table()

    def _set_grid_category(self, cat: str) -> None:
        cat = cat if cat in ("tracks", "artists", "albums") else "tracks"
        self.grid_category = cat
        if hasattr(self, "cat_combo"):
            idx = self.cat_combo.findData(cat)
            if idx >= 0 and self.cat_combo.currentIndex() != idx:
                self.cat_combo.blockSignals(True)
                self.cat_combo.setCurrentIndex(idx)
                self.cat_combo.blockSignals(False)
        if hasattr(self, "view_stack"):
            view_idx = {"tracks": 0, "artists": 1, "albums": 2}[cat]
            self.view_stack.setCurrentIndex(view_idx)
            if cat == "artists":
                self.cat_scroll = self.artists_scroll
                self.cat_container = self.artists_container
                self.cat_grid = self.artists_grid
            elif cat == "albums":
                self.cat_scroll = self.albums_scroll
                self.cat_container = self.albums_container
                self.cat_grid = self.albums_grid
        # Мгновенно показываем готовый вид из QStackedWidget (перестраиваем только если данные реально изменились!)
        sig = self._current_filter_sig()
        if not self._view_dirty.get(cat, True) and self._view_sigs.get(cat) == sig:
            if hasattr(self, "recent_banner"):
                self.recent_banner.setVisible(self.sidebar_filter == "recent_added" and cat == "tracks" and self.active_tab == "tracks")
            self.count_label.setText(self._view_counts.get(cat, ""))
            return
        self._refresh_table()

    def _on_cutoff_toggled(self, checked: bool) -> None:
        self.show_cutoff_line = checked
        if hasattr(self, "spectrum_widget"):
            self.spectrum_widget.show_cutoff = checked
            self.spectrum_widget.update()
        self._save_state()

    def _save_current_lyrics(self) -> None:
        if not self.current_playing_path:
            return
        self.lyrics_map[self.current_playing_path] = self.rp_lyrics_edit.toPlainText()
        self._save_state()

    def _remember_nav_origin(self) -> None:
        if self.active_tab not in ("album", "artist"):
            self._return_origin = (self.active_tab, self.grid_category)

    def _get_back_button_text(self) -> str:
        origin_tab, origin_cat = getattr(self, "_return_origin", ("tracks", "artists"))
        if origin_tab == "listenlater":
            return "← Назад"
        if origin_tab == "tracks":
            if origin_cat == "albums":
                return "← Назад к альбомам"
            if origin_cat == "tracks":
                return "← Назад к трекам"
            return "← Назад к исполнителям"
        return "← Назад"

    def _set_now_labels(self, title: str, artist: str) -> None:
        primary_art, feat_art = _extract_artist_feat_parts(artist or "")
        base_title = (title or "Выберите трек").strip() or "Выберите трек"
        if feat_art and "feat." not in base_title.lower() and "ft." not in base_title.lower():
            base_title = f"{base_title} (feat. {feat_art})"
        self._raw_now_title = base_title
        self._raw_now_artist = primary_art or (artist or "")
        avail = max(120, min(286, (self.width() // 4) - 80))
        self.now_title.setToolTip(self._raw_now_title)
        self.now_artist.setToolTip(artist or self._raw_now_artist)
        self.now_title.setText(QFontMetrics(self.now_title.font()).elidedText(self._raw_now_title, Qt.TextElideMode.ElideRight, avail))
        self.now_artist.setText(QFontMetrics(self.now_artist.font()).elidedText(self._raw_now_artist, Qt.TextElideMode.ElideRight, avail))

    def eventFilter(self, obj, event) -> bool:
        if event.type() == QEvent.Type.Wheel and obj in (getattr(self, "vol_btn", None), getattr(self, "vol_slider", None)):
            delta = 5 if event.angleDelta().y() > 0 else -5
            nv = max(0, min(100, self.vol_slider.value() + delta))
            self.vol_slider.setValue(nv)
            event.accept()
            return True
        return super().eventFilter(obj, event)

    def _dismiss_popups(self) -> None:
        try:
            QToolTip.hideText()
            ap = QApplication.activePopupWidget()
            if ap is not None:
                ap.close()
            for w in QApplication.topLevelWidgets():
                if w is not self and w.isVisible():
                    wt = w.windowFlags()
                    if (wt & Qt.WindowType.ToolTip) == Qt.WindowType.ToolTip:
                        w.hide()
        except Exception:
            pass

    def _update_table_column_widths(self) -> None:
        if not hasattr(self, "table"):
            return
        vw = max(480, self.table.viewport().width())
        col4_w = 112 if getattr(self, "online_mode_enabled", False) else 82
        fixed_sum = 98 + col4_w + 68 + (50 if self.youtube_clips_enabled else 0) + 8
        avail = max(300, vw - fixed_sum)
        # Пропорции ~32% / 22% / 26% от общей ширины таблицы (нормализация на свободное пространство)
        w0 = max(220, int(avail * (32.0 / 80.0)))
        w1 = max(120, int(avail * (22.0 / 80.0)))
        w2 = max(100, avail - w0 - w1)
        self.table.setColumnWidth(0, w0)
        self.table.setColumnWidth(1, w1)
        self.table.setColumnWidth(2, w2)
        self.table.setColumnWidth(3, 98)
        self.table.setColumnWidth(4, col4_w)
        self.table.setColumnWidth(5, 50)
        self.table.setColumnWidth(6, 68)

    def _responsive_card_layout(self) -> Tuple[int, int, int, int]:
        spacing = 12
        avail_w = max(560, self.cat_scroll.viewport().width() - 20)
        base_w, base_h, base_cov = self._card_dims_for_scale()
        cols = max(2, int(round((avail_w + spacing) / max(1, base_w + spacing))))
        card_w = max(136, (avail_w - spacing * (cols - 1)) // cols)
        delta_h = base_h - base_w
        pad_c = max(6, int(round(base_w - base_cov)) // 2)
        cov_sz = max(96, card_w - pad_c * 2)
        card_h = cov_sz + pad_c * 2 + max(38, delta_h)
        return cols, card_w, card_h, cov_sz

    def _reflow_tracks_and_grids(self) -> None:
        self._update_table_column_widths()
        if getattr(self, "grid_category", "tracks") in ("artists", "albums") and hasattr(self, "cat_grid"):
            self._apply_responsive_card_sizes()

    def _apply_responsive_card_sizes(self) -> None:
        cols, card_w, card_h, cov_sz = self._responsive_card_layout()
        pad_c = max(6, (card_w - cov_sz) // 2)
        self.cat_container.setUpdatesEnabled(False)
        try:
            if self.grid_category == "artists" and getattr(self, "_cat_grid_kind", "") == "artists" and getattr(self, "_artist_card_refs", None):
                widgets = []
                while self.cat_grid.count():
                    w = self.cat_grid.takeAt(0).widget()
                    if w is not None:
                        widgets.append(w)
                for idx, w in enumerate(widgets):
                    if hasattr(w, "rescale"):
                        w.rescale(card_w, card_h, cov_sz)
                    self.cat_grid.addWidget(w, idx // cols, idx % cols)
            elif self.grid_category == "albums" and getattr(self, "_cat_grid_kind", "") == "albums" and getattr(self, "_album_card_refs", None):
                t_font = QFont("Segoe UI", 9)
                t_font.setBold(True)
                s_font = QFont("Segoe UI", 8)
                fm_t = QFontMetrics(t_font)
                fm_s = QFontMetrics(s_font)
                while self.cat_grid.count():
                    self.cat_grid.takeAt(0)
                for idx, ref in enumerate(self._album_card_refs):
                    card = ref["card"]
                    card.setFixedSize(card_w, card_h)
                    card.layout().setContentsMargins(pad_c, pad_c, pad_c, 8)
                    cov = ref["cov"]
                    cov.setFixedSize(cov_sz, cov_sz)
                    cov.setPixmap(make_square_rounded_pixmap(ref["pm"], cov_sz, 8.0))
                    nl = ref["nl"]
                    nl.setFixedWidth(cov_sz)
                    nl.setText(fm_t.elidedText(ref["raw_title"], Qt.TextElideMode.ElideRight, cov_sz))
                    sub = ref["sub"]
                    sub.setFixedWidth(cov_sz)
                    sub.setText(fm_s.elidedText(ref["raw_sub"], Qt.TextElideMode.ElideRight, cov_sz))
                    self.cat_grid.addWidget(card, idx // cols, idx % cols)
        finally:
            self.cat_container.setUpdatesEnabled(True)

    def showEvent(self, event) -> None:
        super().showEvent(event)
        QTimer.singleShot(0, self._reflow_tracks_and_grids)

    def resizeEvent(self, event) -> None:
        super().resizeEvent(event)
        if hasattr(self, "now_title") and hasattr(self, "now_artist"):
            self._set_now_labels(getattr(self, "_raw_now_title", self.now_title.text()), getattr(self, "_raw_now_artist", self.now_artist.text()))
        self._reflow_tracks_and_grids()

    def _go_back_from_detail(self) -> None:
        origin_tab, origin_cat = getattr(self, "_return_origin", ("tracks", "artists"))
        # 0 мс: НЕ перестраиваем таблицу и не перечитываем обложки, если категория уже активна!
        if origin_tab == "tracks" and origin_cat in ("artists", "albums", "tracks") and self.grid_category != origin_cat:
            self._set_grid_category(origin_cat)
        self._switch_view(origin_tab or "tracks")

    def _switch_view(self, key: str) -> None:
        self._dismiss_popups()
        if key in ("album", "artist") and self.active_tab not in ("album", "artist"):
            self._remember_nav_origin()
        self.active_tab = key
        self._selected_tab_key = key
        self.nav_bar.set_active(key)

        if key != "directcut":
            self.directcut_panel.stop_preview()
        if hasattr(self, "recent_banner"):
            self.recent_banner.setVisible(key == "tracks" and self.sidebar_filter == "recent_added" and self.grid_category == "tracks")

        if key == "tracks" or self._find_custom_section(key) is not None:
            # Мгновенное переключение готовой таблицы в QStackedWidget (0 мс, без пересборки и чтения диска!)
            self.stack.setCurrentIndex(0)
            cur_sig = (
                self.active_tab,
                self.sidebar_filter,
                self.grid_category,
                self.search_input.text().strip().lower(),
                self.search_scope,
                self.sort_combo.currentIndex(),
                self.scale_mode,
                len(self.tracks),
                len(self.listen_later),
                self.youtube_clips_enabled,
            )
            if getattr(self, "_library_dirty", False) or getattr(self, "_table_dirty", True) or getattr(self, "_last_table_sig", None) != cur_sig:
                self._refresh_table()
                self._table_dirty = False
                self._library_dirty = False
                self._last_table_sig = cur_sig
        elif key == "stats":
            # 0 мс: сначала переключаем страницу, пересчёт только при реальных изменениях (_stats_dirty)
            self.stack.setCurrentIndex(8)
            if getattr(self, "_stats_dirty", True) or not getattr(self, "_stats_loaded_once", False):
                self.stats_panel.refresh()
                self._stats_dirty = False
                self._stats_loaded_once = True
        elif key == "trash":
            self.stack.setCurrentIndex(9)
            self._refresh_trash_panel()
        elif key == "spek":
            if not getattr(self, "spek_enabled", True):
                self._switch_view("tracks")
                return
            self.stack.setCurrentIndex(1)
            self._spek_loaded_once = True
            cur_meta = self._get_track_by_path(self.current_playing_path)
            if cur_meta:
                self._start_spek_analysis(cur_meta)
            elif self.filtered_tracks:
                self._start_spek_analysis(self.filtered_tracks[0])
        elif key == "directcut":
            if not getattr(self, "directcut_enabled", True):
                self._switch_view("tracks")
                return
            self.stack.setCurrentIndex(4)
            self._dc_loaded_once = True
            if not self.directcut_panel.current_meta:
                cur_meta = self._get_track_by_path(self.current_playing_path)
                if cur_meta:
                    self.directcut_panel.load_track(cur_meta)
                elif self.filtered_tracks:
                    self.directcut_panel.load_track(self.filtered_tracks[0])
        elif key == "playlists":
            self.stack.setCurrentIndex(2)
            if getattr(self, "_playlists_dirty", True):
                self._refresh_saved_playlists()
                self._playlists_dirty = False
        elif key == "ratings":
            self.stack.setCurrentIndex(5)
            if getattr(self, "_ratings_dirty", True):
                self._refresh_ratings_panel()
                self._ratings_dirty = False
        elif key == "listenlater":
            self.stack.setCurrentIndex(6)
            if getattr(self, "_listenlater_dirty", True):
                self._refresh_listenlater_panel()
                self._listenlater_dirty = False
        elif key == "album":
            self.stack.setCurrentIndex(7)
            self._refresh_album_panel()
        elif key == "artist":
            self.stack.setCurrentIndex(10)
            self._refresh_artist_panel()
        elif key == "discographies":
            self.stack.setCurrentIndex(11)
            if getattr(self, "_disco_dirty", True) or not getattr(self, "_disco_loaded_once", False):
                self._refresh_discographies_panel()
                self._disco_dirty = False
                self._disco_loaded_once = True
        elif key == "lyrics":
            self.stack.setCurrentIndex(12)
            if hasattr(self, "main_lyrics_btn"):
                self.main_lyrics_btn.blockSignals(True)
                self.main_lyrics_btn.setChecked(True)
                self.main_lyrics_btn.blockSignals(False)
            if hasattr(self, "lyrics_panel"):
                self.lyrics_panel.sync_from_host()
                if self.auto_lyrics_enabled:
                    self._ensure_lyrics_loaded_for_current(force_online=False)
        elif key == "deezertg":
            if not getattr(self, "deezer_tg_enabled", False):
                self._switch_view("tracks")
                return
            self.stack.setCurrentIndex(13)
            if hasattr(self, "deezer_tg_panel"):
                self.deezer_tg_panel.on_activated()
        elif key == "settings":
            self.stack.setCurrentIndex(3)
            self._sync_settings_ui()
        if key != "deezertg" and hasattr(self, "deezer_tg_panel"):
            self.deezer_tg_panel.on_deactivated()
        if key != "lyrics" and hasattr(self, "main_lyrics_btn"):
            self.main_lyrics_btn.blockSignals(True)
            self.main_lyrics_btn.setChecked(False)
            self.main_lyrics_btn.blockSignals(False)

    def _set_spek_mode(self, mode: str) -> None:
        self.spectrum_widget.set_mode(mode)
        self.btn_mode_spectrum.setProperty("active", mode == "spectrum")
        self.btn_mode_real.setProperty("active", mode == "real")
        for b in [self.btn_mode_spectrum, self.btn_mode_real]:
            b.style().unpolish(b)
            b.style().polish(b)

    def _card_dims_for_scale(self) -> Tuple[int, int, int]:
        # Сдвинутая шкала: «Маленький» = прежний «Средний», «Средний» (по умолчанию) = прежний «Большой» (~7 в ряд), «Большой» = ~5 в ряд
        if self.scale_mode == "small":
            return 165, 210, 145
        if self.scale_mode == "large":
            return 265, 315, 240
        return 205, 255, 185

    def _set_scale(self, mode: str) -> None:
        self.scale_mode = mode
        for k, b in self.scale_btns.items():
            b.setProperty("active", k == mode)
            b.style().unpolish(b)
            b.style().polish(b)
        if self.grid_category in ("artists", "albums") and hasattr(self, "cat_grid"):
            # Мгновенный пересчёт размеров карточек с полным заполнением ширины без пустой полосы справа
            cols, card_w, card_h, cov_sz = self._responsive_card_layout()
            spacing = 12
            self.cat_container.setUpdatesEnabled(False)
            try:
                if self.grid_category == "artists" and self._cat_grid_kind == "artists" and self._artist_card_refs:
                    widgets = [self.cat_grid.takeAt(0).widget() for _ in range(self.cat_grid.count())]
                    widgets = [w for w in widgets if w is not None]
                    for idx, w in enumerate(widgets):
                        if hasattr(w, "rescale"):
                            w.rescale(card_w, card_h, cov_sz)
                        self.cat_grid.addWidget(w, idx // cols, idx % cols)
                    self._cat_grid_scale = mode
                elif self.grid_category == "albums" and self._cat_grid_kind == "albums" and self._album_card_refs:
                    t_font = QFont("Segoe UI", 9)
                    t_font.setBold(True)
                    s_font = QFont("Segoe UI", 8)
                    fm_t = QFontMetrics(t_font)
                    fm_s = QFontMetrics(s_font)
                    pad_c = max(6, (card_w - cov_sz) // 2)
                    while self.cat_grid.count():
                        self.cat_grid.takeAt(0)
                    for idx, ref in enumerate(self._album_card_refs):
                        card = ref["card"]
                        card.setFixedSize(card_w, card_h)
                        card.layout().setContentsMargins(pad_c, pad_c, pad_c, 8)
                        cov = ref["cov"]
                        cov.setFixedSize(cov_sz, cov_sz)
                        cov.setPixmap(make_square_rounded_pixmap(ref["pm"], cov_sz, 8.0))
                        nl = ref["nl"]
                        nl.setFixedWidth(cov_sz)
                        nl.setText(fm_t.elidedText(ref["raw_title"], Qt.TextElideMode.ElideRight, cov_sz))
                        sub = ref["sub"]
                        sub.setFixedWidth(cov_sz)
                        sub.setText(fm_s.elidedText(ref["raw_sub"], Qt.TextElideMode.ElideRight, cov_sz))
                        self.cat_grid.addWidget(card, idx // cols, idx % cols)
                    self._cat_grid_scale = mode
                else:
                    self._rebuild_category_cards(self.filtered_tracks)
            finally:
                self.cat_container.setUpdatesEnabled(True)
            return
        # Таблица треков: обновляем только высоту строк и размер иконок без полного сброса
        row_h = {"small": 40, "medium": 62, "large": 86}[self.scale_mode]
        icon_sz = {"small": 28, "medium": 48, "large": 72}[self.scale_mode]
        self.table.setUpdatesEnabled(False)
        try:
            self.table.setIconSize(QSize(icon_sz, icon_sz))
            for r in range(self.table.rowCount()):
                self.table.setRowHeight(r, row_h)
        finally:
            self.table.setUpdatesEnabled(True)

    def _scan_folder_into_library(self, folder: str) -> int:
        existing = {os.path.normcase(os.path.abspath(t.path)) for t in self.tracks}
        added = 0
        for root_dir, _, files in os.walk(folder):
            for name in files:
                if Path(name).suffix.lower() in SUPPORTED_EXTS:
                    full = os.path.normpath(os.path.join(root_dir, name))
                    key = os.path.normcase(os.path.abspath(full))
                    if key not in existing:
                        self.tracks.append(read_track_meta(full))
                        existing.add(key)
                        added += 1
        return added

    def _folder_signature(self, folder: str) -> tuple:
        entries = []
        try:
            stack = [folder]
            while stack:
                cur = stack.pop()
                try:
                    with os.scandir(cur) as it:
                        for e in it:
                            try:
                                if e.is_dir(follow_symlinks=False):
                                    stack.append(e.path)
                                elif Path(e.name).suffix.lower() in SUPPORTED_EXTS:
                                    st = e.stat(follow_symlinks=False)
                                    entries.append((e.path, int(getattr(st, "st_mtime_ns", st.st_mtime * 1e9)), int(st.st_size)))
                            except OSError:
                                continue
                except OSError:
                    continue
        except Exception:
            pass
        entries.sort()
        return tuple(entries)

    def _poll_tracked_folders(self) -> None:
        folders: List[str] = []
        seen = set()
        for f in list(getattr(self, "tracked_folders", []) or []):
            if f and os.path.isdir(f):
                nf = os.path.normcase(os.path.abspath(f))
                if nf not in seen:
                    seen.add(nf)
                    folders.append(f)
        for sec in list(getattr(self, "custom_sections", []) or []):
            sf = sec.get("folder", "") if isinstance(sec, dict) else ""
            if sf and os.path.isdir(sf):
                nf = os.path.normcase(os.path.abspath(sf))
                if nf not in seen:
                    seen.add(nf)
                    folders.append(sf)
        if not folders:
            return
        added_total = 0
        for f in folders:
            nf = os.path.normcase(os.path.abspath(f))
            sig = self._folder_signature(f)
            prev_sig = self._folder_sig_cache.get(nf)
            if prev_sig is None:
                self._folder_sig_cache[nf] = sig
                continue
            if sig != prev_sig:
                self._folder_sig_cache[nf] = sig
                added_total += self._scan_folder_into_library(f)
        if added_total > 0:
            self._save_state()
            self._refresh_table()
            if self.active_tab == "ratings":
                self._refresh_ratings_panel()
            elif self.active_tab == "artist":
                self._refresh_artist_panel(animate_coverflow=False)
            elif self.active_tab == "listenlater":
                self._refresh_listenlater_panel()

    def _add_folder(self) -> None:
        folder = QFileDialog.getExistingDirectory(self, "Выберите папку с музыкой")
        if not folder:
            return
        norm_folder = os.path.normpath(folder)
        if not any(os.path.normcase(os.path.abspath(f)) == os.path.normcase(os.path.abspath(norm_folder)) for f in self.tracked_folders):
            self.tracked_folders.append(norm_folder)
        added = self._scan_folder_into_library(norm_folder)
        self._folder_sig_cache[os.path.normcase(os.path.abspath(norm_folder))] = self._folder_signature(norm_folder)
        self._save_state()
        if added:
            self._refresh_table()

    def _add_files(self) -> None:
        files, _ = QFileDialog.getOpenFileNames(
            self,
            "Выберите аудиофайлы",
            "",
            "Audio Files (*.mp3 *.flac *.wav *.m4a *.ogg *.aac *.opus *.wma *.amr *.3gp);;All Files (*.*)",
        )
        if not files:
            return
        existing = {os.path.normcase(os.path.abspath(t.path)) for t in self.tracks}
        for f in files:
            norm = os.path.normpath(f)
            key = os.path.normcase(os.path.abspath(norm))
            if key not in existing:
                self.tracks.append(read_track_meta(norm))
                existing.add(key)
        self._save_state()
        self._refresh_table()

    def _track_for_table_row(self, row: int) -> Optional[TrackMeta]:
        it0 = self.table.item(row, 0)
        if it0 is not None:
            p = it0.data(Qt.ItemDataRole.UserRole)
            if p:
                meta = next((t for t in self.tracks if t.path == p), None)
                if meta is not None:
                    return meta
        if 0 <= row < len(self.filtered_tracks):
            return self.filtered_tracks[row]
        return None

    def _paths_for_rows(self, rows: List[int]) -> List[str]:
        out: List[str] = []
        for r in rows:
            m = self._track_for_table_row(r)
            if m is not None:
                out.append(m.path)
        return out

    def _is_in_listen_later(self, t: TrackMeta) -> bool:
        alb_key = make_album_key(t.album_artist or t.artist, t.album)
        tk = f"track::{t.path}"
        return any(e.get("key") in (alb_key, tk) for e in self.listen_later)

    def _refresh_table(self) -> None:
        sec = self._find_custom_section(self.active_tab)
        if sec is not None:
            pool = [t for t in self.tracks if is_path_in_folder(t.path, sec["folder"])]
            self.section_path_lbl.setText(sec["folder"])
        else:
            # Строгое разделение локальной библиотеки и онлайн-режима
            if getattr(self, "online_mode_enabled", False):
                q_now = self.search_input.text().strip()
                if q_now and getattr(self, "_online_search_results", None):
                    pool = list(self._online_search_results)
                    self.section_path_lbl.setText(f"Онлайн-поиск · {q_now}")
                else:
                    saved_ids = getattr(self, "_online_saved_ids", set())
                    pool = [
                        t for t in self.tracks
                        if getattr(t, "is_online", False)
                        and (getattr(t, "comment", "") != "stream_search" or t.path in saved_ids)
                        and not self._is_in_listen_later(t)
                    ]
                    self.section_path_lbl.setText("Онлайн-медиатека (library.db)")
            else:
                # В локальном режиме показываются файлы с диска + сохранённые онлайн-треки («Добавить в раздел Треки»)
                saved_ids = getattr(self, "_online_saved_ids", set())
                pool = [
                    t for t in self.tracks
                    if (
                        not getattr(t, "is_online", False)
                        or getattr(t, "comment", "") == "saved"
                        or t.path in saved_ids
                    )
                    and not self._is_in_listen_later(t)
                ]
                self.section_path_lbl.setText(getattr(self, "local_music_folder", "") or "")

        # Sidebar filter: Recently Added / Recently Played
        if self.sidebar_filter == "recent_added":
            pool = sorted(pool, key=lambda x: os.path.getctime(x.path) if os.path.exists(x.path) else 0, reverse=True)
            self.section_path_lbl.setText("Недавно добавленные")
        elif self.sidebar_filter == "recent_played":
            played_ts: Dict[str, int] = {}
            try:
                conn = sqlite3.connect(str(self._stats_db_path))
                for tp, ts in conn.execute("SELECT track_path, MAX(played_at) FROM play_events GROUP BY track_path"):
                    played_ts[tp] = int(ts or 0)
                conn.close()
            except Exception:
                pass
            pool = sorted([t for t in pool if t.path in played_ts], key=lambda x: played_ts.get(x.path, 0), reverse=True)
            self.section_path_lbl.setText("Недавно прослушанные")

        q = self.search_input.text().strip().lower()
        scope = self.search_scope
        def matches(t: TrackMeta) -> bool:
            if not q:
                return True
            q_clean = q.lstrip("#").strip() or q
            raw_ut = self.custom_tags.get(t.path, [])
            user_tags = " ".join(str(x) for x in raw_ut if x).lower() if isinstance(raw_ut, list) else str(raw_ut).lower()
            t_title = (t.title or "").lower()
            t_artist = (t.artist or "").lower()
            t_album = (t.album or "").lower()
            t_genre = (t.genre or "").lower()
            if scope == "title":
                return q in t_title
            if scope == "artist":
                return q in t_artist
            if scope == "album":
                return q in t_album
            if scope == "tags":
                return q_clean in user_tags or q in user_tags or q_clean in t_genre
            return q in t_title or q in t_artist or q in t_album or q_clean in user_tags or q_clean in t_genre

        if getattr(self, "online_mode_enabled", False) and self.search_input.text().strip() and getattr(self, "_online_search_results", None):
            items = list(pool)
        else:
            items = [t for t in pool if matches(t)]
        if self.sidebar_filter == "all":
            sort_idx = self.sort_combo.currentIndex()
            self.table.allow_internal_reorder = (sort_idx == 0 and self.grid_category == "tracks")
            if sort_idx == 0:
                order = self.custom_orders.get(self.active_tab, [])
                if order:
                    idx_map = {p: i for i, p in enumerate(order)}
                    items.sort(key=lambda x: idx_map.get(x.path, 10**9))
            elif sort_idx == 1:
                items.sort(key=lambda x: x.title.lower())
            elif sort_idx == 2:
                items.sort(key=lambda x: x.artist.lower())
            elif sort_idx == 3:
                items.sort(key=lambda x: x.bitrate_kbps, reverse=True)
            elif sort_idx == 4:
                items.sort(key=lambda x: x.size_bytes, reverse=True)
            elif sort_idx == 5:
                # Недавно добавленные (по cached added_time / os.path.getctime)
                items.sort(
                    key=lambda x: (
                        float(x.added_time or 0.0)
                        if float(x.added_time or 0.0) > 0.0
                        else (os.path.getctime(x.path) if os.path.exists(x.path) else 0.0)
                    ),
                    reverse=True,
                )
            elif sort_idx == 6:
                # Недавно прослушанные (по кэшу MAX(played_at) из SQLite)
                played_ts = self._get_last_played_ts_map()
                items.sort(key=lambda x: played_ts.get(x.path, 0), reverse=True)

        self.filtered_tracks = items
        total_bytes = sum(t.size_bytes for t in items)
        total_sec = sum(t.duration_sec for t in items)
        self.summary_size.setText(f"{format_size_bytes(total_bytes)} • {max(0, round(total_sec / 60))} min")

        is_recent_added = (self.sidebar_filter == "recent_added" and self.grid_category == "tracks" and self.active_tab == "tracks")
        if hasattr(self, "recent_banner"):
            self.recent_banner.setVisible(is_recent_added)
            if is_recent_added:
                rp = getattr(self, "recent_period", "today")
                for pk, pb in getattr(self, "recent_period_btns", {}).items():
                    if pk == rp:
                        pb.setStyleSheet("QPushButton { background: #3B82F6; color: #FFFFFF; border: none; border-radius: 13px; padding: 5px 12px; font-size: 11.5px; font-weight: 600; }")
                    else:
                        pb.setStyleSheet("QPushButton { background: rgba(255,255,255,0.06); color: #CBD5E1; border: 1px solid rgba(255,255,255,0.08); border-radius: 13px; padding: 5px 12px; font-size: 11.5px; }")
        if hasattr(self, "view_stack"):
            self.view_stack.setCurrentIndex({"tracks": 0, "artists": 1, "albums": 2}.get(self.grid_category, 0))
        if self.grid_category == "artists":
            self.cat_scroll = self.artists_scroll
            self.cat_container = self.artists_container
            self.cat_grid = self.artists_grid
            self._populate_artists_grid(items)
            return
        if self.grid_category == "albums":
            self.cat_scroll = self.albums_scroll
            self.cat_container = self.albums_container
            self.cat_grid = self.albums_grid
            self._populate_albums_grid(items)
            return
        row_h = 68 if is_recent_added else {"small": 40, "medium": 62, "large": 86}[self.scale_mode]
        icon_sz = {"small": 28, "medium": 48, "large": 72}[self.scale_mode]
        self._table_row_by_path = {}
        self.table.setUpdatesEnabled(False)
        self.table.blockSignals(True)
        try:
            self.table.setRowCount(len(items))
            self.table.setIconSize(QSize(icon_sz, icon_sz))
            if self.youtube_clips_enabled and self._yt_icon_cached is None:
                self._yt_icon_cached = QIcon(make_youtube_icon_pixmap(20, 14))

            placeholder_ic = self._get_cover_placeholder_icon(icon_sz)
            for r, t in enumerate(items):
                self._table_row_by_path[t.path] = r
                self.table.setRowHeight(r, row_h)
                cell_text = self._format_track_title_cell(t)
                tip_text = t.title or Path(t.path).stem
                title_item = QTableWidgetItem(cell_text)
                title_item.setData(Qt.ItemDataRole.UserRole, t.path)
                cached_pm = self.cover_cache.get(t.path)
                if cached_pm is not None:
                    title_item.setIcon(QIcon(cached_pm))
                    title_item.setData(Qt.ItemDataRole.UserRole + 1, True)
                else:
                    # Ленивая загрузка: ставим лёгкий кэшированный плейсхолдер, реальную обложку подгрузим только для видимых строк
                    title_item.setIcon(placeholder_ic)
                    title_item.setData(Qt.ItemDataRole.UserRole + 1, False)
                title_item.setToolTip(tip_text)
                title_item.setForeground(QColor("#F1F5F9"))
                title_item.setTextAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
                artist_item = QTableWidgetItem(t.artist or "Неизвестный исполнитель")
                artist_item.setForeground(QColor("#CBD5E1"))
                artist_item.setTextAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
                album_item = QTableWidgetItem(t.album or "—")
                album_item.setToolTip(t.album or "")
                album_item.setForeground(QColor("#94A3B8"))
                album_item.setTextAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
                qual_str = f"{t.fmt} {t.bitrate_kbps}k" if t.bitrate_kbps else t.fmt
                qual_item = QTableWidgetItem(qual_str)
                qual_item.setForeground(QColor("#94A3B8"))
                qual_item.setTextAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
                is_on_row = bool(getattr(t, "is_online", False)) and bool(getattr(self, "online_mode_enabled", False))
                size_item = QTableWidgetItem("" if is_on_row else ("STREAM" if getattr(t, "is_online", False) else format_size_bytes(t.size_bytes)))
                size_item.setForeground(QColor("#60A5FA" if getattr(t, "is_online", False) else "#94A3B8"))
                size_item.setTextAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
                dur_item = QTableWidgetItem(format_time_sec(t.duration_sec))
                dur_item.setForeground(QColor("#94A3B8"))
                dur_item.setTextAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
                self.table.setItem(r, 0, title_item)
                self.table.setItem(r, 1, artist_item)
                self.table.setItem(r, 2, album_item)
                self.table.setItem(r, 3, qual_item)
                self.table.setItem(r, 4, size_item)
                if is_on_row:
                    saved_now = (t.path in getattr(self, "_online_saved_ids", set())) or getattr(t, "comment", "") == "saved"
                    add_btn = QPushButton("В Треках ✓" if saved_now else "+ В Треки")
                    add_btn.setCursor(Qt.CursorShape.PointingHandCursor)
                    if saved_now:
                        add_btn.setStyleSheet(
                            "QPushButton { background: rgba(16,185,129,0.16); color: #6EE7B7; border: 1px solid rgba(16,185,129,0.40); "
                            "border-radius: 6px; padding: 3px 8px; font-size: 11px; font-weight: 600; margin: 4px 2px; }"
                        )
                    else:
                        add_btn.setStyleSheet(
                            "QPushButton { background: rgba(59,130,246,0.18); color: #93C5FD; border: 1px solid rgba(59,130,246,0.45); "
                            "border-radius: 6px; padding: 3px 8px; font-size: 11px; font-weight: 600; margin: 4px 2px; }"
                            "QPushButton:hover { background: #2563EB; color: #FFFFFF; }"
                        )
                    add_btn.clicked.connect(lambda _=False, _m=t, _b=add_btn: self._save_online_track_to_library(_m, _b))
                    self.table.setCellWidget(r, 4, add_btn)
                # Без тяжёлых setCellWidget: лёгкий QTableWidgetItem с готовой иконкой из кэша
                yt_url = self.youtube_links.get(t.path, "") if self.youtube_clips_enabled else ""
                yt_item = QTableWidgetItem("")
                if yt_url and self._yt_icon_cached is not None:
                    yt_item.setIcon(self._yt_icon_cached)
                    yt_item.setData(Qt.ItemDataRole.UserRole, yt_url)
                    yt_item.setToolTip("Открыть клип на YouTube")
                self.table.setItem(r, 5, yt_item)
                self.table.setItem(r, 6, dur_item)

            self.table.setColumnHidden(5, not self.youtube_clips_enabled)
            self._update_table_column_widths()
        finally:
            self.table.blockSignals(False)
            self.table.setUpdatesEnabled(True)
        self._last_table_sig = (
            self.active_tab,
            self.sidebar_filter,
            self.grid_category,
            self.search_input.text().strip().lower(),
            self.search_scope,
            self.sort_combo.currentIndex(),
            self.scale_mode,
            len(self.tracks),
            len(self.listen_later),
            self.youtube_clips_enabled,
            bool(getattr(self, "online_mode_enabled", False)),
        )
        self._table_dirty = False
        self._library_dirty = False
        self._view_dirty["tracks"] = False
        self._view_sigs["tracks"] = self._current_filter_sig()
        if getattr(self, "online_mode_enabled", False) and getattr(self, "_online_search_in_progress", False) and not items:
            self.count_label.setText("Поиск...")
        else:
            self._view_counts["tracks"] = f"{len(items)} Треков"
            self.count_label.setText(self._view_counts["tracks"])
        self._schedule_visible_table_covers()
        if self.youtube_clips_enabled:
            self._schedule_youtube_scan(items[:30])

    def _get_last_played_ts_map(self) -> Dict[str, int]:
        if not getattr(self, "_last_played_ts_dirty", True) and isinstance(getattr(self, "_last_played_ts_cache", None), dict):
            return self._last_played_ts_cache
        played_ts: Dict[str, int] = {}
        try:
            conn = sqlite3.connect(str(self._stats_db_path))
            for tp, ts in conn.execute("SELECT track_path, MAX(played_at) FROM play_events GROUP BY track_path"):
                if tp:
                    played_ts[str(tp)] = int(ts or 0)
            conn.close()
        except Exception:
            pass
        self._last_played_ts_cache = played_ts
        self._last_played_ts_dirty = False
        return played_ts

    def _current_filter_sig(self):
        return (
            self.active_tab,
            self.sidebar_filter,
            self.search_input.text().strip().lower() if hasattr(self, "search_input") else "",
            self.search_scope,
            self.sort_combo.currentIndex() if hasattr(self, "sort_combo") else 1,
            self.scale_mode,
            len(self.tracks),
            len(self.listen_later),
            self.youtube_clips_enabled,
        )

    def _compute_filtered_tracks(self) -> List[TrackMeta]:
        items = list(self.tracks)
        q = self.search_input.text().strip().lower() if hasattr(self, "search_input") else ""
        if q:
            items = [
                t for t in items
                if q in (t.title or "").lower()
                or q in (t.artist or "").lower()
                or q in (t.album or "").lower()
                or q in (t.genre or "").lower()
            ]
        return items

    def _populate_tracks_table(self, items: List[TrackMeta]) -> None:
        self._refresh_table() if self.grid_category == "tracks" else None

    def _populate_artists_grid(self, items: List[TrackMeta]) -> None:
        sig = self._current_filter_sig()
        if not self._view_dirty.get("artists", True) and self._view_sigs.get("artists") == sig and self.artists_grid.count() > 0:
            self.count_label.setText(self._view_counts.get("artists", ""))
            return
        self.artists_container.setUpdatesEnabled(False)
        try:
            while self.artists_grid.count():
                it = self.artists_grid.takeAt(0)
                if it.widget():
                    it.widget().deleteLater()
            spacing = 12
            self.artists_grid.setSpacing(spacing)
            self.artists_grid.setAlignment(Qt.AlignmentFlag.AlignTop | Qt.AlignmentFlag.AlignLeft)
            prev_scroll = self.cat_scroll
            self.cat_scroll = self.artists_scroll
            cols, card_w, card_h, cov_sz = self._responsive_card_layout()
            self.cat_scroll = prev_scroll

            self._artist_card_refs = {}
            self._artists_card_refs = self._artist_card_refs
            groups: Dict[str, List[TrackMeta]] = {}
            display_names: Dict[str, str] = {}
            for t in items:
                raw_art = (t.album_artist or t.artist or "Неизвестный исполнитель").strip()
                primary_art = _split_primary_artist(raw_art) or "Неизвестный исполнитель"
                lk = primary_art.lower()
                if lk not in display_names:
                    display_names[lk] = primary_art
                groups.setdefault(display_names[lk], []).append(t)
            s_idx = self.sort_combo.currentIndex() if hasattr(self, "sort_combo") else 1
            if s_idx == 3:
                names = sorted(groups.keys(), key=lambda n: max((t.bitrate_kbps for t in groups[n]), default=0), reverse=True)
            elif s_idx == 4:
                names = sorted(groups.keys(), key=lambda n: sum(t.size_bytes for t in groups[n]), reverse=True)
            elif s_idx == 5:
                names = sorted(groups.keys(), key=lambda n: max((float(t.added_time or 0.0) for t in groups[n]), default=0.0), reverse=True)
            elif s_idx == 6:
                _pts = self._get_last_played_ts_map()
                names = sorted(groups.keys(), key=lambda n: max((_pts.get(t.path, 0) for t in groups[n]), default=0), reverse=True)
            else:
                names = sorted(groups.keys(), key=str.lower)
            cnt_txt = f"{len(names)} Исполнителей"
            self._view_counts["artists"] = cnt_txt
            if self.grid_category == "artists":
                self.count_label.setText(cnt_txt)
            for idx, name in enumerate(names):
                g_tr = groups[name]
                alb_cnt = len({make_album_key(t.album_artist or t.artist, t.album) for t in g_tr})
                a_key = _artist_photo_key(name)
                online_pm = self._artist_cached_photo(name)
                if online_pm is not None and not online_pm.isNull():
                    pm = online_pm
                    sq_key = (f"art:{a_key}", cov_sz)
                else:
                    fb_p = g_tr[0].path if g_tr else ""
                    pm = self._album_card_pm_cache.get(fb_p) if fb_p else None
                    if pm is None and fb_p:
                        pm = extract_cover_pixmap(fb_p, 220)
                        if pm is not None:
                            self._album_card_pm_cache[fb_p] = pm
                    sq_key = (f"fb:{fb_p}", cov_sz)
                    self._request_artist_photo(name)
                card = _ArtistPosterCard(name, max(1, alb_cnt), pm, card_w=card_w, card_h=card_h, cov_sz=cov_sz, parent=self.artists_container)
                hit_sq, cached_sq = _lru_get(_ARTIST_CARD_SQ_LRU, sq_key)
                if hit_sq and cached_sq is not None and not cached_sq.isNull():
                    card._cached_sq = cached_sq
                elif pm is not None and not pm.isNull():
                    _lru_put(_ARTIST_CARD_SQ_LRU, sq_key, card._cached_sq, limit=_LRU_LIMIT)
                card.clicked.connect(lambda n=name: QTimer.singleShot(0, lambda nn=n: self._open_artist_page(nn)))
                card.contextRequested.connect(lambda gpos, n=name, gt=g_tr: self._show_artist_context_menu(n, gt, gpos))
                self._artist_card_refs[a_key] = card
                self.artists_grid.addWidget(card, idx // cols, idx % cols)
            self._view_dirty["artists"] = False
            self._view_sigs["artists"] = sig
            self._cat_grid_kind = "artists"
            self._cat_grid_scale = self.scale_mode
        finally:
            self.artists_container.setUpdatesEnabled(True)

    def _populate_albums_grid(self, items: List[TrackMeta]) -> None:
        sig = self._current_filter_sig()
        if not self._view_dirty.get("albums", True) and self._view_sigs.get("albums") == sig and self.albums_grid.count() > 0:
            self.count_label.setText(self._view_counts.get("albums", ""))
            return
        self.albums_container.setUpdatesEnabled(False)
        try:
            while self.albums_grid.count():
                it = self.albums_grid.takeAt(0)
                if it.widget():
                    it.widget().deleteLater()
            self._album_card_refs = []
            self._albums_card_refs = self._album_card_refs
            spacing = 12
            self.albums_grid.setSpacing(spacing)
            self.albums_grid.setAlignment(Qt.AlignmentFlag.AlignTop | Qt.AlignmentFlag.AlignLeft)
            prev_scroll = self.cat_scroll
            self.cat_scroll = self.albums_scroll
            cols, card_w, card_h, cov_sz = self._responsive_card_layout()
            self.cat_scroll = prev_scroll

            alb_groups: Dict[str, List[TrackMeta]] = {}
            for t in items:
                k = make_album_key(t.album_artist or t.artist, t.album)
                alb_groups.setdefault(k, []).append(t)
            s_idx = self.sort_combo.currentIndex() if hasattr(self, "sort_combo") else 1
            if s_idx == 2:
                keys = sorted(alb_groups.keys(), key=lambda k: (alb_groups[k][0].album_artist or alb_groups[k][0].artist or "").lower())
            elif s_idx == 3:
                keys = sorted(alb_groups.keys(), key=lambda k: max((t.bitrate_kbps for t in alb_groups[k]), default=0), reverse=True)
            elif s_idx == 4:
                keys = sorted(alb_groups.keys(), key=lambda k: sum(t.size_bytes for t in alb_groups[k]), reverse=True)
            elif s_idx == 5:
                keys = sorted(alb_groups.keys(), key=lambda k: max((float(t.added_time or 0.0) for t in alb_groups[k]), default=0.0), reverse=True)
            elif s_idx == 6:
                _pts = self._get_last_played_ts_map()
                keys = sorted(alb_groups.keys(), key=lambda k: max((_pts.get(t.path, 0) for t in alb_groups[k]), default=0), reverse=True)
            else:
                keys = sorted(alb_groups.keys(), key=lambda k: (_strip_disc_suffix(alb_groups[k][0].album or "")).lower())
            cnt_txt = f"{len(keys)} Альбомов"
            self._view_counts["albums"] = cnt_txt
            if self.grid_category == "albums":
                self.count_label.setText(cnt_txt)
            t_font = QFont("Segoe UI", 9)
            t_font.setBold(True)
            s_font = QFont("Segoe UI", 8)
            fm_t = QFontMetrics(t_font)
            fm_s = QFontMetrics(s_font)
            pad_c = max(6, (card_w - cov_sz) // 2)
            for idx, k in enumerate(keys):
                g_tr = alb_groups[k]
                t0 = g_tr[0]
                card = _AlbumDragCard([t.path for t in g_tr], parent=self.albums_container)
                card.setFixedSize(card_w, card_h)
                card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px; } QFrame:hover { border-color: #2563EB; background: #162033; }")
                cl = QVBoxLayout(card)
                cl.setContentsMargins(pad_c, pad_c, pad_c, 8)
                cl.setSpacing(5)
                cov = QLabel(card)
                cov.setFixedSize(cov_sz, cov_sz)
                cov.setStyleSheet("background: transparent; border: none;")
                pm = self._album_card_pm_cache.get(t0.path)
                if pm is None:
                    pm = extract_cover_pixmap(t0.path, 380)
                    if pm is not None:
                        self._album_card_pm_cache[t0.path] = pm
                cov.setPixmap(make_square_rounded_pixmap(pm, cov_sz, 8.0))
                cl.addWidget(cov, 0, Qt.AlignmentFlag.AlignCenter)
                raw_title = _strip_disc_suffix(t0.album or "Без альбома") or "Без альбома"
                rat = self.album_ratings.get(k, 0)
                if rat > 0:
                    raw_title = f"{raw_title} ★{rat}"
                nl = QLabel(fm_t.elidedText(raw_title, Qt.TextElideMode.ElideRight, cov_sz), card)
                nl.setFixedWidth(cov_sz)
                nl.setFont(t_font)
                nl.setToolTip(raw_title)
                nl.setStyleSheet("color: #F8FAFC; border: none; background: transparent;")
                raw_sub = f"{t0.album_artist or t0.artist} · {plural_tracks(len(g_tr))}"
                sub = QLabel(fm_s.elidedText(raw_sub, Qt.TextElideMode.ElideRight, cov_sz), card)
                sub.setFixedWidth(cov_sz)
                sub.setFont(s_font)
                sub.setToolTip(raw_sub)
                sub.setStyleSheet("color: #94A3B8; border: none; background: transparent;")
                cl.addWidget(nl)
                cl.addWidget(sub)
                cl.addStretch(1)
                card.clicked.connect(lambda key=k: QTimer.singleShot(0, lambda kk=key: (self._remember_nav_origin(), setattr(self, "selected_album_key", kk), self._switch_view("album"))))
                card.doubleClicked.connect(lambda key=k: QTimer.singleShot(0, lambda kk=key: (self._remember_nav_origin(), setattr(self, "selected_album_key", kk), self._switch_view("album"))))
                card.contextRequested.connect(lambda gpos, key=k, gt=g_tr: self._show_album_context_menu(key, gt, gpos))
                self._album_card_refs.append({"card": card, "cov": cov, "pm": pm, "nl": nl, "sub": sub, "raw_title": raw_title, "raw_sub": raw_sub})
                self.albums_grid.addWidget(card, idx // cols, idx % cols)
            self._view_dirty["albums"] = False
            self._view_sigs["albums"] = sig
            self._cat_grid_kind = "albums"
            self._cat_grid_scale = self.scale_mode
        finally:
            self.albums_container.setUpdatesEnabled(True)

    def _on_search_enter(self) -> None:
        if getattr(self, "online_mode_enabled", False):
            q = self.search_input.text().strip()
            if q:
                self._start_online_search(q, force=True)
            else:
                self._online_search_results = []
                self._set_online_status("", show_install=False, visible=False)
                self._refresh_table()
        else:
            self._on_search_debounced()

    def _on_search_debounced(self) -> None:
        self._library_dirty = True
        self._table_dirty = True
        self._view_dirty = {"tracks": True, "artists": True, "albums": True}
        if getattr(self, "online_mode_enabled", False):
            q = self.search_input.text().strip()
            if not q:
                self._online_search_results = []
                self._set_online_status("", show_install=False, visible=False)
                self._refresh_table()
                return
            self._refresh_table()
            if len(q) >= 3 and q != getattr(self, "_online_search_query_last", ""):
                self._start_online_search(q, force=False)
            return
        self._refresh_table()

    def _set_online_status(self, text: str, show_install: bool = False, visible: bool = True, is_error: bool = False) -> None:
        if not hasattr(self, "online_status_bar"):
            return
        if not visible or not text:
            self.online_status_bar.hide()
            return
        color = "#FCA5A5" if is_error else "#CBD5E1"
        border = "rgba(239,68,68,0.40)" if is_error else "rgba(59,130,246,0.28)"
        self.online_status_bar.setStyleSheet(
            f"QFrame {{ background: #131C2E; border: 1px solid {border}; border-radius: 9px; }}"
        )
        self.online_status_lbl.setStyleSheet(f"color: {color}; font-size: 12px; border: none; background: transparent;")
        self.online_status_lbl.setText(text)
        self.online_install_btn.setVisible(bool(show_install))
        self.online_status_bar.show()

    def _save_online_track_to_library(self, meta: TrackMeta, btn: Optional[QPushButton] = None) -> None:
        if not getattr(meta, "is_online", False):
            return
        meta.comment = "saved"
        self._online_saved_ids.add(meta.path)
        self._online_db.upsert_track(meta, in_library=True)
        existing = self._track_by_path_idx.get(meta.path)
        if existing is None:
            self.tracks.append(meta)
        else:
            existing.comment = "saved"
        self._rebuild_library_indexes()
        self._library_dirty = True
        self._table_dirty = True
        self._view_dirty = {"tracks": True, "artists": True, "albums": True}
        if btn is not None:
            try:
                btn.setText("В Треках ✓")
                btn.setStyleSheet(
                    "QPushButton { background: rgba(16,185,129,0.16); color: #6EE7B7; border: 1px solid rgba(16,185,129,0.40); "
                    "border-radius: 6px; padding: 3px 8px; font-size: 11px; font-weight: 600; margin: 4px 2px; }"
                )
            except Exception:
                pass
        self._set_online_status(
            f"Добавлено в раздел «Треки»: {meta.artist} — {meta.title}",
            show_install=False,
            visible=True,
            is_error=False,
        )

    def _start_silent_ytdlp_setup(self, auto_retry_query: str = "") -> None:
        if self._online_install_thread and self._online_install_thread.isRunning():
            return
        self._set_online_status(
            "Подготовка yt-dlp в фоновом потоке (без всплывающих окон)...",
            show_install=False,
            visible=True,
            is_error=False,
        )
        th = YtDlpInstallThread(self)
        self._online_install_thread = th

        def _on_done(ok: bool, msg: str) -> None:
            if not getattr(self, "online_mode_enabled", False):
                return
            if ok:
                self._set_online_status(
                    "yt-dlp готов. Введите название трека или исполнителя и нажмите Enter.",
                    show_install=False,
                    visible=True,
                    is_error=False,
                )
                retry_q = auto_retry_query or self.search_input.text().strip()
                if retry_q:
                    self._start_online_search(retry_q, force=True)
            else:
                self._set_online_status(msg, show_install=True, visible=True, is_error=True)

        th.done.connect(_on_done)
        th.start()

    def _start_online_search(self, query: str, force: bool = False) -> None:
        if not getattr(self, "online_mode_enabled", False):
            return
        q = (query or "").strip()
        if not q:
            return
        cache_key = q.lower()
        # Мгновенный возврат из кэша памяти (0 мс)
        if not force and cache_key in self._online_search_cache:
            cached_items = list(self._online_search_cache[cache_key])
            self._online_search_query_last = q
            self._online_search_results = cached_items
            self._online_search_in_progress = False
            self._set_online_status(
                f"Найдено {len(cached_items)} студийных треков (кэш) — нажмите «+ В Треки» для сохранения в раздел «Треки».",
                show_install=False,
                visible=True,
                is_error=False,
            )
            self._refresh_table()
            self._prefetch_online_stream_urls(cached_items[:8])
            return
        if not force and q == getattr(self, "_online_search_query_last", "") and self._online_search_results:
            return
        if self._online_search_thread and self._online_search_thread.isRunning():
            if not force:
                return
            try:
                self._online_search_thread.disconnect()
            except Exception:
                pass
        self._online_search_query_last = q
        self._online_search_in_progress = True
        self._set_online_status(f"Поиск в каталогах (iTunes RU/US + Deezer): «{q}»...", show_install=False, visible=True, is_error=False)
        thread = YtDlpSearchThread(q, self)
        self._online_search_thread = thread

        def _on_results(req_q: str, items: list) -> None:
            if not getattr(self, "online_mode_enabled", False):
                return
            if req_q != self.search_input.text().strip():
                return
            self._online_search_in_progress = False
            self._online_search_results = list(items)
            if len(self._online_search_cache) > 60:
                self._online_search_cache.pop(next(iter(self._online_search_cache)))
            self._online_search_cache[req_q.strip().lower()] = list(items)
            # Регистрируем в индексе по path, чтобы _play_track и клик по строке работали в O(1)
            existing = {t.path for t in self.tracks}
            for it in items:
                if it.path not in existing:
                    self.tracks.append(it)
                    existing.add(it.path)
            self._rebuild_library_indexes()
            self._library_dirty = True
            self._table_dirty = True
            if items:
                self._set_online_status(
                    f"Найдено {len(items)} студийных треков — кликните для воспроизведения или «+ В Треки» для сохранения.",
                    show_install=False,
                    visible=True,
                    is_error=False,
                )
            else:
                self._set_online_status(
                    f"По запросу «{req_q}» ничего не найдено. Попробуйте другой запрос.",
                    show_install=True,
                    visible=True,
                    is_error=False,
                )
            self._refresh_table()
            for it in items[:15]:
                self._schedule_online_cover_download(it)
            # Агрессивная фоновая предзагрузка прямых аудиоссылок для первых 8 треков выдачи (моментальный старт <1 сек)
            self._prefetch_online_stream_urls(items[:8])

        def _on_error(err_msg: str, is_missing: bool) -> None:
            if not getattr(self, "online_mode_enabled", False):
                return
            self._online_search_in_progress = False
            if is_missing:
                self._start_silent_ytdlp_setup(auto_retry_query=q)
                return
            self._set_online_status(
                f"Ошибка онлайн-поиска: {err_msg}",
                show_install=True,
                visible=True,
                is_error=True,
            )

        thread.resultsReady.connect(_on_results)
        thread.searchError.connect(_on_error)
        thread.start()

    def _install_or_update_ytdlp_clicked(self) -> None:
        if self._online_install_thread and self._online_install_thread.isRunning():
            return
        self.online_install_btn.setEnabled(False)
        self._set_online_status("Установка / обновление yt-dlp в фоне...", show_install=True, visible=True, is_error=False)
        th = YtDlpInstallThread(self)
        self._online_install_thread = th

        def _on_done(ok: bool, msg: str) -> None:
            self.online_install_btn.setEnabled(True)
            self._set_online_status(msg, show_install=not ok, visible=True, is_error=not ok)
            if ok and self.search_input.text().strip():
                self._start_online_search(self.search_input.text().strip(), force=True)

        th.done.connect(_on_done)
        th.start()

    def _prefetch_online_stream_urls(self, items: List[TrackMeta]) -> None:
        """Заранее в фоне (пул из 5 потоков) получает и кэширует прямые аудиоссылки для первых 8 треков списка."""
        candidates = [
            m for m in (items or [])[:8]
            if getattr(m, "is_online", False)
            and m.online_id
            and m.path not in self._online_stream_cache
            and m.path not in self._online_preload_inflight
        ]
        if not candidates:
            return
        for m in candidates:
            self._online_preload_inflight.add(m.path)

        def _worker_batch(batch: List[TrackMeta]) -> None:
            from concurrent.futures import ThreadPoolExecutor

            def _resolve_one(meta: TrackMeta) -> None:
                try:
                    if meta.path in self._online_stream_cache:
                        return
                    src = getattr(meta, "online_source", "youtube") or "youtube"
                    if src in ("deezer", "itunes"):
                        s_url = _resolve_catalog_track_stream_url(meta.artist, meta.title, float(meta.duration_sec or 0.0), timeout_sec=3)
                    else:
                        s_url = _extract_stream_url_fast(meta.online_id, src, timeout_sec=3)
                    if s_url and s_url.startswith("http"):
                        self._online_stream_cache[meta.path] = s_url
                finally:
                    self._online_preload_inflight.discard(meta.path)

            try:
                with ThreadPoolExecutor(max_workers=min(5, max(1, len(batch)))) as pool:
                    for m in batch:
                        pool.submit(_resolve_one, m)
            except Exception:
                for m in batch:
                    self._online_preload_inflight.discard(m.path)

        threading.Thread(target=_worker_batch, args=(candidates,), daemon=True).start()

    def _schedule_online_cover_download(self, meta: TrackMeta) -> None:
        url = (getattr(meta, "cover_url", "") or "").strip()
        if not url or not meta.online_id:
            return
        if meta.path in self.cover_cache or meta.path in self._online_cover_inflight:
            return
        self._online_cover_inflight.add(meta.path)
        cov_dir = self._online_cover_dir

        def _dl() -> None:
            try:
                cov_dir.mkdir(parents=True, exist_ok=True)
                dest = cov_dir / f"{meta.online_id}.jpg"
                if not dest.is_file():
                    req = urllib.request.Request(url, headers={"User-Agent": "DopamineSpekPlayer/1.0"})
                    with urllib.request.urlopen(req, timeout=8) as resp:
                        dest.write_bytes(resp.read())
                if dest.is_file():
                    self._online_cover_signals.coverReady.emit(meta.path, str(dest))
            except Exception:
                self._online_cover_inflight.discard(meta.path)

        threading.Thread(target=_dl, daemon=True).start()

    def _on_online_cover_ready(self, track_path: str, local_img_path: str) -> None:
        self._online_cover_inflight.discard(track_path)
        pm = QPixmap(local_img_path)
        if pm.isNull():
            return
        self.cover_cache[track_path] = pm
        r = getattr(self, "_table_row_by_path", {}).get(track_path)
        if r is not None and 0 <= r < self.table.rowCount():
            it = self.table.item(r, 0)
            if it is not None:
                icon_sz = {"small": 28, "medium": 48, "large": 72}.get(self.scale_mode, 48)
                it.setIcon(QIcon(make_square_rounded_pixmap(pm, icon_sz, 6.0)))
                it.setData(Qt.ItemDataRole.UserRole + 1, True)
        if track_path == self.current_playing_path and hasattr(self, "now_cover"):
            self.now_cover.setPixmap(make_square_rounded_pixmap(pm, 48, 8.0))

    def _format_track_title_cell(self, t: TrackMeta) -> str:
        # Чистое название трека рядом с мини-обложкой + пометка (feat. ...) при наличии гостей
        base_title = (t.title or "").strip() or Path(t.path).stem
        _primary, feat_art = _extract_artist_feat_parts(t.artist or "")
        if feat_art and "feat." not in base_title.lower() and "ft." not in base_title.lower():
            base_title = f"{base_title} (feat. {feat_art})"
        u_tags = self.custom_tags.get(t.path, [])
        tag_mark = ("  " + " ".join(f"#{tg}" for tg in u_tags[:2])) if u_tags else ""
        return f"  {base_title}{tag_mark}"

    def _update_table_row_rating(self, path: str, _score: int) -> None:
        r = getattr(self, "_table_row_by_path", {}).get(path)
        if r is None or r < 0 or r >= self.table.rowCount():
            return
        t = next((x for x in self.filtered_tracks if x.path == path), None)
        if t is None:
            return
        it = self.table.item(r, 0)
        if it is not None:
            it.setText(self._format_track_title_cell(t))

    def _rebuild_category_cards(self, items: List[TrackMeta]) -> None:
        self.cat_container.setUpdatesEnabled(False)
        try:
            while self.cat_grid.count():
                it = self.cat_grid.takeAt(0)
                if it.widget():
                    it.widget().deleteLater()
            self._album_card_refs = []
            self._cat_grid_kind = self.grid_category
            self._cat_grid_scale = self.scale_mode
            spacing = 12
            self.cat_grid.setSpacing(spacing)
            self.cat_grid.setAlignment(Qt.AlignmentFlag.AlignTop | Qt.AlignmentFlag.AlignLeft)
            cols, card_w, card_h, cov_sz = self._responsive_card_layout()

            if self.grid_category == "artists":
                self._artist_card_refs = {}
                groups: Dict[str, List[TrackMeta]] = {}
                display_names: Dict[str, str] = {}
                for t in items:
                    raw_art = (t.album_artist or t.artist or "Неизвестный исполнитель").strip()
                    primary_art = _split_primary_artist(raw_art) or "Неизвестный исполнитель"
                    lk = primary_art.lower()
                    if lk not in display_names:
                        display_names[lk] = primary_art
                    groups.setdefault(display_names[lk], []).append(t)
                s_idx = self.sort_combo.currentIndex() if hasattr(self, "sort_combo") else 1
                if s_idx == 3:
                    names = sorted(groups.keys(), key=lambda n: max((t.bitrate_kbps for t in groups[n]), default=0), reverse=True)
                elif s_idx == 4:
                    names = sorted(groups.keys(), key=lambda n: sum(t.size_bytes for t in groups[n]), reverse=True)
                else:
                    names = sorted(groups.keys(), key=str.lower)
                self.count_label.setText(f"{len(names)} Исполнителей")
                for idx, name in enumerate(names):
                    g_tr = groups[name]
                    alb_cnt = len({make_album_key(t.album_artist or t.artist, t.album) for t in g_tr})
                    # Сначала мгновенная синхронная проверка папки artist_photos (0 мс)
                    online_pm = self._artist_cached_photo(name)
                    if online_pm is not None and not online_pm.isNull():
                        pm = online_pm
                    else:
                        pm = extract_cover_pixmap(g_tr[0].path, 220) if g_tr else None
                        self._request_artist_photo(name)
                    card = _ArtistPosterCard(name, max(1, alb_cnt), pm, card_w=card_w, card_h=card_h, cov_sz=cov_sz)
                    card.clicked.connect(lambda n=name: QTimer.singleShot(0, lambda nn=n: self._open_artist_page(nn)))
                    card.contextRequested.connect(lambda gpos, n=name, gt=g_tr: self._show_artist_context_menu(n, gt, gpos))
                    self._artist_card_refs[_artist_photo_key(name)] = card
                    self.cat_grid.addWidget(card, idx // cols, idx % cols)
            else:
                alb_groups: Dict[str, List[TrackMeta]] = {}
                for t in items:
                    k = make_album_key(t.album_artist or t.artist, t.album)
                    alb_groups.setdefault(k, []).append(t)
                s_idx = self.sort_combo.currentIndex() if hasattr(self, "sort_combo") else 1
                if s_idx == 2:
                    keys = sorted(alb_groups.keys(), key=lambda k: (alb_groups[k][0].album_artist or alb_groups[k][0].artist or "").lower())
                elif s_idx == 3:
                    keys = sorted(alb_groups.keys(), key=lambda k: max((t.bitrate_kbps for t in alb_groups[k]), default=0), reverse=True)
                elif s_idx == 4:
                    keys = sorted(alb_groups.keys(), key=lambda k: sum(t.size_bytes for t in alb_groups[k]), reverse=True)
                else:
                    keys = sorted(alb_groups.keys(), key=lambda k: (alb_groups[k][0].album or "").lower())
                self.count_label.setText(f"{len(keys)} Альбомов")
                t_font = QFont("Segoe UI", 9)
                t_font.setBold(True)
                s_font = QFont("Segoe UI", 8)
                fm_t = QFontMetrics(t_font)
                fm_s = QFontMetrics(s_font)
                pad_c = max(6, (card_w - cov_sz) // 2)
                for idx, k in enumerate(keys):
                    g_tr = alb_groups[k]
                    t0 = g_tr[0]
                    card = _AlbumDragCard([t.path for t in g_tr])
                    card.setFixedSize(card_w, card_h)
                    card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px; } QFrame:hover { border-color: #2563EB; background: #162033; }")
                    cl = QVBoxLayout(card)
                    cl.setContentsMargins(pad_c, pad_c, pad_c, 8)
                    cl.setSpacing(5)
                    cov = QLabel()
                    cov.setFixedSize(cov_sz, cov_sz)
                    cov.setStyleSheet("background: transparent; border: none;")
                    pm = extract_cover_pixmap(t0.path, 380)
                    cov.setPixmap(make_square_rounded_pixmap(pm, cov_sz, 8.0))
                    cl.addWidget(cov, 0, Qt.AlignmentFlag.AlignCenter)
                    raw_title = t0.album or "Без альбома"
                    rat = self.album_ratings.get(k, 0)
                    if rat > 0:
                        raw_title = f"{raw_title} ★{rat}"
                    nl = QLabel(fm_t.elidedText(raw_title, Qt.TextElideMode.ElideRight, cov_sz))
                    nl.setFixedWidth(cov_sz)
                    nl.setFont(t_font)
                    nl.setToolTip(raw_title)
                    nl.setStyleSheet("color: #F8FAFC; border: none; background: transparent;")
                    raw_sub = f"{t0.album_artist or t0.artist} · {plural_tracks(len(g_tr))}"
                    sub = QLabel(fm_s.elidedText(raw_sub, Qt.TextElideMode.ElideRight, cov_sz))
                    sub.setFixedWidth(cov_sz)
                    sub.setFont(s_font)
                    sub.setToolTip(raw_sub)
                    sub.setStyleSheet("color: #94A3B8; border: none; background: transparent;")
                    cl.addWidget(nl)
                    cl.addWidget(sub)
                    cl.addStretch(1)
                    # Одиночный клик открывает страницу треклиста альбома (без автозапуска первого трека)
                    card.clicked.connect(lambda key=k: QTimer.singleShot(0, lambda kk=key: (self._remember_nav_origin(), setattr(self, "selected_album_key", kk), self._switch_view("album"))))
                    card.doubleClicked.connect(lambda key=k: QTimer.singleShot(0, lambda kk=key: (self._remember_nav_origin(), setattr(self, "selected_album_key", kk), self._switch_view("album"))))
                    card.contextRequested.connect(lambda gpos, key=k, gt=g_tr: self._show_album_context_menu(key, gt, gpos))
                    self._album_card_refs.append({"card": card, "cov": cov, "pm": pm, "nl": nl, "sub": sub, "raw_title": raw_title, "raw_sub": raw_sub})
                    self.cat_grid.addWidget(card, idx // cols, idx % cols)
        finally:
            self.cat_container.setUpdatesEnabled(True)

    def _show_artist_context_menu(self, artist_name: str, tracks: List[TrackMeta], global_pos: QPoint) -> None:
        menu = make_dark_menu(self)
        act_open = QAction("Открыть страницу исполнителя", menu)
        act_play = QAction("▶ Слушать всё", menu)
        act_queue = QAction("Добавить все треки в Playlist", menu)
        menu.addAction(act_open)
        menu.addAction(act_play)
        menu.addAction(act_queue)
        chosen = menu.exec(global_pos)
        if chosen is act_open:
            self._open_artist_page(artist_name)
        elif chosen is act_play and tracks:
            self._play_track(tracks[0], "library")
        elif chosen is act_queue and tracks:
            self._add_tracks_to_queue([t.path for t in tracks], -1)

    def _show_album_context_menu(self, alb_key: str, tracks: List[TrackMeta], global_pos: QPoint) -> None:
        if not tracks:
            tracks = self._album_tracks_for_key(alb_key)
        alb_artist = (tracks[0].album_artist or tracks[0].artist) if tracks else alb_key.split("||")[0]
        alb_title = tracks[0].album if tracks else alb_key.split("||")[-1]
        in_ll = any(e.get("key") == alb_key for e in self.listen_later)
        menu = make_dark_menu(self)
        act_play = QAction("▶ Слушать альбом", menu)
        act_open = QAction("Открыть альбом", menu)
        act_artist = QAction("Перейти на страницу исполнителя", menu)
        act_queue = QAction("Добавить альбом в Playlist", menu)
        act_cover = QAction("Поставить обложку / теги...", menu)
        act_ll = QAction("Убрать из «Слушать позже»" if in_ll else "Добавить в «Слушать позже»", menu)
        for a in (act_play, act_open, act_artist, act_queue):
            menu.addAction(a)
        menu.addSeparator()
        menu.addAction(act_cover)
        menu.addAction(act_ll)
        chosen = menu.exec(global_pos)
        if chosen is act_play:
            self._play_album_key(alb_key, 0)
        elif chosen is act_open:
            self.selected_album_key = alb_key
            self._switch_view("album")
        elif chosen is act_artist:
            self._open_artist_page(alb_artist)
        elif chosen is act_queue and tracks:
            self._add_tracks_to_queue([t.path for t in tracks], -1)
        elif chosen is act_cover and tracks:
            self._open_tag_editor(tracks[0])
        elif chosen is act_ll:
            self._toggle_album_listen_later(alb_artist, alb_title)

    def _show_track_context_menu(self, meta: TrackMeta, global_pos: QPoint) -> None:
        alb_key = make_album_key(meta.album_artist or meta.artist, meta.album)
        in_ll = any(e.get("key") == alb_key for e in self.listen_later)
        tk = f"track::{meta.path}"
        in_ll_track = any(e.get("key") == tk for e in self.listen_later)
        menu = make_dark_menu(self)
        act_play = QAction("▶ Слушать", menu)
        act_add_db = QAction("Добавить в раздел Треки", menu) if getattr(meta, "is_online", False) else None
        act_edit = QAction("Поставить обложку / Редактор тегов...", menu)
        act_utags = QAction("Свои теги для поиска...", menu)
        act_yt = QAction("Ссылка YouTube...", menu)
        act_artist = QAction("Перейти на страницу исполнителя", menu)
        act_album = QAction("Перейти к альбому / Подборке треков", menu)
        act_album.triggered.connect(lambda _=False, _m=meta: self._open_album_for_track(_m))
        act_queue = QAction("Добавить в Playlist", menu)
        act_ll_track = QAction("Убрать трек из «Слушать позже»" if in_ll_track else "Трек в «Слушать позже»", menu)
        act_ll = QAction("Убрать альбом из «Слушать позже»" if in_ll else "Альбом в «Слушать позже»", menu)
        act_spek = QAction("Открыть спектр в SPEK", menu)
        act_cut = QAction("Обрезать / убрать тишину...", menu)
        act_show = QAction("Показать файл в папке", menu)
        act_remove = QAction("Удалить в корзину" if self.trash_enabled else "Удалить из списка", menu)

        if act_add_db is not None:
            menu.addAction(act_add_db)
        for a in (act_play, act_edit, act_utags):
            menu.addAction(a)
        if self.youtube_clips_enabled:
            menu.addAction(act_yt)
        menu.addSeparator()
        for a in (act_artist, act_album, act_queue, act_ll_track, act_ll):
            menu.addAction(a)
        menu.addSeparator()
        if getattr(self, "spek_enabled", True):
            menu.addAction(act_spek)
        if getattr(self, "directcut_enabled", True):
            menu.addAction(act_cut)
        if getattr(self, "spek_enabled", True) or getattr(self, "directcut_enabled", True):
            menu.addSeparator()
        menu.addAction(act_show)
        menu.addAction(act_remove)

        chosen = menu.exec(global_pos)
        if act_add_db is not None and chosen is act_add_db:
            self._save_online_track_to_library(meta)
        elif chosen is act_play:
            self._play_track(meta, "library")
        elif chosen is act_edit:
            self._open_tag_editor(meta)
        elif chosen is act_utags:
            cur = ", ".join(self.custom_tags.get(meta.path, []))
            txt, ok = dark_get_text(self, "Свои теги трека", "Теги через запятую (пример: ночь, любимое, рок):", text=cur)
            if ok:
                tags = [x.strip() for x in txt.split(",") if x.strip()]
                if tags:
                    self.custom_tags[meta.path] = tags
                else:
                    self.custom_tags.pop(meta.path, None)
                self._save_state()
                self._refresh_table()
        elif chosen is act_yt:
            cur_u = self.youtube_links.get(meta.path, "")
            txt, ok = dark_get_text(self, "Ссылка YouTube", "URL клипа (оставьте пустым, чтобы убрать):", text=cur_u)
            if ok:
                if txt.strip():
                    self.youtube_links[meta.path] = txt.strip()
                else:
                    self.youtube_links.pop(meta.path, None)
                self._save_state()
                self._refresh_table()
        elif chosen is act_artist:
            self._open_artist_page(meta.album_artist or meta.artist)
        elif chosen is act_album:
            # Обработка уже выполнена через triggered -> lambda с объектом meta (страховка на случай повторного вызова)
            pass
        elif chosen is act_queue:
            self._add_tracks_to_queue([meta.path], -1)
        elif chosen is act_ll_track:
            if in_ll_track:
                self.listen_later = [e for e in self.listen_later if e.get("key") != tk]
            else:
                self.listen_later.insert(0, {"key": tk, "kind": "track", "track_path": meta.path, "title": meta.title, "artist": meta.artist, "album": meta.album})
            self._save_state()
            self._refresh_table()
            if self.active_tab == "listenlater":
                self._refresh_listenlater_panel()
        elif chosen is act_ll:
            self._toggle_album_listen_later(meta.album_artist or meta.artist, meta.album)
        elif chosen is act_spek:
            self._switch_view("spek")
            self._start_spek_analysis(meta)
        elif chosen is act_cut:
            self.directcut_panel.load_track(meta, force=True)
            self._switch_view("directcut")
        elif chosen is act_show:
            reveal_in_explorer(meta.path)
        elif chosen is act_remove:
            if self.trash_enabled:
                self.trash_items.insert(0, {"path": meta.path, "title": meta.title, "artist": meta.artist})
            self.tracks = [t for t in self.tracks if t.path != meta.path]
            self.queue = [t for t in self.queue if t.path != meta.path]
            self._refresh_queue_widget()
            self._save_state()
            self._refresh_table()
            if self.active_tab == "album":
                self._refresh_album_panel()
            elif self.active_tab == "artist":
                self._refresh_artist_panel()
            elif self.active_tab == "ratings":
                self._refresh_ratings_panel()
            elif self.active_tab == "listenlater":
                self._refresh_listenlater_panel()

    def _on_table_context_menu(self, pos: QPoint) -> None:
        item = self.table.itemAt(pos)
        if item is None:
            return
        meta = self._track_for_table_row(item.row())
        if meta is None:
            return
        self._show_track_context_menu(meta, self.table.viewport().mapToGlobal(pos))

    def _open_album_for_track(self, meta: TrackMeta) -> None:
        """Открывает страницу альбома (с учётом склейки Disc 1 / CD 2) напрямую по объекту трека."""
        if meta is None:
            return
        alb_key = make_album_key(meta.album_artist or meta.artist, meta.album)
        self._remember_nav_origin()
        self.selected_album_key = alb_key
        self._switch_view("album")

    def _open_tag_editor(self, meta: TrackMeta) -> None:
        dlg = TagEditorDialog(self, meta)
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return

        was_playing_this = (
            self.current_playing_path
            and os.path.normcase(os.path.abspath(self.current_playing_path))
            == os.path.normcase(os.path.abspath(meta.path))
        )
        saved_pos = 0
        was_state_playing = False
        if was_playing_this:
            saved_pos = self.player.position()
            was_state_playing = self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
            self.player.stop()
            self.player.setSource(QUrl())

        try:
            write_track_tags(meta.path, dlg.get_fields(), dlg.pending_cover_bytes, dlg.remove_cover)
        except Exception as exc:
            dark_message_box(self, "Ошибка сохранения тегов", str(exc))
            if was_playing_this:
                self.player.setSource(QUrl.fromLocalFile(meta.path))
                self.player.setPosition(saved_pos)
                if was_state_playing:
                    self.player.play()
            return

        # Принудительная очистка старой обложки из ВСЕХ кэшей в RAM (включая memory_pixmap_cache и _PIXMAP_CACHE)
        old_pm = self.cover_cache.pop(meta.path, None)
        if old_pm is not None:
            old_ck = int(old_pm.cacheKey())
            for pk in [k for k in list(_PIXMAP_CACHE.keys()) if k[0] == old_ck]:
                _PIXMAP_CACHE.pop(pk, None)
        alb_key_inv = make_album_key(meta.album_artist or meta.artist, meta.album)
        for mk in [k for k in list(self.memory_pixmap_cache.keys()) if meta.path in str(k) or (alb_key_inv and alb_key_inv in str(k))]:
            mpm = self.memory_pixmap_cache.pop(mk, None)
            if mpm is not None:
                mck = int(mpm.cacheKey())
                for pk in [k for k in list(_PIXMAP_CACHE.keys()) if k[0] == mck]:
                    _PIXMAP_CACHE.pop(pk, None)
        _PIXMAP_CACHE.clear()
        QPixmapCache.clear()
        _invalidate_file_cache(meta.path)
        updated = read_track_meta(meta.path)
        for i, t in enumerate(self.tracks):
            if t.path == meta.path:
                self.tracks[i] = updated
        for i, t in enumerate(self.queue):
            if t.path == meta.path:
                self.queue[i] = updated

        # Сбрасываем кэш обложек всех треков того же альбома, если обложка обновлялась
        if dlg.pending_cover_bytes or dlg.remove_cover:
            for t in self.tracks:
                if make_album_key(t.album_artist or t.artist, t.album) == alb_key_inv:
                    self.cover_cache.pop(t.path, None)
                    _invalidate_file_cache(t.path)

        self._library_dirty = True
        self._table_dirty = True
        self._view_dirty = {"tracks": True, "artists": True, "albums": True}
        self._disco_dirty = True
        self._refresh_table()
        self._refresh_queue_widget()
        # Мгновенная перерисовка карусели исполнителя и страницы альбома без перезапуска
        if self.active_tab == "artist":
            self._refresh_artist_panel(animate_coverflow=False)
        elif self.active_tab == "album":
            self._refresh_album_panel()

        if was_playing_this:
            self._set_now_labels(updated.title, updated.artist)
            pix = extract_cover_pixmap(updated.path, 46)
            self.cover_cache[updated.path] = pix
            self.now_cover.setPixmap(pix)
            if self.pip_window and self.pip_window.isVisible():
                self.pip_window._cover_path = ""
                self.pip_window.sync_from_host()
            if self.mini_player and self.mini_player.isVisible():
                self.mini_player.sync_from_host()
            self.player.setSource(QUrl.fromLocalFile(updated.path))
            self.player.setPosition(saved_pos)
            if was_state_playing:
                self.player.play()

    def _on_row_click(self, row: int, col: int) -> None:
        if col == 5 and self.youtube_clips_enabled:
            it = self.table.item(row, 5)
            yt_url = it.data(Qt.ItemDataRole.UserRole) if it is not None else None
            if yt_url:
                QDesktopServices.openUrl(QUrl(str(yt_url)))
                return
        # Ленивая инициализация: не запускаем тяжёлый анализ спектра SPEK, пока вкладка SPEK закрыта
        if self.active_tab == "spek":
            meta = self._track_for_table_row(row)
            if meta is not None:
                self._start_spek_analysis(meta)

    def _on_row_double_click(self, row: int, _col: int) -> None:
        t = self._track_for_table_row(row)
        if t is None:
            return
        self.current_index = next((i for i, x in enumerate(self.filtered_tracks) if x.path == t.path), row)
        self.play_source = "library"
        self._play_track(t, "library")

    def _on_track_row_reordered(self, from_path: str, to_path: str) -> None:
        cur_paths = [t.path for t in self.filtered_tracks]
        if from_path not in cur_paths or to_path not in cur_paths:
            return
        fi = cur_paths.index(from_path)
        ti = cur_paths.index(to_path)
        moved = cur_paths.pop(fi)
        cur_paths.insert(ti, moved)
        full = cur_paths + [t.path for t in self.tracks if t.path not in cur_paths]
        self.custom_orders[self.active_tab] = full
        if self.sort_combo.currentIndex() != 0:
            self.sort_combo.setCurrentIndex(0)
        self._save_state()
        self._refresh_table()

    def _add_tracks_to_queue(self, paths: List[str], insert_row: int) -> None:
        by_path = {t.path: t for t in self.tracks}
        idx = insert_row if 0 <= insert_row <= len(self.queue) else len(self.queue)
        changed = False
        for p in paths:
            meta = by_path.get(p)
            if not meta:
                continue
            if any(q.path == p for q in self.queue):
                # Не дублируем трек в Playlist — увеличиваем счётчик «Репит»
                self.queue_repeat_counts[p] = self.queue_repeat_counts.get(p, 1) + 1
                changed = True
                continue
            self.queue.insert(idx, meta)
            self.queue_repeat_counts.setdefault(p, 1)
            idx += 1
            changed = True
        if changed:
            self._refresh_queue_widget()

    def _on_tracks_dropped_to_queue(self, paths: List[str], insert_row: int) -> None:
        self._add_tracks_to_queue(paths, insert_row)

    def _on_external_urls_dropped_to_queue(self, raw_paths: List[str], insert_row: int) -> None:
        collected: List[str] = []
        for rp in raw_paths:
            if not rp:
                continue
            if os.path.isdir(rp):
                for root, _dirs, files in os.walk(rp):
                    for fn in sorted(files):
                        if Path(fn).suffix.lower() in SUPPORTED_EXTS:
                            collected.append(os.path.join(root, fn))
            elif os.path.isfile(rp) and Path(rp).suffix.lower() in SUPPORTED_EXTS:
                collected.append(rp)
        if not collected:
            return
        known = {os.path.normcase(os.path.abspath(t.path)): t.path for t in self.tracks}
        final_paths: List[str] = []
        added_lib = False
        for fp in collected:
            norm = os.path.normcase(os.path.abspath(fp))
            if norm in known:
                final_paths.append(known[norm])
            else:
                try:
                    meta = read_track_meta(fp)
                    self.tracks.append(meta)
                    known[norm] = meta.path
                    final_paths.append(meta.path)
                    added_lib = True
                except Exception:
                    pass
        if added_lib:
            self._library_dirty = True
            self._table_dirty = True
            self._view_dirty = {"tracks": True, "artists": True, "albums": True}
            self._disco_dirty = True
            self._save_state()
            self._refresh_table()
        if final_paths:
            self._add_tracks_to_queue(final_paths, insert_row)

    def _refresh_queue_widget(self, force: bool = True) -> None:
        q_sig = (
            tuple((t.path, self.queue_repeat_counts.get(t.path, 1)) for t in self.queue),
            self.current_playing_path if self.play_source == "queue" else "",
            self.play_source == "queue",
            self.playing_repeat_step if self.play_source == "queue" else 0,
        )
        if not force and q_sig == getattr(self, "_last_queue_sig", None):
            return
        self._last_queue_sig = q_sig
        self.queue_list.clear()
        vw = max(120, self.queue_list.viewport().width() - 4)
        for idx, t in enumerate(self.queue):
            cnt = self.queue_repeat_counts.get(t.path, 1)
            is_playing = self.play_source == "queue" and self.current_playing_path == t.path
            it = QListWidgetItem()
            it.setData(Qt.ItemDataRole.UserRole, t.path)
            it.setSizeHint(QSize(vw, 68))
            card = QueueItemWidget(idx, t, cnt, is_playing, self.playing_repeat_step, parent=self.queue_list.viewport())
            card.incRepeat.connect(self._inc_queue_repeat)
            card.decRepeat.connect(self._dec_queue_repeat)
            card.removeClicked.connect(self._remove_from_queue)
            self.queue_list.addItem(it)
            self.queue_list.setItemWidget(it, card)
        self.queue_list.update_empty_hint()
        if self.mini_player and self.mini_player.isVisible():
            self.mini_player.refresh_queue()

    def _inc_queue_repeat(self, path: str) -> None:
        self.queue_repeat_counts[path] = self.queue_repeat_counts.get(path, 1) + 1
        self._refresh_queue_widget()

    def _dec_queue_repeat(self, path: str) -> None:
        self.queue_repeat_counts[path] = max(1, self.queue_repeat_counts.get(path, 1) - 1)
        self._refresh_queue_widget()

    def _remove_from_queue(self, path: str) -> None:
        self.queue = [t for t in self.queue if t.path != path]
        self.queue_repeat_counts.pop(path, None)
        self._refresh_queue_widget()

    def _delete_selected_queue_item(self) -> None:
        item = self.queue_list.currentItem()
        if item is None:
            return
        path = item.data(Qt.ItemDataRole.UserRole)
        if path:
            self._remove_from_queue(path)

    def _on_queue_context_menu(self, pos: QPoint) -> None:
        item = self.queue_list.itemAt(pos)
        if item is None:
            return
        path = item.data(Qt.ItemDataRole.UserRole)
        menu = make_dark_menu(self)
        t = self._get_track_by_path(path) if hasattr(self, "_get_track_by_path") else next((x for x in self.tracks if x.path == path), None)
        act_inc = QAction("Репит +1", self)
        act_dec = QAction("Репит -1", self)
        act_set = QAction("Указать число репитов...", self)
        act_artist = QAction("Перейти к исполнителю", self) if (t and t.artist) else None
        act_cover = QAction("Поставить обложку / изменить теги...", self) if t else None
        act_ll = QAction("Добавить в «Слушать позже»", self) if t else None
        act_rm = QAction("Убрать из Playlist", self)
        menu.addAction(act_inc)
        menu.addAction(act_dec)
        menu.addAction(act_set)
        if t:
            menu.addSeparator()
            if act_artist:
                menu.addAction(act_artist)
            if act_ll:
                menu.addAction(act_ll)
            if act_cover:
                menu.addAction(act_cover)
        menu.addSeparator()
        menu.addAction(act_rm)
        chosen = menu.exec(self.queue_list.viewport().mapToGlobal(pos))
        if chosen is not None and chosen is act_artist and t:
            self._open_artist_page(t.artist)
            return
        if chosen is not None and chosen is act_cover and t and hasattr(self, "_edit_track_tags"):
            self._edit_track_tags(t)
            return
        if chosen is not None and chosen is act_ll and t and hasattr(self, "_add_to_listen_later"):
            self._add_to_listen_later(t.path, is_album=False)
            return
        if chosen is act_inc:
            self.queue_repeat_counts[path] = self.queue_repeat_counts.get(path, 1) + 1
            self._refresh_queue_widget()
        elif chosen is act_dec:
            self.queue_repeat_counts[path] = max(1, self.queue_repeat_counts.get(path, 1) - 1)
            self._refresh_queue_widget()
        elif chosen is act_set:
            cur = self.queue_repeat_counts.get(path, 1)
            val, ok = dark_get_int(self, "Количество репитов", "Сколько раз подряд играть трек:", cur, 1, 999)
            if ok:
                self.queue_repeat_counts[path] = val
                self._refresh_queue_widget()
        elif chosen is act_rm:
            self.queue = [t for t in self.queue if t.path != path]
            self.queue_repeat_counts.pop(path, None)
            self._refresh_queue_widget()

    def _sync_queue_from_widget(self) -> None:
        by_path = {t.path: t for t in self.queue}
        new_q: List[TrackMeta] = []
        for i in range(self.queue_list.count()):
            p = self.queue_list.item(i).data(Qt.ItemDataRole.UserRole)
            if p in by_path:
                new_q.append(by_path[p])
        self.queue = new_q
        self._refresh_queue_widget()

    def _resume_previous_track(self) -> None:
        info = getattr(self, "_prev_resume_info", None)
        if not info:
            return
        prev_path, _prev_title, prev_pos_ms = info
        meta = next((t for t in self.tracks if t.path == prev_path), None)
        if not meta:
            return
        self._prev_resume_info = None
        self._play_track(meta, self.play_source or "library")
        if prev_pos_ms > 0:
            self._seek_lock_until = time.perf_counter() + 0.35
            QTimer.singleShot(140, lambda p=prev_pos_ms: self.player.setPosition(p))

    def _preload_next_track_url(self) -> None:
        """Держит готовый QUrl следующего трека из активного источника для мгновенного переключения."""
        try:
            pool: List[TrackMeta] = []
            if self.play_source == "queue" and self.queue:
                pool = self.queue
            elif self.play_source == "album" and self._active_album_queue:
                pool = self._active_album_queue
            elif self.play_source == "artist" and getattr(self, "_active_artist_queue", None):
                pool = self._active_artist_queue
            else:
                pool = self.filtered_tracks
            if not pool:
                return
            idx = next((i for i, q in enumerate(pool) if q.path == self.current_playing_path), -1)
            next_meta = pool[(idx + 1) % len(pool)]
            self._preloaded_next_path = next_meta.path
            if getattr(next_meta, "is_online", False) and next_meta.online_id:
                cached_fp = self._online_db.get_cached_path(next_meta.online_id)
                if cached_fp:
                    self._preloaded_next_url = QUrl.fromLocalFile(cached_fp)
                elif next_meta.path in self._online_stream_cache:
                    self._preloaded_next_url = QUrl(self._online_stream_cache[next_meta.path])
                elif next_meta.path not in self._online_preload_inflight:
                    self._preloaded_next_url = None
                    self._online_preload_inflight.add(next_meta.path)
                    _tp = next_meta.path
                    _sid = next_meta.online_id
                    _src = getattr(next_meta, "online_source", "youtube") or "youtube"
                    _art = next_meta.artist
                    _ttl = next_meta.title
                    _dur = float(next_meta.duration_sec or 0.0)

                    def _bg_preload() -> None:
                        try:
                            if _src in ("deezer", "itunes"):
                                s_url = _resolve_catalog_track_stream_url(_art, _ttl, _dur, timeout_sec=3)
                            else:
                                s_url = _extract_stream_url_fast(_sid, _src, timeout_sec=3)
                            if s_url:
                                self._online_stream_cache[_tp] = s_url
                                if self._preloaded_next_path == _tp:
                                    self._preloaded_next_url = QUrl(s_url)
                        finally:
                            self._online_preload_inflight.discard(_tp)

                    threading.Thread(target=_bg_preload, daemon=True).start()
            else:
                self._preloaded_next_url = QUrl.fromLocalFile(next_meta.path)
        except Exception:
            pass

    def _rebuild_library_indexes(self) -> None:
        by_path: Dict[str, TrackMeta] = {}
        by_norm: Dict[str, TrackMeta] = {}
        peers: Dict[str, List[str]] = {}
        albums_map: Dict[str, List[TrackMeta]] = {}
        artists_map: Dict[str, List[TrackMeta]] = {}
        for t in self.tracks:
            by_path[t.path] = t
            if not t.is_online:
                by_norm[os.path.normcase(os.path.abspath(t.path))] = t
            ak = make_album_key(t.album_artist or t.artist, t.album)
            peers.setdefault(ak, []).append(t.path)
            albums_map.setdefault(ak, []).append(t)
            art_k = (_split_primary_artist(t.album_artist or t.artist or "") or "Неизвестный исполнитель").lower()
            artists_map.setdefault(art_k, []).append(t)
        self._track_by_path_idx = by_path
        self._track_by_norm_path_idx = by_norm
        self._album_peers_idx = peers
        self._albums_by_key_idx = albums_map
        self._artists_by_key_idx = artists_map
        self._tracks_idx_len = len(self.tracks)

    def _sync_lyrics_buttons_visibility(self) -> None:
        vis = bool(getattr(self, "auto_lyrics_enabled", False))
        if hasattr(self, "main_lyrics_btn"):
            self.main_lyrics_btn.setVisible(vis)
        if getattr(self, "pip_window", None) is not None and hasattr(self.pip_window, "lyr_btn"):
            self.pip_window.lyr_btn.setVisible(vis)
        if not vis and self.active_tab == "lyrics":
            self._close_lyrics_overlay()

    def _browse_local_music_folder(self) -> None:
        cur = self.local_folder_edit.text().strip() if hasattr(self, "local_folder_edit") else ""
        folder = QFileDialog.getExistingDirectory(self, "Папка с локальной музыкой", cur or "")
        if folder:
            norm = os.path.normpath(folder)
            if hasattr(self, "local_folder_edit"):
                self.local_folder_edit.setText(norm)
            self._set_local_music_folder_immediate(norm)

    def _on_local_folder_edited(self) -> None:
        if not hasattr(self, "local_folder_edit"):
            return
        norm = _normalize_folder_path(self.local_folder_edit.text())
        if norm != getattr(self, "local_music_folder", ""):
            self.local_folder_edit.setText(norm)
            self._set_local_music_folder_immediate(norm)

    def _set_local_music_folder_immediate(self, norm_path: str) -> None:
        self.local_music_folder = norm_path
        if norm_path and norm_path not in self.tracked_folders:
            self.tracked_folders.append(norm_path)
        self._save_state()
        if norm_path and os.path.isdir(norm_path):
            self._start_bg_folder_scan([norm_path])
        if not getattr(self, "online_mode_enabled", False):
            self._library_dirty = True
            self._table_dirty = True
            self._refresh_table()
        if hasattr(self, "settings_apply_status"):
            self.settings_apply_status.setText("Папка с локальной музыкой обновлена")
            QTimer.singleShot(2400, lambda: hasattr(self, "settings_apply_status") and self.settings_apply_status.setText(""))

    def _on_online_mode_toggled(self, checked: bool) -> None:
        self.online_mode_enabled = bool(checked)
        self._apply_online_mode_ui()
        if self.online_mode_enabled:
            self._activate_online_mode()
        else:
            self._deactivate_online_mode()
        self._save_state()

    def _apply_online_mode_ui(self) -> None:
        is_on = bool(getattr(self, "online_mode_enabled", False))
        if hasattr(self, "search_input"):
            if is_on:
                self.search_input.setPlaceholderText("Поиск в каталоге (Deezer / iTunes API): введите артиста или трек и нажмите Enter...")
            else:
                self.search_input.setPlaceholderText("Поиск по названию, исполнителю, альбому или своим тегам...")
        if hasattr(self, "online_search_btn"):
            self.online_search_btn.setVisible(is_on)
        if not is_on and hasattr(self, "online_status_bar"):
            self.online_status_bar.hide()

    def _deactivate_online_mode(self) -> None:
        """Мгновенный и чистый возврат к локальной папке (например D:\Music) при выключении Онлайн-режима."""
        self._online_search_results = []
        self._online_search_in_progress = False
        self._online_search_query_last = ""
        if self._online_search_thread and self._online_search_thread.isRunning():
            try:
                self._online_search_thread.disconnect()
            except Exception:
                pass
        if hasattr(self, "search_input") and self.search_input.text().strip():
            self.search_input.blockSignals(True)
            self.search_input.clear()
            self.search_input.blockSignals(False)
        self._set_online_status("", show_install=False, visible=False)
        # Всегда восстанавливаем локальные треки из выбранной папки (и сохраняем в «Треках» добавленные онлайн-треки)
        if hasattr(self, "local_folder_edit"):
            ed_val = self.local_folder_edit.text().strip()
            if ed_val and ed_val != getattr(self, "local_music_folder", ""):
                self.local_music_folder = os.path.normpath(ed_val)
        scan_list: List[str] = []
        lf = getattr(self, "local_music_folder", "")
        if lf and os.path.isdir(lf):
            if lf not in self.tracked_folders:
                self.tracked_folders.append(lf)
            scan_list.append(lf)
        for tf in list(self.tracked_folders):
            if tf and os.path.isdir(tf) and tf not in scan_list:
                scan_list.append(tf)
        if scan_list:
            self._start_bg_folder_scan(scan_list)
        self._library_dirty = True
        self._table_dirty = True
        self._view_dirty = {"tracks": True, "artists": True, "albums": True}
        self._refresh_table()

    def _activate_online_mode(self) -> None:
        if not getattr(self, "online_mode_enabled", False):
            return
        self._online_db.ensure_init()
        online_items = self._online_db.list_tracks()
        existing = {t.path for t in self.tracks}
        for ot in online_items:
            if ot.comment == "saved":
                self._online_saved_ids.add(ot.path)
            if ot.path not in existing:
                self.tracks.append(ot)
                existing.add(ot.path)
        self._rebuild_library_indexes()
        self._library_dirty = True
        self._table_dirty = True
        if not _is_ytdlp_available():
            self._start_silent_ytdlp_setup()
        else:
            if not self._online_update_checked:
                self._online_update_checked = True
                threading.Thread(target=_check_ytdlp_update_bg, daemon=True).start()
            self._set_online_status(
                "Онлайн-каталог готов (Deezer / iTunes API). Введите исполнителя или трек (например «Сплин» или «Кино») и нажмите Enter.",
                show_install=False,
                visible=True,
            )
        self._refresh_table()

    def _on_deezer_tg_toggled(self, checked: bool) -> None:
        self.deezer_tg_enabled = bool(checked)
        self._rebuild_nav()
        if self.deezer_tg_enabled:
            if hasattr(self, "deezer_tg_panel"):
                self.deezer_tg_panel.on_activated()
        elif self.active_tab == "deezertg":
            self._switch_view("tracks")
        self._save_state()

    def _ingest_downloaded_local_track(self, file_path: str) -> None:
        norm = _normalize_folder_path(file_path)
        if not norm or not os.path.isfile(norm):
            return
        try:
            key = os.path.normcase(os.path.abspath(norm))
            existing = {os.path.normcase(os.path.abspath(t.path)) for t in self.tracks if not getattr(t, "is_online", False)}
            if key not in existing:
                meta = read_track_meta(norm)
                self.tracks.append(meta)
                self._rebuild_library_indexes()
                self._library_dirty = True
                self._table_dirty = True
                self._disco_dirty = True
                self._stats_dirty = True
                self._view_dirty = {"tracks": True, "artists": True, "albums": True}
                self._refresh_table()
                self._save_state()
        except Exception:
            pass

    def _on_bg_folder_scan_finished(self, found_new: list) -> None:
        try:
            cur_norm = {
                os.path.normcase(os.path.abspath(t.path))
                for t in self.tracks
                if not getattr(t, "is_online", False)
            }
            added = []
            for m in (found_new or []):
                try:
                    nk = os.path.normcase(os.path.abspath(m.path))
                except Exception:
                    continue
                if nk not in cur_norm:
                    cur_norm.add(nk)
                    added.append(m)
            if added:
                self.tracks.extend(added)
                self._rebuild_library_indexes()
                self._library_dirty = True
                self._table_dirty = True
                self._disco_dirty = True
                self._stats_dirty = True
                self._view_dirty = {"tracks": True, "artists": True, "albums": True}
                self._refresh_table()
                self._save_state()
                if hasattr(self, "settings_apply_status"):
                    self.settings_apply_status.setText(f"Найдено локальных треков: +{len(added)} (всего {len([t for t in self.tracks if not getattr(t, 'is_online', False)])})")
            elif not getattr(self, "online_mode_enabled", False) and (self._table_dirty or len(self.filtered_tracks) == 0):
                self._refresh_table()
        except Exception:
            pass

    def _start_bg_folder_scan(self, folders: List[str]) -> None:
        valid: List[str] = []
        seen_f = set()
        for raw_f in (folders or []):
            nf = _normalize_folder_path(raw_f)
            if nf and os.path.isdir(nf):
                ck = os.path.normcase(os.path.abspath(nf))
                if ck not in seen_f:
                    seen_f.add(ck)
                    valid.append(nf)
        if not valid:
            return
        existing = set(
            os.path.normcase(os.path.abspath(t.path))
            for t in self.tracks
            if not getattr(t, "is_online", False)
        )
        sig_emitter = getattr(self, "_local_scan_signals", None)

        def _worker() -> None:
            found_new: List[TrackMeta] = []
            for fld in valid:
                try:
                    for root, _dirs, files in os.walk(fld):
                        for fn in files:
                            if Path(fn).suffix.lower() not in SUPPORTED_EXTS:
                                continue
                            fp = os.path.normpath(os.path.join(root, fn))
                            np_f = os.path.normcase(os.path.abspath(fp))
                            if np_f in existing:
                                continue
                            existing.add(np_f)
                            try:
                                found_new.append(read_track_meta(fp))
                            except Exception:
                                continue
                except Exception:
                    continue
            # 100% потокобезопасная передача в главный GUI-поток Qt (QTimer.singleShot из threading.Thread в PyQt6 НЕ срабатывает!)
            if sig_emitter is not None:
                try:
                    sig_emitter.synced.emit(found_new)
                except Exception:
                    pass

        threading.Thread(target=_worker, daemon=True).start()

    def _ensure_heard_cache_loaded(self) -> None:
        if self._heard_cache_loaded:
            return
        hp: set = set()
        hk: set = set()
        try:
            conn = sqlite3.connect(str(self._stats_db_path))
            for tp, art, alb, ttl in conn.execute("SELECT track_path, artist, album, title FROM play_events").fetchall():
                if tp:
                    hp.add(os.path.normcase(os.path.abspath(tp)))
                tk = make_track_tag_key(art or "", alb or "", ttl or "")
                if tk != "||":
                    hk.add(tk)
            conn.close()
        except Exception:
            pass
        for tk_p, pdata in getattr(self, "_listening_progress", {}).items():
            if isinstance(pdata, dict) and pdata.get("completed"):
                hk.add(tk_p)
        self._heard_paths_cache = hp
        self._heard_keys_cache = hk
        self._heard_cache_loaded = True

    def _enqueue_play_event_async(self, row: tuple) -> None:
        with self._stats_write_lock:
            self._stats_write_queue.append(row)
            if self._stats_writer_running:
                return
            self._stats_writer_running = True

        def _writer() -> None:
            while True:
                with self._stats_write_lock:
                    if not self._stats_write_queue:
                        self._stats_writer_running = False
                        return
                    batch = list(self._stats_write_queue)
                    self._stats_write_queue.clear()
                try:
                    conn = sqlite3.connect(str(self._stats_db_path))
                    conn.executemany(
                        "INSERT INTO play_events (track_path, artist, album, title, duration, played_at, tag_key) VALUES (?, ?, ?, ?, ?, ?, ?)",
                        batch,
                    )
                    conn.commit()
                    conn.close()
                except Exception:
                    pass

        threading.Thread(target=_writer, daemon=True).start()

    def _get_track_by_path(self, path: str) -> Optional[TrackMeta]:
        if not path:
            return None
        if getattr(self, "_tracks_idx_len", -1) != len(self.tracks):
            self._rebuild_library_indexes()
        meta = self._track_by_path_idx.get(path)
        if meta is not None:
            return meta
        self._rebuild_library_indexes()
        return self._track_by_path_idx.get(path)

    def _get_album_peers_fast(self, meta: TrackMeta) -> List[str]:
        if getattr(self, "_tracks_idx_len", -1) != len(self.tracks):
            self._rebuild_library_indexes()
        ak = make_album_key(meta.album_artist or meta.artist, meta.album)
        return self._album_peers_idx.get(ak, [meta.path])

    def _play_track(self, meta: TrackMeta, source: str = "library", resume_override_sec: Optional[int] = None) -> None:
        # 1) СНАЧАЛА ЗАПУСК ЗВУКА — до отрисовки обложек, меню, карусели и записи прогресса на диск
        prev_path = self.current_playing_path
        prev_pos = int(self.player.position() or 0) if (prev_path and prev_path != meta.path) else 0
        prev_dur = int(self.player.duration() or 0) if (prev_path and prev_path != meta.path) else 0
        if getattr(self, "_fade_timer", None) and self._fade_timer.isActive():
            self._fade_timer.stop()
        if getattr(meta, "is_online", False) and meta.online_id:
            cached_fp = self._online_db.get_cached_path(meta.online_id)
            if cached_fp:
                next_url = QUrl.fromLocalFile(cached_fp)
            elif meta.path in self._online_stream_cache:
                next_url = QUrl(self._online_stream_cache[meta.path])
            else:
                next_url = None
                self._online_db.upsert_track(meta)
                self._set_now_labels(meta.title, f"{meta.artist} · Буферизация потока...")
                self._online_stream_thread = YtDlpStreamUrlThread(
                    meta.path,
                    meta.online_id,
                    self,
                    online_source=getattr(meta, "online_source", "youtube") or "youtube",
                    artist=meta.artist,
                    title=meta.title,
                    duration_sec=float(meta.duration_sec or 0.0),
                )
                def _on_stream_ready(tp: str, s_url: str) -> None:
                    self._online_stream_cache[tp] = s_url
                    if self.current_playing_path == tp:
                        self.player.setSource(QUrl(s_url))
                        self.player.play()
                        self._set_now_labels(meta.title, meta.artist)
                def _on_stream_err(tp: str, err_txt: str) -> None:
                    if self.current_playing_path == tp:
                        self._set_now_labels(meta.title, meta.artist)
                        self._set_online_status(f"Не удалось воспроизвести «{meta.artist} — {meta.title}»: {err_txt}", show_install=True, visible=True, is_error=True)
                self._online_stream_thread.urlReady.connect(_on_stream_ready)
                self._online_stream_thread.urlError.connect(_on_stream_err)
                self._online_stream_thread.start()
        elif getattr(self, "_preloaded_next_path", "") == meta.path and getattr(self, "_preloaded_next_url", None) is not None:
            next_url = self._preloaded_next_url
        else:
            next_url = QUrl.fromLocalFile(meta.path)
        self._pop_guard_token = getattr(self, "_pop_guard_token", 0) + 1
        _tok = self._pop_guard_token
        self.current_playing_path = meta.path
        self.play_source = source
        # Глушим щелчок (click/pop) при обрыве буфера: 0.0 -> stop -> setSource -> play -> плавный возврат через 25 мс
        self.audio_output.setVolume(0.0)
        if self.player.playbackState() != QMediaPlayer.PlaybackState.StoppedState:
            self.player.stop()
        if next_url is not None:
            self.player.setSource(next_url)
            self.player.play()
        QTimer.singleShot(25, lambda tok=_tok: self._restore_volume_after_switch(tok))
        # 2) Отложенная фоновая работа (O(1) индексы — ноль сканирования всей библиотеки!)
        self._dismiss_popups()
        if prev_path and prev_path != meta.path and getattr(self, "stats_collection_enabled", True):
            prev_meta = self._get_track_by_path(prev_path)
            if prev_meta is not None:
                self._record_track_progress(prev_meta, prev_pos / 1000.0, prev_dur / 1000.0, force_save=False)
                threading.Thread(target=self._save_listening_progress_atomic, daemon=True).start()
            if getattr(self, "remember_prev_track_enabled", False) and prev_pos >= 3000 and (prev_dur <= 0 or prev_pos < prev_dur - 4000):
                prev_title = prev_meta.title if prev_meta else os.path.basename(prev_path)
                self._prev_resume_info = (prev_path, prev_title, prev_pos)
        self._pending_seek_ms = None
        if resume_override_sec is not None and resume_override_sec >= 2:
            self._pending_seek_ms = int(resume_override_sec * 1000)
        self.directcut_panel.stop_preview()
        self.repeat_step = 0
        if source == "queue":
            self.playing_repeat_step = 1
        self.rating_btn.set_score(self.track_ratings.get(meta.path, 0))
        self._update_repeat_buttons()
        QTimer.singleShot(220, self._preload_next_track_url)
        self._set_now_labels(meta.title, meta.artist)
        _peers_cur = self._get_album_peers_fast(meta)
        pix = extract_cover_pixmap(meta.path, 96, album_peers=_peers_cur)
        self.cover_cache[meta.path] = pix
        self.now_cover.setPixmap(
            make_square_rounded_pixmap(pix, 48, 8.0)
        )
        if hasattr(self, "rp_cover"):
            big_pm = extract_cover_pixmap(meta.path, 240, album_peers=_peers_cur)
            self.rp_cover.setPixmap(big_pm.scaled(168, 168, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation))
            self.rp_info_lbl.setText(
                f"<b>{meta.title}</b><br>{meta.artist}<br>{meta.album or '—'}<br><br>"
                f"Формат: {meta.fmt.upper()} · {meta.bitrate_kbps} kbps · {meta.sample_rate} Hz<br>"
                f"Жанр: {meta.genre or '—'} · Год: {meta.year or '—'}"
            )
            self.rp_lyrics_edit.setPlainText(self.lyrics_map.get(meta.path, ""))
        self._play_logged_for_path = ""
        self._lastfm_scrobbled_for_path = ""
        self._play_acc_ms = 0
        self._last_pos_tick_ms = 0
        self._last_wall_tick = time.monotonic()
        if getattr(self, "stats_collection_enabled", True) and not self.stats_threshold_enabled:
            self._log_play_event(meta)
            self._play_logged_for_path = meta.path
        if getattr(self, "lastfm_enabled", False) and getattr(self, "lastfm_session_key", ""):
            self._lastfm_send_now_playing(meta)
        self._update_current_yt_button()
        if self.youtube_clips_enabled:
            self._schedule_youtube_scan([meta])
        self._refresh_queue_widget(force=False)
        if self.mini_player and self.mini_player.isVisible():
            self.mini_player.sync_from_host()
        if self.pip_window and self.pip_window.isVisible():
            self.pip_window.sync_from_host()
        if hasattr(self, "lyrics_panel"):
            self.lyrics_panel.reset_for_new_track(meta.path)
            if self.active_tab == "lyrics":
                self.lyrics_panel.sync_from_host()
        pip_cur = getattr(self, "pip_window", None)
        if pip_cur is not None and hasattr(pip_cur, "lyrics_overlay_mini"):
            pip_cur.lyrics_overlay_mini.reset_for_new_track(meta.path)
            if pip_cur.isVisible() and getattr(pip_cur, "_mode", "") == "lyrics":
                pip_cur.lyrics_overlay_mini.sync_from_host()
        # Автопоиск синхронизированного текста (СТРОГО только если тумблер включён в Настройках!)
        if getattr(self, "auto_lyrics_enabled", False):
            self._ensure_lyrics_loaded_for_current(force_online=False)
        # Автосинхронизация Coverflow на странице исполнителя при смене трека (без пересборки всей страницы!)
        if self.active_tab == "artist":
            cur_art = (getattr(self, "selected_artist_name", "") or "").strip().lower()
            meta_art = (meta.album_artist or meta.artist or "").strip().lower()
            if cur_art and (meta_art == cur_art or (meta.artist or "").strip().lower() == cur_art):
                groups = getattr(self, "_artist_album_groups", [])
                tk = make_album_key(meta.album_artist or meta.artist, meta.album)
                alb_keys = [kv[0] for kv in groups]
                if tk in alb_keys:
                    new_idx = alb_keys.index(tk)
                    self._select_artist_album(new_idx, animate=True)
                else:
                    self._sync_artist_eq_widgets()
            else:
                self._sync_artist_eq_widgets()
        if self.normalizer_enabled:
            self._ensure_normalizer_gain(meta.path)
        # Ленивый запуск анализа SPEK: НЕ грузим CPU в фоне, если пользователь не открыл вкладку SPEK
        if self.active_tab == "spek":
            self._start_spek_analysis(meta)

    def _log_play_event(self, meta: TrackMeta) -> None:
        if not getattr(self, "stats_collection_enabled", True):
            return
        if self._is_track_skipped(meta.path):
            return
        try:
            now_ts = int(time.time())
            tk = make_track_tag_key(meta.artist, meta.album, meta.title)
            self._enqueue_play_event_async(
                (meta.path, meta.artist, meta.album, meta.title, float(meta.duration_sec or 0), now_ts, tk)
            )
            # Мгновенно обновляем in-memory кэш прослушиваний без синхронного SELECT на UI-потоке
            if not meta.is_online:
                self._heard_paths_cache.add(os.path.normcase(os.path.abspath(meta.path)))
            if tk != "||":
                self._heard_keys_cache.add(tk)
            self._stats_dirty = True
            self._disco_dirty = True
            self._disco_progress_cache = None
            self._last_played_ts_dirty = True
            self._last_played_ts_cache[meta.path] = now_ts
            # Онлайн-режим: тихое автокэширование в .online_cache после 2 завершённых прослушиваний
            if meta.is_online and meta.online_id and getattr(self, "online_mode_enabled", False):
                def _online_bump() -> None:
                    cnt, cp = self._online_db.increment_play_and_get(meta.online_id)
                    if cnt >= 2 and (not cp or not os.path.isfile(cp)):
                        cache_dir = get_app_dir() / ".online_cache"
                        saved_fp = _download_online_audio_bg(
                            meta.online_id,
                            cache_dir,
                            online_source=getattr(meta, "online_source", "youtube") or "youtube",
                            artist=meta.artist,
                            title=meta.title,
                            duration_sec=float(meta.duration_sec or 0.0),
                        )
                        if saved_fp:
                            self._online_db.set_cached_path(meta.online_id, saved_fp)
                threading.Thread(target=_online_bump, daemon=True).start()
            if self.active_tab == "stats":
                QTimer.singleShot(0, self.stats_panel.refresh)
            elif self.active_tab == "discographies":
                QTimer.singleShot(0, self._refresh_discographies_panel)
        except Exception:
            pass

    def _check_listen_later_autoremove(self, track_path: str) -> None:
        if not self.listen_later_auto_remove or not track_path or not self.listen_later:
            return
        meta = next((t for t in self.tracks if t.path == track_path), None)
        self._ll_completed_paths.add(os.path.normcase(os.path.abspath(track_path)))
        tk = f"track::{track_path}"
        alb_key = make_album_key(meta.album_artist or meta.artist, meta.album) if meta else ""
        changed = False
        kept = []
        for entry in self.listen_later:
            ek = entry.get("key", "")
            if entry.get("kind") == "track" and (ek == tk or os.path.normcase(os.path.abspath(entry.get("track_path", ""))) == os.path.normcase(os.path.abspath(track_path))):
                changed = True
                continue
            if alb_key and ek == alb_key and entry.get("kind") != "track":
                alb_tracks = self._album_tracks_for_key(alb_key)
                if alb_tracks and all(os.path.normcase(os.path.abspath(at.path)) in self._ll_completed_paths for at in alb_tracks):
                    changed = True
                    continue
            kept.append(entry)
        if changed:
            self.listen_later = kept
            self._save_state()
            self._refresh_table()
            if self.active_tab == "listenlater":
                self._refresh_listenlater_panel()
            if self.active_tab == "album":
                self._refresh_album_panel()

    def _open_current_track_youtube(self) -> None:
        if not self.current_playing_path:
            return
        url = self.youtube_links.get(self.current_playing_path, "")
        if url:
            QDesktopServices.openUrl(QUrl(url))

    def _play_path_if_exists(self, path: str) -> None:
        if not path:
            return
        norm_p = os.path.normcase(os.path.abspath(path))
        meta = next((t for t in self.tracks if os.path.normcase(os.path.abspath(t.path)) == norm_p), None)
        if meta:
            self._play_track(meta, "library")
        elif os.path.exists(path):
            self._play_track(read_track_meta(path), "library")

    def _update_current_yt_button(self) -> None:
        if hasattr(self, "yt_ctrl_btn"):
            self.yt_ctrl_btn.hide()

    def _on_youtube_clips_toggled(self, checked: bool) -> None:
        self.youtube_clips_enabled = bool(checked)
        self.youtube_badges_enabled = bool(checked)
        self._update_current_yt_button()
        self._save_state()
        self._refresh_table()
        if checked:
            self._schedule_youtube_scan(self.filtered_tracks[:30])

    def _schedule_youtube_scan(self, metas: List[TrackMeta]) -> None:
        if not self.youtube_clips_enabled:
            return
        jobs = [
            (m.path, m.artist or "", m.title or "")
            for m in metas
            if m.path not in self.youtube_links and m.path not in self.youtube_checked
        ]
        if not jobs:
            return
        if self._yt_thread and self._yt_thread.isRunning():
            return
        self._yt_thread = YouTubeSearchThread(jobs, self)
        self._yt_thread.clipChecked.connect(self._on_yt_clip_checked)
        self._yt_thread.clipFound.connect(self._on_yt_clip_found)
        self._yt_thread.start()

    def _on_yt_clip_checked(self, path: str, url: str) -> None:
        self.youtube_checked[path] = url or ""

    def _on_yt_clip_found(self, path: str, url: str) -> None:
        self.youtube_links[path] = url
        self._update_current_yt_button()
        self._save_state()
        if self.active_tab == "tracks" and self.grid_category == "tracks":
            self._refresh_table()

    def _strict_artist_tracks(self, artist_name: str) -> List[TrackMeta]:
        key = _split_primary_artist(artist_name or "").strip().lower()
        if not key:
            return []
        return [
            t for t in self.tracks
            if _split_primary_artist(t.album_artist or "").strip().lower() == key
            or _split_primary_artist(t.artist or "").strip().lower() == key
            or (t.album_artist or "").strip().lower() == key
            or (t.artist or "").strip().lower() == key
        ]

    def _build_artist_photo_files_index(self) -> Dict[str, Path]:
        def _norm_fname(s: str) -> str:
            return re.sub(r"[^a-z0-9а-яё]+", "", (s or "").lower())
        idx: Dict[str, Path] = {}
        photos_root = Path(ARTIST_PHOTOS_DIR)
        if photos_root.exists():
            try:
                for fp in photos_root.iterdir():
                    if fp.is_file() and fp.suffix.lower() in (".jpg", ".jpeg", ".png", ".webp", ".bmp"):
                        fn = _norm_fname(fp.stem)
                        if fn and not fp.stem.endswith("_banner") and fn not in idx:
                            idx[fn] = fp
            except OSError:
                pass
        self._artist_photo_files_idx = idx
        return idx

    def _artist_cached_photo(self, artist_name: str) -> Optional[QPixmap]:
        name = (artist_name or "").strip()
        if not name:
            return None
        key = _artist_photo_key(name)
        hit, cached = _lru_get(_ARTIST_PHOTO_LRU, key)
        if hit and cached is not None and not cached.isNull():
            return cached
        def _norm_fname(s: str) -> str:
            return re.sub(r"[^a-z0-9а-яё]+", "", (s or "").lower())
        photos_root = Path(ARTIST_PHOTOS_DIR)
        self._artist_photo_cache_dir = photos_root
        direct = photos_root / f"{key}.jpg"
        candidates: List[Path] = []
        if direct.exists() and direct.stat().st_size > 1024:
            candidates.append(direct)
        else:
            f_idx = self._artist_photo_files_idx
            if f_idx is None:
                f_idx = self._build_artist_photo_files_index()
            target_n = _norm_fname(key)
            target_full = _norm_fname(name)
            fp = f_idx.get(target_n) or f_idx.get(target_full)
            if fp is not None:
                candidates.append(fp)
            elif len(target_n) >= 4:
                for fn, fpath in f_idx.items():
                    if target_n in fn:
                        candidates.append(fpath)
                        break
        for p in candidates:
            try:
                if p.stat().st_size > 1024:
                    pm = QPixmap(str(p))
                    if not pm.isNull():
                        _lru_put(_ARTIST_PHOTO_LRU, key, pm, limit=_LRU_LIMIT)
                        return pm
            except OSError:
                continue
        return None

    def _preload_artist_photos(self) -> None:
        seen = set()
        for t in list(self.tracks):
            name = (t.artist or "").strip()
            if not name or name.lower().startswith("неизвестный"):
                continue
            key = _artist_photo_key(name)
            if key in seen:
                continue
            seen.add(key)
            if self._artist_cached_photo(name) is None:
                self._request_artist_photo(name)

    def _artist_cached_banner(self, artist_name: str) -> Optional[QPixmap]:
        name = (artist_name or "").strip()
        if not name:
            return None
        key = _artist_photo_key(name)
        hit, cached = _lru_get(_ARTIST_BANNER_LRU, key)
        if hit and cached is not None and not cached.isNull():
            return cached
        b_path = Path(ARTIST_PHOTOS_DIR) / f"{key}_banner.jpg"
        try:
            if b_path.exists() and b_path.stat().st_size > 1024:
                pm = QPixmap(str(b_path))
                if not pm.isNull():
                    _lru_put(_ARTIST_BANNER_LRU, key, pm, limit=_LRU_LIMIT)
                    return pm
        except OSError:
            pass
        return None

    def _make_round_avatar_pixmap(self, src_pm: Optional[QPixmap], av_sz: int = 132) -> QPixmap:
        circ = QPixmap(av_sz, av_sz)
        circ.fill(Qt.GlobalColor.transparent)
        if src_pm and not src_pm.isNull():
            scaled = src_pm.scaled(av_sz, av_sz, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
            acp = QPainter(circ)
            acp.setRenderHint(QPainter.RenderHint.Antialiasing)
            acpath = QPainterPath()
            acpath.addEllipse(QRectF(0, 0, av_sz, av_sz))
            acp.setClipPath(acpath)
            acp.drawPixmap(0, 0, scaled.copy(max(0, (scaled.width() - av_sz) // 2), max(0, (scaled.height() - av_sz) // 2), av_sz, av_sz))
            acp.end()
        return circ

    def _request_artist_photo(self, artist_name: str) -> None:
        name = (artist_name or "").strip()
        if not name:
            return
        has_p = self._artist_cached_photo(name) is not None
        has_b = self._artist_cached_banner(name) is not None
        if has_p and has_b:
            return
        key = _artist_photo_key(name)
        if key in self._artist_photo_inflight:
            return
        self._artist_photo_inflight.add(key)
        runnable = ArtistPhotoRunnable(name, self._artist_photo_cache_dir, self._artist_photo_signals)
        pool = getattr(self, "_artist_photo_pool", QThreadPool.globalInstance())
        pool.start(runnable)

    def _on_artist_photo_ready(self, artist_name: str, portrait_path: str, banner_path: str = "") -> None:
        key = _artist_photo_key(artist_name)
        pm = None
        if portrait_path and os.path.exists(portrait_path):
            cand = QPixmap(portrait_path)
            if not cand.isNull():
                pm = cand
                _lru_put(_ARTIST_PHOTO_LRU, key, pm, limit=_LRU_LIMIT)
        b_pm = None
        if banner_path and os.path.exists(banner_path):
            cand_b = QPixmap(banner_path)
            if not cand_b.isNull():
                b_pm = cand_b
                _lru_put(_ARTIST_BANNER_LRU, key, b_pm, limit=_LRU_LIMIT)
        if pm is not None:
            if self._artist_photo_files_idx is not None:
                norm_k = re.sub(r"[^a-z0-9а-яё]+", "", (key or "").lower())
                if norm_k:
                    self._artist_photo_files_idx[norm_k] = Path(portrait_path)
            card = getattr(self, "_artist_card_refs", {}).get(key)
            if card is not None:
                try:
                    card.set_photo(pm)
                    _lru_put(_ARTIST_CARD_SQ_LRU, (f"art:{key}", card._cov_sz), card._cached_sq, limit=_LRU_LIMIT)
                except RuntimeError:
                    pass
        # Обновляем аватар и фон шапки НА МЕСТЕ без пересборки страницы (0 миганий!)
        if self.active_tab == "artist" and _artist_photo_key(getattr(self, "selected_artist_name", "") or "") == key:
            av_lbl = getattr(self, "_artist_hero_av", None)
            hero_f = getattr(self, "_artist_hero_frame", None)
            if av_lbl is not None and pm is not None:
                try:
                    av_lbl.setPixmap(self._make_round_avatar_pixmap(pm, 132))
                except RuntimeError:
                    pass
            if hero_f is not None and (pm is not None or b_pm is not None):
                try:
                    grad_src = b_pm if b_pm is not None else pm
                    c1, c2, c3 = _extract_dominant_colors(grad_src)
                    if hasattr(hero_f, "set_gradient_colors"):
                        hero_f.set_gradient_colors(c1, c2, c3)
                    banner_lbl = getattr(self, "_artist_hero_banner_lbl", None)
                    if banner_lbl is not None and b_pm is not None:
                        hw = max(400, hero_f.width())
                        hh = max(152, hero_f.height())
                        banner_lbl.setPixmap(b_pm.scaled(hw, hh, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation))
                        banner_lbl.setGeometry(0, 0, hw, hh)
                        banner_lbl.lower()
                        banner_lbl.show()
                        scrim_lbl = getattr(self, "_artist_hero_scrim", None)
                        if scrim_lbl is not None:
                            scrim_lbl.setGeometry(0, 0, hw, hh)
                            scrim_lbl.show()
                            banner_lbl.stackUnder(scrim_lbl)
                except RuntimeError:
                    pass

    def _start_spek_analysis(self, meta: TrackMeta) -> None:
        if not getattr(self, "spek_enabled", True):
            return
        if self.analyze_thread and self.analyze_thread.isRunning():
            self.analyze_thread.cancel()
            self.analyze_thread.wait(250)
        self.spectrum_widget.set_loading(meta.title)
        self.verdict_banner.setText("Анализ спектра и частоты среза...")
        self.verdict_banner.setStyleSheet(
            "background-color: #222933; color: #dbe2ec; padding: 6px 14px; border-radius: 4px; font-weight: 700; font-size: 12px;"
        )
        self.spectrum_widget.show_cutoff = self.show_cutoff_line
        self.analyze_thread = SpekAnalyzeThread(meta, n_fft=self.fft_size, max_seconds=self.max_analyze_seconds)
        self.analyze_thread.finished_ok.connect(self._on_spek_ready)
        self.analyze_thread.failed.connect(self._on_spek_failed)
        self.analyze_thread.start()

    def _on_spek_ready(self, _path: str, payload: dict) -> None:
        self.spectrum_widget.set_analysis(payload)
        verdict = payload["verdict"]
        bg = "#4fb837" if verdict == "true" else ("#d93b3b" if verdict == "fake" else "#d99124")
        icon = "OK" if verdict == "true" else ("!" if verdict == "fake" else "?")
        self.verdict_banner.setText(f"{icon} {payload['headline']} | {payload['detail']}")
        self.verdict_banner.setStyleSheet(
            f"background-color: {bg}; color: #ffffff; padding: 6px 14px; border-radius: 4px; font-weight: 700; font-size: 12px;"
        )

    def _on_spek_failed(self, _path: str, err: str) -> None:
        self.spectrum_widget.set_error(err)
        self.verdict_banner.setText(f"Ошибка анализа: {err}")

    def _toggle_play(self) -> None:
        if self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState:
            self.player.pause()
        elif self.player.source().isValid():
            if self.current_playing_path and (not self.now_title.text() or self.now_title.text() == "Выберите трек"):
                meta = next((t for t in self.tracks if t.path == self.current_playing_path), None)
                if meta:
                    self._play_track(meta, self.play_source or "library")
                    return
            self.player.play()
        elif self.filtered_tracks:
            self.current_index = 0
            self._play_track(self.filtered_tracks[0])

    def _is_track_skipped(self, path: str) -> bool:
        if not path or not getattr(self, "skipped_tracks", None):
            return False
        return os.path.normcase(os.path.abspath(path)) in self.skipped_tracks

    def _toggle_track_skip(self, path: str) -> None:
        if not path:
            return
        norm = os.path.normcase(os.path.abspath(path))
        if norm in self.skipped_tracks:
            self.skipped_tracks.discard(norm)
        else:
            self.skipped_tracks.add(norm)
        self._disco_dirty = True
        self._stats_dirty = True
        self._save_state()
        if self.active_tab == "discographies":
            self._refresh_discographies_panel()
        elif self.active_tab == "stats":
            self.stats_panel.refresh()
        if self.active_tab == "album":
            self._refresh_album_panel()
        elif self.active_tab == "artist":
            groups = getattr(self, "_artist_album_groups", [])
            sel_idx = getattr(self, "artist_active_album_idx", 0)
            if 0 <= sel_idx < len(groups):
                self._fill_artist_track_rows(groups[sel_idx][1])

    def _prev_track(self) -> None:
        if self.play_source == "queue" and self.queue:
            idx = next((i for i, q in enumerate(self.queue) if q.path == self.current_playing_path), 0)
            for step in range(1, len(self.queue) + 1):
                cand_idx = (idx - step) % len(self.queue)
                if not self._is_track_skipped(self.queue[cand_idx].path) or step == len(self.queue):
                    self._play_track(self.queue[cand_idx], "queue")
                    return
            return
        if self.play_source == "album" and self._active_album_queue:
            aq = self._active_album_queue
            idx = next((i for i, q in enumerate(aq) if q.path == self.current_playing_path), 0)
            for step in range(1, len(aq) + 1):
                cand_idx = (idx - step) % len(aq)
                if not self._is_track_skipped(aq[cand_idx].path) or step == len(aq):
                    self._play_track(aq[cand_idx], "album", resume_override_sec=0)
                    return
            return
        if self.play_source == "artist" and getattr(self, "_active_artist_queue", None):
            arq = self._active_artist_queue
            idx = next((i for i, q in enumerate(arq) if q.path == self.current_playing_path), 0)
            for step in range(1, len(arq) + 1):
                cand_idx = (idx - step) % len(arq)
                if not self._is_track_skipped(arq[cand_idx].path) or step == len(arq):
                    self._play_track(arq[cand_idx], "artist", resume_override_sec=0)
                    return
            return
        if not self.filtered_tracks:
            return
        self.current_index = (self.current_index - 1) % len(self.filtered_tracks)
        self.table.selectRow(self.current_index)
        self._play_track(self.filtered_tracks[self.current_index], "library")

    def _next_track(self, from_ended: bool = False) -> None:
        if self.play_source == "queue" and self.queue:
            idx = next((i for i, q in enumerate(self.queue) if q.path == self.current_playing_path), -1)
            if from_ended and 0 <= idx < len(self.queue):
                cur = self.queue[idx]
                target_rep = self.queue_repeat_counts.get(cur.path, 1)
                if self.playing_repeat_step < target_rep:
                    self.playing_repeat_step += 1
                    self._seek_lock_until = time.perf_counter() + 0.22
                    self.player.setPosition(0)
                    self.player.play()
                    self._refresh_queue_widget()
                    return
            # Автоматически пропускаем треки, отмеченные красным Skip
            base_idx = -1 if idx < 0 else idx
            for step in range(1, len(self.queue) + 1):
                cand_idx = (base_idx + step) % len(self.queue)
                if not self._is_track_skipped(self.queue[cand_idx].path) or step == len(self.queue):
                    self._play_track(self.queue[cand_idx], "queue")
                    return
            return
        if self.play_source == "album" and self._active_album_queue:
            aq = self._active_album_queue
            idx = next((i for i, q in enumerate(aq) if q.path == self.current_playing_path), -1)
            if self.shuffle_enabled and len(aq) > 1:
                cands = [t for t in aq if t.path != self.current_playing_path and not self._is_track_skipped(t.path)]
                if cands:
                    self._play_track(random.choice(cands), "album", resume_override_sec=0)
                    return
            base_idx = -1 if idx < 0 else idx
            for step in range(1, len(aq) + 1):
                cand_idx = (base_idx + step) % len(aq)
                if not self._is_track_skipped(aq[cand_idx].path) or step == len(aq):
                    self._play_track(aq[cand_idx], "album", resume_override_sec=0)
                    return
            return
        if self.play_source == "artist" and getattr(self, "_active_artist_queue", None):
            arq = self._active_artist_queue
            idx = next((i for i, q in enumerate(arq) if q.path == self.current_playing_path), -1)
            if self.shuffle_enabled and len(arq) > 1:
                cands = [t for t in arq if t.path != self.current_playing_path and not self._is_track_skipped(t.path)]
                if cands:
                    self._play_track(random.choice(cands), "artist", resume_override_sec=0)
                    return
            base_idx = -1 if idx < 0 else idx
            for step in range(1, len(arq) + 1):
                cand_idx = (base_idx + step) % len(arq)
                if not self._is_track_skipped(arq[cand_idx].path) or step == len(arq):
                    self._play_track(arq[cand_idx], "artist", resume_override_sec=0)
                    return
            return

        if not self.filtered_tracks:
            return
        # Album Chain: when album finishes, auto-start next album (wraps across library/artist)
        if from_ended and self.album_chain_enabled and self.current_playing_path:
            pool = self.filtered_tracks if self.filtered_tracks else self.tracks
            cur_idx = next((i for i, t in enumerate(pool) if t.path == self.current_playing_path), -1)
            if 0 <= cur_idx < len(pool):
                cur_t = pool[cur_idx]
                cur_key = make_album_key(cur_t.album_artist or cur_t.artist, cur_t.album)
                search_order = list(range(cur_idx + 1, len(pool))) + list(range(0, cur_idx))
                for j in search_order:
                    cand = pool[j]
                    if make_album_key(cand.album_artist or cand.artist, cand.album) != cur_key:
                        self.current_index = j
                        if pool is self.filtered_tracks:
                            self.table.selectRow(j)
                        self._play_track(cand, "library")
                        return
        if self.shuffle_enabled and len(self.filtered_tracks) > 1:
            self.current_index = random.randrange(len(self.filtered_tracks))
        else:
            self.current_index = (self.current_index + 1) % len(self.filtered_tracks)
        self.table.selectRow(self.current_index)
        self._play_track(self.filtered_tracks[self.current_index], "library")

    def _replace_original_cut(self, orig_path: str, tmp_path: str) -> None:
        was_playing_this = (
            self.current_playing_path
            and os.path.normcase(os.path.abspath(self.current_playing_path))
            == os.path.normcase(os.path.abspath(orig_path))
        )
        was_state_playing = False
        if was_playing_this:
            was_state_playing = self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
            self.player.stop()
            self.player.setSource(QUrl())
        self.directcut_panel.release_file()

        try:
            os.replace(tmp_path, orig_path)
        except Exception as exc:
            dark_message_box(self, "Не удалось заменить файл", f"Файл занят системой или нет прав:\n{exc}")
            if os.path.exists(tmp_path):
                try:
                    os.remove(tmp_path)
                except OSError:
                    pass
            if was_playing_this:
                self.player.setSource(QUrl.fromLocalFile(orig_path))
            return

        self.cover_cache.pop(orig_path, None)
        _invalidate_file_cache(orig_path)
        updated = read_track_meta(orig_path)
        for i, t in enumerate(self.tracks):
            if t.path == orig_path:
                self.tracks[i] = updated
        for i, t in enumerate(self.queue):
            if t.path == orig_path:
                self.queue[i] = updated
        self._refresh_table()
        self._refresh_queue_widget()
        if was_playing_this:
            self._set_now_labels(updated.title, updated.artist)
            self.player.setSource(QUrl.fromLocalFile(updated.path))
            self.player.setPosition(0)
            if was_state_playing:
                self.player.play()
        self.directcut_panel.load_track(updated, force=True)
        dark_message_box(self, "Готово", "Оригинальный файл обновлён.\nКачество сохранено без перекодирования, теги и обложка на месте.")

    def _norm_gain(self) -> float:
        if not self.normalizer_enabled or not self.current_playing_path:
            return 1.0
        return self.loudness_gain_cache.get(self.current_playing_path, 1.0)

    def _apply_output_volume(self) -> None:
        base = 0.0 if self.is_muted else (self.vol_slider.value() / 100.0)
        self.audio_output.setVolume(max(0.0, min(1.0, base * self._norm_gain())))

    def _restore_volume_after_switch(self, token: int) -> None:
        if token != getattr(self, "_pop_guard_token", 0):
            return
        base = 0.0 if self.is_muted else (self.vol_slider.value() / 100.0)
        target = max(0.0, min(1.0, base * self._norm_gain()))
        self.audio_output.setVolume(target * 0.55)
        QTimer.singleShot(20, lambda tok=token, tgt=target: self.audio_output.setVolume(tgt) if tok == getattr(self, "_pop_guard_token", 0) else None)

    def _ensure_normalizer_gain(self, path: str) -> None:
        if path in self.loudness_gain_cache:
            self._apply_output_volume()
            return
        if self.norm_thread and self.norm_thread.isRunning():
            return
        self.norm_thread = NormalizerGainThread(path, self.normalizer_target_db)
        self.norm_thread.measured.connect(self._on_norm_measured)
        self.norm_thread.start()

    def _on_norm_measured(self, path: str, gain: float) -> None:
        if len(self.loudness_gain_cache) >= 2000:
            oldest = next(iter(self.loudness_gain_cache))
            self.loudness_gain_cache.pop(oldest, None)
        self.loudness_gain_cache[path] = float(max(0.15, min(4.0, gain)))
        if path == self.current_playing_path:
            self._apply_output_volume()
        self._save_state()

    def _on_search_scope_changed(self, idx: int) -> None:
        self.search_scope = ["all", "title", "artist", "album", "tags"][max(0, min(4, idx))]
        self._refresh_table()

    def _on_normalizer_toggled(self, checked: bool) -> None:
        self.normalizer_enabled = checked
        if checked and self.current_playing_path:
            self._ensure_normalizer_gain(self.current_playing_path)
        self._apply_output_volume()
        self._save_state()

    def _on_album_chain_toggled(self, checked: bool) -> None:
        self.album_chain_enabled = checked
        self._save_state()

    def _populate_output_devices(self) -> None:
        if not hasattr(self, "output_combo"):
            return
        self.output_combo.blockSignals(True)
        self.output_combo.clear()
        self.output_combo.addItem("Системное по умолчанию", "")
        for dev in QMediaDevices.audioOutputs():
            dev_id = bytes(dev.id()).decode("utf-8", errors="ignore")
            self.output_combo.addItem(dev.description(), dev_id)
        self.output_combo.blockSignals(False)

    def _on_output_device_selected(self, idx: int) -> None:
        if not hasattr(self, "output_combo"):
            return
        dev_id = self.output_combo.itemData(idx) or ""
        if not dev_id:
            dev = QMediaDevices.defaultAudioOutput()
        else:
            dev = next((d for d in QMediaDevices.audioOutputs() if bytes(d.id()).decode("utf-8", errors="ignore") == dev_id), QMediaDevices.defaultAudioOutput())
        self.audio_output.setDevice(dev)
        new_id = bytes(dev.id()).decode("utf-8", errors="ignore")
        self.last_output_id = new_id
        # Safe Device Volume Memory with 1s fade-in
        saved_vol = self.device_volumes.get(new_id, self.vol_slider.value())
        self._fade_to_volume(saved_vol)

    def _on_audio_outputs_changed(self) -> None:
        cur_default = QMediaDevices.defaultAudioOutput()
        new_id = bytes(cur_default.id()).decode("utf-8", errors="ignore")
        changed = bool(self.last_output_id and new_id != self.last_output_id)
        if changed and self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState:
            self.player.pause()
        self.last_output_id = new_id
        self._populate_output_devices()
        if changed:
            saved_vol = self.device_volumes.get(new_id, self.vol_slider.value())
            self._fade_to_volume(saved_vol)

    def _fade_to_volume(self, target_vol: int) -> None:
        if self._fade_timer and self._fade_timer.isActive():
            self._fade_timer.stop()
        self.vol_slider.blockSignals(True)
        self.vol_slider.setValue(target_vol)
        self.vol_slider.blockSignals(False)
        if self.is_muted:
            self.audio_output.setVolume(0.0)
            return
        start_gain = float(self.audio_output.volume())
        end_gain = max(0.0, min(1.0, (target_vol / 100.0) * self._norm_gain()))
        self._fade_step = 0
        timer = QTimer(self)
        timer.setInterval(40)

        def step():
            self._fade_step += 1
            frac = min(1.0, self._fade_step / 12.0)
            self.audio_output.setVolume(start_gain + (end_gain - start_gain) * frac)
            if frac >= 1.0:
                self.audio_output.setVolume(end_gain)
                timer.stop()

        timer.timeout.connect(step)
        self._fade_timer = timer
        timer.start()

    def _init_stats_db(self) -> None:
        try:
            self._stats_db_path.parent.mkdir(parents=True, exist_ok=True)
            conn = sqlite3.connect(str(self._stats_db_path))
            conn.execute(
                "CREATE TABLE IF NOT EXISTS play_events (id INTEGER PRIMARY KEY AUTOINCREMENT, "
                "track_path TEXT, artist TEXT, album TEXT, title TEXT, duration REAL, played_at INTEGER, tag_key TEXT)"
            )
            cols = [r[1] for r in conn.execute("PRAGMA table_info(play_events)").fetchall()]
            if "tag_key" not in cols:
                conn.execute("ALTER TABLE play_events ADD COLUMN tag_key TEXT")
            conn.execute(
                "CREATE TABLE IF NOT EXISTS rating_history (id INTEGER PRIMARY KEY AUTOINCREMENT, "
                "kind TEXT, target TEXT, old_score INTEGER, new_score INTEGER, changed_at INTEGER)"
            )
            conn.commit()
            conn.close()
        except Exception:
            pass

    def _log_rating_change(self, kind: str, target: str, old_score: int, new_score: int) -> None:
        if old_score == new_score:
            return
        try:
            conn = sqlite3.connect(str(self._stats_db_path))
            conn.execute(
                "INSERT INTO rating_history (kind, target, old_score, new_score, changed_at) VALUES (?, ?, ?, ?, ?)",
                (kind, target, old_score, new_score, int(time.time())),
            )
            conn.commit()
            conn.close()
        except Exception:
            pass

    def _export_zip_backup(self) -> None:
        out_path, _ = QFileDialog.getSaveFileName(
            self, "Экспорт резервной копии", "dopamine_backup.zip", "ZIP Archive (*.zip)"
        )
        if not out_path:
            return
        self._save_state()
        try:
            with zipfile.ZipFile(out_path, "w", zipfile.ZIP_DEFLATED) as zf:
                if DATA_FILE.exists():
                    zf.write(DATA_FILE, arcname=DATA_FILE.name)
                if self._stats_db_path.exists():
                    zf.write(self._stats_db_path, arcname=self._stats_db_path.name)
            dark_message_box(self, "Готово", f"Резервная копия сохранена:\n{out_path}")
        except Exception as exc:
            dark_message_box(self, "Ошибка", f"Не удалось создать ZIP:\n{exc}")

    def _import_zip_backup(self) -> None:
        in_path, _ = QFileDialog.getOpenFileName(
            self, "Восстановление резервной копии", "", "ZIP Archive (*.zip)"
        )
        if not in_path:
            return
        try:
            with zipfile.ZipFile(in_path, "r") as zf:
                if DATA_FILE.name in zf.namelist():
                    DATA_FILE.write_bytes(zf.read(DATA_FILE.name))
                if self._stats_db_path.name in zf.namelist():
                    self._stats_db_path.write_bytes(zf.read(self._stats_db_path.name))
            self.tracks.clear()
            self._load_state()
            self._sync_settings_ui()
            self._refresh_table()
            dark_message_box(self, "Готово", "Резервная копия восстановлена.")
        except Exception as exc:
            dark_message_box(self, "Ошибка", f"Не удалось восстановить ZIP:\n{exc}")

    def _set_directcut_save_mode(self, mode: str) -> None:
        if mode in ("ask", "replace", "copy"):
            self.directcut_save_mode = mode
            self._sync_settings_ui()
            self._save_state()

    def _on_dc_save_combo_changed(self, idx: int) -> None:
        mode = ["ask", "replace", "copy"][max(0, min(2, idx))]
        self.directcut_save_mode = mode
        self._save_state()

    def _sync_settings_ui(self) -> None:
        for attr, val in [
            ("spek_enabled_checkbox", getattr(self, "spek_enabled", True)),
            ("directcut_enabled_checkbox", getattr(self, "directcut_enabled", True)),
            ("norm_checkbox", self.normalizer_enabled),
            ("album_chain_checkbox", self.album_chain_enabled),
            ("ll_autoremove_checkbox", self.listen_later_auto_remove),
            ("remember_prev_checkbox", getattr(self, "remember_prev_track_enabled", False)),
            ("trash_checkbox", self.trash_enabled),
            ("yt_clips_checkbox", self.youtube_clips_enabled),
            ("stats_collect_checkbox", getattr(self, "stats_collection_enabled", True)),
            ("thr_enabled_checkbox", self.stats_threshold_enabled),
            ("lastfm_enabled_checkbox", getattr(self, "lastfm_enabled", False)),
            ("auto_lyrics_checkbox", getattr(self, "auto_lyrics_enabled", False)),
            ("online_mode_checkbox", getattr(self, "online_mode_enabled", False)),
            ("deezer_tg_checkbox", getattr(self, "deezer_tg_enabled", False)),
        ]:
            cb = getattr(self, attr, None)
            if cb is not None:
                cb.blockSignals(True); cb.setChecked(bool(val)); cb.blockSignals(False)
        if hasattr(self, "lyrics_lang_combo"):
            li = self.lyrics_lang_combo.findData(getattr(self, "lyrics_target_lang", "ru"))
            if li >= 0:
                self.lyrics_lang_combo.blockSignals(True)
                self.lyrics_lang_combo.setCurrentIndex(li)
                self.lyrics_lang_combo.blockSignals(False)
        if hasattr(self, "thr_mode_combo"):
            self.thr_mode_combo.setEnabled(bool(self.stats_threshold_enabled))
        if hasattr(self, "thr_val_spin"):
            self.thr_val_spin.setEnabled(bool(self.stats_threshold_enabled))
        if hasattr(self, "local_folder_edit"):
            self.local_folder_edit.setText(getattr(self, "local_music_folder", "") or "")
        if hasattr(self, "lastfm_user_edit"):
            self.lastfm_user_edit.setText(self.lastfm_username or "")
        if hasattr(self, "lastfm_key_edit"):
            self.lastfm_key_edit.setText(self.lastfm_api_key or "")
        if hasattr(self, "lastfm_secret_edit"):
            self.lastfm_secret_edit.setText(self.lastfm_api_secret or "")
        if hasattr(self, "lastfm_status_lbl"):
            if self.lastfm_session_key and self.lastfm_username:
                self.lastfm_status_lbl.setText(f"Подключён: {self.lastfm_username}")
                self.lastfm_status_lbl.setStyleSheet("font-size: 11.5px; font-weight: 600; color: #4ADE80; border: none;")
            else:
                self.lastfm_status_lbl.setText("Не подключён")
                self.lastfm_status_lbl.setStyleSheet("font-size: 11.5px; font-weight: 600; color: #94A3B8; border: none;")
        if hasattr(self, "dc_save_combo"):
            self.dc_save_combo.blockSignals(True)
            self.dc_save_combo.setCurrentIndex({"ask": 0, "replace": 1, "copy": 2}.get(self.directcut_save_mode, 0))
            self.dc_save_combo.blockSignals(False)
        if hasattr(self, "fft_combo"):
            self.fft_combo.blockSignals(True)
            self.fft_combo.setCurrentIndex(1 if self.fft_size == 4096 else 0)
            self.fft_combo.blockSignals(False)
        if hasattr(self, "dur_combo"):
            self.dur_combo.blockSignals(True)
            self.dur_combo.setCurrentIndex({30: 0, 60: 1, 120: 2}.get(self.max_analyze_seconds, 1))
            self.dur_combo.blockSignals(False)
        if hasattr(self, "thr_mode_combo"):
            self.thr_mode_combo.blockSignals(True)
            self.thr_mode_combo.setCurrentIndex(1 if self.stats_threshold_mode == "seconds" else 0)
            self.thr_mode_combo.blockSignals(False)
        if hasattr(self, "thr_val_spin"):
            self.thr_val_spin.blockSignals(True)
            self.thr_val_spin.setValue(int(self.stats_threshold_value))
            self.thr_val_spin.blockSignals(False)

    def _on_thr_switch_toggled(self, checked: bool) -> None:
        self.stats_threshold_enabled = bool(checked)
        if hasattr(self, "thr_mode_combo"):
            self.thr_mode_combo.setEnabled(bool(checked))
        if hasattr(self, "thr_val_spin"):
            self.thr_val_spin.setEnabled(bool(checked))
        self._save_state()

    def _apply_settings_clicked(self) -> None:
        if hasattr(self, "spek_enabled_checkbox"):
            self.spek_enabled = bool(self.spek_enabled_checkbox.isChecked())
        if hasattr(self, "directcut_enabled_checkbox"):
            self.directcut_enabled = bool(self.directcut_enabled_checkbox.isChecked())
        if not self.spek_enabled:
            if self.analyze_thread and self.analyze_thread.isRunning():
                self.analyze_thread.cancel()
                self.analyze_thread.wait(200)
        if not self.directcut_enabled:
            try:
                self.directcut_panel.stop_preview()
                self.directcut_panel.release_file()
            except Exception:
                pass
        if hasattr(self, "yt_clips_checkbox"):
            self.youtube_clips_enabled = bool(self.yt_clips_checkbox.isChecked())
            self.youtube_badges_enabled = self.youtube_clips_enabled
        if hasattr(self, "trash_checkbox"):
            self.trash_enabled = bool(self.trash_checkbox.isChecked())
        if hasattr(self, "norm_checkbox"):
            self.normalizer_enabled = bool(self.norm_checkbox.isChecked())
        if hasattr(self, "album_chain_checkbox"):
            self.album_chain_enabled = bool(self.album_chain_checkbox.isChecked())
        if hasattr(self, "ll_autoremove_checkbox"):
            self.listen_later_auto_remove = bool(self.ll_autoremove_checkbox.isChecked())
        if hasattr(self, "remember_prev_checkbox"):
            self.remember_prev_track_enabled = bool(self.remember_prev_checkbox.isChecked())
            if not self.remember_prev_track_enabled:
                self._prev_resume_info = None
        if hasattr(self, "stats_collect_checkbox"):
            self.stats_collection_enabled = bool(self.stats_collect_checkbox.isChecked())
        if hasattr(self, "thr_enabled_checkbox"):
            self.stats_threshold_enabled = bool(self.thr_enabled_checkbox.isChecked())
        if hasattr(self, "lastfm_enabled_checkbox"):
            self.lastfm_enabled = bool(self.lastfm_enabled_checkbox.isChecked())
        if hasattr(self, "lastfm_user_edit"):
            self.lastfm_username = self.lastfm_user_edit.text().strip()
        if hasattr(self, "lastfm_key_edit"):
            self.lastfm_api_key = self.lastfm_key_edit.text().strip()
        if hasattr(self, "lastfm_secret_edit"):
            self.lastfm_api_secret = self.lastfm_secret_edit.text().strip()
        if hasattr(self, "auto_lyrics_checkbox"):
            self.auto_lyrics_enabled = bool(self.auto_lyrics_checkbox.isChecked())
        self._sync_lyrics_buttons_visibility()
        if hasattr(self, "local_folder_edit"):
            norm_lf = _normalize_folder_path(self.local_folder_edit.text())
            self.local_folder_edit.setText(norm_lf)
            self.local_music_folder = norm_lf
            if self.local_music_folder and os.path.isdir(self.local_music_folder):
                if not any(os.path.normcase(os.path.abspath(f)) == os.path.normcase(os.path.abspath(self.local_music_folder)) for f in self.tracked_folders):
                    self.tracked_folders.append(self.local_music_folder)
                # Единый источник истины: всегда рекурсивно досканируем локальную папку при нажатии «Применить»
                self._start_bg_folder_scan([self.local_music_folder])
        if hasattr(self, "online_mode_checkbox"):
            prev_online = bool(getattr(self, "online_mode_enabled", False))
            self.online_mode_enabled = bool(self.online_mode_checkbox.isChecked())
            self._apply_online_mode_ui()
            if self.online_mode_enabled and not prev_online:
                self._activate_online_mode()
            elif not self.online_mode_enabled:
                self._deactivate_online_mode()
        if hasattr(self, "deezer_tg_checkbox"):
            prev_tg = bool(getattr(self, "deezer_tg_enabled", False))
            self.deezer_tg_enabled = bool(self.deezer_tg_checkbox.isChecked())
            if self.deezer_tg_enabled and not prev_tg and hasattr(self, "deezer_tg_panel"):
                self.deezer_tg_panel.on_activated()
        if hasattr(self, "lyrics_lang_combo"):
            self.lyrics_target_lang = str(self.lyrics_lang_combo.currentData() or "ru")
        if hasattr(self, "thr_mode_combo"):
            self.stats_threshold_mode = "seconds" if self.thr_mode_combo.currentIndex() == 1 else "percent"
        if hasattr(self, "thr_val_spin"):
            self.stats_threshold_value = int(self.thr_val_spin.value())
        if hasattr(self, "dc_save_combo"):
            self.directcut_save_mode = ["ask", "replace", "copy"][max(0, min(2, self.dc_save_combo.currentIndex()))]
        if self.normalizer_enabled and self.current_playing_path:
            self._ensure_normalizer_gain(self.current_playing_path)
        self._apply_output_volume()
        self._update_current_yt_button()
        self._rebuild_nav()
        if (self.active_tab == "spek" and not self.spek_enabled) or (self.active_tab == "directcut" and not self.directcut_enabled):
            self._switch_view("tracks")
        self._refresh_table()
        if self.youtube_clips_enabled:
            self._schedule_youtube_scan(self.filtered_tracks[:30])
        self._save_state()
        if hasattr(self, "settings_apply_status"):
            self.settings_apply_status.setText("Настройки применены")
            QTimer.singleShot(2600, lambda: hasattr(self, "settings_apply_status") and self.settings_apply_status.setText(""))

    def _load_lyrics_cache(self) -> None:
        if not LYRICS_CACHE_FILE.exists():
            return
        try:
            raw = json.loads(LYRICS_CACHE_FILE.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                self.lyrics_cache = {str(k): v for k, v in raw.items() if isinstance(v, dict)}
        except Exception:
            pass

    def _save_lyrics_cache_atomic(self) -> None:
        try:
            data = json.dumps(self.lyrics_cache, ensure_ascii=False, indent=2)
            LYRICS_CACHE_FILE.parent.mkdir(parents=True, exist_ok=True)
            tmp = LYRICS_CACHE_FILE.with_suffix(".json.tmp")
            tmp.write_text(data, encoding="utf-8")
            os.replace(str(tmp), str(LYRICS_CACHE_FILE))
        except Exception:
            pass

    def _get_lyrics_entry(self, track_path: str) -> Tuple[str, bool]:
        if not track_path:
            return "", False
        manual = (self.lyrics_map.get(track_path, "") or "").strip()
        if manual:
            _lines, has_ts = _parse_lrc_lines(manual)
            return manual, has_ts
        cached = self.lyrics_cache.get(track_path)
        if isinstance(cached, dict) and str(cached.get("raw") or "").strip():
            return str(cached["raw"]), bool(cached.get("synced", False))
        local_raw, local_sync = _read_local_or_embedded_lyrics(track_path)
        if local_raw:
            self.lyrics_cache[track_path] = {"raw": local_raw, "synced": local_sync, "trans": {}}
            return local_raw, local_sync
        return "", False

    def _get_cached_translation(self, track_path: str, lang_code: str) -> List[str]:
        cached = self.lyrics_cache.get(track_path)
        if isinstance(cached, dict):
            tr_map = cached.get("trans")
            if isinstance(tr_map, dict) and isinstance(tr_map.get(lang_code), list):
                return [str(x) for x in tr_map[lang_code]]
        return []

    def _sync_other_lyrics_views(self, except_widget=None) -> None:
        if hasattr(self, "lyrics_panel") and self.lyrics_panel is not except_widget and self.active_tab == "lyrics":
            self.lyrics_panel.refresh_lyrics(force=True)
        pip = getattr(self, "pip_window", None)
        if pip is not None and pip.isVisible() and getattr(pip, "_mode", "") == "lyrics":
            ov = getattr(pip, "lyrics_overlay_mini", None)
            if ov is not None and ov is not except_widget:
                ov.refresh_lyrics(force=True)

    def _set_lyrics_status_all(self, txt: str) -> None:
        if hasattr(self, "lyrics_panel"):
            self.lyrics_panel.set_status(txt)
        pip = getattr(self, "pip_window", None)
        if pip is not None and hasattr(pip, "lyrics_overlay_mini"):
            pip.lyrics_overlay_mini.set_status(txt)

    def _toggle_lyrics_overlay(self) -> None:
        if self.active_tab == "lyrics":
            self._close_lyrics_overlay()
        else:
            self._tab_before_lyrics = self.active_tab if self.active_tab != "lyrics" else "tracks"
            self._switch_view("lyrics")

    def _close_lyrics_overlay(self) -> None:
        target = getattr(self, "_tab_before_lyrics", "tracks") or "tracks"
        if target == "lyrics":
            target = "tracks"
        self._switch_view(target)

    def _ensure_lyrics_loaded_for_current(self, force_online: bool = False) -> None:
        p = self.current_playing_path or ""
        if not p:
            return
        meta = self._get_track_by_path(p)
        raw, _is_sync = self._get_lyrics_entry(p)
        if raw and not force_online:
            if getattr(self, "lyrics_display_mode", "original") in ("translation", "dual"):
                self._ensure_translation_for_current(user_requested=False)
            return
        # Строгое правило нулевой нагрузки: без force_online и при выключенном тумблере — НИКАКИХ сетевых запросов
        if not force_online and not getattr(self, "auto_lyrics_enabled", False):
            return
        if p in self._lyrics_inflight:
            return
        self._lyrics_inflight.add(p)
        self._set_lyrics_status_all("Поиск синхронизированного текста...")
        self._sync_other_lyrics_views()
        artist = meta.artist if meta else ""
        title = meta.title if meta else Path(p).stem
        album = meta.album if meta else ""
        dur_s = float(meta.duration_sec if meta else 0.0)
        if dur_s <= 5.0:
            try:
                p_dur = float(self.player.duration() or 0) / 1000.0
                if p_dur > 5.0:
                    dur_s = p_dur
            except Exception:
                pass

        def _worker() -> None:
            found_raw, found_sync = _fetch_lyrics_online(artist, title, album, dur_s)
            self._lyrics_signals.lyricsReady.emit(p, found_raw, bool(found_sync))

        threading.Thread(target=_worker, daemon=True).start()

    def _on_lyrics_ready(self, track_path: str, raw_text: str, is_synced: bool) -> None:
        self._lyrics_inflight.discard(track_path)
        if raw_text:
            entry = self.lyrics_cache.get(track_path)
            if not isinstance(entry, dict):
                entry = {"raw": raw_text, "synced": bool(is_synced), "trans": {}}
            else:
                entry["raw"] = raw_text
                entry["synced"] = bool(is_synced)
            self.lyrics_cache[track_path] = entry
            threading.Thread(target=self._save_lyrics_cache_atomic, daemon=True).start()
            self._set_lyrics_status_all("")
            if track_path == self.current_playing_path:
                self._sync_other_lyrics_views()
                if getattr(self, "lyrics_display_mode", "original") in ("translation", "dual"):
                    self._ensure_translation_for_current(user_requested=False)
        else:
            if track_path == self.current_playing_path:
                self._sync_other_lyrics_views()
                self._set_lyrics_status_all("Текст не найден в LRCLIB. Можно вставить вручную через «Правка».")
                QTimer.singleShot(4000, lambda: self._set_lyrics_status_all(""))

    def _ensure_translation_for_current(self, user_requested: bool = False) -> None:
        p = self.current_playing_path or ""
        if not p:
            return
        if not user_requested and not getattr(self, "auto_lyrics_enabled", False):
            return
        lang = getattr(self, "lyrics_target_lang", "ru")
        if self._get_cached_translation(p, lang):
            return
        raw, _is_sync = self._get_lyrics_entry(p)
        parsed, _has_ts = _parse_lrc_lines(raw)
        if not parsed:
            return
        key = (p, lang)
        if key in self._trans_inflight:
            return
        self._trans_inflight.add(key)
        self._set_lyrics_status_all(f"Перевод текста ({lang.upper()})...")
        src_lines = [tx for _ts, tx in parsed]

        def _worker() -> None:
            tr_lines = _translate_lines_online(src_lines, lang)
            self._lyrics_signals.translationReady.emit(p, lang, tr_lines)

        threading.Thread(target=_worker, daemon=True).start()

    def _on_translation_ready(self, track_path: str, lang_code: str, tr_lines: list) -> None:
        self._trans_inflight.discard((track_path, lang_code))
        if tr_lines and any(str(x).strip() for x in tr_lines):
            entry = self.lyrics_cache.get(track_path)
            if not isinstance(entry, dict):
                entry = {"raw": "", "synced": False, "trans": {}}
            if not isinstance(entry.get("trans"), dict):
                entry["trans"] = {}
            entry["trans"][lang_code] = [str(x) for x in tr_lines]
            self.lyrics_cache[track_path] = entry
            threading.Thread(target=self._save_lyrics_cache_atomic, daemon=True).start()
            if track_path == self.current_playing_path:
                self._set_lyrics_status_all("")
                self._sync_other_lyrics_views()
        else:
            if track_path == self.current_playing_path:
                self._set_lyrics_status_all("Не удалось получить перевод")
                QTimer.singleShot(3000, lambda: self._set_lyrics_status_all(""))

    def _lastfm_connect_clicked(self) -> None:
        user = self.lastfm_user_edit.text().strip() if hasattr(self, "lastfm_user_edit") else ""
        pw = self.lastfm_pass_edit.text() if hasattr(self, "lastfm_pass_edit") else ""
        api_key = self.lastfm_key_edit.text().strip() if hasattr(self, "lastfm_key_edit") else ""
        api_secret = self.lastfm_secret_edit.text().strip() if hasattr(self, "lastfm_secret_edit") else ""
        if not (user and pw and api_key and api_secret):
            self.lastfm_status_lbl.setText("Заполните логин, пароль, API Key и API Secret")
            self.lastfm_status_lbl.setStyleSheet("font-size: 11.5px; font-weight: 600; color: #F87171; border: none;")
            return
        self.lastfm_username = user
        self.lastfm_api_key = api_key
        self.lastfm_api_secret = api_secret
        self.lastfm_connect_btn.setEnabled(False)
        self.lastfm_status_lbl.setText("Подключение к Last.fm...")
        self.lastfm_status_lbl.setStyleSheet("font-size: 11.5px; font-weight: 600; color: #93C5FD; border: none;")

        def _worker() -> None:
            ok, data, err = _lastfm_post(
                {
                    "method": "auth.getMobileSession",
                    "username": user,
                    "password": pw,
                    "api_key": api_key,
                },
                api_secret,
                timeout=8,
            )
            if ok:
                sess = data.get("session", {}) if isinstance(data, dict) else {}
                sk = str(sess.get("key") or "")
                uname = str(sess.get("name") or user)
                if sk:
                    self._lastfm_signals.authDone.emit(True, uname, sk)
                else:
                    self._lastfm_signals.authDone.emit(False, "", "Сервер не вернул session key")
            else:
                self._lastfm_signals.authDone.emit(False, "", err or "Ошибка авторизации")

        threading.Thread(target=_worker, daemon=True).start()

    def _on_lastfm_auth_done(self, ok: bool, username: str, key_or_err: str) -> None:
        if hasattr(self, "lastfm_connect_btn"):
            self.lastfm_connect_btn.setEnabled(True)
        if ok:
            self.lastfm_username = username
            self.lastfm_session_key = key_or_err
            if hasattr(self, "lastfm_pass_edit"):
                self.lastfm_pass_edit.clear()
            if hasattr(self, "lastfm_status_lbl"):
                self.lastfm_status_lbl.setText(f"Подключён: {username}")
                self.lastfm_status_lbl.setStyleSheet("font-size: 11.5px; font-weight: 600; color: #4ADE80; border: none;")
            self._save_state()
        else:
            if hasattr(self, "lastfm_status_lbl"):
                self.lastfm_status_lbl.setText(f"Ошибка: {key_or_err}")
                self.lastfm_status_lbl.setStyleSheet("font-size: 11.5px; font-weight: 600; color: #F87171; border: none;")

    def _lastfm_send_now_playing(self, meta: TrackMeta) -> None:
        if not (self.lastfm_enabled and self.lastfm_session_key and self.lastfm_api_key and self.lastfm_api_secret):
            return
        if self._is_track_skipped(meta.path):
            return
        params = {
            "method": "track.updateNowPlaying",
            "api_key": self.lastfm_api_key,
            "sk": self.lastfm_session_key,
            "artist": meta.artist or "Unknown Artist",
            "track": meta.title or Path(meta.path).stem,
        }
        if meta.album:
            params["album"] = meta.album
        if meta.duration_sec and meta.duration_sec > 0:
            params["duration"] = str(int(round(meta.duration_sec)))
        secret = self.lastfm_api_secret
        threading.Thread(target=_lastfm_post, args=(params, secret, 6), daemon=True).start()

    def _lastfm_send_scrobble(self, meta: TrackMeta) -> None:
        if not (self.lastfm_enabled and self.lastfm_session_key and self.lastfm_api_key and self.lastfm_api_secret):
            return
        if self._is_track_skipped(meta.path):
            return
        params = {
            "method": "track.scrobble",
            "api_key": self.lastfm_api_key,
            "sk": self.lastfm_session_key,
            "artist": meta.artist or "Unknown Artist",
            "track": meta.title or Path(meta.path).stem,
            "timestamp": str(int(time.time())),
        }
        if meta.album:
            params["album"] = meta.album
        if meta.duration_sec and meta.duration_sec > 0:
            params["duration"] = str(int(round(meta.duration_sec)))
        secret = self.lastfm_api_secret
        threading.Thread(target=_lastfm_post, args=(params, secret, 6), daemon=True).start()

    def _hide_mini_players(self) -> None:
        if getattr(self, "pip_window", None) is not None and self.pip_window.isVisible():
            self.pip_window.hide()
        if getattr(self, "mini_player", None) is not None and self.mini_player.isVisible():
            self.mini_player.hide()

    def _sync_right_tabs(self) -> None:
        if not hasattr(self, "right_tabs"):
            return
        show_extra = bool(getattr(self, "show_right_info_tabs", False))
        for idx in (1, 2):
            if idx < self.right_tabs.count():
                self.right_tabs.setTabVisible(idx, show_extra)
        if not show_extra and self.right_tabs.currentIndex() != 0:
            self.right_tabs.setCurrentIndex(0)
        self.right_tabs.tabBar().setVisible(show_extra)

    def _restore_hidden_tabs(self) -> None:
        self.hidden_tabs = []
        self._save_state()
        self._rebuild_nav()

    def _confirm_delete_tab(self, tab_key: str) -> None:
        if tab_key in ("tracks", "settings"):
            return
        labels = self._tab_label_map()
        name = labels.get(tab_key, tab_key)
        if not dark_confirm_dialog(
            self,
            "Удалить раздел",
            f"Действительно ли вы хотите удалить раздел «{name}»?",
            "Удалить",
            "Отмена",
        ):
            return
        sec = self._find_custom_section(tab_key)
        if sec is not None:
            self.custom_sections = [s for s in self.custom_sections if s["id"] != tab_key]
            self.tab_order = [k for k in self.tab_order if k != tab_key]
        else:
            if tab_key not in self.hidden_tabs:
                self.hidden_tabs.append(tab_key)
        if self.active_tab == tab_key:
            self.active_tab = "tracks"
        self._selected_tab_key = self.active_tab
        self._save_state()
        self._rebuild_nav()
        self._switch_view(self.active_tab)

    def keyPressEvent(self, event) -> None:
        if event.key() == Qt.Key.Key_Delete:
            fw = QApplication.focusWidget()
            if not isinstance(fw, (QLineEdit, QTextEdit, QSpinBox, QTableWidget, QListWidget)):
                target = getattr(self, "_selected_tab_key", "") or self.active_tab
                if target and target not in ("tracks", "settings"):
                    self._confirm_delete_tab(target)
                    event.accept()
                    return
        super().keyPressEvent(event)

    def showEvent(self, event) -> None:
        super().showEvent(event)
        if not self.isMinimized():
            self._hide_mini_players()

    def changeEvent(self, event) -> None:
        if event.type() == QEvent.Type.WindowStateChange:
            if self.isMinimized():
                # Автопауза всех фоновых UI-таймеров при сворачивании (аудиодвижок продолжает играть!)
                if hasattr(self, "_folder_watch_timer") and self._folder_watch_timer.isActive():
                    self._folder_watch_timer.stop()
                if self.player.playbackState() != QMediaPlayer.PlaybackState.PlayingState:
                    if hasattr(self, "_session_save_timer") and self._session_save_timer.isActive():
                        self._session_save_timer.stop()
                if hasattr(self, "directcut_panel"):
                    self.directcut_panel.stop_preview()
                if self.pip_window is None:
                    self.pip_window = PiPCoverWindow(self)
                self.pip_window.sync_from_host()
                if hasattr(self.pip_window, "_timer") and not self.pip_window._timer.isActive():
                    self.pip_window._timer.start()
                geo = self.screen().availableGeometry() if self.screen() else None
                if geo and not self.pip_window.isVisible():
                    cx = geo.center().x() - self.pip_window.width() // 2
                    cy = geo.center().y() - self.pip_window.height() // 2
                    self.pip_window.move(cx, cy)

                def _show_pip_safe() -> None:
                    if self.isMinimized():
                        self.hide()
                        self.pip_window.show()
                        self.pip_window.raise_()

                QTimer.singleShot(15, _show_pip_safe)
            else:
                self._hide_mini_players()
                if self.pip_window is not None and hasattr(self.pip_window, "_timer") and self.pip_window._timer.isActive():
                    self.pip_window._timer.stop()
                if hasattr(self, "_folder_watch_timer") and not self._folder_watch_timer.isActive():
                    self._folder_watch_timer.start()
                if hasattr(self, "_session_save_timer") and not self._session_save_timer.isActive():
                    self._session_save_timer.start()
        elif event.type() == QEvent.Type.ActivationChange and self.isActiveWindow() and not self.isMinimized():
            self._hide_mini_players()
            if self.pip_window is not None and hasattr(self.pip_window, "_timer") and self.pip_window._timer.isActive():
                self.pip_window._timer.stop()
            if hasattr(self, "_folder_watch_timer") and not self._folder_watch_timer.isActive():
                self._folder_watch_timer.start()
            if hasattr(self, "_session_save_timer") and not self._session_save_timer.isActive():
                self._session_save_timer.start()
        super().changeEvent(event)

    def _toggle_mini_player(self) -> None:
        if self.mini_player is None:
            self.mini_player = MiniPlayerWindow(self)
        if self.mini_player.isVisible():
            self.mini_player.hide()
        else:
            self.mini_player.sync_from_host()
            self.mini_player.show()
            self.mini_player.raise_()

    def _on_mini_volume_changed(self, v: int) -> None:
        self.vol_slider.setValue(v)

    def _on_current_rating_changed(self, score: int) -> None:
        if not self.current_playing_path:
            return
        self._set_track_rating(self.current_playing_path, score)

    def _set_track_rating(self, path: str, score: int) -> None:
        old = self.track_ratings.get(path, 0)
        meta = self._get_track_by_path(path)
        tk = make_track_tag_key(meta.artist, meta.album, meta.title) if meta else ""
        if score <= 0:
            self.track_ratings.pop(path, None)
            if tk:
                self.track_tag_ratings.pop(tk, None)
        else:
            self.track_ratings[path] = score
            if tk:
                self.track_tag_ratings[tk] = score
            self._log_rating_change("track", path, old, score)
        # Точечное обновление ТОЛЬКО бейджа оценки в текущей строке и нижней панели (без перестройки таблицы!)
        self._update_table_row_rating(path, score)
        if path == self.current_playing_path:
            self.rating_btn.set_score(score)
        if self.pip_window and self.pip_window.isVisible() and path == self.current_playing_path:
            self.pip_window.rating_btn.set_score(score)
        if self.mini_player and self.mini_player.isVisible() and path == self.current_playing_path:
            self.mini_player.rating_btn.set_score(score)
        self._stats_dirty = True
        self._ratings_dirty = True
        if self.active_tab == "ratings":
            self._refresh_ratings_panel()
            self._ratings_dirty = False
        if self.active_tab == "stats":
            self.stats_panel.refresh()
            self._stats_dirty = False
        self._save_state()

    def _set_album_rating(self, alb_key: str, score: int) -> None:
        old = self.album_ratings.get(alb_key, 0)
        if score <= 0:
            self.album_ratings.pop(alb_key, None)
        else:
            self.album_ratings[alb_key] = score
            self._log_rating_change("album", alb_key, old, score)
        self._ratings_dirty = True
        self._listenlater_dirty = True
        self._stats_dirty = True
        if self.active_tab == "ratings":
            self._refresh_ratings_panel()
            self._ratings_dirty = False
        if self.active_tab == "listenlater":
            self._refresh_listenlater_panel()
            self._listenlater_dirty = False
        if self.active_tab == "stats":
            self.stats_panel.refresh()
            self._stats_dirty = False
        self._save_state()

    def _album_tracks_for_key(self, alb_key: str) -> List[TrackMeta]:
        res = [t for t in self.tracks if make_album_key(t.album_artist or t.artist, t.album) == alb_key]
        res.sort(key=_track_sort_key)
        return res

    def _toggle_album_listen_later(self, artist: str, album: str) -> None:
        key = make_album_key(artist, album)
        if any(e.get("key") == key for e in self.listen_later):
            self.listen_later = [e for e in self.listen_later if e.get("key") != key]
        else:
            self.listen_later.append({"key": key, "artist": artist or "Неизвестный исполнитель", "album": album or "Без альбома"})
        self._listenlater_dirty = True
        self._view_dirty = {"tracks": True, "artists": True, "albums": True}
        self._save_state()
        self._refresh_table()
        if self.active_tab == "listenlater":
            self._refresh_listenlater_panel()
            self._listenlater_dirty = False
        if self.active_tab == "album":
            self._refresh_album_panel()

    def _toggle_selected_album_listen_later(self) -> None:
        if not self.selected_album_key:
            return
        alb_tracks = self._album_tracks_for_key(self.selected_album_key)
        artist = (alb_tracks[0].album_artist or alb_tracks[0].artist) if alb_tracks else ""
        album = alb_tracks[0].album if alb_tracks else ""
        self._toggle_album_listen_later(artist, album)

    def _on_selected_album_rating_changed(self, score: int) -> None:
        if self.selected_album_key:
            self._set_album_rating(self.selected_album_key, score)

    def _play_album_key(self, alb_key: str, start_idx: int = -1) -> None:
        alb_tracks = self._album_tracks_for_key(alb_key)
        if not alb_tracks:
            return
        # СТРОГИЙ ЗАПРЕТ автодобавления в правую панель очереди!
        # Проигрываем альбом из собственного списка _active_album_queue, не трогая self.queue.
        self._active_album_queue = list(alb_tracks)
        self._active_album_key = alb_key
        if start_idx >= 0:
            # Прямой клик пользователя по треку (даже с включённым Skip) всегда играет его нормально
            idx = max(0, min(len(alb_tracks) - 1, start_idx))
        else:
            # При запуске «Слушать альбом» автоматически пропускаем треки с включённым красным Skip
            idx = next((i for i, t in enumerate(alb_tracks) if not self._is_track_skipped(t.path)), 0)
        self._play_track(alb_tracks[idx], "album")

    def _play_selected_album(self) -> None:
        if self.selected_album_key:
            self._play_album_key(self.selected_album_key)

    def _clear_layout(self, lay: QLayout) -> None:
        if lay is None:
            return
        while lay.count():
            it = lay.takeAt(0)
            if it is None:
                continue
            child_lay = it.layout()
            if child_lay is not None:
                self._clear_layout(child_lay)
                child_lay.deleteLater()
            w = it.widget()
            if w is not None:
                w.hide()
                w.deleteLater()

    def _set_ratings_filter(self, key: str) -> None:
        self.ratings_filter = key
        for k, b in self.rat_filter_btns.items():
            b.setProperty("active", k == key)
            b.style().unpolish(b)
            b.style().polish(b)
        self._refresh_ratings_panel()

    def _refresh_ratings_panel(self) -> None:
        """Matches Web RatingsView: segmented counts, 2-col album cover cards with rating-colored border, tracks rows with cover art & play btn."""
        self._clear_layout(self.ratings_layout)
        by_path_norm = {os.path.normcase(os.path.abspath(t.path)): t for t in self.tracks}

        seen_norm = set()
        rated_tracks: List[Tuple[int, TrackMeta]] = []
        for p, sc in self.track_ratings.items():
            if sc <= 0 or not p:
                continue
            np = os.path.normcase(os.path.abspath(p))
            meta = by_path_norm.get(np)
            if meta is not None and np not in seen_norm:
                seen_norm.add(np)
                rated_tracks.append((int(sc), meta))
        rsort = self.ratings_sort_combo.currentData() if hasattr(self, "ratings_sort_combo") else "desc"
        if rsort == "asc":
            rated_tracks.sort(key=lambda r: (r[0], r[1].title.lower()))
        elif rsort == "title":
            rated_tracks.sort(key=lambda r: r[1].title.lower())
        else:
            rated_tracks.sort(key=lambda r: (-r[0], r[1].title.lower()))

        rated_albums: List[Tuple[int, str, List[TrackMeta]]] = []
        for key, sc in self.album_ratings.items():
            if sc > 0:
                atr = self._album_tracks_for_key(key)
                if atr:
                    rated_albums.append((sc, key, atr))
        if rsort == "asc":
            rated_albums.sort(key=lambda r: (r[0], (r[2][0].album or "").lower()))
        elif rsort == "title":
            rated_albums.sort(key=lambda r: (r[2][0].album or "").lower())
        else:
            rated_albums.sort(key=lambda r: (-r[0], (r[2][0].album or "").lower()))

        # Update segmented filter counts
        if hasattr(self, "rat_filter_btns"):
            counts = {
                "all": f"Все ({len(rated_tracks) + len(rated_albums)})",
                "tracks": f"Треки ({len(rated_tracks)})",
                "albums": f"Альбомы ({len(rated_albums)})",
            }
            for k, lbl in counts.items():
                if k in self.rat_filter_btns:
                    self.rat_filter_btns[k].setText(lbl)

        if not rated_tracks and not rated_albums:
            empty = QLabel("Пока нет оценённых треков или альбомов. Поставьте оценку от 1 до 10 кнопкой слева от Play или в карточке альбома.")
            empty.setStyleSheet("color: #8b95a5; font-size: 13px; padding: 36px; border: 1px dashed #262e3a; border-radius: 8px;")
            empty.setAlignment(Qt.AlignmentFlag.AlignCenter)
            empty.setWordWrap(True)
            self.ratings_layout.addWidget(empty)
            self.ratings_layout.addStretch()
            return

        def rating_border_hex(sc: int) -> str:
            if sc <= 4:
                return "#ef4444"
            if sc <= 6:
                return "#eab308"
            return "#3B82F6"

        # 2-column album cards section
        if self.ratings_filter in ("all", "albums") and rated_albums:
            hdr_a = QLabel("Оценённые альбомы")
            hdr_a.setStyleSheet("font-size: 14px; font-weight: 600; color: #dce3ed; margin-top: 4px;")
            self.ratings_layout.addWidget(hdr_a)

            grid_w = QWidget()
            grid_w.setStyleSheet("background: transparent;")
            grid = QGridLayout(grid_w)
            grid.setContentsMargins(0, 0, 0, 8)
            grid.setSpacing(10)

            for idx, (sc, alb_key, atr) in enumerate(rated_albums):
                first = atr[0]
                alb_title = first.album or "Без альбома"
                alb_artist = first.album_artist or first.artist
                bcol = rating_border_hex(sc)

                card = QFrame()
                card.setStyleSheet(
                    f"QFrame {{ background: #131821; border: 1px solid {bcol}; border-radius: 8px; }}"
                    "QFrame:hover { background: #19202b; }"
                )
                card.setCursor(Qt.CursorShape.PointingHandCursor)
                cl = QHBoxLayout(card)
                cl.setContentsMargins(12, 10, 12, 10)
                cl.setSpacing(12)

                cov = QLabel()
                cov.setFixedSize(52, 52)
                cov.setStyleSheet("background: #1a202c; border: none; border-radius: 5px;")
                pm = self.cover_cache.get(first.path) or extract_cover_pixmap(first.path, 52)
                if pm and not pm.isNull():
                    cov.setPixmap(pm.scaled(52, 52, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation))
                cl.addWidget(cov)

                info = QVBoxLayout()
                info.setSpacing(2)
                t_lbl = QLabel(alb_title)
                t_lbl.setStyleSheet("font-size: 13.5px; font-weight: 600; color: #ffffff; border: none; background: transparent;")
                sub_lbl = QLabel(f"{alb_artist} · {len(atr)} трек.")
                sub_lbl.setStyleSheet("font-size: 12px; color: #8b95a5; border: none; background: transparent;")
                info.addWidget(t_lbl)
                info.addWidget(sub_lbl)
                cl.addLayout(info, 1)

                rb = RatingButton(sc, "", 44, 28)
                rb.ratingChanged.connect(lambda val, k=alb_key: self._set_album_rating(k, val))
                cl.addWidget(rb)

                card.mouseDoubleClickEvent = lambda _e, k=alb_key: QTimer.singleShot(0, lambda kk=k: (setattr(self, "selected_album_key", kk), self._switch_view("album")))
                grid.addWidget(card, idx // 2, idx % 2)

            grid.setColumnStretch(0, 1)
            grid.setColumnStretch(1, 1)
            self.ratings_layout.addWidget(grid_w)

        # Tracks list section with play circle + cover art + artist/album + rating picker
        if self.ratings_filter in ("all", "tracks") and rated_tracks:
            hdr_t = QLabel("Оценённые треки")
            hdr_t.setStyleSheet("font-size: 14px; font-weight: 600; color: #dce3ed; margin-top: 6px;")
            self.ratings_layout.addWidget(hdr_t)

            list_frame = QFrame()
            list_frame.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.07); border-radius: 14px; }")
            ll = QVBoxLayout(list_frame)
            ll.setContentsMargins(0, 0, 0, 0)
            ll.setSpacing(0)

            for i, (sc, meta) in enumerate(rated_tracks):
                row = _TrackRowFrame(meta.path)
                row.setStyleSheet(
                    "QFrame { background: transparent; border: none; border-radius: 10px; }"
                    "QFrame:hover { background: rgba(255,255,255,0.06); }"
                )
                row.clicked.connect(lambda m=meta: self._play_track(m, "library"))
                row.contextRequested.connect(lambda gpos, m=meta: self._show_track_context_menu(m, gpos))
                rl = QHBoxLayout(row)
                rl.setContentsMargins(14, 9, 14, 9)
                rl.setSpacing(12)

                play_b = QPushButton("▶")
                play_b.setFixedSize(28, 28)
                play_b.setCursor(Qt.CursorShape.PointingHandCursor)
                play_b.setStyleSheet(
                    "QPushButton { background: rgba(13,141,240,0.16); color: #2ba3ff; border: none; border-radius: 14px; font-size: 11px; }"
                    "QPushButton:hover { background: #0d8df0; color: #ffffff; }"
                )
                play_b.clicked.connect(lambda _=False, m=meta: self._play_track(m, "library"))
                rl.addWidget(play_b)

                cov = QLabel()
                cov.setFixedSize(38, 38)
                cov.setStyleSheet("background: #1a202c; border: none; border-radius: 4px;")
                pm = self.cover_cache.get(meta.path) or extract_cover_pixmap(meta.path, 38)
                if pm and not pm.isNull():
                    cov.setPixmap(pm.scaled(38, 38, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation))
                rl.addWidget(cov)

                info = QVBoxLayout()
                info.setSpacing(1)
                t_lbl = QLabel(meta.title)
                t_lbl.setStyleSheet("font-size: 13px; font-weight: 500; color: #ffffff; border: none; background: transparent;")
                sub_lbl = QLabel(f"{meta.artist} · {meta.album or 'Без альбома'}")
                sub_lbl.setStyleSheet("font-size: 11.5px; color: #8b95a5; border: none; background: transparent;")
                info.addWidget(t_lbl)
                info.addWidget(sub_lbl)
                rl.addLayout(info, 1)

                rb = RatingButton(sc, "", 44, 28)
                rb.ratingChanged.connect(lambda val, p=meta.path: self._set_track_rating(p, val))
                rl.addWidget(rb)
                ll.addWidget(row)

            self.ratings_layout.addWidget(list_frame)

        self.ratings_layout.addStretch()

    def _refresh_listenlater_panel(self) -> None:
        self._clear_layout(self.ll_layout)
        if not self.listen_later:
            empty = QLabel("Список пуст. Нажмите правой кнопкой по треку → «Альбом в \"Послушать позже\"» или добавьте на странице альбома.")
            empty.setStyleSheet("color: #6f7a8b; font-size: 13px; padding: 24px;")
            empty.setWordWrap(True)
            self.ll_layout.addWidget(empty)
            self.ll_layout.addStretch()
            return

        for entry in list(self.listen_later):
            key = entry.get("key", "")
            kind = entry.get("kind", "album")
            if kind == "track":
                t_path = entry.get("track_path", "")
                meta = next((t for t in self.tracks if t.path == t_path), None)
                card = _TrackRowFrame(meta.path if meta else "")
                card.setFixedHeight(76)
                card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px; } QFrame:hover { background: #182338; }")
                if meta:
                    card.clicked.connect(lambda m=meta: self._play_track(m, "library"))
                    card.contextRequested.connect(lambda gpos, m=meta: self._show_track_context_menu(m, gpos))
                cl = QHBoxLayout(card)
                cl.setContentsMargins(12, 10, 14, 10)
                cl.setSpacing(12)
                cov = QLabel()
                cov.setFixedSize(56, 56)
                cov.setStyleSheet("background: #182235; border-radius: 8px; border: none;")
                if meta:
                    pm = self.cover_cache.get(meta.path) or extract_cover_pixmap(meta.path, 112)
                    cov.setPixmap(pm.scaled(56, 56, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation))
                cl.addWidget(cov)
                info = QVBoxLayout()
                info.setSpacing(3)
                t_lbl = QLabel(entry.get("title") or (meta.title if meta else "Трек"))
                t_lbl.setStyleSheet("font-size: 14px; font-weight: 600; color: #F8FAFC; border: none; background: transparent;")
                sub = QLabel(f"Трек · {entry.get('artist') or (meta.artist if meta else '')}")
                sub.setStyleSheet("font-size: 12px; color: #94A3B8; border: none; background: transparent;")
                info.addWidget(t_lbl)
                info.addWidget(sub)
                cl.addLayout(info, 1)
                if meta:
                    rb = RatingButton(self.track_ratings.get(meta.path, 0), "", 48, 34)
                    rb.ratingChanged.connect(lambda val, p=meta.path: self._set_track_rating(p, val))
                    cl.addWidget(rb)
                play_b = QPushButton("▶ Слушать")
                play_b.setFixedHeight(34)
                play_b.setStyleSheet("QPushButton { background: #2563EB; color: #FFFFFF; border: none; border-radius: 6px; padding: 0 14px; font-weight: 600; font-size: 12px; } QPushButton:hover { background: #3B82F6; }")
                if meta:
                    play_b.clicked.connect(lambda _=False, m=meta: self._play_track(m, "library"))
                rm_b = QPushButton("Убрать")
                rm_b.setFixedHeight(34)
                rm_b.setStyleSheet("QPushButton { background: rgba(255,255,255,0.06); color: #E5E7EB; border: 1px solid rgba(255,255,255,0.10); border-radius: 6px; padding: 0 14px; font-size: 12px; } QPushButton:hover { background: rgba(255,255,255,0.12); }")
                rm_b.clicked.connect(lambda _=False, k=key: (setattr(self, "listen_later", [e for e in self.listen_later if e.get("key") != k]), self._save_state(), self._refresh_listenlater_panel()))
                cl.addWidget(play_b)
                cl.addWidget(rm_b)
                self.ll_layout.addWidget(card)
                continue

            atr = self._album_tracks_for_key(key)
            alb_title = entry.get("album") or (atr[0].album if atr else "Без альбома")
            alb_artist = entry.get("artist") or ((atr[0].album_artist or atr[0].artist) if atr else "")
            card = _AlbumDragCard([t.path for t in atr])
            card.setFixedHeight(76)
            card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px; } QFrame:hover { background: #182338; }")
            # В «Слушать позже» двойной клик ТОЛЬКО открывает альбом (без автозапуска треков!)
            card.doubleClicked.connect(lambda k=key: (self._remember_nav_origin(), setattr(self, "selected_album_key", k), self._switch_view("album")))
            card.contextRequested.connect(lambda gpos, k=key, gt=atr: self._show_album_context_menu(k, gt, gpos))
            cl = QHBoxLayout(card)
            cl.setContentsMargins(12, 10, 14, 10)
            cl.setSpacing(12)

            cov = QLabel()
            cov.setFixedSize(56, 56)
            cov.setStyleSheet("background: #182235; border-radius: 8px; border: none;")
            if atr:
                pm = self.cover_cache.get(atr[0].path) or extract_cover_pixmap(atr[0].path, 112)
                cov.setPixmap(pm.scaled(56, 56, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation))
            cl.addWidget(cov)

            info = QVBoxLayout()
            info.setSpacing(3)
            t_lbl = QLabel(alb_title)
            t_lbl.setStyleSheet("font-size: 14px; font-weight: 600; color: #F8FAFC; border: none; background: transparent;")
            sub = QLabel(f"Альбом · {alb_artist} · {plural_tracks(len(atr))}")
            sub.setStyleSheet("font-size: 12px; color: #94A3B8; border: none; background: transparent;")
            info.addWidget(t_lbl)
            info.addWidget(sub)
            cl.addLayout(info, 1)

            rb = RatingButton(self.album_ratings.get(key, 0), "", 48, 34)
            rb.ratingChanged.connect(lambda val, k=key: self._set_album_rating(k, val))
            cl.addWidget(rb)

            play_b = QPushButton("▶ Слушать")
            play_b.setFixedHeight(34)
            play_b.setStyleSheet("QPushButton { background: #2563EB; color: #FFFFFF; border: none; border-radius: 6px; padding: 0 14px; font-weight: 600; font-size: 12px; } QPushButton:hover { background: #3B82F6; }")
            play_b.clicked.connect(lambda _=False, k=key: self._play_album_key(k, 0))
            open_b = QPushButton("Открыть")
            open_b.setFixedHeight(34)
            open_b.setStyleSheet("QPushButton { background: rgba(255,255,255,0.06); color: #E5E7EB; border: 1px solid rgba(255,255,255,0.10); border-radius: 6px; padding: 0 14px; font-size: 12px; } QPushButton:hover { background: rgba(255,255,255,0.12); }")
            open_b.clicked.connect(lambda _=False, k=key: (setattr(self, "selected_album_key", k), self._switch_view("album")))
            rm_b = QPushButton("Убрать")
            rm_b.setFixedHeight(34)
            rm_b.setStyleSheet("QPushButton { background: rgba(255,255,255,0.06); color: #E5E7EB; border: 1px solid rgba(255,255,255,0.10); border-radius: 6px; padding: 0 14px; font-size: 12px; } QPushButton:hover { background: rgba(255,255,255,0.12); }")
            rm_b.clicked.connect(lambda _=False, a=alb_artist, al=alb_title: self._toggle_album_listen_later(a, al))
            cl.addWidget(play_b)
            cl.addWidget(open_b)
            cl.addWidget(rm_b)

            self.ll_layout.addWidget(card)
        self.ll_layout.addStretch()

    def _open_artist_page(self, artist_name: str) -> None:
        self._remember_nav_origin()
        self.selected_artist_name = artist_name
        # Автоматически выбираем альбом текущего играющего трека, если он принадлежит этому исполнителю
        self.artist_active_album_idx = 0
        cur_meta = next((t for t in self.tracks if t.path == self.current_playing_path), None)
        if cur_meta and ((cur_meta.album_artist or cur_meta.artist) == artist_name or cur_meta.artist == artist_name):
            atr = [t for t in self.tracks if (t.album_artist or t.artist) == artist_name or t.artist == artist_name]
            alb_map: Dict[str, List[TrackMeta]] = {}
            for t in atr:
                alb_map.setdefault(make_album_key(t.album_artist or t.artist, t.album), []).append(t)
            alb_keys = [kv[0] for kv in sorted(alb_map.items(), key=lambda kv: (kv[1][0].album or "").lower())]
            tk = make_album_key(cur_meta.album_artist or cur_meta.artist, cur_meta.album)
            if tk in alb_keys:
                self.artist_active_album_idx = alb_keys.index(tk)
        self._switch_view("artist")

    def _create_artist_panel(self) -> QWidget:
        w = QWidget()
        outer = QVBoxLayout(w)
        outer.setContentsMargins(0, 0, 0, 0)
        sc = QScrollArea()
        sc.setWidgetResizable(True)
        sc.setStyleSheet("QScrollArea { border: none; background: transparent; }")
        self.artist_body = QWidget()
        self.artist_body.setStyleSheet("background: transparent;")
        self.artist_body_lay = QVBoxLayout(self.artist_body)
        self.artist_body_lay.setContentsMargins(24, 18, 24, 24)
        self.artist_body_lay.setSpacing(16)
        sc.setWidget(self.artist_body)
        outer.addWidget(sc)
        return w

    def _update_artist_row_highlights(self) -> None:
        """Обновляет подсветку, Skip и эквалайзер существующих строк без пересоздания виджетов (0 миганий!)."""
        is_playing = self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
        row_refs = getattr(self, "_artist_row_refs", [])
        cur_path = self.current_playing_path or ""
        alb_key = getattr(self, "_artist_displayed_album_key", "")
        sel_map = getattr(self, "_selected_track_by_album", {})
        alb_has_playing = bool(cur_path) and any(ref["path"] == cur_path for ref in row_refs)
        if alb_key and alb_has_playing:
            sel_map[alb_key] = cur_path
        remembered = sel_map.get(alb_key, "")
        for ref in row_refs:
            try:
                p = ref["path"]
                is_playing_this = (p == cur_path)
                is_cur = is_playing_this or ((not alb_has_playing) and bool(remembered) and p == remembered)
                is_skip = self._is_track_skipped(p)
                ref["is_skip"] = is_skip
                row_w = ref["row"]
                row_w.setProperty("playing", is_cur)
                row_w.setStyleSheet(
                    f"QFrame {{ background: {'rgba(59,130,246,0.16)' if is_cur else ('rgba(220,38,38,0.08)' if is_skip else 'transparent')}; border: none; border-radius: 8px; }}"
                    "QFrame:hover { background: rgba(255,255,255,0.06); }"
                )
                row_w.style().unpolish(row_w)
                row_w.style().polish(row_w)
                num_lbl = ref["num_lbl"]
                eq_w = ref["eq_w"]
                show_eq = is_playing_this and is_playing
                eq_w.setVisible(show_eq)
                eq_w.set_active(show_eq)
                num_lbl.setVisible(not show_eq)
                num_lbl.setStyleSheet(f"color: {'#60A5FA' if is_cur else '#64748B'}; font-size: 11.5px; border: none; background: transparent;")
                ref["title_lbl"].setStyleSheet(
                    f"font-size: 13px; font-weight: 600; "
                    f"color: {'#60A5FA' if is_cur else ('#94A3B8' if is_skip else '#f8fafc')}; border: none; background: transparent; padding-left: 1px;"
                )
                ref["dur_lbl"].setStyleSheet(
                    f"color: {'#60A5FA' if is_cur else '#94A3B8'}; font-family: Consolas, monospace; font-size: 11.5px; border: none; background: transparent;"
                )
                sb = ref.get("skip_btn")
                if sb is not None:
                    if is_skip:
                        sb.setStyleSheet(
                            "QPushButton { background: #DC2626; color: #FFFFFF; border: none; outline: none; "
                            "border-radius: 6px; padding: 0 8px; font-size: 10.5px; font-weight: 700; }"
                            "QPushButton:hover { background: #EF4444; }"
                        )
                    else:
                        sb.setStyleSheet(
                            "QPushButton { background: rgba(255,255,255,0.06); color: #94A3B8; border: none; outline: none; "
                            "border-radius: 6px; padding: 0 8px; font-size: 10.5px; font-weight: 600; }"
                            "QPushButton:hover { background: rgba(220,38,38,0.28); color: #FCA5A5; }"
                        )
            except RuntimeError:
                pass

    def _sync_artist_eq_widgets(self) -> None:
        self._update_artist_row_highlights()

    def _update_artist_mid_title(self) -> None:
        lbl = getattr(self, "_artist_mid_title_lbl", None)
        if lbl is None:
            return
        raw = getattr(self, "_artist_mid_title_raw", "") or "Без альбома"
        mid_c = getattr(self, "_artist_mid_card", None)
        avail = max(180, (mid_c.width() if mid_c is not None else 520) - 48)
        lbl.setToolTip(raw)
        lbl.setText(QFontMetrics(lbl.font()).elidedText(raw, Qt.TextElideMode.ElideRight, avail))

    def _fill_artist_track_rows(self, active_tracks: List[TrackMeta]) -> None:
        container = getattr(self, "_artist_tracks_container", None)
        trl = getattr(self, "_artist_tracks_layout", None)
        if container is None or trl is None:
            return
        is_playing = self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
        pool = getattr(self, "_artist_row_pool", None)
        if not isinstance(pool, list):
            pool = []
            self._artist_row_pool = pool
        self._artist_num_widgets = []
        self._artist_row_refs = []
        _cur_alb_key = make_album_key(active_tracks[0].album_artist or active_tracks[0].artist, active_tracks[0].album) if active_tracks else ""
        self._artist_displayed_album_key = _cur_alb_key
        _alb_queue = list(active_tracks)
        mid_c = getattr(self, "_artist_mid_card", None)
        if mid_c is not None:
            mid_c.setUpdatesEnabled(False)
        container.setUpdatesEnabled(False)
        try:
            _sel_map = getattr(self, "_selected_track_by_album", None)
            if not isinstance(_sel_map, dict):
                _sel_map = {}
                self._selected_track_by_album = _sel_map
            _album_has_playing = bool(self.current_playing_path) and any(x.path == self.current_playing_path for x in active_tracks)
            if _cur_alb_key and _album_has_playing:
                _sel_map[_cur_alb_key] = self.current_playing_path
            _remembered_path = _sel_map.get(_cur_alb_key, "")

            for i, m in enumerate(active_tracks):
                is_playing_this = (m.path == self.current_playing_path)
                is_cur = is_playing_this or ((not _album_has_playing) and bool(_remembered_path) and m.path == _remembered_path)
                is_skip = self._is_track_skipped(m.path)
                _p_art, _f_art = _extract_artist_feat_parts(m.artist or "")
                _row_title = (m.title or "").strip() or Path(m.path).stem
                if _f_art and "feat." not in _row_title.lower() and "ft." not in _row_title.lower():
                    _row_title = f"{_row_title} (feat. {_f_art})"
                dur_txt = format_time_sec(m.duration_sec)
                show_eq = is_playing_this and is_playing

                if i < len(pool):
                    ref = pool[i]
                    r = ref["row"]
                    num_lbl = ref["num_lbl"]
                    eq_w = ref["eq_w"]
                    tl = ref["title_lbl"]
                    skip_btn = ref["skip_btn"]
                    dl = ref["dur_lbl"]
                    r._track_path = m.path
                    num_lbl.setText(f"{i + 1}")
                    tl.setText(_row_title)
                    tl.setToolTip(_row_title)
                    dl.setText(dur_txt)
                    ref["path"] = m.path
                    ref["meta"] = m
                    ref["album_queue"] = _alb_queue
                    ref["album_key"] = _cur_alb_key
                    ref["is_skip"] = is_skip
                    r.setVisible(True)
                else:
                    # Все дочерние виджеты создаются СТРОГО с родителем и БЕЗ ручного .show()/setVisible(True) до addWidget!
                    r = _TrackRowFrame(m.path, container)
                    r.setFrameShape(QFrame.Shape.NoFrame)
                    rl = QHBoxLayout(r)
                    rl.setContentsMargins(10, 7, 10, 7)
                    rl.setSpacing(0)

                    slot = QWidget(r)
                    slot.setFixedSize(22, 18)
                    slot.setStyleSheet("background: transparent; border: none;")
                    sl_l = QHBoxLayout(slot)
                    sl_l.setContentsMargins(0, 0, 0, 0)
                    sl_l.setAlignment(Qt.AlignmentFlag.AlignCenter)
                    num_lbl = QLabel(f"{i + 1}", slot)
                    num_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
                    eq_w = LiveEqualizerWidget("#60A5FA", slot)
                    sl_l.addWidget(num_lbl)
                    sl_l.addWidget(eq_w)

                    tl = QLabel(_row_title, r)
                    tl.setWordWrap(False)
                    tl.setMinimumWidth(140)
                    tl.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
                    tl.setToolTip(_row_title)

                    skip_btn = QPushButton("Skip", r)
                    skip_btn.setFixedHeight(22)
                    skip_btn.setCursor(Qt.CursorShape.PointingHandCursor)
                    skip_btn.setFocusPolicy(Qt.FocusPolicy.NoFocus)
                    skip_btn.setToolTip("Пропускать этот трек при автоматическом переходе (прямой клик воспроизводит его)")

                    dl = QLabel(dur_txt, r)
                    dl.setFixedWidth(40)
                    dl.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)

                    rl.addWidget(slot, 0)
                    rl.addSpacing(10)
                    rl.addWidget(tl, 1)
                    rl.addSpacing(16)
                    rl.addWidget(skip_btn, 0)
                    rl.addSpacing(10)
                    rl.addWidget(dl, 0)

                    ref = {
                        "path": m.path,
                        "meta": m,
                        "album_queue": _alb_queue,
                        "album_key": _cur_alb_key,
                        "row": r,
                        "num_lbl": num_lbl,
                        "eq_w": eq_w,
                        "title_lbl": tl,
                        "skip_btn": skip_btn,
                        "dur_lbl": dl,
                        "is_skip": is_skip,
                    }
                    skip_btn.clicked.connect(lambda _=False, _ref=ref: self._toggle_track_skip(_ref["path"]))
                    r.clicked.connect(lambda _ref=ref: (
                        getattr(self, "_selected_track_by_album", {}).update({_ref["album_key"]: _ref["path"]}) if _ref["album_key"] else None,
                        setattr(self, "_active_album_queue", list(_ref["album_queue"])),
                        self._play_track(_ref["meta"], "album"),
                    ))
                    r.contextRequested.connect(lambda gpos, _ref=ref: self._show_track_context_menu(_ref["meta"], gpos))
                    trl.addWidget(r)
                    pool.append(ref)

                r.setStyleSheet(
                    f"QFrame {{ background: {'rgba(59,130,246,0.16)' if is_cur else ('rgba(220,38,38,0.08)' if is_skip else 'transparent')}; border: none; border-radius: 8px; }}"
                    "QFrame:hover { background: rgba(255,255,255,0.06); }"
                )
                eq_w.setVisible(show_eq)
                eq_w.set_active(show_eq)
                num_lbl.setVisible(not show_eq)
                num_lbl.setStyleSheet(f"color: {'#60A5FA' if is_cur else '#64748B'}; font-size: 11.5px; border: none; background: transparent;")
                tl.setStyleSheet(
                    f"font-size: 13px; font-weight: 600; "
                    f"color: {'#60A5FA' if is_cur else ('#94A3B8' if is_skip else '#f8fafc')}; border: none; background: transparent; padding-left: 1px;"
                )
                if is_skip:
                    skip_btn.setStyleSheet(
                        "QPushButton { background: #DC2626; color: #FFFFFF; border: none; outline: none; "
                        "border-radius: 6px; padding: 0 8px; font-size: 10.5px; font-weight: 700; }"
                        "QPushButton:hover { background: #EF4444; }"
                    )
                else:
                    skip_btn.setStyleSheet(
                        "QPushButton { background: rgba(255,255,255,0.06); color: #94A3B8; border: none; outline: none; "
                        "border-radius: 6px; padding: 0 8px; font-size: 10.5px; font-weight: 600; }"
                        "QPushButton:hover { background: rgba(220,38,38,0.28); color: #FCA5A5; }"
                    )
                dl.setStyleSheet(f"color: {'#60A5FA' if is_cur else '#94A3B8'}; font-family: Consolas, monospace; font-size: 11.5px; border: none; background: transparent;")
                self._artist_num_widgets.append((m.path, num_lbl, eq_w))
                self._artist_row_refs.append(ref)

            # Лишние строки из пула просто скрываем — НИКАКОГО deleteLater/setParent(None) при смене альбома!
            for j in range(len(active_tracks), len(pool)):
                pool[j]["row"].hide()
                pool[j]["eq_w"].set_active(False)
        finally:
            container.setUpdatesEnabled(True)
            if mid_c is not None:
                mid_c.setUpdatesEnabled(True)

    def _on_artist_left_album_clicked(self, idx: int) -> None:
        self._select_artist_album(idx, animate=True)
        # Если сейчас ничего не играет и не на паузе — сразу запускаем первый не-Skip трек альбома
        st = self.player.playbackState()
        if st not in (QMediaPlayer.PlaybackState.PlayingState, QMediaPlayer.PlaybackState.PausedState) or not self.current_playing_path:
            groups = getattr(self, "_artist_album_groups", [])
            if 0 <= idx < len(groups):
                _ak, active_tracks = groups[idx]
                first_playable = next((t for t in active_tracks if not self._is_track_skipped(t.path)), None)
                if first_playable is not None:
                    if _ak and hasattr(self, "_selected_track_by_album"):
                        self._selected_track_by_album[_ak] = first_playable.path
                    self._active_artist_queue = list(active_tracks)
                    self._active_album_queue = list(active_tracks)
                    self._play_track(first_playable, "album", resume_override_sec=0)

    def _select_artist_album(self, idx: int, animate: bool = True) -> None:
        groups = getattr(self, "_artist_album_groups", [])
        if not groups:
            return
        idx = max(0, min(len(groups) - 1, int(idx)))
        self._artist_prev_album_idx = getattr(self, "artist_active_album_idx", idx)
        self.artist_active_album_idx = idx
        for i, card in enumerate(getattr(self, "_artist_album_cards", [])):
            if hasattr(card, "set_active"):
                card.set_active(i == idx)
        car = getattr(self, "_artist_carousel", None)
        if car is not None:
            if animate:
                car.animate_to(idx)
            else:
                car.update()
        _ak, active_tracks = groups[idx]
        if active_tracks:
            self._artist_mid_title_raw = _strip_disc_suffix(active_tracks[0].album or "Без альбома") or "Без альбома"
            self._update_artist_mid_title()
        # НЕ перестраиваем список треков при клике внутри уже открытого альбома!
        if _ak and _ak == getattr(self, "_artist_displayed_album_key", "") and getattr(self, "_artist_row_refs", None):
            self._update_artist_row_highlights()
            return
        self._fill_artist_track_rows(active_tracks)

    def _refresh_artist_panel(self, animate_coverflow: bool = False) -> None:
        self._clear_layout(self.artist_body_lay)
        artist = getattr(self, "selected_artist_name", "") or ""
        atr = self._strict_artist_tracks(artist)
        if not atr:
            lbl = QLabel("Исполнитель не найден")
            lbl.setStyleSheet("color: #94A3B8; font-size: 14px; padding: 24px;")
            self.artist_body_lay.addWidget(lbl)
            self.artist_body_lay.addStretch()
            return

        # Один раз группируем треки артиста по альбомам в памяти
        alb_map: Dict[str, List[TrackMeta]] = {}
        for t in atr:
            k = make_album_key(t.album_artist or t.artist, t.album)
            alb_map.setdefault(k, []).append(t)
        for _k in alb_map:
            alb_map[_k] = sorted(alb_map[_k], key=_track_sort_key)
        alb_list = sorted(alb_map.items(), key=lambda kv: _strip_disc_suffix(kv[1][0].album or "").lower())
        self._artist_album_groups = alb_list
        self._artist_albums_map = {
            (al_tr[0].album or "Без альбома"): al_tr
            for _ak, al_tr in alb_list
            if al_tr
        }
        sel_idx = max(0, min(len(alb_list) - 1, getattr(self, "artist_active_album_idx", 0)))
        self.artist_active_album_idx = sel_idx
        active_key, active_tracks = alb_list[sel_idx]

        # Загружаем реальное фото и баннер артиста (Deezer -> TheAudioDB -> Wikipedia)
        online_photo = self._artist_cached_photo(artist)
        online_banner = self._artist_cached_banner(artist)
        if online_photo is None or online_banner is None:
            self._request_artist_photo(artist)
        cover_fallback = extract_cover_pixmap(active_tracks[0].path, 360) or extract_cover_pixmap(atr[0].path, 360)
        av_src = online_photo if (online_photo and not online_photo.isNull()) else cover_fallback

        tot_sec = sum(t.duration_sec for t in atr)
        hrs, mins = int(tot_sec // 3600), int((tot_sec % 3600) // 60)
        dur_txt = f"{hrs}ч {mins}м" if hrs > 0 else f"{mins} мин"

        # Чистая шапка с баннером / доминирующим градиентом (QPainter + обновление на месте при загрузке фото)
        hero = _ArtistHeroFrame()
        hero.setObjectName("ArtistHeroFrame")
        hero.setFrameShape(QFrame.Shape.NoFrame)
        hero.setFixedHeight(196)
        self._artist_hero_frame = hero
        hero_src = online_banner if (online_banner and not online_banner.isNull()) else (online_photo if (online_photo and not online_photo.isNull()) else cover_fallback)
        c1, c2, c3 = _extract_dominant_colors(hero_src)
        hero.set_gradient_colors(c1, c2, c3)

        hero_banner_lbl = QLabel(hero)
        hero_banner_lbl.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        hero_banner_lbl.setStyleSheet("border: none; border-radius: 14px; background: transparent;")
        self._artist_hero_banner_lbl = hero_banner_lbl
        if online_banner and not online_banner.isNull():
            hero_banner_lbl.setPixmap(online_banner.scaled(max(1200, hero.width()), 196, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation))
            hero_banner_lbl.show()
        else:
            hero_banner_lbl.hide()

        hero_scrim = QLabel(hero)
        hero_scrim.setStyleSheet(
            "background: qlineargradient(x1:0, y1:0, x2:0, y2:1, "
            "stop:0 rgba(11,17,30,18), stop:0.60 rgba(11,17,30,78), stop:1 rgba(11,17,30,210)); "
            "border-radius: 14px; border: none;"
        )
        hero_scrim.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        self._artist_hero_scrim = hero_scrim
        if online_banner and not online_banner.isNull():
            hero_scrim.show()
        else:
            hero_scrim.hide()

        back_btn = QPushButton(self._get_back_button_text(), hero)
        back_btn.setFixedHeight(32)
        back_btn.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        back_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        back_btn.setStyleSheet(
            "QPushButton { background: rgba(11,17,30,175); color: #F1F5F9; border: 1px solid rgba(255,255,255,0.14); outline: none; "
            "border-radius: 8px; padding: 0 14px; font-size: 12px; font-weight: 500; }"
            "QPushButton:hover { background: rgba(37,99,235,0.75); color: #FFFFFF; }"
        )
        back_btn.adjustSize()
        back_btn.clicked.connect(self._go_back_from_detail)

        def _hero_resize(ev, _bn=hero_banner_lbl, _sc=hero_scrim, _bb=back_btn, _h=hero):
            _bn.setGeometry(0, 0, _h.width(), _h.height())
            _sc.setGeometry(0, 0, _h.width(), _h.height())
            _bb.move(max(12, _h.width() - _bb.width() - 20), 16)
            _bb.raise_()
            QFrame.resizeEvent(_h, ev)
        hero.resizeEvent = _hero_resize
        hero_banner_lbl.setGeometry(0, 0, max(1600, hero.width()), 196)
        hero_scrim.setGeometry(0, 0, max(1600, hero.width()), 196)
        back_btn.move(max(12, hero.width() - back_btn.width() - 20), 16)
        back_btn.raise_()

        hl = QHBoxLayout(hero)
        hl.setContentsMargins(24, 18, 24, 18)
        hl.setSpacing(22)
        av_sz = 132
        av = QLabel()
        av.setFixedSize(av_sz, av_sz)
        av.setStyleSheet(f"background: transparent; border-radius: {av_sz // 2}px; border: none;")
        av.setPixmap(self._make_round_avatar_pixmap(av_src, av_sz))
        self._artist_hero_av = av
        hl.addWidget(av)

        hcol = QVBoxLayout()
        hcol.setSpacing(8)
        hcol.setAlignment(Qt.AlignmentFlag.AlignVCenter)
        name_lbl = QLabel(artist.upper())
        name_lbl.setStyleSheet("font-size: 30px; font-weight: 800; color: #FFFFFF; border: none; background: transparent;")
        hcol.addWidget(name_lbl)
        hbtns = QHBoxLayout()
        hbtns.setContentsMargins(0, 0, 0, 0)
        hbtns.setSpacing(8)
        play_all = QPushButton("▶  Слушать всё")
        play_all.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        play_all.setMinimumHeight(34)
        play_all.setStyleSheet(
            "QPushButton { background: #2563EB; color: #FFFFFF; border: none; outline: none; border-radius: 8px; padding: 0 18px; font-size: 13px; font-weight: 600; }"
            "QPushButton:hover { background: #3B82F6; }"
        )
        play_all.clicked.connect(lambda _=False, _aq=list(atr): (setattr(self, "_active_artist_queue", _aq), self._play_track(_aq[0], "artist")))
        plus_all = QPushButton("+")
        plus_all.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        plus_all.setFixedSize(34, 34)
        plus_all.setToolTip("Добавить все треки исполнителя в очередь")
        plus_all.setStyleSheet(
            "QPushButton { background: rgba(255,255,255,0.08); border: none; outline: none; border-radius: 8px; color: #FFFFFF; font-size: 16px; }"
            "QPushButton:hover { background: rgba(255,255,255,0.16); }"
        )
        plus_all.clicked.connect(lambda: self._add_tracks_to_queue([t.path for t in atr], -1))
        genres_uniq = sorted({t.genre for t in atr if t.genre})[:2]
        g_tail = (" · " + " · ".join(genres_uniq)) if genres_uniq else ""
        meta_sub = QLabel(f"{plural_albums(len(alb_list))} · {plural_tracks(len(atr))}{g_tail}")
        meta_sub.setStyleSheet("color: #CBD5E1; font-size: 12.5px; border: none; background: transparent; padding-left: 6px;")
        hbtns.addWidget(play_all)
        hbtns.addWidget(plus_all)
        hbtns.addWidget(meta_sub)
        hbtns.addStretch(1)
        hcol.addLayout(hbtns)
        hl.addLayout(hcol, 1)

        self.artist_body_lay.addWidget(hero)

        # 3-Column Grid с корректными пропорциями
        cols = QHBoxLayout()
        cols.setSpacing(14)
        cols.setAlignment(Qt.AlignmentFlag.AlignTop)

        # LEFT COLUMN: выровненные карточки альбомов (без съезжания длинных названий)
        left_wrap = QWidget(self.artist_body)
        left_wrap.setMinimumWidth(0)
        left_wrap.setSizePolicy(QSizePolicy.Policy.Preferred, QSizePolicy.Policy.Maximum)
        left_col = QVBoxLayout(left_wrap)
        left_col.setContentsMargins(0, 0, 0, 0)
        left_col.setSpacing(8)
        lh = QLabel(f"АЛЬБОМЫ — {len(alb_list)}", left_wrap)
        lh.setStyleSheet("font-size: 11px; font-weight: 700; color: #94A3B8; letter-spacing: 0.5px; border: none;")
        left_col.addWidget(lh)
        self._artist_album_cards = []
        alb_font = QFont("Segoe UI", 9)
        alb_font.setBold(True)
        for i, (ak, al_tr) in enumerate(alb_list):
            is_act = (i == sel_idx)
            tpm = extract_cover_pixmap(al_tr[0].path, 128)
            ac = _BlurredAlbumCard(tpm, is_act, [t.path for t in al_tr], parent=left_wrap)
            ac.setFrameShape(QFrame.Shape.NoFrame)
            ac.setFixedHeight(64)
            ac.contextRequested.connect(lambda gpos, k=ak, gt=al_tr: self._show_album_context_menu(k, gt, gpos))
            acl = QHBoxLayout(ac)
            acl.setContentsMargins(10, 8, 12, 8)
            acl.setSpacing(10)
            acl.setAlignment(Qt.AlignmentFlag.AlignVCenter)
            tcov = QLabel(ac)
            tcov.setFixedSize(46, 46)
            tcov.setStyleSheet("background: #1C2230; border-radius: 8px; border: none;")
            if tpm and not tpm.isNull():
                tcov.setPixmap(make_square_rounded_pixmap(tpm, 46, 6.0))
            acl.addWidget(tcov, 0, Qt.AlignmentFlag.AlignVCenter)
            tinfo = QVBoxLayout()
            tinfo.setContentsMargins(0, 0, 0, 0)
            tinfo.setSpacing(2)
            tinfo.setAlignment(Qt.AlignmentFlag.AlignVCenter)
            raw_alb_name = al_tr[0].album or "Без альбома"
            an = QLabel(raw_alb_name, ac)
            an.setFont(alb_font)
            an.setToolTip(raw_alb_name)
            an.setAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
            an.setWordWrap(False)
            an.setMinimumWidth(0)
            an.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
            an.setStyleSheet("font-size: 12.5px; font-weight: 600; color: #FFFFFF; border: none; background: transparent;")
            at = QLabel(plural_tracks(len(al_tr)), ac)
            at.setAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
            at.setStyleSheet("font-size: 11px; color: #CBD5E1; border: none; background: transparent;")
            tinfo.addWidget(an)
            tinfo.addWidget(at)
            acl.addLayout(tinfo, 1)
            ac.clicked.connect(lambda ii=i: self._on_artist_left_album_clicked(ii))
            left_col.addWidget(ac)
            self._artist_album_cards.append(ac)
        left_col.addStretch(1)
        cols.addWidget(left_wrap, 26, Qt.AlignmentFlag.AlignTop)

        # CENTER COLUMN: широкая карточка (min 520px, Expanding) без сжатия названий + 1-строчный заголовок elidedText
        _is_single_album = (len(alb_list) == 1)
        mid_card = QFrame(self.artist_body)
        mid_card.setFrameShape(QFrame.Shape.NoFrame)
        mid_card.setMinimumWidth(520)
        self._artist_mid_card = mid_card
        mid_card.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Maximum)
        mid_card.setStyleSheet("QFrame { background: #131C2E; border: none; border-radius: 14px; }")
        mcl = QVBoxLayout(mid_card)
        mcl.setContentsMargins(16, 16, 16, 16)
        mcl.setSpacing(8)
        mcl.setAlignment(Qt.AlignmentFlag.AlignTop)

        prev_idx = getattr(self, "_artist_prev_album_idx", sel_idx)
        carousel = CoverCarouselWidget(mid_card)
        if _is_single_album:
            carousel.setFixedHeight(160)
        raw_covers = [extract_cover_pixmap(al_tr[0].path, 420) for _ak, al_tr in alb_list]
        carousel.set_covers(raw_covers, sel_idx, start_idx=prev_idx if animate_coverflow else None)
        carousel.indexSelected.connect(lambda new_i: self._select_artist_album(new_i, animate=True))
        mcl.addWidget(carousel)
        self._artist_carousel = carousel
        self._artist_prev_album_idx = sel_idx

        self._artist_mid_title_raw = _strip_disc_suffix(active_tracks[0].album or "Без альбома") or "Без альбома"
        alb_title_mid = QLabel(mid_card)
        alb_title_mid.setAlignment(Qt.AlignmentFlag.AlignCenter)
        alb_title_mid.setWordWrap(False)
        alb_title_mid.setMinimumWidth(0)
        alb_title_mid.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        alb_title_mid.setStyleSheet("color: #f8fafc; font-size: 14.5px; font-weight: 700; border: none; background: transparent; padding: 2px 8px;")
        mcl.addWidget(alb_title_mid)
        self._artist_mid_title_lbl = alb_title_mid
        self._update_artist_mid_title()

        def _mid_resize(ev, _mc=mid_card):
            self._update_artist_mid_title()
            QFrame.resizeEvent(_mc, ev)
        mid_card.resizeEvent = _mid_resize

        self._artist_row_pool = []
        self._artist_tracks_container = QWidget(mid_card)
        self._artist_tracks_container.setStyleSheet("background: transparent; border: none;")
        self._artist_tracks_layout = QVBoxLayout(self._artist_tracks_container)
        self._artist_tracks_layout.setContentsMargins(0, 2, 0, 0)
        self._artist_tracks_layout.setSpacing(2)
        mcl.addWidget(self._artist_tracks_container)
        self._fill_artist_track_rows(active_tracks)
        cols.addWidget(mid_card, 44, Qt.AlignmentFlag.AlignTop)

        # RIGHT COLUMN: строго треки текущего исполнителя
        right_wrap = QWidget(self.artist_body)
        right_wrap.setMinimumWidth(0)
        right_wrap.setSizePolicy(QSizePolicy.Policy.Preferred, QSizePolicy.Policy.Maximum)
        right_col = QVBoxLayout(right_wrap)
        right_col.setContentsMargins(0, 0, 0, 0)
        right_col.setSpacing(10)
        rh = QLabel("ИНФОРМАЦИЯ", right_wrap)
        rh.setStyleSheet("font-size: 11px; font-weight: 700; color: #94A3B8; letter-spacing: 0.5px; border: none;")
        right_col.addWidget(rh)

        sg = QGridLayout()
        sg.setSpacing(8)
        for idx_s, (val_s, cap_s) in enumerate([(str(len(alb_list)), "АЛЬБОМОВ"), (str(len(atr)), "ТРЕКОВ"), (dur_txt, "ДЛИТ.")]):
            tile = QFrame(right_wrap)
            tile.setFrameShape(QFrame.Shape.NoFrame)
            tile.setFixedHeight(72)
            tile.setMinimumWidth(0)
            tile.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.06); border-radius: 12px; }")
            tl_v = QVBoxLayout(tile)
            tl_v.setContentsMargins(6, 10, 6, 10)
            tl_v.setSpacing(3)
            tl_v.setAlignment(Qt.AlignmentFlag.AlignCenter)
            vl = QLabel(val_s, tile)
            vl.setWordWrap(False)
            vl.setAlignment(Qt.AlignmentFlag.AlignCenter)
            vl.setStyleSheet("font-size: 14.5px; font-weight: 700; color: #FFFFFF; border: none; background: transparent;")
            cl_t = QLabel(cap_s, tile)
            cl_t.setWordWrap(False)
            cl_t.setAlignment(Qt.AlignmentFlag.AlignCenter)
            cl_t.setStyleSheet("font-size: 9px; font-weight: 600; color: #94A3B8; letter-spacing: 0.4px; border: none; background: transparent;")
            tl_v.addWidget(vl)
            tl_v.addWidget(cl_t)
            sg.addWidget(tile, 0, idx_s)
            sg.setColumnStretch(idx_s, 1)
        right_col.addLayout(sg)
        right_col.addSpacing(10)

        th = QLabel("ТОП ТРЕКИ ИСПОЛНИТЕЛЯ", right_wrap)
        th.setStyleSheet("font-size: 11px; font-weight: 700; color: #94A3B8; letter-spacing: 0.5px; padding-top: 2px; border: none;")
        right_col.addWidget(th)
        top_card = QFrame(right_wrap)
        top_card.setFrameShape(QFrame.Shape.NoFrame)
        top_card.setMinimumWidth(0)
        top_card.setStyleSheet("QFrame { background: #131C2E; border: none; border-radius: 14px; }")
        topl = QVBoxLayout(top_card)
        topl.setContentsMargins(8, 8, 8, 8)
        topl.setSpacing(2)
        top_tr = sorted(atr, key=lambda t: (-self.track_ratings.get(t.path, 0), t.title.lower()))[:5]
        mt_font = QFont("Segoe UI", 9)
        mt_font.setBold(True)
        for i, m in enumerate(top_tr, 1):
            rr = _TrackRowFrame(m.path, top_card)
            rr.setFrameShape(QFrame.Shape.NoFrame)
            rr.setStyleSheet("QFrame { background: transparent; border: none; border-radius: 8px; } QFrame:hover { background: rgba(255,255,255,0.06); }")
            rrl = QHBoxLayout(rr)
            rrl.setContentsMargins(8, 6, 8, 6)
            rrl.setSpacing(6)
            ni = QLabel(str(i), rr)
            ni.setFixedWidth(14)
            ni.setStyleSheet("color: #64748B; font-size: 11px; border: none; background: transparent;")
            mt = QLabel(QFontMetrics(mt_font).elidedText(m.title, Qt.TextElideMode.ElideRight, 150), rr)
            mt.setFont(mt_font)
            mt.setToolTip(m.title)
            mt.setMinimumWidth(0)
            mt.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
            mt.setStyleSheet("color: #F3F4F6; border: none; background: transparent;")
            rat = self.track_ratings.get(m.path, 0)
            dt = QLabel((f"★{rat}  " if rat > 0 else "") + format_time_sec(m.duration_sec), rr)
            dt.setStyleSheet("color: #94A3B8; font-size: 10.5px; border: none; background: transparent;")
            rrl.addWidget(ni, 0)
            rrl.addWidget(mt, 1)
            rrl.addWidget(dt, 0)
            rr.clicked.connect(lambda mm=m: QTimer.singleShot(0, lambda m0=mm: self._play_track(m0, "library")))
            rr.contextRequested.connect(lambda gpos, mm=m: self._show_track_context_menu(mm, gpos))
            topl.addWidget(rr)
        right_col.addWidget(top_card)
        cols.addWidget(right_wrap, 30, Qt.AlignmentFlag.AlignTop)

        self.artist_body_lay.addLayout(cols)
        self.artist_body_lay.addStretch(1)

    def _create_discographies_panel(self) -> QWidget:
        w = QWidget()
        outer = QVBoxLayout(w)
        outer.setContentsMargins(24, 18, 24, 16)
        outer.setSpacing(14)

        hdr = QHBoxLayout()
        hdr.setSpacing(10)
        t_col = QVBoxLayout()
        t_col.setSpacing(2)
        title = QLabel("ДИСКОГРАФИИ")
        title.setStyleSheet("font-size: 20px; font-weight: 800; color: #FFFFFF; border: none;")
        sub = QLabel("Прогресс прослушивания по артистам и альбомам с привязкой к вечной статистике по тегам")
        sub.setStyleSheet("font-size: 12px; color: #94A3B8; border: none;")
        t_col.addWidget(title)
        t_col.addWidget(sub)
        hdr.addLayout(t_col, 1)

        add_btn = QPushButton("Добавить дискографию исполнителя")
        add_btn.setObjectName("BlueBtn")
        add_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        add_btn.clicked.connect(self._add_discography_folder)
        hdr.addWidget(add_btn)

        refresh_btn = QPushButton("Обновить")
        refresh_btn.setObjectName("DarkBtn")
        refresh_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        refresh_btn.clicked.connect(self._rescan_discographies_and_refresh)
        hdr.addWidget(refresh_btn)
        outer.addLayout(hdr)

        self.disco_folders_lbl = QLabel("")
        self.disco_folders_lbl.setStyleSheet("color: #64748B; font-size: 11.5px; border: none;")
        self.disco_folders_lbl.setWordWrap(True)
        outer.addWidget(self.disco_folders_lbl)

        sc = QScrollArea()
        sc.setWidgetResizable(True)
        sc.setStyleSheet("QScrollArea { border: none; background: transparent; }")
        self.disco_body = QWidget()
        self.disco_body.setStyleSheet("background: transparent;")
        self.disco_body_lay = QVBoxLayout(self.disco_body)
        self.disco_body_lay.setContentsMargins(0, 0, 8, 12)
        self.disco_body_lay.setSpacing(12)
        sc.setWidget(self.disco_body)
        outer.addWidget(sc, 1)
        return w

    def _add_discography_folder(self) -> None:
        dlg = AddDiscographyDialog(self)
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return
        picked = dlg.get_all_folders()
        cat_lists = [
            ("albums", self.discography_folders),
            ("singles", self.discography_singles_folders),
            ("ep", self.discography_ep_folders),
            ("live", self.discography_live_folders),
            ("instrumental", self.discography_instrumental_folders),
        ]
        added_any = False
        for c_key, target_list in cat_lists:
            folder = picked.get(c_key, "")
            if not folder:
                continue
            norm = os.path.normpath(folder)
            if not any(os.path.normcase(os.path.abspath(f)) == os.path.normcase(os.path.abspath(norm)) for f in target_list):
                target_list.append(norm)
            self._scan_folder_into_library(norm)
            added_any = True
        if not added_any:
            return
        self._rebuild_library_indexes()
        self._library_dirty = True
        self._table_dirty = True
        self._view_dirty = {"tracks": True, "artists": True, "albums": True}
        self._disco_dirty = True
        self._stats_dirty = True
        self._save_state()
        self._refresh_discographies_panel()

    def _remove_discography_folder(self, folder: str) -> None:
        target = os.path.normcase(os.path.abspath(folder))
        self.discography_folders = [f for f in self.discography_folders if os.path.normcase(os.path.abspath(f)) != target]
        self.discography_singles_folders = [f for f in self.discography_singles_folders if os.path.normcase(os.path.abspath(f)) != target]
        self.discography_ep_folders = [f for f in self.discography_ep_folders if os.path.normcase(os.path.abspath(f)) != target]
        self.discography_live_folders = [f for f in self.discography_live_folders if os.path.normcase(os.path.abspath(f)) != target]
        self.discography_instrumental_folders = [f for f in self.discography_instrumental_folders if os.path.normcase(os.path.abspath(f)) != target]
        self.discography_extras_folders = [f for f in self.discography_extras_folders if os.path.normcase(os.path.abspath(f)) != target]
        self._disco_dirty = True
        self._stats_dirty = True
        self._save_state()
        self._refresh_discographies_panel()

    def _rescan_discographies_and_refresh(self) -> None:
        """Пересканирует все папки дискографий, докидывая новые альбомы/треки без сброса статистики."""
        added_total = 0
        all_dirs = (
            list(getattr(self, "discography_folders", []))
            + list(getattr(self, "discography_singles_folders", []))
            + list(getattr(self, "discography_ep_folders", []))
            + list(getattr(self, "discography_live_folders", []))
            + list(getattr(self, "discography_instrumental_folders", []))
            + list(getattr(self, "discography_extras_folders", []))
        )
        for fld in all_dirs:
            if fld and os.path.isdir(fld):
                added_total += self._scan_folder_into_library(fld)
        if added_total > 0:
            self._rebuild_library_indexes()
            self._library_dirty = True
            self._table_dirty = True
            self._view_dirty = {"tracks": True, "artists": True, "albums": True}
            self._save_state()
            if self.active_tab == "tracks":
                self._refresh_table()
        self._disco_dirty = True
        self._refresh_discographies_panel()

    def _compute_discography_progress(self) -> List[dict]:
        if not getattr(self, "_disco_dirty", True) and getattr(self, "_disco_progress_cache", None) is not None:
            return self._disco_progress_cache  # type: ignore[return-value]
        folders = list(getattr(self, "discography_folders", []))
        singles_folders = list(getattr(self, "discography_singles_folders", []))
        ep_folders = list(getattr(self, "discography_ep_folders", []))
        live_folders = list(getattr(self, "discography_live_folders", []))
        instrumental_folders = list(getattr(self, "discography_instrumental_folders", []))
        extras_folders = list(getattr(self, "discography_extras_folders", []))
        all_folders = folders + singles_folders + ep_folders + live_folders + instrumental_folders + extras_folders
        if not all_folders:
            self._disco_progress_cache = []
            return []
        self._ensure_heard_cache_loaded()
        heard_keys = self._heard_keys_cache
        heard_paths = self._heard_paths_cache
        disco_tracks = [
            t for t in self.tracks
            if any(is_path_in_folder(t.path, fld) for fld in all_folders)
        ]
        # Умное объединение по главному исполнителю без дублей и с сохранением всей истории прослушиваний
        by_artist_key: Dict[str, Dict[str, List[TrackMeta]]] = {}
        artist_display: Dict[str, str] = {}
        seen_paths: set = set()
        for t in disco_tracks:
            np = os.path.normcase(os.path.abspath(t.path))
            if np in seen_paths:
                continue
            seen_paths.add(np)
            raw_aname = (t.album_artist or t.artist or "Неизвестный исполнитель").strip()
            aname = _split_primary_artist(raw_aname) or "Неизвестный исполнитель"
            akey = aname.lower()
            if akey not in artist_display:
                artist_display[akey] = aname
            alb = _strip_disc_suffix(t.album or "Без альбома") or "Без альбома"
            by_artist_key.setdefault(akey, {}).setdefault(alb, []).append(t)
        by_artist: Dict[str, Dict[str, List[TrackMeta]]] = {
            artist_display[ak]: albs for ak, albs in by_artist_key.items()
        }

        results: List[dict] = []
        for aname, alb_map in sorted(by_artist.items(), key=lambda kv: kv[0].lower()):
            albums_out = []
            tot_tr = 0
            tot_heard = 0
            main_tr = 0
            main_heard = 0
            extra_tr = 0
            extra_heard = 0
            next_unheard: Optional[TrackMeta] = None
            for alb_name, trs in sorted(alb_map.items(), key=lambda kv: kv[0].lower()):
                trs = sorted(trs, key=_track_sort_key)
                active_trs = [t for t in trs if not self._is_track_skipped(t.path)]
                first_dir = os.path.dirname(trs[0].path) if trs else ""
                folder_cat = ""
                if trs:
                    if live_folders and all(any(is_path_in_folder(t.path, f) for f in live_folders) for t in trs):
                        folder_cat = "live"
                    elif instrumental_folders and all(any(is_path_in_folder(t.path, f) for f in instrumental_folders) for t in trs):
                        folder_cat = "instrumental"
                    elif extras_folders and all(any(is_path_in_folder(t.path, f) for f in extras_folders) for t in trs):
                        folder_cat = "extras"
                    elif singles_folders and all(any(is_path_in_folder(t.path, f) for f in singles_folders) for t in trs):
                        folder_cat = "singles"
                    elif ep_folders and all(any(is_path_in_folder(t.path, f) for f in ep_folders) for t in trs):
                        folder_cat = "ep"
                    elif folders and all(any(is_path_in_folder(t.path, f) for f in folders) for t in trs):
                        folder_cat = "albums"
                rel_type, rel_group = _classify_release_type(
                    alb_name, first_dir, len(trs), in_extras_folder=(folder_cat == "extras"), folder_category=folder_cat
                )
                a_heard = 0
                for t in active_trs:
                    tk = make_track_tag_key(t.artist, t.album, t.title)
                    is_h = (tk in heard_keys) or (os.path.normcase(os.path.abspath(t.path)) in heard_paths)
                    if is_h:
                        a_heard += 1
                    elif next_unheard is None:
                        next_unheard = t
                tot_tr += len(active_trs)
                tot_heard += a_heard
                if rel_group in ("live", "instrumental", "extras"):
                    extra_tr += len(active_trs)
                    extra_heard += a_heard
                else:
                    main_tr += len(active_trs)
                    main_heard += a_heard
                albums_out.append({
                    "album": alb_name,
                    "tracks": trs,
                    "heard": a_heard,
                    "total": len(active_trs),
                    "pct": (100.0 * a_heard / len(active_trs)) if active_trs else (100.0 if trs else 0.0),
                    "rel_type": rel_type,
                    "rel_group": rel_group,
                })
            results.append({
                "artist": aname,
                "albums": albums_out,
                "heard": tot_heard,
                "total": tot_tr,
                "pct": (100.0 * tot_heard / tot_tr) if tot_tr else 0.0,
                "main_heard": main_heard,
                "main_total": main_tr,
                "main_pct": (100.0 * main_heard / main_tr) if main_tr else 0.0,
                "extra_heard": extra_heard,
                "extra_total": extra_tr,
                "extra_pct": (100.0 * extra_heard / extra_tr) if extra_tr else 0.0,
                "next_unheard": next_unheard,
            })
        self._disco_progress_cache = results
        return results

    def _load_listening_progress(self) -> None:
        if not PROGRESS_FILE.exists():
            return
        try:
            raw = json.loads(PROGRESS_FILE.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                with self._progress_lock:
                    self._listening_progress = {
                        str(k): v for k, v in raw.items() if isinstance(v, dict)
                    }
        except Exception:
            pass

    def _save_listening_progress_atomic(self) -> None:
        try:
            with self._progress_lock:
                data_json = json.dumps(self._listening_progress, ensure_ascii=False, indent=2)
            PROGRESS_FILE.parent.mkdir(parents=True, exist_ok=True)
            tmp_path = PROGRESS_FILE.with_suffix(".json.tmp")
            tmp_path.write_text(data_json, encoding="utf-8")
            os.replace(str(tmp_path), str(PROGRESS_FILE))
        except Exception:
            pass

    def _get_unfinished_progress(self, meta: TrackMeta) -> Optional[dict]:
        tk = make_track_tag_key(meta.artist, meta.album, meta.title)
        entry = self._listening_progress.get(tk)
        if not isinstance(entry, dict) or entry.get("completed"):
            return None
        sec = float(entry.get("sec", 0.0) or 0.0)
        dur = float(entry.get("duration", 0.0) or meta.duration_sec or 0.0)
        if sec >= 3.0 and (dur <= 0.0 or sec < dur - 3.0):
            return entry
        return None

    def _record_track_progress(
        self,
        meta: TrackMeta,
        pos_sec: float,
        dur_sec: float,
        completed: bool = False,
        force_save: bool = False,
    ) -> None:
        if not getattr(self, "stats_collection_enabled", True):
            return
        tk = make_track_tag_key(meta.artist, meta.album, meta.title)
        if not tk or tk == "||":
            return
        if self._is_track_skipped(meta.path):
            return
        dur = max(float(dur_sec or 0.0), float(meta.duration_sec or 0.0))
        if completed:
            with self._progress_lock:
                self._listening_progress[tk] = {
                    "sec": 0.0,
                    "duration": round(dur, 1),
                    "pct": 100,
                    "completed": True,
                    "updated_at": int(time.time()),
                }
            threading.Thread(target=self._save_listening_progress_atomic, daemon=True).start()
            self._disco_dirty = True
            if self.active_tab == "discographies":
                QTimer.singleShot(0, self._refresh_discographies_panel)
            return
        if pos_sec < 3.0:
            return
        now_m = time.monotonic()
        if not force_save and (now_m - getattr(self, "_last_progress_save_mono", 0.0)) < 3.0:
            return
        self._last_progress_save_mono = now_m
        pct = int(min(99, max(1, round((pos_sec / dur) * 100.0)))) if dur > 0.0 else 0
        with self._progress_lock:
            self._listening_progress[tk] = {
                "sec": round(pos_sec, 1),
                "duration": round(dur, 1),
                "pct": pct,
                "completed": False,
                "updated_at": int(time.time()),
            }
        if force_save:
            self._save_listening_progress_atomic()
        else:
            threading.Thread(target=self._save_listening_progress_atomic, daemon=True).start()

    def _toggle_disco_album_expand(self, album_key: str) -> None:
        s = getattr(self, "_expanded_disco_albums", set())
        if album_key in s:
            s.discard(album_key)
        else:
            s.add(album_key)
        self._expanded_disco_albums = s
        self._refresh_discographies_panel()

    def _play_next_unheard_in_discography(self, track: Optional[TrackMeta]) -> None:
        if track is None:
            return
        unfin = self._get_unfinished_progress(track)
        sec = int(unfin.get("sec", 0)) if unfin else 0
        self._play_track(track, "library", resume_override_sec=sec)

    def _refresh_discographies_panel(self) -> None:
        if not hasattr(self, "disco_body_lay"):
            return
        self._clear_layout(self.disco_body_lay)
        tracked_parts = []
        if self.discography_folders:
            tracked_parts.append("Альбомы: " + " · ".join(self.discography_folders))
        if getattr(self, "discography_singles_folders", []):
            tracked_parts.append("Синглы: " + " · ".join(self.discography_singles_folders))
        if getattr(self, "discography_ep_folders", []):
            tracked_parts.append("EP: " + " · ".join(self.discography_ep_folders))
        if getattr(self, "discography_live_folders", []):
            tracked_parts.append("Лайвы: " + " · ".join(self.discography_live_folders))
        if getattr(self, "discography_instrumental_folders", []):
            tracked_parts.append("Инструменталы: " + " · ".join(self.discography_instrumental_folders))
        if tracked_parts:
            self.disco_folders_lbl.setText("  |  ".join(tracked_parts))
        else:
            self.disco_folders_lbl.setText("Добавьте папку с полными дискографиями артистов, чтобы видеть % прослушивания.")
        prog = self._compute_discography_progress()
        if not prog:
            empty = QLabel("Пока нет треков из папок дискографий.\nНажмите «Добавить дискографию исполнителя», чтобы начать отслеживание.")
            empty.setAlignment(Qt.AlignmentFlag.AlignCenter)
            empty.setStyleSheet("color: #64748B; font-size: 13.5px; padding: 48px; border: none;")
            self.disco_body_lay.addWidget(empty)
            self.disco_body_lay.addStretch(1)
            return
        self._ensure_heard_cache_loaded()
        heard_paths = self._heard_paths_cache
        heard_keys = self._heard_keys_cache

        for entry in prog:
            card = QFrame()
            card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.06); border-radius: 14px; }")
            cl = QVBoxLayout(card)
            cl.setContentsMargins(16, 14, 16, 14)
            cl.setSpacing(10)

            top = QHBoxLayout()
            top.setSpacing(12)
            av = QLabel()
            av.setFixedSize(44, 44)
            av.setStyleSheet("background: #162235; border-radius: 22px; border: none;")
            online_pm = self._artist_cached_photo(entry["artist"])
            fb_track = entry["albums"][0]["tracks"][0] if (entry["albums"] and entry["albums"][0]["tracks"]) else None
            av_src = online_pm if (online_pm and not online_pm.isNull()) else (extract_cover_pixmap(fb_track.path, 96) if fb_track else None)
            if av_src and not av_src.isNull():
                av.setPixmap(make_square_rounded_pixmap(av_src, 44, 22.0))
            top.addWidget(av, 0)

            name_b = QPushButton(entry["artist"])
            name_b.setCursor(Qt.CursorShape.PointingHandCursor)
            name_b.setStyleSheet("QPushButton { background: transparent; color: #FFFFFF; font-size: 16px; font-weight: 700; border: none; text-align: left; padding: 0; } QPushButton:hover { color: #60A5FA; }")
            name_b.clicked.connect(lambda _=False, a=entry["artist"]: self._open_artist_page(a))
            top.addWidget(name_b, 0)
            is_art_done = entry["pct"] >= 99.9
            breakdown = f"Общий: {int(round(entry['pct']))}% · {entry['heard']}/{entry['total']}"
            if entry.get("main_total", 0) > 0:
                breakdown += f"  |  Основные: {int(round(entry['main_pct']))}% ({entry['main_heard']}/{entry['main_total']})"
            if entry.get("extra_total", 0) > 0:
                breakdown += f"  |  Лайвы/инструм.: {int(round(entry['extra_pct']))}% ({entry['extra_heard']}/{entry['extra_total']})"
            pct_lbl = QLabel(breakdown)
            pct_lbl.setStyleSheet(f"color: {'#4ADE80' if is_art_done else '#93C5FD'}; font-family: Consolas, monospace; font-size: 11.5px; font-weight: 600; border: none;")
            top.addWidget(pct_lbl, 0)
            top.addStretch(1)
            nxt = entry["next_unheard"]
            cont_lbl = "Прослушано 100%" if nxt is None else "▶ Продолжить с непрослушанного"
            cont_btn = QPushButton(cont_lbl)
            cont_btn.setEnabled(nxt is not None)
            cont_btn.setCursor(Qt.CursorShape.PointingHandCursor if nxt else Qt.CursorShape.ArrowCursor)
            cont_btn.setObjectName("BlueBtn" if nxt else "DarkBtn")
            if nxt is not None:
                unfin_n = self._get_unfinished_progress(nxt)
                if unfin_n:
                    cont_btn.setToolTip(f"▶ Продолжить с {format_time_sec(unfin_n.get('sec', 0))} · добить до 100%")
                cont_btn.clicked.connect(lambda _=False, t=nxt: self._play_next_unheard_in_discography(t))
            top.addWidget(cont_btn, 0)
            cl.addLayout(top)

            abar = QProgressBar()
            abar.setRange(0, 100)
            abar.setValue(int(round(entry["pct"])))
            abar.setTextVisible(False)
            abar.setFixedHeight(8)
            a_grad = (
                "qlineargradient(x1:0, y1:0, x2:1, y2:0, stop:0 #16A34A, stop:1 #4ADE80)"
                if is_art_done
                else "qlineargradient(x1:0, y1:0, x2:1, y2:0, stop:0 #2563EB, stop:1 #60A5FA)"
            )
            abar.setStyleSheet(
                "QProgressBar { background: rgba(255,255,255,0.08); border: none; border-radius: 4px; }"
                f"QProgressBar::chunk {{ background: {a_grad}; border-radius: 4px; }}"
            )
            cl.addWidget(abar)

            _group_order = [
                ("albums", "Студийные альбомы"),
                ("singles", "Синглы"),
                ("ep", "EP"),
                ("live", "Лайвы"),
                ("instrumental", "Инструменталы"),
            ]
            _grouped: Dict[str, List[dict]] = {k: [] for k, _lbl in _group_order}
            for alb in entry["albums"]:
                gk = alb.get("rel_group", "albums")
                if gk == "main":
                    gk = "albums"
                elif gk in ("extra", "extras"):
                    gk = "live" if alb.get("rel_type") == "LIVE" else "instrumental"
                if gk not in _grouped:
                    gk = "albums"
                _grouped[gk].append(alb)

            for g_key, g_title in _group_order:
                g_items = _grouped.get(g_key, [])
                if not g_items:
                    continue
                g_hdr = QLabel(g_title)
                g_hdr.setStyleSheet(
                    "color: #94A3B8; font-size: 11px; font-weight: 700; letter-spacing: 0.5px; "
                    "border: none; background: transparent; padding: 6px 6px 2px 6px;"
                )
                cl.addWidget(g_hdr)
                for alb in g_items:
                    alb_key = f"{entry['artist']}|{alb['album']}"
                    is_exp = alb_key in getattr(self, "_expanded_disco_albums", set())
                    first_t = alb["tracks"][0] if alb["tracks"] else None
                    yr_txt = (first_t.year or "")[:4] if first_t else ""
                    alb_btn = QFrame()
                    alb_btn.setCursor(Qt.CursorShape.PointingHandCursor)
                    alb_btn.setStyleSheet(
                        "QFrame { background: rgba(255,255,255,0.02); border: none; border-radius: 8px; }"
                        "QFrame:hover { background: rgba(37,99,235,0.12); }"
                    )
                    arow = QHBoxLayout(alb_btn)
                    arow.setContentsMargins(6, 5, 8, 5)
                    arow.setSpacing(10)
                    chev = QLabel("▾" if is_exp else "▸")
                    chev.setFixedWidth(12)
                    chev.setStyleSheet("color: #94A3B8; font-size: 11px; border: none; background: transparent;")
                    arow.addWidget(chev, 0)
                    mini_cov = QLabel()
                    mini_cov.setFixedSize(36, 36)
                    mini_cov.setStyleSheet("background: #162235; border-radius: 6px; border: none;")
                    if first_t:
                        mc_pm = extract_cover_pixmap(first_t.path, 72)
                        if mc_pm and not mc_pm.isNull():
                            mini_cov.setPixmap(make_square_rounded_pixmap(mc_pm, 36, 6.0))
                    arow.addWidget(mini_cov, 0)
                    anl = QLabel(alb["album"])
                    anl.setMinimumWidth(0)
                    anl.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
                    anl.setStyleSheet("color: #E2E8F0; font-size: 12.5px; font-weight: 600; border: none; background: transparent;")
                    arow.addWidget(anl, 1)
                    r_type = alb.get("rel_type", "АЛЬБОМ")
                    r_fg, r_bg = _release_badge_style(r_type)
                    type_badge = QLabel(r_type)
                    type_badge.setAlignment(Qt.AlignmentFlag.AlignCenter)
                    type_badge.setStyleSheet(
                        f"QLabel {{ background: {r_bg}; color: {r_fg}; border: none; border-radius: 5px; "
                        "padding: 2px 7px; font-size: 10px; font-weight: 700; }}"
                    )
                    arow.addWidget(type_badge, 0)
                    if yr_txt:
                        yrl = QLabel(yr_txt)
                        yrl.setStyleSheet("color: #64748B; font-family: Consolas, monospace; font-size: 11px; border: none; background: transparent;")
                        arow.addWidget(yrl, 0)
                    apb = QProgressBar()
                    apb.setRange(0, 100)
                    apb.setValue(int(round(alb["pct"])))
                    apb.setTextVisible(False)
                    apb.setFixedHeight(6)
                    apb.setFixedWidth(160)
                    alb_grad = (
                        "qlineargradient(x1:0, y1:0, x2:1, y2:0, stop:0 #16A34A, stop:1 #4ADE80)"
                        if alb["pct"] >= 99.9
                        else "qlineargradient(x1:0, y1:0, x2:1, y2:0, stop:0 #2563EB, stop:1 #38BDF8)"
                    )
                    apb.setStyleSheet(
                        "QProgressBar { background: rgba(255,255,255,0.06); border: none; border-radius: 3px; }"
                        f"QProgressBar::chunk {{ background: {alb_grad}; border-radius: 3px; }}"
                    )
                    apl = QLabel(f"{int(round(alb['pct']))}% ({alb['heard']}/{alb['total']})")
                    apl.setFixedWidth(92)
                    apl.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
                    apl.setStyleSheet(f"color: {'#4ADE80' if alb['pct'] >= 99.9 else '#94A3B8'}; font-family: Consolas, monospace; font-size: 11px; border: none; background: transparent;")
                    arow.addWidget(apb, 0)
                    arow.addWidget(apl, 0)
                    alb_btn.mousePressEvent = lambda ev, _k=alb_key: self._toggle_disco_album_expand(_k) if ev.button() == Qt.MouseButton.LeftButton else None
                    cl.addWidget(alb_btn)

                    if is_exp:
                        for tr in alb["tracks"]:
                            tk_t = make_track_tag_key(tr.artist, tr.album, tr.title)
                            is_done_t = (tk_t in heard_keys) or (os.path.normcase(os.path.abspath(tr.path)) in heard_paths)
                            unfin_t = None if is_done_t else self._get_unfinished_progress(tr)
                            t_row = QFrame()
                            t_row.setFixedHeight(39)
                            t_row.setCursor(Qt.CursorShape.PointingHandCursor)
                            t_row.setStyleSheet(
                                "QFrame { background: rgba(11,17,30,0.42); border: none; border-radius: 7px; }"
                                "QFrame:hover { background: rgba(37,99,235,0.16); }"
                            )
                            tl_h = QHBoxLayout(t_row)
                            tl_h.setContentsMargins(34, 0, 12, 0)
                            tl_h.setSpacing(10)
                            _dp_art, _df_art = _extract_artist_feat_parts(tr.artist or "")
                            _d_title = (tr.title or "").strip() or Path(tr.path).stem
                            if _df_art and "feat." not in _d_title.lower() and "ft." not in _d_title.lower():
                                _d_title = f"{_d_title} (feat. {_df_art})"
                            tn = QLabel(_d_title)
                            tn.setMinimumWidth(0)
                            tn.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
                            tn.setStyleSheet("color: #E2E8F0; font-size: 12.5px; font-weight: 500; border: none; background: transparent;")
                            tl_h.addWidget(tn, 1)
                            if self._is_track_skipped(tr.path):
                                st_lbl = QLabel("Skip")
                                st_lbl.setStyleSheet("color: #F87171; font-family: Consolas, monospace; font-size: 11.5px; font-weight: 600; border: none; background: transparent;")
                                t_row.setToolTip("Трек помечен Skip — не учитывается в статистике и 100%")
                                tl_h.addWidget(st_lbl, 0)
                            elif is_done_t:
                                st_lbl = QLabel("100%")
                                st_lbl.setStyleSheet("color: #4ADE80; font-family: Consolas, monospace; font-size: 11.5px; font-weight: 600; border: none; background: transparent;")
                                t_row.setToolTip("Трек прослушан на 100%")
                                tl_h.addWidget(st_lbl, 0)
                            elif unfin_t:
                                sec_u = float(unfin_t.get("sec", 0.0) or 0.0)
                                pill = QLabel(f"Продолжить с {format_time_sec(sec_u)} · добить до 100%")
                                pill.setStyleSheet(
                                    "QLabel { background: rgba(37,99,235,0.22); color: #93C5FD; "
                                    "border: 1px solid rgba(96,165,250,0.35); border-radius: 10px; "
                                    "padding: 2px 9px; font-size: 11px; font-weight: 600; }"
                                )
                                t_row.setToolTip(f"Продолжить с {format_time_sec(sec_u)} · добить до 100%")
                                tl_h.addWidget(pill, 0)
                            else:
                                dur_lbl = QLabel(format_time_sec(tr.duration_sec))
                                dur_lbl.setStyleSheet("color: #64748B; font-family: Consolas, monospace; font-size: 11.5px; border: none; background: transparent;")
                                tl_h.addWidget(dur_lbl, 0)
                            t_sec_jump = int(unfin_t.get("sec", 0)) if unfin_t else 0
                            t_row.mousePressEvent = lambda ev, _tr=tr, _s=t_sec_jump: self._play_track(_tr, "library", resume_override_sec=_s) if ev.button() == Qt.MouseButton.LeftButton else None
                            cl.addWidget(t_row)

            self.disco_body_lay.addWidget(card)
        self.disco_body_lay.addStretch(1)

    def _refresh_album_panel(self) -> None:
        if hasattr(self, "alb_back_btn"):
            self.alb_back_btn.setText(self._get_back_button_text())
        self._clear_layout(self.alb_tracks_layout)
        key = self.selected_album_key or ""
        atr = self._album_tracks_for_key(key)
        if not atr:
            self.alb_title_lbl.setText("Альбом не найден")
            self.alb_artist_lbl.setText("")
            self.alb_count_lbl.setText("0 треков")
            self.alb_tracks_layout.addStretch()
            return
        first = atr[0]
        alb_title = first.album or "Без альбома"
        alb_artist = first.album_artist or first.artist
        self.alb_title_lbl.setText(alb_title)
        self.alb_artist_lbl.setText(alb_artist)
        self.alb_count_lbl.setText(f"{len(atr)} треков в альбоме")
        pm = extract_cover_pixmap(first.path, 344) or self.cover_cache.get(first.path)
        if pm and not pm.isNull():
            self.alb_cover.setPixmap(pm.scaled(172, 172, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation))
        self.alb_rating_btn.set_score(self.album_ratings.get(key, 0))
        in_ll = any(e.get("key") == key for e in self.listen_later)
        self.alb_ll_btn.setText("В «Слушать позже»" if in_ll else "В «Слушать позже»")

        alb_parent = self.alb_tracks_layout.parentWidget() or self
        list_card = QFrame(alb_parent)
        list_card.setStyleSheet("QFrame { background: #131C2E; border: 1px solid rgba(255,255,255,0.07); border-radius: 14px; }")
        lcl = QVBoxLayout(list_card)
        lcl.setContentsMargins(8, 8, 8, 8)
        lcl.setSpacing(2)
        for i, m in enumerate(atr):
            is_cur = (m.path == self.current_playing_path)
            is_skip = self._is_track_skipped(m.path)
            row = _TrackRowFrame(m.path, list_card)
            row.setStyleSheet(
                f"QFrame {{ background: {'rgba(59,130,246,0.16)' if is_cur else ('rgba(220,38,38,0.08)' if is_skip else 'transparent')}; border: none; border-radius: 10px; }}"
                "QFrame:hover { background: rgba(255,255,255,0.06); }"
            )
            rl = QHBoxLayout(row)
            rl.setContentsMargins(12, 8, 12, 8)
            rl.setSpacing(10)
            num = QLabel("▮▮▮" if is_cur else str(i + 1), row)
            num.setFixedWidth(24)
            num.setStyleSheet(f"color: {'#3B82F6' if is_cur else '#64748B'}; font-family: Consolas, monospace; font-size: {'9px' if is_cur else '12px'}; border: none; background: transparent;")
            rl.addWidget(num)
            tl = QLabel(f"<b>{m.title}</b>  <span style='color:#94A3B8;'>{m.artist}</span>", row)
            tl.setStyleSheet(
                f"font-size: 13px; color: {'#60A5FA' if is_cur else ('#94A3B8' if is_skip else '#F1F5F9')}; border: none; background: transparent;"
            )
            rl.addWidget(tl, 1)
            skip_btn = QPushButton("Skip", row)
            skip_btn.setFixedHeight(24)
            skip_btn.setCursor(Qt.CursorShape.PointingHandCursor)
            skip_btn.setFocusPolicy(Qt.FocusPolicy.NoFocus)
            skip_btn.setToolTip("Пропускать этот трек при проигрывании альбома")
            if is_skip:
                skip_btn.setStyleSheet(
                    "QPushButton { background: #DC2626; color: #FFFFFF; border: none; outline: none; "
                    "border-radius: 6px; padding: 0 9px; font-size: 11px; font-weight: 700; }"
                    "QPushButton:hover { background: #EF4444; }"
                )
            else:
                skip_btn.setStyleSheet(
                    "QPushButton { background: rgba(255,255,255,0.06); color: #94A3B8; border: none; outline: none; "
                    "border-radius: 6px; padding: 0 9px; font-size: 11px; font-weight: 600; }"
                    "QPushButton:hover { background: rgba(220,38,38,0.28); color: #FCA5A5; }"
                )
            skip_btn.clicked.connect(lambda _=False, p=m.path: self._toggle_track_skip(p))
            rl.addWidget(skip_btn)
            dl = QLabel(format_time_sec(m.duration_sec), row)
            dl.setFixedWidth(42)
            dl.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
            dl.setStyleSheet("color: #94A3B8; font-family: Consolas, monospace; font-size: 12px; border: none; background: transparent;")
            rl.addWidget(dl)
            rb = RatingButton(self.track_ratings.get(m.path, 0), "", 46, 26, parent=row)
            rb.ratingChanged.connect(lambda val, p=m.path: self._set_track_rating(p, val))
            rl.addWidget(rb)
            row.clicked.connect(lambda _m=m, _aq=list(atr): (setattr(self, "_active_album_queue", _aq), self._play_track(_m, "album", resume_override_sec=0)))
            row.contextRequested.connect(lambda gpos, mm=m: self._show_track_context_menu(mm, gpos))
            lcl.addWidget(row)
        self.alb_tracks_layout.addWidget(list_card)
        self.alb_tracks_layout.addStretch()

    def _update_repeat_buttons(self) -> None:
        in_queue = self.play_source == "queue"
        is_on = (self.repeat_target != 0) and not in_queue
        self.repeat_off_btn.set_active(not is_on and not in_queue)
        self.repeat_off_btn.set_dimmed(is_on or in_queue)
        self.repeat_btn.set_active(is_on)
        self.repeat_btn.set_dimmed(not is_on or in_queue)
        if self.repeat_target == -1:
            self.repeat_btn.set_badge("∞")
        elif self.repeat_target > 0:
            self.repeat_btn.set_badge(str(self.repeat_target))
        else:
            self.repeat_btn.set_badge("")
        tip = (
            "В Playlist работают только собственные репиты очереди (независимо от этой кнопки)"
            if in_queue
            else "Повтор трека вне Playlist (на 10-е нажатие — ввод числа, 100+ = ∞)"
        )
        self.repeat_btn.setToolTip(tip)
        if getattr(self, "pip_window", None) is not None and self.pip_window.isVisible():
            rep_badge = "∞" if self.repeat_target == -1 else (str(self.repeat_target) if self.repeat_target > 0 else "")
            pip_on = self.repeat_target != 0
            if hasattr(self.pip_window, "rep_off_btn"):
                self.pip_window.rep_off_btn.set_active(not pip_on)
                self.pip_window.rep_off_btn.set_dimmed(pip_on)
            self.pip_window.rep_btn.set_active(pip_on)
            self.pip_window.rep_btn.set_dimmed(not pip_on)
            self.pip_window.rep_btn.set_badge(rep_badge if pip_on else "")
            if hasattr(self.pip_window, "shuf_btn"):
                self.pip_window.shuf_btn.set_kind("shuffle" if self.shuffle_enabled else "sequential")
                self.pip_window.shuf_btn.set_active(True)
                self.pip_window.shuf_btn.set_dimmed(False)
            if False:
                self.pip_window.shuf_btn.set_active(self.shuffle_enabled)
                self.pip_window.shuf_btn.set_dimmed(not self.shuffle_enabled)

    def _disable_repeat(self) -> None:
        if self.repeat_target != 0:
            self.last_repeat_target = self.repeat_target
        self.repeat_target = 0
        self.repeat_step = 0
        self._update_repeat_buttons()

    def _bump_repeat(self) -> None:
        if self.repeat_target == 0:
            self.repeat_target = self.last_repeat_target if self.last_repeat_target != 0 else 1
            self.repeat_step = 0
        elif self.repeat_target == 9 or self.repeat_target == -1:
            cur = 100 if self.repeat_target == -1 else 10
            dlg_parent = self.pip_window if (getattr(self, "pip_window", None) is not None and self.pip_window.isVisible()) else self
            val, ok = dark_get_int(
                dlg_parent,
                "Количество повторов",
                "Введите число повторов (при 100 и выше — бесконечно ∞):",
                cur,
                1,
                999,
            )
            if not ok:
                return
            self.repeat_target = -1 if val >= 100 else val
            self.last_repeat_target = self.repeat_target
            self.repeat_step = 0
        elif self.repeat_target < 9:
            self.repeat_target += 1
            self.last_repeat_target = self.repeat_target
        self._update_repeat_buttons()

    def _sync_order_toggle_btn(self) -> None:
        if hasattr(self, "shuf_btn"):
            self.shuf_btn.set_kind("shuffle" if self.shuffle_enabled else "sequential")
            self.shuf_btn.set_active(True)
            self.shuf_btn.set_dimmed(False)
            self.shuf_btn.setToolTip(
                "Случайный порядок (Shuffle) — нажмите для режима по порядку вниз (↓)"
                if self.shuffle_enabled
                else "По порядку вниз (↓) — нажмите для включения Shuffle"
            )

    def _set_sequential_mode(self) -> None:
        self.shuffle_enabled = False
        self._sync_order_toggle_btn()
        self._update_repeat_buttons()

    def _set_shuffle_mode(self) -> None:
        self.shuffle_enabled = True
        self._sync_order_toggle_btn()
        self._update_repeat_buttons()

    def _toggle_shuffle(self) -> None:
        self.shuffle_enabled = not self.shuffle_enabled
        self._sync_order_toggle_btn()
        self._update_repeat_buttons()

    def _on_volume_changed(self, v: int) -> None:
        self.is_muted = v == 0
        if v > 0:
            self.last_volume = v
            if self.last_output_id:
                self.device_volumes[self.last_output_id] = v
        self.master_volume = v if v > 0 else self.last_volume
        self._apply_output_volume()
        self.vol_btn.set_kind("mute" if self.is_muted else "volume")
        self._save_state()
        if self.mini_player and self.mini_player.isVisible():
            self.mini_player.vol_slider.blockSignals(True)
            self.mini_player.vol_slider.setValue(v)
            self.mini_player.vol_slider.blockSignals(False)

    def _toggle_mute(self) -> None:
        if self.is_muted:
            restore = max(5, self.last_volume)
            self.is_muted = False
            self.vol_slider.setValue(restore)
            self._apply_output_volume()
            self.vol_btn.set_kind("volume")
        else:
            self.last_volume = max(5, self.vol_slider.value())
            self.is_muted = True
            self.vol_slider.blockSignals(True)
            self.vol_slider.setValue(0)
            self.vol_slider.blockSignals(False)
            self.vol_slider.update()
            self.audio_output.setVolume(0.0)
            self.vol_btn.set_kind("mute")

    def _seek_to(self, val: int) -> None:
        dur = self.player.duration()
        if dur <= 0:
            return
        target_ms = int((val / 1000.0) * dur)
        cur_ms = int(self.player.position() or 0)
        if abs(target_ms - cur_ms) < 120:
            return
        # Плавная бесшумная перемотка без клика/щелчка (mute 0.0 -> setPosition -> плавный возврат)
        self._pop_guard_token = getattr(self, "_pop_guard_token", 0) + 1
        _tok = self._pop_guard_token
        self._seek_lock_until = time.perf_counter() + 0.16
        self._last_pos_tick_ms = target_ms
        self._last_wall_tick = time.monotonic()
        self.audio_output.setVolume(0.0)
        self.player.setPosition(target_ms)
        if hasattr(self, "lyrics_panel") and self.active_tab == "lyrics":
            self.lyrics_panel.update_progress(target_ms, dur, force_recalc=True, instant_jump=True)
        pip_s = getattr(self, "pip_window", None)
        if pip_s is not None and pip_s.isVisible() and hasattr(pip_s, "lyrics_overlay_mini") and pip_s.lyrics_overlay_mini.isVisible():
            pip_s.lyrics_overlay_mini.update_progress(target_ms, dur, force_recalc=True, instant_jump=True)
        QTimer.singleShot(26, lambda tok=_tok: self._restore_volume_after_switch(tok))

    def _on_pos_changed(self, pos: int) -> None:
        now_mono = time.monotonic()
        if time.perf_counter() < self._seek_lock_until:
            self._last_wall_tick = now_mono
            self._last_pos_tick_ms = pos
            return
        dur = self.player.duration()
        _stats_on = getattr(self, "stats_collection_enabled", True)
        _lfm_on = bool(getattr(self, "lastfm_enabled", False) and getattr(self, "lastfm_session_key", ""))
        # Честный подсчёт прослушивания: при выключенной внутренней статистике и выключенном Last.fm — нулевая нагрузка
        if (
            ((_stats_on and self.stats_threshold_enabled) or _lfm_on)
            and self.current_playing_path
            and not self._is_track_skipped(self.current_playing_path)
            and (
                (_stats_on and self.stats_threshold_enabled and self._play_logged_for_path != self.current_playing_path)
                or (_lfm_on and getattr(self, "_lastfm_scrobbled_for_path", "") != self.current_playing_path)
            )
            and self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
        ):
            last_w = getattr(self, "_last_wall_tick", 0.0)
            if last_w > 0.0:
                wall_delta_ms = int(max(0.0, min(1.5, now_mono - last_w)) * 1000.0)
                if 0 < wall_delta_ms <= 1500 and pos != self._last_pos_tick_ms:
                    self._play_acc_ms += wall_delta_ms
            self._last_wall_tick = now_mono
            self._last_pos_tick_ms = pos
            need_ms = (
                int(self.stats_threshold_value) * 1000
                if self.stats_threshold_mode == "seconds"
                else int(max(1, dur) * (max(1, min(100, int(self.stats_threshold_value))) / 100.0))
            )
            if dur > 0 and self._play_acc_ms >= max(1000, need_ms):
                meta = self._get_track_by_path(self.current_playing_path)
                if meta:
                    if _stats_on and self.stats_threshold_enabled and self._play_logged_for_path != meta.path:
                        self._log_play_event(meta)
                        self._record_track_progress(meta, dur / 1000.0, dur / 1000.0, completed=True, force_save=True)
                        self._play_logged_for_path = meta.path
                    if _lfm_on and getattr(self, "_lastfm_scrobbled_for_path", "") != meta.path:
                        self._lastfm_send_scrobble(meta)
                        self._lastfm_scrobbled_for_path = meta.path
        else:
            self._last_wall_tick = now_mono
            self._last_pos_tick_ms = pos
        # Запись прогресса на диск выполняется ТОЛЬКО если включён сбор внутренней статистики (O(1) поиск)
        if _stats_on and self.current_playing_path and dur > 0 and self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState:
            cur_meta = self._get_track_by_path(self.current_playing_path)
            if cur_meta is not None:
                self._record_track_progress(cur_meta, pos / 1000.0, dur / 1000.0)
        now_perf = time.perf_counter()
        if now_perf - getattr(self, "_last_ui_pos_update", 0.0) < 0.25:
            return
        self._last_ui_pos_update = now_perf
        if dur > 0 and not self.seek_slider._dragging:
            v = int((pos / dur) * 1000)
            self.seek_slider.blockSignals(True)
            self.seek_slider.setValue(v)
            self.seek_slider.blockSignals(False)
            self.seek_slider.update()
            if self.mini_player and self.mini_player.isVisible() and not self.mini_player.seek_slider._dragging:
                self.mini_player.seek_slider.blockSignals(True)
                self.mini_player.seek_slider.setValue(v)
                self.mini_player.seek_slider.blockSignals(False)
                self.mini_player.seek_slider.update()
        t_cur = format_time_sec(pos / 1000.0)
        t_tot = format_time_sec(dur / 1000.0)
        txt = f"{t_cur} / {t_tot}"
        self.time_label.setText(txt)
        if hasattr(self, "time_elapsed_lbl"):
            self.time_elapsed_lbl.setText(t_cur)
        if hasattr(self, "time_total_lbl"):
            self.time_total_lbl.setText(t_tot)
        if self.mini_player and self.mini_player.isVisible():
            self.mini_player.time_lbl.setText(txt)
        if self.active_tab == "lyrics" and hasattr(self, "lyrics_panel"):
            self.lyrics_panel.update_progress(pos, dur)

    def _on_dur_changed(self, dur: int) -> None:
        t_cur = format_time_sec(self.player.position() / 1000.0)
        t_tot = format_time_sec(dur / 1000.0)
        txt = f"{t_cur} / {t_tot}"
        self.time_label.setText(txt)
        if hasattr(self, "time_elapsed_lbl"):
            self.time_elapsed_lbl.setText(t_cur)
        if hasattr(self, "time_total_lbl"):
            self.time_total_lbl.setText(t_tot)
        if self.mini_player and self.mini_player.isVisible():
            self.mini_player.time_lbl.setText(txt)

    def _save_session_if_playing(self) -> None:
        if not self.current_playing_path and not self.queue:
            return
        if self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState or getattr(self, "remember_prev_track_enabled", False):
            self._save_state()

    def closeEvent(self, event) -> None:
        try:
            if hasattr(self, "_save_debounce_timer") and self._save_debounce_timer.isActive():
                self._save_debounce_timer.stop()
            if self.current_playing_path:
                cm = next((t for t in self.tracks if t.path == self.current_playing_path), None)
                if cm is not None:
                    self._record_track_progress(cm, (self.player.position() or 0) / 1000.0, (self.player.duration() or 0) / 1000.0, force_save=True)
            if hasattr(self, "deezer_tg_panel"):
                self.deezer_tg_panel.shutdown()
            self._save_state(sync=True)
        except Exception:
            pass
        super().closeEvent(event)

    def _on_media_status(self, status) -> None:
        if (
            self._pending_restore_pos_ms is not None
            and status in (QMediaPlayer.MediaStatus.LoadedMedia, QMediaPlayer.MediaStatus.BufferedMedia)
        ):
            pos = self._pending_restore_pos_ms
            autoplay = self._pending_restore_autoplay
            self._pending_restore_pos_ms = None
            self._pending_restore_autoplay = False
            if pos > 0:
                self.player.setPosition(pos)
            self._apply_output_volume()
            if autoplay:
                self.player.play()
            return
        if (
            getattr(self, "_pending_seek_ms", None) is not None
            and status in (QMediaPlayer.MediaStatus.LoadedMedia, QMediaPlayer.MediaStatus.BufferedMedia)
        ):
            seek_ms = self._pending_seek_ms
            self._pending_seek_ms = None
            if seek_ms and seek_ms > 0:
                self.player.setPosition(int(seek_ms))
            return
        if status == QMediaPlayer.MediaStatus.EndOfMedia:
            if self.current_playing_path:
                fin_meta = next((t for t in self.tracks if t.path == self.current_playing_path), None)
                if fin_meta is not None:
                    self._record_track_progress(fin_meta, fin_meta.duration_sec, fin_meta.duration_sec, completed=True, force_save=True)
                self._check_listen_later_autoremove(self.current_playing_path)
            # STRICT separation: playbar repeat button NEVER affects Playlist queue playback
            if self.play_source == "queue":
                self.repeat_step = 0
                self._next_track(from_ended=True)
                return
            if self.repeat_target == -1:
                self._seek_lock_until = time.perf_counter() + 0.22
                self.player.setPosition(0)
                self.player.play()
            elif self.repeat_target > 0 and self.repeat_step < self.repeat_target:
                self.repeat_step += 1
                self._seek_lock_until = time.perf_counter() + 0.22
                self.player.setPosition(0)
                self.player.play()
            else:
                self.repeat_step = 0
                self._next_track(from_ended=True)

    def _on_state_changed(self, state) -> None:
        playing = state == QMediaPlayer.PlaybackState.PlayingState
        self.play_btn.set_kind("pause" if playing else "play")
        if self.mini_player and self.mini_player.isVisible():
            self.mini_player.play_btn.set_kind("pause" if playing else "play")
        if self.pip_window and self.pip_window.isVisible():
            self.pip_window.play_btn.set_kind("pause" if playing else "play")
            if hasattr(self.pip_window, "lyrics_overlay_mini") and self.pip_window.lyrics_overlay_mini.isVisible():
                self.pip_window.lyrics_overlay_mini.play_btn.set_kind("pause" if playing else "play")
        if hasattr(self, "lyrics_panel") and self.active_tab == "lyrics":
            self.lyrics_panel.play_btn.set_kind("pause" if playing else "play")
        self.spectrum_widget.set_playing(playing)
        if self.active_tab == "artist":
            self._sync_artist_eq_widgets()
        if not playing and self.current_playing_path:
            pm = self._get_track_by_path(self.current_playing_path)
            if pm is not None:
                self._record_track_progress(pm, (self.player.position() or 0) / 1000.0, (self.player.duration() or 0) / 1000.0, force_save=True)
            self._save_state()

    def _play_queue_item(self, item: QListWidgetItem) -> None:
        path = item.data(Qt.ItemDataRole.UserRole)
        if not path:
            return
        meta = next((t for t in self.queue if t.path == path), None)
        if meta is not None:
            self._play_track(meta, "queue")

    def _save_playlist(self) -> None:
        if not self.queue:
            return
        name, ok = dark_get_text(self, "Сохранить плейлист", "Название плейлиста:")
        if ok and name.strip():
            self.playlists[name.strip()] = {
                "paths": [t.path for t in self.queue],
                "repeats": {t.path: self.queue_repeat_counts.get(t.path, 1) for t in self.queue if self.queue_repeat_counts.get(t.path, 1) > 1},
            }
            self._save_state()

    def _clear_queue(self) -> None:
        self.queue.clear()
        self.queue_repeat_counts.clear()
        self.queue_list.clear()
        self.queue_list.update_empty_hint()

    def _refresh_saved_playlists(self) -> None:
        self.saved_playlists_list.clear()
        for name, entry in self.playlists.items():
            paths = entry["paths"] if isinstance(entry, dict) else entry
            self.saved_playlists_list.addItem(f"{name} ({len(paths)} треков)")

    def _load_saved_playlist(self, item: QListWidgetItem) -> None:
        idx = self.saved_playlists_list.row(item)
        name = list(self.playlists.keys())[idx]
        entry = self.playlists[name]
        paths = entry["paths"] if isinstance(entry, dict) else entry
        repeats = entry.get("repeats", {}) if isinstance(entry, dict) else {}
        by_path = {t.path: t for t in self.tracks}
        # Строго в сохранённом порядке пользователя
        self.queue = [by_path[p] for p in paths if p in by_path]
        self.queue_repeat_counts = {p: max(1, int(repeats.get(p, 1))) for p in paths if p in by_path}
        self.play_source = "queue"
        self._refresh_queue_widget()
        self._switch_view("tracks")

    def _clear_library(self) -> None:
        self.tracks.clear()
        self.queue.clear()
        self.queue_repeat_counts.clear()
        self._refresh_queue_widget()
        self._save_state()
        self._refresh_table()

    def _build_state_payload(self) -> dict:
        return {
            "tracks": [t.path for t in self.tracks if not getattr(t, "is_online", False)],
            "playlists": self.playlists,
            "custom_sections": self.custom_sections,
            "custom_orders": self.custom_orders,
            "tab_order": self.tab_order,
            "hidden_tabs": self.hidden_tabs,
            "show_right_info_tabs": self.show_right_info_tabs,
            "track_ratings": self.track_ratings,
            "track_tag_ratings": self.track_tag_ratings,
            "album_ratings": self.album_ratings,
            "skipped_tracks": sorted(self.skipped_tracks),
            "discography_folders": self.discography_folders,
            "discography_singles_folders": getattr(self, "discography_singles_folders", []),
            "discography_ep_folders": getattr(self, "discography_ep_folders", []),
            "discography_live_folders": getattr(self, "discography_live_folders", []),
            "discography_instrumental_folders": getattr(self, "discography_instrumental_folders", []),
            "local_music_folder": getattr(self, "local_music_folder", ""),
            "online_mode_enabled": bool(getattr(self, "online_mode_enabled", False)),
            "deezer_tg_enabled": bool(getattr(self, "deezer_tg_enabled", False)),
            "deezer_tg_api_id": str(getattr(self, "deezer_tg_api_id", "") or ""),
            "deezer_tg_api_hash": str(getattr(self, "deezer_tg_api_hash", "") or ""),
            "deezer_tg_phone": str(getattr(self, "deezer_tg_phone", "") or ""),
            "listen_later": self.listen_later,
            "normalizer_enabled": self.normalizer_enabled,
            "loudness_gain_cache": dict(list(self.loudness_gain_cache.items())[-2000:]),
            "album_chain_enabled": self.album_chain_enabled,
            "directcut_save_mode": self.directcut_save_mode,
            "device_volumes": self.device_volumes,
            "master_volume": int(self.last_volume if self.is_muted else self.vol_slider.value()),
            "is_muted": bool(self.is_muted),
            "sidebar_collapsed": self.sidebar_collapsed,
            "lyrics_map": self.lyrics_map,
            "lyrics_offset_map": getattr(self, "lyrics_offset_map", {}),
            "auto_lyrics_enabled": getattr(self, "auto_lyrics_enabled", False),
            "lyrics_target_lang": getattr(self, "lyrics_target_lang", "ru"),
            "lyrics_display_mode": getattr(self, "lyrics_display_mode", "original"),
            "custom_tags": self.custom_tags,
            "youtube_links": self.youtube_links,
            "youtube_checked": self.youtube_checked,
            "youtube_clips_enabled": self.youtube_clips_enabled,
            "spek_enabled": getattr(self, "spek_enabled", True),
            "directcut_enabled": getattr(self, "directcut_enabled", True),
            "remember_prev_track_enabled": getattr(self, "remember_prev_track_enabled", False),
            "tracked_folders": self.tracked_folders,
            "trash_enabled": self.trash_enabled,
            "trash_items": self.trash_items,
            "listen_later_auto_remove": self.listen_later_auto_remove,
            "stats_collection_enabled": getattr(self, "stats_collection_enabled", True),
            "stats_threshold_enabled": self.stats_threshold_enabled,
            "stats_threshold_mode": self.stats_threshold_mode,
            "stats_threshold_value": self.stats_threshold_value,
            "lastfm_enabled": getattr(self, "lastfm_enabled", False),
            "lastfm_username": getattr(self, "lastfm_username", ""),
            "lastfm_api_key": getattr(self, "lastfm_api_key", ""),
            "lastfm_api_secret": getattr(self, "lastfm_api_secret", ""),
            "lastfm_session_key": getattr(self, "lastfm_session_key", ""),
            "fft_size": self.fft_size,
            "max_analyze_seconds": self.max_analyze_seconds,
            "show_cutoff_line": self.show_cutoff_line,
            "battle_of_year_enabled": self.battle_of_year_enabled,
            "youtube_badges_enabled": self.youtube_clips_enabled,
            "session": {
                "last_path": self.current_playing_path or "",
                "last_pos_ms": int(self.player.position()),
                "last_play_source": self.play_source or "library",
                "last_queue_index": next(
                    (i for i, q in enumerate(self.queue) if q.path == self.current_playing_path),
                    -1,
                ),
                "was_playing": bool(self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState),
                "queue_paths": [q.path for q in self.queue],
                "queue_repeats": self.queue_repeat_counts,
            },
        }

    def _write_state_atomic(self, payload_json: str) -> None:
        lock = getattr(self, "_save_lock", None)
        if lock is not None:
            with lock:
                try:
                    tmp_file = DATA_FILE.with_suffix(".json.tmp")
                    tmp_file.write_text(payload_json, encoding="utf-8")
                    os.replace(tmp_file, DATA_FILE)
                except Exception:
                    pass
        else:
            try:
                tmp_file = DATA_FILE.with_suffix(".json.tmp")
                tmp_file.write_text(payload_json, encoding="utf-8")
                os.replace(tmp_file, DATA_FILE)
            except Exception:
                pass

    def _flush_state_async(self) -> None:
        try:
            payload_json = json.dumps(self._build_state_payload(), ensure_ascii=False, indent=2)
            threading.Thread(target=self._write_state_atomic, args=(payload_json,), daemon=True).start()
        except Exception:
            pass

    def _save_state(self, sync: bool = False) -> None:
        if sync:
            try:
                if hasattr(self, "_save_debounce_timer") and self._save_debounce_timer.isActive():
                    self._save_debounce_timer.stop()
                payload_json = json.dumps(self._build_state_payload(), ensure_ascii=False, indent=2)
                self._write_state_atomic(payload_json)
            except Exception:
                pass
            return
        # Debounce сохранения JSON на диск (не чаще 1 раза в 2.5 сек в фоновом потоке)
        if hasattr(self, "_save_debounce_timer"):
            if not self._save_debounce_timer.isActive():
                self._save_debounce_timer.start()
        else:
            self._flush_state_async()

    def _load_state(self) -> None:
        self._load_listening_progress()
        if not DATA_FILE.exists():
            return
        try:
            raw = json.loads(DATA_FILE.read_text(encoding="utf-8"))
            cached_lib: Dict[str, dict] = {}
            if LIBRARY_CACHE_FILE.exists():
                try:
                    raw_cache = json.loads(LIBRARY_CACHE_FILE.read_text(encoding="utf-8"))
                    if isinstance(raw_cache, dict):
                        cached_lib = {str(k): v for k, v in raw_cache.items() if isinstance(v, dict)}
                except Exception:
                    cached_lib = {}
            self._library_cache_mem = cached_lib
            # Мгновенная загрузка библиотеки из library_cache.json (без синхронного чтения тегов на старте!)
            for p in raw.get("tracks", []):
                if not p:
                    continue
                ce = cached_lib.get(p)
                if isinstance(ce, dict) and ce.get("title"):
                    self.tracks.append(_track_meta_from_cache_dict(ce))
                elif os.path.exists(p):
                    try:
                        st = os.stat(p)
                        ct = float(getattr(st, "st_ctime", st.st_mtime) or 0.0)
                        sz = int(st.st_size)
                    except Exception:
                        ct, sz = 0.0, 0
                    self.tracks.append(TrackMeta(
                        path=p,
                        title=Path(p).stem,
                        artist="Неизвестный исполнитель",
                        album="",
                        album_artist="",
                        year="",
                        genre="",
                        track_number="",
                        comment="",
                        fmt=Path(p).suffix.lstrip(".").upper(),
                        bitrate_kbps=0,
                        sample_rate=0,
                        size_bytes=sz,
                        duration_sec=0.0,
                        added_time=ct,
                    ))
            self.playlists = raw.get("playlists", {})
            self.custom_sections = raw.get("custom_sections", [])
            self.custom_orders = raw.get("custom_orders", {})
            self.track_ratings = {str(k): int(v) for k, v in raw.get("track_ratings", {}).items() if 1 <= int(v) <= 10}
            self.track_tag_ratings = {str(k): int(v) for k, v in raw.get("track_tag_ratings", {}).items() if 1 <= int(v) <= 10}
            self.album_ratings = {str(k): int(v) for k, v in raw.get("album_ratings", {}).items() if 1 <= int(v) <= 10}
            self.discography_folders = [str(f) for f in raw.get("discography_folders", []) if isinstance(f, str) and f]
            self.discography_singles_folders = [str(f) for f in raw.get("discography_singles_folders", []) if isinstance(f, str) and f]
            self.discography_ep_folders = [str(f) for f in raw.get("discography_ep_folders", []) if isinstance(f, str) and f]
            self.discography_live_folders = [str(f) for f in raw.get("discography_live_folders", []) if isinstance(f, str) and f]
            self.discography_instrumental_folders = [str(f) for f in raw.get("discography_instrumental_folders", []) if isinstance(f, str) and f]
            legacy_extras = [str(f) for f in raw.get("discography_extras_folders", []) if isinstance(f, str) and f]
            if legacy_extras and not self.discography_live_folders and not self.discography_instrumental_folders:
                for lf in legacy_extras:
                    if re.search(r"live|concert|лайв|концерт", lf.lower()):
                        self.discography_live_folders.append(lf)
                    else:
                        self.discography_instrumental_folders.append(lf)
            self.discography_extras_folders = []
            self.local_music_folder = _normalize_folder_path(raw.get("local_music_folder", "") or "")
            self.online_mode_enabled = bool(raw.get("online_mode_enabled", False))
            self.deezer_tg_enabled = bool(raw.get("deezer_tg_enabled", False))
            self.deezer_tg_api_id = str(raw.get("deezer_tg_api_id", "") or "")
            self.deezer_tg_api_hash = str(raw.get("deezer_tg_api_hash", "") or "")
            self.deezer_tg_phone = str(raw.get("deezer_tg_phone", "") or "")
            if isinstance(raw.get("lyrics_offset_map"), dict):
                self.lyrics_offset_map = {str(k): float(v) for k, v in raw["lyrics_offset_map"].items() if isinstance(v, (int, float))}
            # Восстановление вечных оценок по тегам (artist|album|title), если файл перемещался или передобавлялся
            for t in self.tracks:
                tk = make_track_tag_key(t.artist, t.album, t.title)
                if t.path not in self.track_ratings and tk in self.track_tag_ratings:
                    self.track_ratings[t.path] = self.track_tag_ratings[tk]
                elif t.path in self.track_ratings and tk not in self.track_tag_ratings:
                    self.track_tag_ratings[tk] = self.track_ratings[t.path]
            self.skipped_tracks = {
                os.path.normcase(os.path.abspath(str(p)))
                for p in raw.get("skipped_tracks", [])
                if isinstance(p, str) and p
            }
            self.listen_later = [e for e in raw.get("listen_later", []) if isinstance(e, dict) and e.get("key")]
            self.normalizer_enabled = bool(raw.get("normalizer_enabled", False))
            self.spek_enabled = bool(raw.get("spek_enabled", True))
            self.directcut_enabled = bool(raw.get("directcut_enabled", True))
            self.remember_prev_track_enabled = bool(raw.get("remember_prev_track_enabled", False))
            raw_lgc = raw.get("loudness_gain_cache", {})
            if isinstance(raw_lgc, dict):
                self.loudness_gain_cache = {
                    str(k): max(0.15, min(4.0, float(v)))
                    for k, v in list(raw_lgc.items())[-2000:]
                    if isinstance(v, (int, float))
                }
            self.album_chain_enabled = bool(raw.get("album_chain_enabled", False))
            self.trash_enabled = bool(raw.get("trash_enabled", False))
            self.trash_items = [x for x in raw.get("trash_items", []) if isinstance(x, dict)]
            self.listen_later_auto_remove = bool(raw.get("listen_later_auto_remove", False))
            self.stats_collection_enabled = bool(raw.get("stats_collection_enabled", True))
            self.stats_threshold_enabled = bool(raw.get("stats_threshold_enabled", True))
            self.stats_threshold_mode = "seconds" if raw.get("stats_threshold_mode") == "seconds" else "percent"
            self.stats_threshold_value = max(1, min(600, int(raw.get("stats_threshold_value", 50))))
            self.lastfm_enabled = bool(raw.get("lastfm_enabled", False))
            self.lastfm_username = str(raw.get("lastfm_username", "") or "")
            self.lastfm_api_key = str(raw.get("lastfm_api_key", "") or "")
            self.lastfm_api_secret = str(raw.get("lastfm_api_secret", "") or "")
            self.lastfm_session_key = str(raw.get("lastfm_session_key", "") or "")
            self.fft_size = 4096 if int(raw.get("fft_size", 2048)) == 4096 else 2048
            ma = int(raw.get("max_analyze_seconds", 60))
            self.max_analyze_seconds = ma if ma in (30, 60, 120) else 60
            self.show_cutoff_line = bool(raw.get("show_cutoff_line", True))
            self.battle_of_year_enabled = False
            self.youtube_clips_enabled = bool(raw.get("youtube_clips_enabled", False))
            self.youtube_badges_enabled = self.youtube_clips_enabled
            self.tracked_folders = [str(f) for f in raw.get("tracked_folders", []) if isinstance(f, str) and f]
            self.hidden_tabs = [str(x) for x in raw.get("hidden_tabs", []) if isinstance(x, str) and x not in ("tracks", "settings")]
            self.show_right_info_tabs = False
            self._sync_right_tabs()
            self.custom_tags = {str(k): [str(x) for x in v] for k, v in raw.get("custom_tags", {}).items() if isinstance(v, list)} if isinstance(raw.get("custom_tags"), dict) else {}
            self.youtube_links = {str(k): str(v) for k, v in raw.get("youtube_links", {}).items()} if isinstance(raw.get("youtube_links"), dict) else {}
            self.youtube_checked = {str(k): str(v) for k, v in raw.get("youtube_checked", {}).items()} if isinstance(raw.get("youtube_checked"), dict) else {}
            self.device_volumes = {str(k): int(v) for k, v in raw.get("device_volumes", {}).items() if 0 <= int(v) <= 100}
            saved_mv = raw.get("master_volume")
            if saved_mv is not None:
                self.master_volume = max(0, min(100, int(saved_mv)))
                self.last_volume = max(5, self.master_volume)
            else:
                self.master_volume = self.device_volumes.get(self.last_output_id, 75)
            self.is_muted = bool(raw.get("is_muted", False))
            self.vol_slider.blockSignals(True)
            self.vol_slider.setValue(0 if self.is_muted else self.master_volume)
            self.vol_slider.blockSignals(False)
            self.vol_btn.set_kind("mute" if self.is_muted else "volume")
            self._apply_output_volume()
            self.lyrics_map = {str(k): str(v) for k, v in raw.get("lyrics_map", {}).items()} if isinstance(raw.get("lyrics_map"), dict) else {}
            self.auto_lyrics_enabled = bool(raw.get("auto_lyrics_enabled", False))
            self.lyrics_target_lang = str(raw.get("lyrics_target_lang", "ru") or "ru")
            lm_disp = str(raw.get("lyrics_display_mode", "original") or "original")
            self.lyrics_display_mode = lm_disp if lm_disp in ("original", "translation", "dual") else "original"
            self._load_lyrics_cache()
            if raw.get("sidebar_collapsed") and not self.sidebar_collapsed:
                self.sidebar_collapsed = True
                if hasattr(self, "sidebar"):
                    self.sidebar.setVisible(False)
                if hasattr(self, "sidebar_toggle_btn"):
                    self.sidebar_toggle_btn.setText("›")
            dc_mode = raw.get("directcut_save_mode", "ask")
            self.directcut_save_mode = dc_mode if dc_mode in ("ask", "replace", "copy") else "ask"
            # Пересканируем все подключённые папки и папки пользовательских разделов без пропуска из-за кэша
            scan_dirs = (
                set(self.tracked_folders)
                | set(self.discography_folders)
                | set(getattr(self, "discography_singles_folders", []))
                | set(getattr(self, "discography_ep_folders", []))
                | set(getattr(self, "discography_live_folders", []))
                | set(getattr(self, "discography_instrumental_folders", []))
            )
            if self.local_music_folder and os.path.isdir(self.local_music_folder):
                if not any(os.path.normcase(os.path.abspath(f)) == os.path.normcase(os.path.abspath(self.local_music_folder)) for f in self.tracked_folders):
                    self.tracked_folders.append(self.local_music_folder)
                scan_dirs.add(self.local_music_folder)
            for sec in list(self.custom_sections):
                folder = sec.get("folder", "")
                if folder:
                    scan_dirs.add(folder)
            # Не блокируем старт окна — досканируем папки в фоновом потоке
            # Подгружаем сохранённые пользователем онлайн-треки («Добавить в раздел Треки») из library.db
            try:
                saved_online = self._online_db.list_tracks(only_saved=True)
                existing_p = {t.path for t in self.tracks}
                for st in saved_online:
                    st.comment = "saved"
                    self._online_saved_ids.add(st.path)
                    if st.path not in existing_p:
                        self.tracks.append(st)
                        existing_p.add(st.path)
            except Exception:
                pass
            self._rebuild_library_indexes()
            self._sync_lyrics_buttons_visibility()
            self._apply_online_mode_ui()
            if scan_dirs:
                QTimer.singleShot(200, lambda dirs=sorted(scan_dirs): self._start_bg_folder_scan(dirs))
            if self.online_mode_enabled:
                QTimer.singleShot(400, self._activate_online_mode)
            sess = raw.get("session", {})
            if isinstance(sess, dict):
                by_p = {t.path: t for t in self.tracks}
                q_paths = sess.get("queue_paths", [])
                self.queue = [by_p[p] for p in q_paths if p in by_p]
                self.queue_repeat_counts = {str(k): int(v) for k, v in sess.get("queue_repeats", {}).items() if int(v) >= 1}
                self._refresh_queue_widget()
                lp = sess.get("last_path", "")
                saved_src = str(sess.get("last_play_source", "library") or "library")
                saved_q_idx = int(sess.get("last_queue_index", -1))
                if saved_src == "queue" and 0 <= saved_q_idx < len(self.queue):
                    self.play_source = "queue"
                    if not lp or lp not in by_p:
                        lp = self.queue[saved_q_idx].path
                    self.queue_list.setCurrentRow(saved_q_idx)
                if lp and lp in by_p:
                    lm = by_p[lp]
                    self.current_playing_path = lp
                    self._set_now_labels(lm.title, lm.artist)
                    lpm = self.cover_cache.get(lp) or extract_cover_pixmap(lp, 46)
                    if lpm and not lpm.isNull():
                        self.now_cover.setPixmap(lpm.scaled(46, 46, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation))
                    self.rating_btn.set_score(self.track_ratings.get(lp, 0))
                    self._update_current_yt_button()
                    pos = max(0, int(sess.get("last_pos_ms", 0)))
                    self._pending_restore_pos_ms = pos
                    # НИКОГДА не автозапускаем трек при открытии приложения — только восстанавливаем позицию на паузе
                    self._pending_restore_autoplay = False
                    self.player.setSource(QUrl.fromLocalFile(lp))
                    self._apply_output_volume()
            saved_order = raw.get("tab_order")
            if isinstance(saved_order, list) and saved_order:
                self.tab_order = [k for k in saved_order if k != "split"]
                if "directcut" not in self.tab_order:
                    if "spek" in self.tab_order:
                        self.tab_order.insert(self.tab_order.index("spek") + 1, "directcut")
                    else:
                        self.tab_order.append("directcut")
                for extra_tab in ("discographies", "ratings", "listenlater"):
                    if extra_tab not in self.tab_order:
                        if "settings" in self.tab_order:
                            self.tab_order.insert(self.tab_order.index("settings"), extra_tab)
                        else:
                            self.tab_order.append(extra_tab)
        except Exception:
            pass


def main() -> None:
    app = QApplication(sys.argv)
    app.setStyle("Fusion")
    app.setStyleSheet(
        "QToolTip { background-color: #0f172a; color: #f8fafc; border: 1px solid #26364d; "
        "border-radius: 8px; padding: 5px 10px; font-size: 11px; }"
        "QMenu { background-color: #162235; color: #f8fafc; border: 1px solid #26364d; "
        "border-radius: 10px; padding: 5px; }"
        "QMenu::item { padding: 7px 14px; border-radius: 6px; color: #f8fafc; }"
        "QMenu::item:selected { background-color: rgba(37,99,235,0.34); color: #FFFFFF; }"
    )
    QPixmapCache.setCacheLimit(64 * 1024)  # Ограничение кэша обложек в ОЗУ до 64 МБ
    # Single-instance guard: повторный запуск exe не дублирует окно/мини-плеер, а восстанавливает основное окно
    srv_name = "DopamineSpekPlayerSingleInstanceV1"
    probe = QLocalSocket()
    probe.connectToServer(srv_name)
    if probe.waitForConnected(180):
        probe.write(b"RAISE")
        probe.flush()
        probe.waitForBytesWritten(180)
        probe.disconnectFromServer()
        return

    server = QLocalServer()
    QLocalServer.removeServer(srv_name)
    server.listen(srv_name)

    win = DopamineSpekWindow()
    win._single_instance_server = server

    def _on_second_instance() -> None:
        while server.hasPendingConnections():
            sock = server.nextPendingConnection()
            if sock:
                sock.readAll()
                sock.disconnectFromServer()
        win._hide_mini_players()
        win.showNormal()
        win.raise_()
        win.activateWindow()

    server.newConnection.connect(_on_second_instance)
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
