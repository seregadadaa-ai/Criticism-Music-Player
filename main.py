import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.parse
import urllib.request
import wave
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np
from PyQt6.QtCore import (
    QMimeData,
    QPoint,
    QPointF,
    QRectF,
    QSize,
    Qt,
    QThread,
    QTimer,
    QUrl,
    pyqtSignal,
)
from PyQt6.QtGui import (
    QAction,
    QColor,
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
    QPolygonF,
    QShortcut,
)
from PyQt6.QtMultimedia import QAudioOutput, QMediaPlayer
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
    QGridLayout,
    QHBoxLayout,
    QHeaderView,
    QInputDialog,
    QLabel,
    QLineEdit,
    QListWidget,
    QListWidgetItem,
    QMainWindow,
    QMenu,
    QMessageBox,
    QPushButton,
    QScrollArea,
    QSizePolicy,
    QSlider,
    QStackedWidget,
    QTableWidget,
    QTableWidgetItem,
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


SUPPORTED_EXTS = {".mp3", ".flac", ".wav", ".m4a", ".ogg", ".aac", ".opus", ".wma"}
MIME_TRACKS = "application/x-dopamine-track-paths"
MIME_TAB = "application/x-dopamine-tab-key"
USER_AGENT = "DopamineSpekPlayer/2.2 (https://github.com/seregadadaa-ai/Criticism-Music-Player)"


def clean_search_part(raw: str) -> str:
    txt = re.sub(r"\([^)]*(official|video|audio|lyrics|remaster|hd|hq|mv|feat|ft\.|bonus|live)[^)]*\)", " ", raw, flags=re.I)
    txt = re.sub(r"\[[^\]]*\]", " ", txt)
    txt = txt.replace("_", " ")
    txt = re.sub(r"\b(320\s*kbps|256\s*kbps|192\s*kbps|128\s*kbps|flac|wav|mp3|lossless|hi-?res)\b", " ", txt, flags=re.I)
    return re.sub(r"\s+", " ", txt).strip()


def get_app_dir() -> Path:
    if getattr(sys, "frozen", False):
        return Path(sys.executable).resolve().parent
    return Path(__file__).resolve().parent


DATA_FILE = get_app_dir() / "library_data.json"


def format_time_sec(seconds: float) -> str:
    if not seconds or seconds < 0 or math.isnan(seconds):
        return "0:00"
    total = int(seconds)
    return f"{total // 60}:{total % 60:02d}"


def format_size_bytes(size_bytes: int) -> str:
    mb = size_bytes / (1024 * 1024)
    return f"{mb:.0f} MB" if mb >= 100 else f"{mb:.1f} MB"


def is_path_in_folder(file_path: str, folder_path: str) -> bool:
    try:
        fp = os.path.normcase(os.path.abspath(file_path))
        dp = os.path.normcase(os.path.abspath(folder_path))
        return os.path.commonpath([fp, dp]) == dp
    except Exception:
        return False


def reveal_in_explorer(file_path: str) -> None:
    norm = os.path.normpath(file_path)
    if not os.path.exists(norm):
        return
    try:
        if os.name == "nt":
            subprocess.Popen(["explorer", f"/select,{norm}"])
        elif sys.platform == "darwin":
            subprocess.Popen(["open", "-R", norm])
        else:
            subprocess.Popen(["xdg-open", str(Path(norm).parent)])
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


def _first_str(val, default: str = "") -> str:
    if isinstance(val, list) and val:
        return str(val[0]).strip()
    if val is not None:
        return str(val).strip()
    return default


def read_track_meta(file_path: str) -> TrackMeta:
    p = Path(file_path)
    size_bytes = p.stat().st_size if p.exists() else 0
    title = p.stem
    artist = "Неизвестный исполнитель"
    album = "Неизвестный альбом"
    album_artist = ""
    year = ""
    genre = ""
    track_number = ""
    comment = ""
    fmt = p.suffix.lstrip(".").upper() or "AUDIO"
    bitrate_kbps = 0
    sample_rate = 44100
    duration_sec = 0.0

    if mutagen is not None:
        try:
            audio = mutagen.File(file_path, easy=True)
            if audio is not None:
                if audio.tags:
                    title = _first_str(audio.tags.get("title"), title) or title
                    artist = _first_str(audio.tags.get("artist"), artist) or artist
                    album = _first_str(audio.tags.get("album"), album) or album
                    album_artist = _first_str(audio.tags.get("albumartist"), "")
                    year = _first_str(audio.tags.get("date"), "")[:4]
                    genre = _first_str(audio.tags.get("genre"), "")
                    track_number = _first_str(audio.tags.get("tracknumber"), "")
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
                for t in tags.values():
                    if t.FrameID == "COMM" and t.text:
                        comment = str(t.text[0]).strip()
                        break
            elif ext == ".flac":
                fl = FLAC(file_path)
                if fl.tags:
                    if not album_artist:
                        album_artist = _first_str(fl.tags.get("ALBUMARTIST"), "")
                    if not comment:
                        comment = _first_str(fl.tags.get("COMMENT"), "")
            elif ext in {".m4a", ".mp4", ".aac"}:
                mp = MP4(file_path)
                if mp.tags:
                    if not album_artist:
                        album_artist = _first_str(mp.tags.get("aART"), "")
                    if not comment:
                        comment = _first_str(mp.tags.get("\xa9cmt"), "")
        except Exception:
            pass

    if bitrate_kbps == 0 and duration_sec > 0 and size_bytes > 0:
        bitrate_kbps = int(round((size_bytes * 8) / duration_sec / 1000))

    return TrackMeta(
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
    )


def extract_cover_bytes(file_path: str) -> Optional[bytes]:
    if mutagen is None:
        return None
    try:
        ext = Path(file_path).suffix.lower()
        if ext == ".mp3":
            tags = ID3(file_path)
            for tag in tags.values():
                if tag.FrameID == "APIC":
                    return bytes(tag.data)
        elif ext == ".flac":
            audio = FLAC(file_path)
            if audio.pictures:
                return bytes(audio.pictures[0].data)
        elif ext in {".m4a", ".mp4", ".aac"}:
            audio = MP4(file_path)
            if audio.tags and "covr" in audio.tags and audio.tags["covr"]:
                return bytes(audio.tags["covr"][0])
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
    fallback.fill(QColor("#1a2029"))
    painter = QPainter(fallback)
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    painter.setPen(QColor("#526074"))
    painter.setFont(QFont("Segoe UI", max(10, int(size * 0.42))))
    painter.drawText(fallback.rect(), Qt.AlignmentFlag.AlignCenter, "♪")
    painter.end()
    return fallback


def extract_cover_pixmap(file_path: str, size: int = 44) -> QPixmap:
    return make_cover_pixmap(extract_cover_bytes(file_path), size)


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
        self.apply_tags_chk = QCheckBox("Подтянуть также все теги (название, альбом, год, жанр)")
        self.apply_tags_chk.setChecked(apply_tags_default)
        self.apply_tags_chk.toggled.connect(self._update_use_btn_text)
        footer.addWidget(self.apply_tags_chk)
        footer.addStretch()

        cancel_btn = QPushButton("Отмена")
        cancel_btn.setObjectName("DarkBtn")
        cancel_btn.setMinimumHeight(36)
        cancel_btn.clicked.connect(self.reject)

        self.use_btn = QPushButton("✓  Использовать обложку и теги")
        self.use_btn.setObjectName("BlueBtn")
        self.use_btn.setMinimumHeight(36)
        self.use_btn.setEnabled(False)
        self.use_btn.clicked.connect(self._accept_selected)

        footer.addWidget(cancel_btn)
        footer.addWidget(self.use_btn)
        lay.addLayout(footer)
        self._update_use_btn_text(apply_tags_default)

        self._start_search(title, artist, album)

    def _update_use_btn_text(self, checked: bool) -> None:
        self.apply_tags = checked
        self.use_btn.setText("✓  Использовать обложку и теги" if checked else "✓  Использовать обложку")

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
            img_lbl.setText("♪")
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
        pick_file_btn = QPushButton("✎  Свой файл")
        pick_file_btn.setObjectName("DarkBtn")
        pick_file_btn.clicked.connect(self._pick_local_cover)

        find_cover_btn = QPushButton("☁  Выбрать обложку")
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

        self.fetch_btn = QPushButton("☁  Загрузить теги и обложки")
        self.fetch_btn.setMinimumHeight(40)
        self.fetch_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.fetch_btn.setStyleSheet(
            "QPushButton { background-color: #0d8df0; color: white; border: none; border-radius: 8px; "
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
        self.ed_genre = QLineEdit(meta.genre)
        self.ed_track = QLineEdit(meta.track_number)
        self.ed_comment = QLineEdit(meta.comment)

        for label_text, widget in [
            ("Название трека", self.ed_title),
            ("Альбом", self.ed_album),
            ("Исполнитель", self.ed_artist),
            ("Исполнитель альбома", self.ed_album_artist),
            ("Год", self.ed_year),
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
                if it.get("genre"):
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
        creationflags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=creationflags)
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

    def __init__(self, meta: TrackMeta):
        super().__init__()
        self.meta = meta
        self._cancelled = False

    def cancel(self) -> None:
        self._cancelled = True

    def run(self) -> None:
        try:
            target_sr = 44100 if self.meta.sample_rate <= 44100 else 48000
            samples, sr = decode_audio_mono(self.meta.path, target_sr=target_sr, max_seconds=60)
            if self._cancelled:
                return

            n_fft = 2048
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


def slice_mp3_lossless(src_path: str, keep_ranges: List[Tuple[float, float]], out_path: str) -> int:
    data = Path(src_path).read_bytes()
    id3v2, frames, id3v1 = parse_mp3_frames(data)
    if not frames:
        raise RuntimeError("Не удалось разобрать MPEG-фреймы MP3-файла.")
    keeps = merge_ranges(keep_ranges)
    if not keeps:
        raise RuntimeError("После обрезки не осталось аудиоданных.")
    kept_chunks: List[bytes] = []
    frame_count = 0
    k_idx = 0
    for off, flen, fs, fe in frames:
        mid = 0.5 * (fs + fe)
        while k_idx < len(keeps) and keeps[k_idx][1] < mid:
            k_idx += 1
        if k_idx < len(keeps) and keeps[k_idx][0] <= mid <= keeps[k_idx][1]:
            kept_chunks.append(data[off:off + flen])
            frame_count += 1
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
    threshold_db: float = -40.0,
    min_silence_ms: int = 260,
    keep_pad_ms: int = 38,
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
    fade_n = max(8, int(sr * 0.008))  # 8ms cosine declick
    chunks = []
    for a, b in merge_ranges(keep_ranges):
        i0 = max(0, min(arr.shape[0], int(round(a * sr))))
        i1 = max(i0, min(arr.shape[0], int(round(b * sr))))
        if i1 <= i0:
            continue
        seg = arr[i0:i1].copy()
        fn = min(fade_n, seg.shape[0] // 2)
        if fn > 1:
            ramp = (0.5 - 0.5 * np.cos(np.linspace(0.0, math.pi, fn, dtype=np.float32))).reshape(-1, 1)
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


def export_cut_audio(src_path: str, keep_ranges: List[Tuple[float, float]], out_path: str) -> None:
    ext = Path(src_path).suffix.lower()
    if ext == ".mp3":
        slice_mp3_lossless(src_path, keep_ranges, out_path)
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
            res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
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
            res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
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
        self.sel_start: float = 0.0
        self.sel_end: float = 0.0
        self.zoom: float = 1.0
        self.scroll_frac: float = 0.0
        self.playhead_sec: float = -1.0
        self.status_message: str = ""
        self._dragging = False
        self._drag_anchor = 0.0

    def visible_duration(self) -> float:
        return self.total_dur / max(1.0, self.zoom)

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

    def set_data(self, peaks: np.ndarray, total_dur: float, keep_ranges: List[Tuple[float, float]]) -> None:
        self.peaks = peaks
        self.total_dur = total_dur
        self.keep_ranges = list(keep_ranges)
        eff = self.effective_duration()
        self.sel_start = 0.0
        self.sel_end = eff
        self.status_message = ""
        self.update()

    def set_keep_ranges(self, keep_ranges: List[Tuple[float, float]], clamp_sel: bool = True) -> None:
        self.keep_ranges = list(keep_ranges)
        eff = self.effective_duration()
        if clamp_sel:
            self.sel_start = max(0.0, min(eff, self.sel_start))
            self.sel_end = max(self.sel_start, min(eff, self.sel_end))
            if self.sel_end - self.sel_start < 0.01:
                self.sel_start = 0.0
                self.sel_end = eff
        self.update()

    def set_selection(self, s: float, e: float) -> None:
        eff = self.effective_duration()
        a, b = min(s, e), max(s, e)
        self.sel_start = max(0.0, min(eff, a))
        self.sel_end = max(self.sel_start, min(eff, b))
        self.update()

    def set_zoom(self, zoom: float) -> None:
        self.zoom = max(1.0, min(32.0, zoom))
        if self.zoom <= 1.001:
            self.scroll_frac = 0.0
        self.update()

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton and self.effective_duration() > 0:
            self._dragging = True
            self._drag_anchor = self._x_to_sec(event.position().x())
            self.sel_start = self._drag_anchor
            self.sel_end = self._drag_anchor
            self.selectionChanged.emit(self.sel_start, self.sel_end)
            self.setFocus()
            self.update()

    def mouseMoveEvent(self, event) -> None:
        if self._dragging and self.effective_duration() > 0:
            cur = self._x_to_sec(event.position().x())
            self.sel_start = min(self._drag_anchor, cur)
            self.sel_end = max(self._drag_anchor, cur)
            self.selectionChanged.emit(self.sel_start, self.sel_end)
            self.update()

    def mouseReleaseEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            self._dragging = False
            self.update()

    def wheelEvent(self, event) -> None:
        if self.zoom > 1.01:
            delta = event.angleDelta().y() or event.angleDelta().x()
            step = -0.08 if delta > 0 else 0.08
            self.scroll_frac = max(0.0, min(1.0, self.scroll_frac + step))
            self.update()
        else:
            super().wheelEvent(event)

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

        # Selection fill behind waveform
        sx0 = self._sec_to_x(self.sel_start)
        sx1 = self._sec_to_x(self.sel_end)
        if sx1 > sx0 + 1.0:
            p.fillRect(QRectF(sx0, 0, sx1 - sx0, h), QColor(30, 156, 255, 28))

        # Crisp cyan vertical waveform bars mapped through keep_ranges
        v0, v1 = self._view_span()
        n_peaks = self.peaks.size
        src_dur = max(1e-6, self.total_dur)
        pen = QPen(QColor("#1eb4f2"), 1.0)
        p.setPen(pen)

        span = max(1e-6, v1 - v0)
        for px in range(0, w, 1):
            ed_t0 = v0 + (px / float(w)) * span
            ed_t1 = v0 + ((px + 1) / float(w)) * span
            src_t0 = self._map_edited_to_source(ed_t0)
            src_t1 = self._map_edited_to_source(ed_t1)
            i0 = max(0, min(n_peaks - 1, int((src_t0 / src_dur) * n_peaks)))
            i1 = max(i0 + 1, min(n_peaks, int((src_t1 / src_dur) * n_peaks) + 1))
            val = float(np.max(self.peaks[i0:i1]))
            bh = max(1.0, val * amp_h)
            p.drawLine(QPointF(px, cy - bh), QPointF(px, cy + bh))

        # Center baseline subtle line
        p.setPen(QPen(QColor(15, 70, 105, 110), 1.0))
        p.drawLine(QPointF(0, cy), QPointF(w, cy))

        # Red vertical selection markers (matching mp3DirectCut screenshot)
        p.setPen(QPen(QColor("#ff2d4b"), 1.6))
        if 0 <= sx0 <= w:
            p.drawLine(QPointF(sx0, 0), QPointF(sx0, h))
        if 0 <= sx1 <= w:
            p.drawLine(QPointF(sx1, 0), QPointF(sx1, h))

        # Playhead indicator while previewing
        if self.playhead_sec >= 0:
            phx = self._sec_to_x(self.playhead_sec)
            if 0 <= phx <= w:
                p.setPen(QPen(QColor("#ffffff"), 1.5))
                p.drawLine(QPointF(phx, 0), QPointF(phx, h))

        p.end()


class DirectCutPanel(QWidget):
    replaceOriginalRequested = pyqtSignal(str, str)  # (orig_path, temp_cut_path)

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setStyleSheet("background-color: #090c14;")

        self.current_meta: Optional[TrackMeta] = None
        self.samples: np.ndarray = np.zeros(0, dtype=np.float32)
        self.sr: int = 11025
        self.total_dur: float = 0.0
        self.keep_ranges: List[Tuple[float, float]] = []
        self.undo_stack: List[List[Tuple[float, float]]] = []
        self.load_thread: Optional[DirectCutLoadThread] = None
        self._has_edits = False

        # Dedicated preview player
        self.preview_audio = QAudioOutput()
        self.preview_audio.setVolume(0.75)
        self.preview_player = QMediaPlayer()
        self.preview_player.setAudioOutput(self.preview_audio)
        self.preview_player.positionChanged.connect(self._on_preview_pos)
        self._preview_end_ms = 0
        self._preview_playing = False

        self._build_ui()

        # Keyboard shortcuts scoped to DirectCut panel
        sc_del = QShortcut(QKeySequence(Qt.Key.Key_Delete), self)
        sc_del.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
        sc_del.activated.connect(self._delete_selection)

        sc_undo = QShortcut(QKeySequence.StandardKey.Undo, self)
        sc_undo.setContext(Qt.ShortcutContext.WidgetWithChildrenShortcut)
        sc_undo.activated.connect(self._undo)

    def _build_ui(self) -> None:
        lay = QVBoxLayout(self)
        lay.setContentsMargins(10, 8, 10, 8)
        lay.setSpacing(8)

        # Top bar (matches screenshot 2)
        top = QHBoxLayout()
        top.setSpacing(8)

        self.header_lbl = QLabel("mp3DirectCut — выберите трек")
        self.header_lbl.setStyleSheet("color: #1ea7ff; font-size: 13px; font-weight: 600;")
        self.header_lbl.setMinimumWidth(220)
        top.addWidget(self.header_lbl)

        self.btn_cut_silence = QPushButton("Вырезать тишину")
        self.btn_cut_silence.setObjectName("BlueBtn")
        self.btn_cut_silence.setFixedHeight(30)
        self.btn_cut_silence.clicked.connect(self._auto_cut_silence)

        self.btn_declick = QPushButton("Убрать клик")
        self.btn_declick.setObjectName("DarkBtn")
        self.btn_declick.setFixedHeight(30)
        self.btn_declick.clicked.connect(self._declick_edges)

        self.btn_zoom_out = QPushButton("Зум -")
        self.btn_zoom_out.setObjectName("DarkBtn")
        self.btn_zoom_out.setFixedHeight(30)
        self.btn_zoom_out.clicked.connect(lambda: self._adjust_zoom(0.66))

        self.btn_zoom_in = QPushButton("Зум +")
        self.btn_zoom_in.setObjectName("DarkBtn")
        self.btn_zoom_in.setFixedHeight(30)
        self.btn_zoom_in.clicked.connect(lambda: self._adjust_zoom(1.5))

        self.btn_zoom_100 = QPushButton("100%")
        self.btn_zoom_100.setObjectName("DarkBtn")
        self.btn_zoom_100.setFixedHeight(30)
        self.btn_zoom_100.clicked.connect(lambda: self.wave.set_zoom(1.0))

        for btn in [self.btn_cut_silence, self.btn_declick, self.btn_zoom_out, self.btn_zoom_in, self.btn_zoom_100]:
            top.addWidget(btn, 1)

        lay.addLayout(top)

        # Center waveform canvas
        self.wave = DirectCutWaveformWidget()
        self.wave.selectionChanged.connect(self._on_wave_selection_changed)
        lay.addWidget(self.wave, 1)

        # Bottom controls bar (matches screenshot 2)
        bot = QHBoxLayout()
        bot.setSpacing(8)

        self.btn_set_begin = QPushButton("[ Set Begin")
        self.btn_set_begin.setObjectName("DarkBtn")
        self.btn_set_begin.setFixedHeight(30)
        self.btn_set_begin.clicked.connect(self._set_begin_from_playhead)

        self.btn_set_end = QPushButton("Set End ]")
        self.btn_set_end.setObjectName("DarkBtn")
        self.btn_set_end.setFixedHeight(30)
        self.btn_set_end.clicked.connect(self._set_end_from_playhead)

        self.spin_begin = QDoubleSpinBox()
        self.spin_begin.setPrefix("Begin: ")
        self.spin_begin.setSuffix(" s")
        self.spin_begin.setDecimals(3)
        self.spin_begin.setSingleStep(0.1)
        self.spin_begin.setRange(0.0, 36000.0)
        self.spin_begin.setFixedHeight(30)
        self.spin_begin.setStyleSheet(
            "QDoubleSpinBox { background: #141923; border: 1px solid #283140; border-radius: 4px; "
            "color: #dce4ef; padding: 0 8px; }"
        )
        self.spin_begin.valueChanged.connect(self._on_spin_changed)

        self.spin_end = QDoubleSpinBox()
        self.spin_end.setPrefix("End: ")
        self.spin_end.setSuffix(" s")
        self.spin_end.setDecimals(3)
        self.spin_end.setSingleStep(0.1)
        self.spin_end.setRange(0.0, 36000.0)
        self.spin_end.setFixedHeight(30)
        self.spin_end.setStyleSheet(
            "QDoubleSpinBox { background: #141923; border: 1px solid #283140; border-radius: 4px; "
            "color: #dce4ef; padding: 0 8px; }"
        )
        self.spin_end.valueChanged.connect(self._on_spin_changed)

        self.btn_play_sel = QPushButton("Play Selection")
        self.btn_play_sel.setObjectName("DarkBtn")
        self.btn_play_sel.setFixedHeight(30)
        self.btn_play_sel.clicked.connect(self._toggle_play_selection)

        self.btn_delete = QPushButton("Delete (Вырезать)")
        self.btn_delete.setObjectName("DarkBtn")
        self.btn_delete.setFixedHeight(30)
        self.btn_delete.clicked.connect(self._delete_selection)

        self.btn_save = QPushButton("Save Selection")
        self.btn_save.setObjectName("BlueBtn")
        self.btn_save.setFixedHeight(30)
        self.btn_save.clicked.connect(lambda: self._prompt_save(save_edited=self._has_edits))

        for w in [
            self.btn_set_begin, self.btn_set_end,
            self.spin_begin, self.spin_end,
            self.btn_play_sel, self.btn_delete, self.btn_save,
        ]:
            bot.addWidget(w, 1)

        lay.addLayout(bot)

    def stop_preview(self) -> None:
        self._preview_playing = False
        self.preview_player.stop()
        self.wave.playhead_sec = -1.0
        self.btn_play_sel.setText("Play Selection")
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
        self.wave.set_zoom(self.wave.zoom * factor)

    def _set_begin_from_playhead(self) -> None:
        t = self.wave.playhead_sec if self.wave.playhead_sec >= 0 else 0.0
        self.wave.set_selection(t, max(t, self.wave.sel_end))
        self._sync_spins(self.wave.sel_start, self.wave.sel_end)

    def _set_end_from_playhead(self) -> None:
        eff = self.wave.effective_duration()
        t = self.wave.playhead_sec if self.wave.playhead_sec >= 0 else eff
        self.wave.set_selection(min(t, self.wave.sel_start), t)
        self._sync_spins(self.wave.sel_start, self.wave.sel_end)

    def _toggle_play_selection(self) -> None:
        if not self.current_meta:
            return
        if self._preview_playing:
            self.stop_preview()
            return
        src_a = self.wave._map_edited_to_source(self.wave.sel_start)
        src_b = self.wave._map_edited_to_source(self.wave.sel_end)
        if src_b - src_a < 0.05:
            src_a = 0.0
            src_b = self.total_dur
        self._preview_end_ms = int(src_b * 1000)
        self.preview_player.setSource(QUrl.fromLocalFile(self.current_meta.path))
        self.preview_player.setPosition(int(src_a * 1000))
        self.preview_player.play()
        self._preview_playing = True
        self.btn_play_sel.setText("Stop")

    def _on_preview_pos(self, pos_ms: int) -> None:
        if not self._preview_playing:
            return
        if pos_ms >= self._preview_end_ms and self._preview_end_ms > 0:
            self.stop_preview()
            return
        src_t = pos_ms / 1000.0
        acc = 0.0
        ed_t = -1.0
        for a, b in self.keep_ranges:
            if a <= src_t <= b:
                ed_t = acc + (src_t - a)
                break
            acc += (b - a)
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
                sa = snap_declick_sec(self.samples, self.sr, sa, 12.0)
                sb = snap_declick_sec(self.samples, self.sr, sb, 12.0)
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
        if not self.current_meta or not self.keep_ranges:
            return
        a, b = self.wave.sel_start, self.wave.sel_end
        if b - a < 0.03:
            return
        cuts = self._map_edited_range_to_source_cuts(a, b)
        new_keeps = self._subtract_cuts_from_keeps(cuts)
        if not new_keeps:
            QMessageBox.information(self, "Нельзя вырезать всё", "Должен остаться хотя бы небольшой фрагмент трека.")
            return
        self.undo_stack.append(list(self.keep_ranges))
        self.keep_ranges = new_keeps
        self._has_edits = True
        self.wave.set_keep_ranges(self.keep_ranges, clamp_sel=True)
        self._sync_spins(self.wave.sel_start, self.wave.sel_end)
        removed = sum(cb - ca for ca, cb in cuts)
        self.header_lbl.setText(
            f"mp3DirectCut — {self.current_meta.artist} - {self.current_meta.title}  (вырезано {removed:.2f} с · Ctrl+Z отмена)"
        )

    def _undo(self) -> None:
        if not self.undo_stack or not self.current_meta:
            return
        self.keep_ranges = self.undo_stack.pop()
        self._has_edits = len(self.undo_stack) > 0
        self.wave.set_keep_ranges(self.keep_ranges, clamp_sel=True)
        self._sync_spins(self.wave.sel_start, self.wave.sel_end)
        self.header_lbl.setText(f"mp3DirectCut — {self.current_meta.artist} - {self.current_meta.title}")

    def _declick_edges(self) -> None:
        if not self.current_meta or self.samples.size == 0:
            return
        # Snap all internal keep_range boundaries and active selection to quietest zero-crossings
        snapped_keeps: List[Tuple[float, float]] = []
        for a, b in self.keep_ranges:
            sa = 0.0 if a <= 0.01 else snap_declick_sec(self.samples, self.sr, a, 16.0)
            sb = self.total_dur if b >= self.total_dur - 0.01 else snap_declick_sec(self.samples, self.sr, b, 16.0)
            if sb - sa > 0.02:
                snapped_keeps.append((sa, sb))
        if snapped_keeps:
            self.keep_ranges = merge_ranges(snapped_keeps)
            self.wave.set_keep_ranges(self.keep_ranges, clamp_sel=False)
        sa = snap_declick_sec(self.samples, self.sr, self.wave._map_edited_to_source(self.wave.sel_start), 16.0)
        sb = snap_declick_sec(self.samples, self.sr, self.wave._map_edited_to_source(self.wave.sel_end), 16.0)
        self.header_lbl.setText(
            f"mp3DirectCut — {self.current_meta.artist} - {self.current_meta.title}  (границы выровнены по нулю: {sa:.3f}–{sb:.3f} с)"
        )

    def _auto_cut_silence(self) -> None:
        if not self.current_meta or self.samples.size == 0:
            return
        cuts = detect_silence_ranges(self.samples, self.sr, threshold_db=-40.0, min_silence_ms=260, keep_pad_ms=38)
        if not cuts:
            QMessageBox.information(self, "Тишина не найдена", "В этом треке не обнаружено длинных пауз или тишины.")
            return
        new_keeps = invert_cut_ranges(self.total_dur, cuts)
        if not new_keeps:
            QMessageBox.warning(self, "Слишком тихий трек", "Автопоиск отметил весь трек как тишину. Отменено.")
            return
        self.undo_stack.append(list(self.keep_ranges))
        self.keep_ranges = new_keeps
        self._has_edits = True
        self.wave.set_keep_ranges(self.keep_ranges, clamp_sel=True)
        self._sync_spins(0.0, self.wave.effective_duration())
        removed = sum(b - a for a, b in cuts)
        self.header_lbl.setText(
            f"mp3DirectCut — {self.current_meta.artist} - {self.current_meta.title}  (убрано пауз: {len(cuts)}, −{removed:.2f} с)"
        )
        # Immediately prompt where to save (with option to replace original)
        self._prompt_save(save_edited=True, info_text=f"Найдено участков тишины: {len(cuts)} (всего −{removed:.2f} с).\nГраницы выровнены для удаления кликов. Теги и обложка сохранятся без потери качества.")

    def _prompt_save(self, save_edited: bool = True, info_text: str = "") -> None:
        if not self.current_meta:
            return
        if save_edited:
            target_keeps = list(self.keep_ranges)
        else:
            src_a = self.wave._map_edited_to_source(self.wave.sel_start)
            src_b = self.wave._map_edited_to_source(self.wave.sel_end)
            if src_b - src_a < 0.05:
                target_keeps = list(self.keep_ranges)
            else:
                target_keeps = [(src_a, src_b)]

        src = self.current_meta.path
        ext = Path(src).suffix.lower()
        mode_note = "Без перекодирования (потеря качества 0%), теги и обложка сохраняются." if ext == ".mp3" else "С сохранением тегов и обложки."

        box = QMessageBox(self)
        box.setWindowTitle("Куда сохранить файл?")
        box.setIcon(QMessageBox.Icon.Question)
        body = f"{info_text}\n\n" if info_text else ""
        body += f"Файл: {Path(src).name}\n{mode_note}\n\nВыберите действие:"
        box.setText(body)
        btn_replace = box.addButton("Заменить оригинальный файл", QMessageBox.ButtonRole.AcceptRole)
        btn_copy = box.addButton("Сохранить как копию...", QMessageBox.ButtonRole.ActionRole)
        btn_cancel = box.addButton("Отмена", QMessageBox.ButtonRole.RejectRole)
        box.setDefaultButton(btn_copy)
        box.exec()

        clicked = box.clickedButton()
        if clicked is btn_cancel or clicked is None:
            return

        if clicked is btn_copy:
            default_out = str(Path(src).with_name(f"{Path(src).stem}_cut{ext}"))
            out_path, _ = QFileDialog.getSaveFileName(self, "Сохранить копию", default_out, f"Audio (*{ext});;All (*.*)")
            if not out_path:
                return
            try:
                export_cut_audio(src, target_keeps, out_path)
                QMessageBox.information(self, "Готово", f"Файл сохранён:\n{out_path}")
            except Exception as exc:
                QMessageBox.critical(self, "Ошибка сохранения", str(exc))
            return

        if clicked is btn_replace:
            self.release_file()
            tmp_path = str(Path(src).with_name(f".{Path(src).stem}.tmp_cut{ext}"))
            try:
                export_cut_audio(src, target_keeps, tmp_path)
            except Exception as exc:
                if os.path.exists(tmp_path):
                    try:
                        os.remove(tmp_path)
                    except OSError:
                        pass
                QMessageBox.critical(self, "Ошибка обработки", str(exc))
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
        self.setStyleSheet("background: transparent; border: none;")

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
            border_c = QColor("#1e9cff") if self._hovered else QColor(235, 240, 246, 200)
            p.setPen(QPen(border_c, 1.4))
            p.setBrush(QColor(30, 156, 255, 22) if self._hovered else Qt.BrushStyle.NoBrush)
            p.drawEllipse(QPointF(cx, cy), min(w, h) * 0.5 - 2.0, min(w, h) * 0.5 - 2.0)

            fg = QColor("#1e9cff") if self._hovered else QColor("#eef2f6")
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            if self._kind == "play":
                tri = QPolygonF([
                    QPointF(cx - 3.5, cy - 6.0),
                    QPointF(cx - 3.5, cy + 6.0),
                    QPointF(cx + 6.0, cy),
                ])
                p.drawPolygon(tri)
            else:
                p.drawRoundedRect(QRectF(cx - 4.4, cy - 5.8, 2.8, 11.6), 0.8, 0.8)
                p.drawRoundedRect(QRectF(cx + 1.6, cy - 5.8, 2.8, 11.6), 0.8, 0.8)
            p.end()
            return

        if self._active:
            fg = QColor("#1e9cff")
        elif self._hovered:
            fg = QColor("#ffffff")
        elif self._dimmed:
            fg = QColor("#4a5464")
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
        self.lay.setSpacing(2)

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
            btn.setProperty("active", key == active_key)
            btn.clicked.connect(lambda _, k=key: self.tabClicked.emit(k))
            btn.contextMenuRequested.connect(self.tabContextMenu.emit)
            self.buttons[key] = btn
            self.lay.addWidget(btn)

        self.lay.addSpacing(4)
        self.lay.addWidget(self.add_btn)

    def set_active(self, active_key: str) -> None:
        self.active_key = active_key
        for k, btn in self.buttons.items():
            btn.setProperty("active", k == active_key)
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
        bg = "rgba(30, 156, 255, 0.14)" if is_playing else "#141820"
        bd = "rgba(30, 156, 255, 0.55)" if is_playing else "#1f2631"
        self.setStyleSheet(
            f"QueueItemWidget {{ background-color: {bg}; border: 1px solid {bd}; border-radius: 5px; }}"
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

        rep_text = f"↻ Репит {repeat_step}/{repeat_cnt}" if (is_playing and repeat_cnt > 1) else f"↻ Репит {repeat_cnt}×"
        rep_color = "#1e9cff" if repeat_cnt > 1 else "#8d98a8"
        rep_lbl = QLabel(rep_text)
        rep_lbl.setStyleSheet(
            f"font-size: 11px; font-weight: {'600' if repeat_cnt > 1 else '400'}; color: {rep_color}; background: transparent; border: none;"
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
            "Перетащите треки сюда.\nПовторный сброс того же трека\nувеличит счётчик «Репит».",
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
        if event.mimeData().hasFormat(MIME_TRACKS) or event.source() is self:
            event.acceptProposedAction()
        else:
            super().dragEnterEvent(event)

    def dragMoveEvent(self, event) -> None:
        if event.mimeData().hasFormat(MIME_TRACKS) or event.source() is self:
            event.acceptProposedAction()
        else:
            super().dragMoveEvent(event)

    def dropEvent(self, event) -> None:
        if event.mimeData().hasFormat(MIME_TRACKS):
            try:
                paths = json.loads(bytes(event.mimeData().data(MIME_TRACKS)).decode("utf-8"))
            except Exception:
                paths = []
            if paths:
                row = self.indexAt(event.position().toPoint()).row()
                self.tracksDropped.emit(paths, row)
            event.acceptProposedAction()
            return
        super().dropEvent(event)
        if event.source() is self:
            self.queueReordered.emit()


class CustomSectionDialog(QDialog):
    def __init__(self, parent: QWidget, name: str = "", folder: str = ""):
        super().__init__(parent)
        self.setWindowTitle("Свой раздел по папке")
        self.resize(480, 190)
        self.setStyleSheet("""
            QDialog { background-color: #0e1116; color: #eef1f5; }
            QLineEdit {
                background-color: #141820; border: 1px solid #262e3a;
                border-radius: 5px; padding: 7px 10px; color: #eef1f5;
            }
            QLineEdit:focus { border: 1px solid #1692ff; }
        """)

        lay = QVBoxLayout(self)
        lay.setContentsMargins(20, 18, 20, 18)
        lay.setSpacing(12)

        form = QFormLayout()
        self.ed_folder = QLineEdit(folder)
        self.ed_folder.setPlaceholderText("Укажите путь к папке...")
        browse_btn = QPushButton("Обзор...")
        browse_btn.setObjectName("DarkBtn")
        browse_btn.clicked.connect(self._browse)

        fp_row = QHBoxLayout()
        fp_row.addWidget(self.ed_folder, 1)
        fp_row.addWidget(browse_btn)
        form.addRow("Папка:", fp_row)

        self.ed_name = QLineEdit(name)
        self.ed_name.setPlaceholderText("Например: Саундтреки")
        form.addRow("Название раздела:", self.ed_name)
        lay.addLayout(form)

        btns = QHBoxLayout()
        btns.addStretch()
        cancel_btn = QPushButton("Отмена")
        cancel_btn.setObjectName("DarkBtn")
        cancel_btn.clicked.connect(self.reject)
        ok_btn = QPushButton("Сохранить")
        ok_btn.setObjectName("BlueBtn")
        ok_btn.clicked.connect(self._try_accept)
        btns.addWidget(cancel_btn)
        btns.addWidget(ok_btn)
        lay.addLayout(btns)

    def _browse(self) -> None:
        folder = QFileDialog.getExistingDirectory(self, "Выберите папку для раздела", self.ed_folder.text())
        if folder:
            self.ed_folder.setText(folder)
            if not self.ed_name.text().strip():
                self.ed_name.setText(Path(folder).name)

    def _try_accept(self) -> None:
        folder = self.ed_folder.text().strip()
        if not folder or not os.path.isdir(folder):
            QMessageBox.warning(self, "Папка не найдена", "Укажите существующий путь к папке.")
            return
        if not self.ed_name.text().strip():
            self.ed_name.setText(Path(folder).name)
        self.accept()

    def get_values(self) -> Tuple[str, str]:
        return self.ed_name.text().strip(), os.path.normpath(self.ed_folder.text().strip())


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
        self.tab_order: List[str] = ["tracks", "spek", "directcut", "playlists", "settings"]
        self.active_tab: str = "tracks"
        self.cover_cache: Dict[str, QPixmap] = {}
        self.current_index = -1
        self.current_playing_path: Optional[str] = None
        self.scale_mode = "medium"
        self.shuffle_enabled = False
        self.repeat_target = 0  # 0 = off, 1..99 = count, -1 = infinite (∞)
        self.repeat_step = 0
        self.is_muted = False
        self.last_volume = 75
        self._seek_lock_until = 0.0
        self._seek_gen = 0
        self.analyze_thread: Optional[SpekAnalyzeThread] = None

        self.audio_output = QAudioOutput()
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
        self._rebuild_nav()
        self._switch_view(self.active_tab)
        self._refresh_table()

    def _apply_styles(self) -> None:
        self.setStyleSheet("""
            QMainWindow, QWidget {
                background-color: #0c0e11;
                color: #eef1f5;
                font-family: "Segoe UI", Arial, sans-serif;
                font-size: 13px;
            }
            QPushButton#LogoBtn {
                background-color: #0d8df0;
                color: white;
                border: none;
                border-radius: 6px;
                font-size: 18px;
                font-weight: 700;
                min-width: 42px;
                max-width: 42px;
                min-height: 28px;
                max-height: 28px;
            }
            QPushButton#NavTab {
                background: transparent;
                color: #8f9aab;
                border: none;
                border-bottom: 2px solid transparent;
                padding: 8px 10px;
                font-size: 11px;
                font-weight: 600;
                letter-spacing: 0.4px;
            }
            QPushButton#NavTab:hover { color: #ffffff; }
            QPushButton#NavTab[active="true"] {
                color: #ffffff;
                border-bottom: 2px solid #1692ff;
            }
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
                background-color: #0d8df0;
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
                background-color: #0d8df0;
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
            QTableWidget {
                background-color: #0f1216;
                border: none;
                gridline-color: transparent;
                selection-background-color: #0d8df0;
                selection-color: #ffffff;
                outline: none;
            }
            QTableWidget::item {
                padding: 4px 8px;
                border-bottom: 1px solid #161a20;
            }
            QHeaderView::section {
                background-color: #0f1216;
                color: #9ba5b4;
                border: none;
                border-bottom: 1px solid #1f252e;
                padding: 8px;
                font-size: 12px;
                font-weight: 600;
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
                background-color: #0d8df0;
                color: #ffffff;
            }
            QMenu {
                background-color: #141922;
                border: 1px solid #262e3a;
                border-radius: 6px;
                padding: 4px;
                color: #eef1f5;
            }
            QMenu::item {
                padding: 7px 16px;
                border-radius: 4px;
            }
            QMenu::item:selected {
                background-color: #0d8df0;
                color: white;
            }
            QScrollBar:vertical { background: transparent; width: 6px; margin: 0; }
            QScrollBar::handle:vertical { background: #2b323d; border-radius: 3px; min-height: 24px; }
            QScrollBar::handle:vertical:hover { background: #3f4b5e; }
            QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical,
            QScrollBar::add-page:vertical, QScrollBar::sub-page:vertical { height: 0; background: transparent; }
            QScrollBar:horizontal { background: transparent; height: 6px; margin: 0; }
            QScrollBar::handle:horizontal { background: #2b323d; border-radius: 3px; min-width: 24px; }
            QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal,
            QScrollBar::add-page:horizontal, QScrollBar::sub-page:horizontal { width: 0; background: transparent; }
        """)

    def _build_ui(self) -> None:
        root = QWidget()
        self.setCentralWidget(root)
        main_layout = QVBoxLayout(root)
        main_layout.setContentsMargins(0, 0, 0, 0)
        main_layout.setSpacing(0)

        top_bar = QFrame()
        top_bar.setFixedHeight(48)
        top_bar.setStyleSheet("background-color: #090b0e; border-bottom: 1px solid #1b2028;")
        tb = QHBoxLayout(top_bar)
        tb.setContentsMargins(12, 0, 12, 0)
        tb.setSpacing(8)

        logo = QPushButton("d")
        logo.setObjectName("LogoBtn")
        logo.clicked.connect(lambda: self._switch_view("tracks"))
        tb.addWidget(logo)

        self.nav_bar = DraggableNavBar()
        self.nav_bar.tabClicked.connect(self._switch_view)
        self.nav_bar.tabOrderChanged.connect(self._on_tab_order_changed)
        self.nav_bar.addSectionClicked.connect(self._create_custom_section)
        self.nav_bar.tabContextMenu.connect(self._on_tab_context_menu)
        tb.addWidget(self.nav_bar)

        tb.addStretch()

        self.search_input = QLineEdit()
        self.search_input.setObjectName("SearchBox")
        self.search_input.setPlaceholderText("Поиск по трекам...")
        self.search_input.textChanged.connect(self._refresh_table)
        tb.addWidget(self.search_input)

        add_folder_btn = QPushButton("+ Папка")
        add_folder_btn.setObjectName("BlueBtn")
        add_folder_btn.clicked.connect(self._add_folder)
        tb.addWidget(add_folder_btn)

        add_files_btn = QPushButton("+ Файлы")
        add_files_btn.setObjectName("DarkBtn")
        add_files_btn.clicked.connect(self._add_files)
        tb.addWidget(add_files_btn)

        main_layout.addWidget(top_bar)

        self.tracks_panel = self._create_tracks_panel()
        self.spek_panel = self._create_spek_panel()
        self.playlists_panel = self._create_playlists_panel()
        self.settings_panel = self._create_settings_panel()
        self.directcut_panel = DirectCutPanel()
        self.directcut_panel.replaceOriginalRequested.connect(self._replace_original_cut)

        self.stack = QStackedWidget()
        self.stack.addWidget(self.tracks_panel)
        self.stack.addWidget(self.spek_panel)
        self.stack.addWidget(self.playlists_panel)
        self.stack.addWidget(self.settings_panel)
        self.stack.addWidget(self.directcut_panel)
        main_layout.addWidget(self.stack, 1)

        self.seek_slider = MinimalSeekSlider(Qt.Orientation.Horizontal)
        self.seek_slider.setRange(0, 1000)
        self.seek_slider.setFixedHeight(12)
        self.seek_slider.seekRequested.connect(self._seek_to)
        main_layout.addWidget(self.seek_slider)

        bottom = QFrame()
        bottom.setFixedHeight(66)
        bottom.setStyleSheet("background-color: #090b0e;")
        bl = QHBoxLayout(bottom)
        bl.setContentsMargins(14, 4, 14, 8)
        bl.setSpacing(14)

        self.now_cover = QLabel()
        self.now_cover.setFixedSize(46, 46)
        self.now_cover.setStyleSheet("background: #1a1f27; border-radius: 3px;")
        bl.addWidget(self.now_cover)

        title_col = QVBoxLayout()
        title_col.setSpacing(1)
        self.now_title = QLabel("Выберите трек")
        self.now_title.setStyleSheet("font-size: 13px; font-weight: 600; color: #ffffff;")
        self.now_artist = QLabel("Добавьте папку или аудиофайлы")
        self.now_artist.setStyleSheet("font-size: 12px; color: #8b95a5;")
        title_col.addWidget(self.now_title)
        title_col.addWidget(self.now_artist)
        bl.addLayout(title_col, 1)

        ctrl = QHBoxLayout()
        ctrl.setSpacing(6)
        self.repeat_off_btn = TransportIconButton("repeat_off", 32)
        self.repeat_off_btn.setToolTip("Отключить повтор")
        self.repeat_btn = TransportIconButton("repeat", 32)
        self.repeat_btn.setToolTip("Повтор трека (на 10-е нажатие — ввод числа, 100+ = ∞)")
        self.prev_btn = TransportIconButton("prev", 32)
        self.play_btn = TransportIconButton("play", 38)
        self.next_btn = TransportIconButton("next", 32)
        self.shuffle_btn = TransportIconButton("shuffle", 32)
        self.repeat_off_btn.clicked.connect(self._disable_repeat)
        self.repeat_btn.clicked.connect(self._bump_repeat)
        self.prev_btn.clicked.connect(self._prev_track)
        self.play_btn.clicked.connect(self._toggle_play)
        self.next_btn.clicked.connect(self._next_track)
        self.shuffle_btn.clicked.connect(self._toggle_shuffle)
        for b in [self.repeat_off_btn, self.repeat_btn, self.prev_btn, self.play_btn, self.next_btn, self.shuffle_btn]:
            ctrl.addWidget(b)
        bl.addLayout(ctrl)
        self._update_repeat_buttons()

        bl.addStretch(1)

        self.time_label = QLabel("0:00 / 0:00")
        self.time_label.setStyleSheet("font-family: Consolas, monospace; font-size: 12px; color: #aeb7c4;")
        bl.addWidget(self.time_label)

        self.vol_btn = TransportIconButton("volume", 28)
        self.vol_btn.clicked.connect(self._toggle_mute)
        bl.addWidget(self.vol_btn)

        self.vol_slider = MinimalSeekSlider(Qt.Orientation.Horizontal)
        self.vol_slider.setRange(0, 100)
        self.vol_slider.setValue(75)
        self.vol_slider.setFixedSize(96, 12)
        self.vol_slider.valueChanged.connect(self._on_volume_changed)
        self.vol_slider.seekRequested.connect(self._on_volume_changed)
        bl.addWidget(self.vol_slider)

        main_layout.addWidget(bottom)

    def _create_spek_panel(self) -> QWidget:
        panel = QWidget()
        panel.setStyleSheet("background-color: #14171c;")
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

        toolbar = QHBoxLayout()
        self.count_label = QLabel("0 Треков")
        self.count_label.setStyleSheet("font-size: 14px; font-weight: 600; color: #dce3ed;")
        toolbar.addWidget(self.count_label)

        self.section_path_lbl = QLabel("")
        self.section_path_lbl.setStyleSheet("color: #6d798b; font-size: 12px; margin-left: 8px;")
        toolbar.addWidget(self.section_path_lbl)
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

        self.sort_combo = QComboBox()
        self.sort_combo.addItems(["Своя сортировка", "По названию (А–Я)", "По исполнителю", "По качеству", "По размеру"])
        self.sort_combo.setCurrentIndex(1)
        self.sort_combo.setStyleSheet("background: #161a20; border: 1px solid #262c36; padding: 5px 10px;")
        self.sort_combo.currentIndexChanged.connect(self._refresh_table)
        toolbar.addWidget(self.sort_combo)
        ll.addLayout(toolbar)

        self.table = TrackTableWidget(self._paths_for_rows)
        self.table.setColumnCount(5)
        self.table.setHorizontalHeaderLabels(["Название", "Исполнитель", "Качество", "Размер", "Время"])
        self.table.verticalHeader().setVisible(False)
        hdr = self.table.horizontalHeader()
        hdr.setSectionResizeMode(0, QHeaderView.ResizeMode.Stretch)
        hdr.setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        hdr.setSectionResizeMode(2, QHeaderView.ResizeMode.ResizeToContents)
        hdr.setSectionResizeMode(3, QHeaderView.ResizeMode.ResizeToContents)
        hdr.setSectionResizeMode(4, QHeaderView.ResizeMode.ResizeToContents)
        self.table.cellDoubleClicked.connect(self._on_row_double_click)
        self.table.cellClicked.connect(self._on_row_click)
        self.table.rowReordered.connect(self._on_track_row_reordered)
        self.table.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.table.customContextMenuRequested.connect(self._on_table_context_menu)
        ll.addWidget(self.table, 1)

        footer = QHBoxLayout()
        self.summary_size = QLabel("0 MB")
        self.summary_size.setStyleSheet("color: #8b95a5; font-family: Consolas, monospace;")
        self.summary_time = QLabel("0 min")
        self.summary_time.setStyleSheet("color: #8b95a5; font-family: Consolas, monospace;")
        footer.addWidget(self.summary_size)
        footer.addStretch()
        footer.addWidget(self.summary_time)
        ll.addLayout(footer)

        outer.addWidget(left, 1)

        side = QFrame()
        side.setFixedWidth(256)
        side.setStyleSheet("background-color: #101318; border-left: 1px solid #1d222b;")
        sl = QVBoxLayout(side)
        sl.setContentsMargins(12, 12, 12, 12)
        sl.setSpacing(10)

        p_title = QLabel("Playlist")
        p_title.setStyleSheet("font-size: 16px; font-weight: 500; color: #eef1f5;")
        sl.addWidget(p_title)

        self.queue_list = PlaylistQueueWidget()
        self.queue_list.itemClicked.connect(self._play_queue_item)
        self.queue_list.tracksDropped.connect(self._on_tracks_dropped_to_queue)
        self.queue_list.queueReordered.connect(self._sync_queue_from_widget)
        self.queue_list.deleteSelectedRequested.connect(self._delete_selected_queue_item)
        self.queue_list.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.queue_list.customContextMenuRequested.connect(self._on_queue_context_menu)
        sl.addWidget(self.queue_list, 1)

        btn_row = QHBoxLayout()
        btn_row.setSpacing(8)
        save_btn = QPushButton("Сохранить")
        save_btn.setObjectName("BlueBtn")
        save_btn.setMinimumHeight(32)
        save_btn.clicked.connect(self._save_playlist)
        clear_btn = QPushButton("Очистить")
        clear_btn.setObjectName("DarkBtn")
        clear_btn.setMinimumHeight(32)
        clear_btn.clicked.connect(self._clear_queue)
        btn_row.addWidget(save_btn, 1)
        btn_row.addWidget(clear_btn, 1)
        sl.addLayout(btn_row)

        outer.addWidget(side)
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

    def _create_settings_panel(self) -> QWidget:
        w = QWidget()
        lay = QVBoxLayout(w)
        lay.setContentsMargins(24, 20, 24, 20)
        lay.setSpacing(12)
        title = QLabel("Настройки библиотеки")
        title.setStyleSheet("font-size: 20px; font-weight: 600;")
        lay.addWidget(title)
        info = QLabel(
            "Движок звука: встроенный PyQt6 QtMultimedia (без VLC).\n"
            "Анализатор Spek: NumPy FFT + встроенный imageio-ffmpeg.\n"
            "Теги и обложки: запись через mutagen + поиск в MusicBrainz / Cover Art Archive.\n"
            "Перетаскивайте вкладки сверху мышкой, чтобы менять их порядок. Кнопка «+» создаёт раздел для любой папки."
        )
        info.setStyleSheet("color: #9ba5b4;")
        lay.addWidget(info)
        clear_lib_btn = QPushButton("Очистить список треков")
        clear_lib_btn.setObjectName("DarkBtn")
        clear_lib_btn.setFixedWidth(220)
        clear_lib_btn.clicked.connect(self._clear_library)
        lay.addWidget(clear_lib_btn)
        lay.addStretch()
        return w

    def _tab_label_map(self) -> Dict[str, str]:
        labels = {
            "tracks": "ТРЕКИ",
            "spek": "SPEK",
            "directcut": "DIRECTCUT",
            "playlists": "ПЛЕЙЛИСТЫ",
            "settings": "НАСТРОЙКИ",
        }
        for sec in self.custom_sections:
            labels[sec["id"]] = sec["name"]
        return labels

    def _rebuild_nav(self) -> None:
        labels = self._tab_label_map()
        valid = [k for k in self.tab_order if k in labels]
        for k in labels:
            if k not in valid:
                valid.append(k)
        self.tab_order = valid
        items = [(k, labels[k]) for k in self.tab_order]
        if self.active_tab not in labels:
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
        menu = QMenu(self)
        act_edit = QAction("Изменить название / папку...", self)
        act_del = QAction("Удалить раздел", self)
        chosen = menu.exec([act_edit, act_del], global_pos)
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

    def _switch_view(self, key: str) -> None:
        self.active_tab = key
        self.nav_bar.set_active(key)

        if key != "directcut":
            self.directcut_panel.stop_preview()

        if key == "tracks" or self._find_custom_section(key) is not None:
            self.stack.setCurrentIndex(0)
            self._refresh_table()
        elif key == "spek":
            self.stack.setCurrentIndex(1)
        elif key == "directcut":
            self.stack.setCurrentIndex(4)
            if not self.directcut_panel.current_meta:
                cur_meta = next((t for t in self.tracks if t.path == self.current_playing_path), None)
                if cur_meta:
                    self.directcut_panel.load_track(cur_meta)
                elif self.filtered_tracks:
                    self.directcut_panel.load_track(self.filtered_tracks[0])
        elif key == "playlists":
            self._refresh_saved_playlists()
            self.stack.setCurrentIndex(2)
        elif key == "settings":
            self.stack.setCurrentIndex(3)

    def _set_spek_mode(self, mode: str) -> None:
        self.spectrum_widget.set_mode(mode)
        self.btn_mode_spectrum.setProperty("active", mode == "spectrum")
        self.btn_mode_real.setProperty("active", mode == "real")
        for b in [self.btn_mode_spectrum, self.btn_mode_real]:
            b.style().unpolish(b)
            b.style().polish(b)

    def _set_scale(self, mode: str) -> None:
        self.scale_mode = mode
        for k, b in self.scale_btns.items():
            b.setProperty("active", k == mode)
            b.style().unpolish(b)
            b.style().polish(b)
        self._refresh_table()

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

    def _add_folder(self) -> None:
        folder = QFileDialog.getExistingDirectory(self, "Выберите папку с музыкой")
        if not folder:
            return
        if self._scan_folder_into_library(folder):
            self._save_state()
            self._refresh_table()

    def _add_files(self) -> None:
        files, _ = QFileDialog.getOpenFileNames(
            self,
            "Выберите аудиофайлы",
            "",
            "Audio Files (*.mp3 *.flac *.wav *.m4a *.ogg *.aac *.opus)",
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

    def _paths_for_rows(self, rows: List[int]) -> List[str]:
        return [self.filtered_tracks[r].path for r in rows if 0 <= r < len(self.filtered_tracks)]

    def _refresh_table(self) -> None:
        sec = self._find_custom_section(self.active_tab)
        if sec is not None:
            pool = [t for t in self.tracks if is_path_in_folder(t.path, sec["folder"])]
            self.section_path_lbl.setText(sec["folder"])
        else:
            pool = list(self.tracks)
            self.section_path_lbl.setText("")

        q = self.search_input.text().strip().lower()
        items = [
            t for t in pool
            if not q or q in t.title.lower() or q in t.artist.lower() or q in t.album.lower()
        ]
        sort_idx = self.sort_combo.currentIndex()
        self.table.allow_internal_reorder = (sort_idx == 0)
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

        self.filtered_tracks = items
        row_h = {"small": 40, "medium": 62, "large": 86}[self.scale_mode]
        icon_sz = {"small": 28, "medium": 48, "large": 72}[self.scale_mode]

        self.table.setRowCount(len(items))
        self.table.setIconSize(QSize(icon_sz, icon_sz))
        total_bytes = 0
        total_sec = 0.0

        for r, t in enumerate(items):
            self.table.setRowHeight(r, row_h)
            total_bytes += t.size_bytes
            total_sec += t.duration_sec

            if t.path not in self.cover_cache:
                self.cover_cache[t.path] = extract_cover_pixmap(t.path, 76)
            title_item = QTableWidgetItem(f"  {t.title}")
            title_item.setIcon(QIcon(self.cover_cache[t.path]))

            artist_item = QTableWidgetItem(t.artist)
            qual_str = f"{t.fmt} {t.bitrate_kbps}k" if t.bitrate_kbps else t.fmt
            qual_item = QTableWidgetItem(qual_str)
            size_item = QTableWidgetItem(format_size_bytes(t.size_bytes))
            dur_item = QTableWidgetItem(format_time_sec(t.duration_sec))
            dur_item.setTextAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)

            self.table.setItem(r, 0, title_item)
            self.table.setItem(r, 1, artist_item)
            self.table.setItem(r, 2, qual_item)
            self.table.setItem(r, 3, size_item)
            self.table.setItem(r, 4, dur_item)

        self.count_label.setText(f"{len(items)} Треков")
        self.summary_size.setText(format_size_bytes(total_bytes))
        self.summary_time.setText(f"{max(0, round(total_sec / 60))} min")

    def _on_table_context_menu(self, pos: QPoint) -> None:
        item = self.table.itemAt(pos)
        if item is None:
            return
        row = item.row()
        if not (0 <= row < len(self.filtered_tracks)):
            return
        meta = self.filtered_tracks[row]

        menu = QMenu(self)
        act_edit = QAction("Редактор тегов и обложки...", self)
        act_spek = QAction("Открыть спектр в SPEK", self)
        act_cut = QAction("Обрезать / убрать тишину...", self)
        act_queue = QAction("Добавить в Playlist", self)
        act_show = QAction("Показать файл в папке", self)
        act_remove = QAction("Удалить из списка", self)

        menu.addAction(act_edit)
        menu.addAction(act_spek)
        menu.addAction(act_cut)
        menu.addAction(act_queue)
        menu.addSeparator()
        menu.addAction(act_show)
        menu.addAction(act_remove)

        chosen = menu.exec(self.table.viewport().mapToGlobal(pos))
        if chosen is act_edit:
            self._open_tag_editor(meta)
        elif chosen is act_spek:
            self._switch_view("spek")
            self._start_spek_analysis(meta)
        elif chosen is act_cut:
            self.directcut_panel.load_track(meta, force=True)
            self._switch_view("directcut")
        elif chosen is act_queue:
            self._add_tracks_to_queue([meta.path], -1)
        elif chosen is act_show:
            reveal_in_explorer(meta.path)
        elif chosen is act_remove:
            self.tracks = [t for t in self.tracks if t.path != meta.path]
            self.queue = [t for t in self.queue if t.path != meta.path]
            self._refresh_queue_widget()
            self._save_state()
            self._refresh_table()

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
            QMessageBox.critical(self, "Ошибка сохранения тегов", str(exc))
            if was_playing_this:
                self.player.setSource(QUrl.fromLocalFile(meta.path))
                self.player.setPosition(saved_pos)
                if was_state_playing:
                    self.player.play()
            return

        self.cover_cache.pop(meta.path, None)
        updated = read_track_meta(meta.path)
        for i, t in enumerate(self.tracks):
            if t.path == meta.path:
                self.tracks[i] = updated
        for i, t in enumerate(self.queue):
            if t.path == meta.path:
                self.queue[i] = updated

        self._refresh_table()
        self._refresh_queue_widget()

        if was_playing_this:
            self.now_title.setText(updated.title)
            self.now_artist.setText(updated.artist)
            pix = extract_cover_pixmap(updated.path, 46)
            self.cover_cache[updated.path] = pix
            self.now_cover.setPixmap(pix)
            self.player.setSource(QUrl.fromLocalFile(updated.path))
            self.player.setPosition(saved_pos)
            if was_state_playing:
                self.player.play()

    def _on_row_click(self, row: int, _col: int) -> None:
        if 0 <= row < len(self.filtered_tracks):
            self._start_spek_analysis(self.filtered_tracks[row])

    def _on_row_double_click(self, row: int, _col: int) -> None:
        if 0 <= row < len(self.filtered_tracks):
            self.current_index = row
            self.play_source = "library"
            t = self.filtered_tracks[row]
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

    def _refresh_queue_widget(self) -> None:
        self.queue_list.clear()
        vw = max(120, self.queue_list.viewport().width() - 4)
        for idx, t in enumerate(self.queue):
            cnt = self.queue_repeat_counts.get(t.path, 1)
            is_playing = self.play_source == "queue" and self.current_playing_path == t.path
            it = QListWidgetItem()
            it.setData(Qt.ItemDataRole.UserRole, t.path)
            it.setSizeHint(QSize(vw, 68))
            card = QueueItemWidget(idx, t, cnt, is_playing, self.playing_repeat_step)
            card.incRepeat.connect(self._inc_queue_repeat)
            card.decRepeat.connect(self._dec_queue_repeat)
            card.removeClicked.connect(self._remove_from_queue)
            self.queue_list.addItem(it)
            self.queue_list.setItemWidget(it, card)
        self.queue_list.update_empty_hint()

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
        menu = QMenu(self)
        act_inc = QAction("Репит +1", self)
        act_dec = QAction("Репит -1", self)
        act_set = QAction("Указать число репитов...", self)
        act_rm = QAction("Убрать из Playlist", self)
        menu.addAction(act_inc)
        menu.addAction(act_dec)
        menu.addAction(act_set)
        menu.addSeparator()
        menu.addAction(act_rm)
        chosen = menu.exec(self.queue_list.viewport().mapToGlobal(pos))
        if chosen is act_inc:
            self.queue_repeat_counts[path] = self.queue_repeat_counts.get(path, 1) + 1
            self._refresh_queue_widget()
        elif chosen is act_dec:
            self.queue_repeat_counts[path] = max(1, self.queue_repeat_counts.get(path, 1) - 1)
            self._refresh_queue_widget()
        elif chosen is act_set:
            cur = self.queue_repeat_counts.get(path, 1)
            val, ok = QInputDialog.getInt(self, "Количество репитов", "Сколько раз подряд играть трек:", cur, 1, 999)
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

    def _play_track(self, meta: TrackMeta, source: str = "library") -> None:
        self.directcut_panel.stop_preview()
        self.play_source = source
        self.repeat_step = 0
        if source == "queue":
            self.playing_repeat_step = 1
        self.current_playing_path = meta.path
        self.player.setSource(QUrl.fromLocalFile(meta.path))
        self.player.play()
        self.now_title.setText(meta.title)
        self.now_artist.setText(meta.artist)
        pix = self.cover_cache.get(meta.path) or extract_cover_pixmap(meta.path, 46)
        self.now_cover.setPixmap(
            pix.scaled(46, 46, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
        )
        self._refresh_queue_widget()
        self._start_spek_analysis(meta)

    def _start_spek_analysis(self, meta: TrackMeta) -> None:
        if self.analyze_thread and self.analyze_thread.isRunning():
            self.analyze_thread.cancel()
            self.analyze_thread.wait(250)
        self.spectrum_widget.set_loading(meta.title)
        self.verdict_banner.setText("Анализ спектра и частоты среза...")
        self.verdict_banner.setStyleSheet(
            "background-color: #222933; color: #dbe2ec; padding: 6px 14px; border-radius: 4px; font-weight: 700; font-size: 12px;"
        )
        self.analyze_thread = SpekAnalyzeThread(meta)
        self.analyze_thread.finished_ok.connect(self._on_spek_ready)
        self.analyze_thread.failed.connect(self._on_spek_failed)
        self.analyze_thread.start()

    def _on_spek_ready(self, _path: str, payload: dict) -> None:
        self.spectrum_widget.set_analysis(payload)
        verdict = payload["verdict"]
        bg = "#4fb837" if verdict == "true" else ("#d93b3b" if verdict == "fake" else "#d99124")
        icon = "✓" if verdict == "true" else ("✕" if verdict == "fake" else "!")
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
            self.player.play()
        elif self.filtered_tracks:
            self.current_index = 0
            self._play_track(self.filtered_tracks[0])

    def _prev_track(self) -> None:
        if self.play_source == "queue" and self.queue:
            idx = next((i for i, q in enumerate(self.queue) if q.path == self.current_playing_path), 0)
            prev_idx = (idx - 1) % len(self.queue)
            self._play_track(self.queue[prev_idx], "queue")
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
            if self.shuffle_enabled and len(self.queue) > 1:
                next_idx = random.randrange(len(self.queue))
            else:
                next_idx = 0 if idx < 0 else (idx + 1) % len(self.queue)
            # Строго порядок пользователя в Playlist (track_number из MP3 не учитывается)
            self._play_track(self.queue[next_idx], "queue")
            return

        if not self.filtered_tracks:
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
            QMessageBox.critical(self, "Не удалось заменить файл", f"Файл занят системой или нет прав:\n{exc}")
            if os.path.exists(tmp_path):
                try:
                    os.remove(tmp_path)
                except OSError:
                    pass
            if was_playing_this:
                self.player.setSource(QUrl.fromLocalFile(orig_path))
            return

        self.cover_cache.pop(orig_path, None)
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
            self.now_title.setText(updated.title)
            self.now_artist.setText(updated.artist)
            self.player.setSource(QUrl.fromLocalFile(updated.path))
            self.player.setPosition(0)
            if was_state_playing:
                self.player.play()
        self.directcut_panel.load_track(updated, force=True)
        QMessageBox.information(self, "Готово", "Оригинальный файл обновлён.\nКачество сохранено без перекодирования, теги и обложка на месте.")

    def _update_repeat_buttons(self) -> None:
        is_on = self.repeat_target != 0
        self.repeat_off_btn.set_active(not is_on)
        self.repeat_off_btn.set_dimmed(is_on)
        self.repeat_btn.set_active(is_on)
        self.repeat_btn.set_dimmed(not is_on)
        if self.repeat_target == -1:
            self.repeat_btn.set_badge("∞")
        elif self.repeat_target > 0:
            self.repeat_btn.set_badge(str(self.repeat_target))
        else:
            self.repeat_btn.set_badge("")

    def _disable_repeat(self) -> None:
        self.repeat_target = 0
        self.repeat_step = 0
        self._update_repeat_buttons()

    def _bump_repeat(self) -> None:
        # 1..9 increments; 10th click (or clicking while ∞) opens custom dialog (100+ = ∞)
        if self.repeat_target == 9 or self.repeat_target == -1:
            cur = 100 if self.repeat_target == -1 else 10
            val, ok = QInputDialog.getInt(
                self,
                "Количество повторов",
                "Введите число повторов (при 100 и выше — бесконечно ∞):",
                cur,
                1,
                999,
            )
            if not ok:
                return
            self.repeat_target = -1 if val >= 100 else val
            self.repeat_step = 0
        elif self.repeat_target < 9:
            self.repeat_target += 1
        self._update_repeat_buttons()

    def _toggle_shuffle(self) -> None:
        self.shuffle_enabled = not self.shuffle_enabled
        self.shuffle_btn.set_active(self.shuffle_enabled)

    def _on_volume_changed(self, v: int) -> None:
        self.is_muted = v == 0
        if v > 0:
            self.last_volume = v
        self.audio_output.setVolume(v / 100.0)
        self.vol_btn.set_kind("mute" if self.is_muted else "volume")

    def _toggle_mute(self) -> None:
        if self.is_muted:
            restore = max(5, self.last_volume)
            self.is_muted = False
            self.vol_slider.setValue(restore)
            self.audio_output.setVolume(restore / 100.0)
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
        self._seek_lock_until = time.perf_counter() + 0.24
        if self.is_muted or self.player.playbackState() != QMediaPlayer.PlaybackState.PlayingState:
            self.player.setPosition(target_ms)
            return

        # Subtle micro-ramp down -> seek -> gentle ramp back up (eliminates harsh cut/pop)
        self._seek_gen += 1
        gen = self._seek_gen
        base_vol = max(0.0, min(1.0, self.vol_slider.value() / 100.0))
        self.audio_output.setVolume(base_vol * 0.16)

        def do_seek() -> None:
            if gen != self._seek_gen:
                return
            self.player.setPosition(target_ms)
            if not self.is_muted:
                self.audio_output.setVolume(base_vol * 0.35)

        def step2() -> None:
            if gen == self._seek_gen and not self.is_muted:
                self.audio_output.setVolume(base_vol * 0.72)

        def step3() -> None:
            if gen == self._seek_gen and not self.is_muted:
                self.audio_output.setVolume(base_vol)

        QTimer.singleShot(16, do_seek)
        QTimer.singleShot(32, step2)
        QTimer.singleShot(48, step3)

    def _on_pos_changed(self, pos: int) -> None:
        if time.perf_counter() < self._seek_lock_until:
            return
        dur = self.player.duration()
        if dur > 0 and not self.seek_slider._dragging:
            self.seek_slider.blockSignals(True)
            self.seek_slider.setValue(int((pos / dur) * 1000))
            self.seek_slider.blockSignals(False)
            self.seek_slider.update()
        self.time_label.setText(f"{format_time_sec(pos / 1000.0)} / {format_time_sec(dur / 1000.0)}")

    def _on_dur_changed(self, dur: int) -> None:
        self.time_label.setText(f"{format_time_sec(self.player.position() / 1000.0)} / {format_time_sec(dur / 1000.0)}")

    def _on_media_status(self, status) -> None:
        if status == QMediaPlayer.MediaStatus.EndOfMedia:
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
        self.spectrum_widget.set_playing(playing)

    def _play_queue_item(self, item: QListWidgetItem) -> None:
        idx = self.queue_list.row(item)
        if 0 <= idx < len(self.queue):
            self._play_track(self.queue[idx], "queue")

    def _save_playlist(self) -> None:
        if not self.queue:
            return
        name, ok = QInputDialog.getText(self, "Сохранить плейлист", "Название плейлиста:")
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

    def _save_state(self) -> None:
        data = {
            "tracks": [t.path for t in self.tracks],
            "playlists": self.playlists,
            "custom_sections": self.custom_sections,
            "custom_orders": self.custom_orders,
            "tab_order": self.tab_order,
        }
        try:
            DATA_FILE.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
        except Exception:
            pass

    def _load_state(self) -> None:
        if not DATA_FILE.exists():
            return
        try:
            raw = json.loads(DATA_FILE.read_text(encoding="utf-8"))
            for p in raw.get("tracks", []):
                if os.path.exists(p):
                    self.tracks.append(read_track_meta(p))
            self.playlists = raw.get("playlists", {})
            self.custom_sections = raw.get("custom_sections", [])
            self.custom_orders = raw.get("custom_orders", {})
            saved_order = raw.get("tab_order")
            if isinstance(saved_order, list) and saved_order:
                self.tab_order = [k for k in saved_order if k != "split"]
                if "directcut" not in self.tab_order:
                    if "spek" in self.tab_order:
                        self.tab_order.insert(self.tab_order.index("spek") + 1, "directcut")
                    else:
                        self.tab_order.append("directcut")
        except Exception:
            pass


def main() -> None:
    app = QApplication(sys.argv)
    app.setStyle("Fusion")
    win = DopamineSpekWindow()
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
