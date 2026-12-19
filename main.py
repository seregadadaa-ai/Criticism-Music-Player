import json
import math
import os
import random
import subprocess
import sys
import wave
from dataclasses import dataclass, asdict
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np
from PyQt6.QtCore import (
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
    QColor,
    QFont,
    QIcon,
    QImage,
    QLinearGradient,
    QPainter,
    QPainterPath,
    QPen,
    QPixmap,
    QPolygonF,
)
from PyQt6.QtMultimedia import QAudioOutput, QMediaPlayer
from PyQt6.QtWidgets import (
    QAbstractItemView,
    QApplication,
    QComboBox,
    QFileDialog,
    QFrame,
    QHBoxLayout,
    QHeaderView,
    QInputDialog,
    QLabel,
    QLineEdit,
    QListWidget,
    QListWidgetItem,
    QMainWindow,
    QMessageBox,
    QPushButton,
    QSizePolicy,
    QSlider,
    QSplitter,
    QStackedWidget,
    QTableWidget,
    QTableWidgetItem,
    QVBoxLayout,
    QWidget,
)

try:
    import mutagen
    from mutagen.flac import FLAC
    from mutagen.id3 import ID3
    from mutagen.mp4 import MP4
except ImportError:
    mutagen = None

try:
    import imageio_ffmpeg
except ImportError:
    imageio_ffmpeg = None


SUPPORTED_EXTS = {".mp3", ".flac", ".wav", ".m4a", ".ogg", ".aac", ".opus", ".wma"}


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


@dataclass
class TrackMeta:
    path: str
    title: str
    artist: str
    album: str
    fmt: str
    bitrate_kbps: int
    sample_rate: int
    size_bytes: int
    duration_sec: float


def read_track_meta(file_path: str) -> TrackMeta:
    p = Path(file_path)
    size_bytes = p.stat().st_size if p.exists() else 0
    title = p.stem
    artist = "Неизвестный исполнитель"
    album = "Неизвестный альбом"
    fmt = p.suffix.lstrip(".").upper() or "AUDIO"
    bitrate_kbps = 0
    sample_rate = 44100
    duration_sec = 0.0

    if mutagen is not None:
        try:
            audio = mutagen.File(file_path, easy=True)
            if audio is not None:
                if audio.tags:
                    title = str(audio.tags.get("title", [title])[0])
                    artist = str(audio.tags.get("artist", [artist])[0])
                    album = str(audio.tags.get("album", [album])[0])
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

    if bitrate_kbps == 0 and duration_sec > 0 and size_bytes > 0:
        bitrate_kbps = int(round((size_bytes * 8) / duration_sec / 1000))

    return TrackMeta(
        path=file_path,
        title=title,
        artist=artist,
        album=album,
        fmt=fmt,
        bitrate_kbps=bitrate_kbps,
        sample_rate=sample_rate,
        size_bytes=size_bytes,
        duration_sec=duration_sec,
    )


def extract_cover_pixmap(file_path: str, size: int = 44) -> QPixmap:
    pix = QPixmap()
    if mutagen is not None:
        try:
            ext = Path(file_path).suffix.lower()
            raw = None
            if ext == ".mp3":
                tags = ID3(file_path)
                for tag in tags.values():
                    if tag.FrameID == "APIC":
                        raw = tag.data
                        break
            elif ext == ".flac":
                audio = FLAC(file_path)
                if audio.pictures:
                    raw = audio.pictures[0].data
            elif ext in {".m4a", ".mp4", ".aac"}:
                audio = MP4(file_path)
                if audio.tags and "covr" in audio.tags and audio.tags["covr"]:
                    raw = bytes(audio.tags["covr"][0])
            if raw:
                pix.loadFromData(raw)
        except Exception:
            pass

    if not pix.isNull():
        return pix.scaled(
            size,
            size,
            Qt.AspectRatioMode.KeepAspectRatioByExpanding,
            Qt.TransformationMode.SmoothTransformation,
        )

    fallback = QPixmap(size, size)
    fallback.fill(QColor("#1c222b"))
    painter = QPainter(fallback)
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    painter.setPen(QColor("#4e5c70"))
    f = QFont("Segoe UI", max(10, int(size * 0.42)))
    painter.setFont(f)
    painter.drawText(fallback.rect(), Qt.AlignmentFlag.AlignCenter, "♪")
    painter.end()
    return fallback


def decode_audio_mono(file_path: str, target_sr: int = 44100, max_seconds: int = 60) -> Tuple[np.ndarray, int]:
    """Декодирует аудиофайл в mono float32 [-1..1] без установки системного VLC/FFmpeg."""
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
    """Классическая палитра Spek: черный -> синий -> циан -> зеленый -> желтый -> красный."""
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
    """Возвращает (verdict_key, headline, detail_text)."""
    is_lossless = meta.fmt in {"FLAC", "WAV", "ALAC", "APE"}
    spec_info = f"({meta.fmt} {meta.bitrate_kbps} kbps • {meta.sample_rate} Hz)"

    if is_lossless:
        if cutoff_khz < 18.5:
            return (
                "fake",
                "FAKE QUALITY",
                f"Похоже на транскод из MP3 (обрезка на {cutoff_khz:.1f} кГц) {spec_info}",
            )
        return (
            "true",
            "TRUE QUALITY",
            f"Честный Lossless (спектр до {cutoff_khz:.1f} кГц) {spec_info}",
        )

    if meta.bitrate_kbps >= 280:
        if cutoff_khz >= 19.3:
            return (
                "true",
                "TRUE QUALITY",
                f"Честные 320 kbps / Lossless (спектр до {cutoff_khz:.1f} кГц) {spec_info}",
            )
        if cutoff_khz < 17.5:
            return (
                "fake",
                "FAKE QUALITY",
                f"Вероятный апскейл из 128 kbps (обрезка на {cutoff_khz:.1f} кГц) {spec_info}",
            )
        return (
            "warn",
            "SUSPECT QUALITY",
            f"Возможный транскод 192–256 kbps (спектр до {cutoff_khz:.1f} кГц) {spec_info}",
        )

    if cutoff_khz < 16.5:
        return (
            "fake",
            "FAKE QUALITY",
            f"Сильный срез частот на {cutoff_khz:.1f} кГц {spec_info}",
        )
    return (
        "warn",
        "MEDIUM QUALITY",
        f"VBR / средний битрейт (спектр до {cutoff_khz:.1f} кГц) {spec_info}",
    )


class SpekAnalyzeThread(QThread):
    finished_ok = pyqtSignal(str, object)
    failed = pyqtSignal(str, str)

    def __init__(self, meta: TrackMeta):
        super().__init__()
        self.meta = meta

    def run(self) -> None:
        try:
            target_sr = 44100 if self.meta.sample_rate <= 44100 else 48000
            samples, sr = decode_audio_mono(self.meta.path, target_sr=target_sr, max_seconds=60)
            n_fft = 2048
            hop = max(512, len(samples) // 320)
            window = np.hanning(n_fft).astype(np.float32)

            frames = []
            for start in range(0, len(samples) - n_fft, hop):
                chunk = samples[start : start + n_fft] * window
                mag = np.abs(np.fft.rfft(chunk)) / (n_fft * 0.5)
                db = 20.0 * np.log10(np.maximum(mag, 1e-6))
                frames.append(db)

            if not frames:
                raise RuntimeError("Слишком короткий файл")

            spec = np.stack(frames, axis=0)  # (time, freq)
            freqs = np.fft.rfftfreq(n_fft, d=1.0 / sr)
            avg_db = np.percentile(spec, 85, axis=0)

            # Определяем реальную границу среза (cutoff) от 22 кГц вниз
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

            # Формируем RGB-изображение для REAL SPECTRUM
            width = min(320, spec.shape[0])
            height = 240
            rgb = np.zeros((height, width, 3), dtype=np.uint8)
            freq_bins = np.linspace(0, spec.shape[1] - 1, height).astype(int)
            time_bins = np.linspace(0, spec.shape[0] - 1, width).astype(int)
            sub = spec[np.ix_(time_bins, freq_bins)]
            norm_mat = np.clip((sub + 96.0) / 86.0, 0.0, 1.0)

            for x in range(width):
                for y in range(height):
                    c = compute_spek_color(float(norm_mat[x, height - 1 - y]))
                    rgb[y, x] = c

            qimg = QImage(rgb.data, width, height, width * 3, QImage.Format.Format_RGB888).copy()

            # Собираем логарифмический профиль (128 точек от 20 Hz до 20 kHz)
            log_freqs = np.geomspace(20.0, 20000.0, 128)
            interp_db = np.interp(log_freqs, freqs, avg_db)
            interp_db = np.clip(interp_db, -96.0, 0.0)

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
            self.finished_ok.emit(self.meta.path, payload)
        except Exception as exc:
            self.failed.emit(self.meta.path, str(exc))


class SpectrumWidget(QWidget):
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setMinimumSize(460, 320)
        self.mode = "spectrum"  # "spectrum" | "real"
        self.data: Optional[dict] = None
        self.trails: List[np.ndarray] = []
        self.current_curve = np.full(128, -90.0, dtype=np.float32)
        self.anim_step = 0
        self.is_playing = False
        self.status_text = "Выберите трек, чтобы увидеть спектрограмму и проверку True / Fake Quality"

        self.anim_timer = QTimer(self)
        self.anim_timer.timeout.connect(self._tick)
        self.anim_timer.start(75)

    def set_mode(self, mode: str) -> None:
        self.mode = mode
        self.update()

    def set_playing(self, playing: bool) -> None:
        self.is_playing = playing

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
        self.trails = [self.current_curve.copy() for _ in range(6)]
        self.anim_step = 0
        self.update()

    def _tick(self) -> None:
        if self.mode != "spectrum" or self.data is None:
            return
        if self.is_playing:
            frames = self.data["frames"]
            raw_freqs = self.data["raw_freqs"]
            log_freqs = self.data["freqs"]
            idx = self.anim_step % len(frames)
            target = np.interp(log_freqs, raw_freqs, frames[idx])
            target = np.clip(target, -96.0, 0.0)
            self.anim_step += 1
        else:
            target = self.data["avg_db"]

        # Сглаживание как в Spek / Dopamine
        self.current_curve = self.current_curve * 0.72 + target * 0.28
        if len(self.trails) >= 6:
            self.trails.pop(0)
        self.trails.append(self.current_curve.copy())
        self.update()

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)

        w, h = self.width(), self.height()
        grad = QLinearGradient(0, 0, w, h)
        grad.setColorAt(0.0, QColor("#1f2326"))
        grad.setColorAt(0.55, QColor("#2b2827"))
        grad.setColorAt(1.0, QColor("#44352f"))
        p.fillRect(self.rect(), grad)

        left, right, top, bottom = 48, 18, 14, 28
        plot_w = max(10, w - left - right)
        plot_h = max(10, h - top - bottom)

        # Лёгкая тёмная подложка области сетки как в веб-версии
        p.fillRect(int(left), int(top), int(plot_w), int(plot_h), QColor(18, 22, 26, 72))

        grid_pen = QPen(QColor(255, 255, 255, 56), 1)
        db_ticks = [0, -12, -24, -36, -48, -60, -72, -84, -96]
        font_mono = QFont("Consolas", 9)
        p.setFont(font_mono)
        for db in db_ticks:
            y = top + ((0 - db) / 96.0) * plot_h
            p.setPen(grid_pen)
            p.drawLine(QPointF(left, y), QPointF(left + plot_w, y))
            p.setPen(QColor(232, 238, 245, 215))
            p.drawText(4, int(y - 8), left - 12, 16, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter, str(db))

        hz_ticks = [
            (20, "20"), (50, "50"), (100, "100"), (200, "200"),
            (500, "500"), (1000, "1k"), (2000, "2k"), (5000, "5k"),
            (10000, "10k"), (20000, "20k"),
        ]
        log_min = math.log10(20.0)
        log_max = math.log10(20000.0)
        for hz, label in hz_ticks:
            nx = (math.log10(hz) - log_min) / (log_max - log_min)
            x = left + nx * plot_w
            p.setPen(QPen(QColor(255, 255, 255, 52), 1))
            p.drawLine(QPointF(x, top), QPointF(x, top + plot_h))
            p.setPen(QColor(232, 238, 245, 215))
            p.drawText(int(x - 18), int(top + plot_h + 6), 36, 18, Qt.AlignmentFlag.AlignCenter, label)

        if self.data is None:
            p.setPen(QColor("#a8b2c0"))
            p.setFont(QFont("Segoe UI", 11))
            p.drawText(left, top, plot_w, plot_h, Qt.AlignmentFlag.AlignCenter, self.status_text)
            p.end()
            return

        if self.mode == "real":
            img: QImage = self.data["image"]
            scaled = img.scaled(
                int(plot_w),
                int(plot_h),
                Qt.AspectRatioMode.IgnoreAspectRatio,
                Qt.TransformationMode.SmoothTransformation,
            )
            p.drawImage(int(left), int(top), scaled)
            cutoff_hz = max(20.0, min(20000.0, self.data["cutoff_khz"] * 1000.0))
            cutoff_y = top + (1.0 - (cutoff_hz / 22050.0)) * plot_h
            p.setPen(QPen(QColor(255, 255, 255, 220), 1.4, Qt.PenStyle.DashLine))
            p.drawLine(QPointF(left, cutoff_y), QPointF(left + plot_w, cutoff_y))
            p.end()
            return

        # Режим SPECTRUM: плавная заливка и мягкие полупрозрачные шлейфы точно как в веб-версии
        freqs = self.data["freqs"]
        xs = [left + ((math.log10(float(f)) - log_min) / (log_max - log_min)) * plot_w for f in freqs]

        def curve_to_pts(vals: np.ndarray) -> List[Tuple[float, float]]:
            # Лёгкое пространственное сглаживание (убирает угловатость и "колхозную" пилу)
            smooth = np.convolve(np.pad(vals, 1, mode="edge"), [0.22, 0.56, 0.22], mode="valid")
            return [(xs[i], top + ((0.0 - float(smooth[i])) / 96.0) * plot_h) for i in range(len(smooth))]

        def build_smooth_path(pts_list: List[Tuple[float, float]]) -> QPainterPath:
            path = QPainterPath()
            if not pts_list:
                return path
            path.moveTo(pts_list[0][0], pts_list[0][1])
            for i in range(1, len(pts_list) - 1):
                mx = (pts_list[i][0] + pts_list[i + 1][0]) * 0.5
                my = (pts_list[i][1] + pts_list[i + 1][1]) * 0.5
                path.quadTo(pts_list[i][0], pts_list[i][1], mx, my)
            path.lineTo(pts_list[-1][0], pts_list[-1][1])
            return path

        pts = curve_to_pts(self.current_curve)
        fill_path = build_smooth_path(pts)
        fill_path.lineTo(left + plot_w, top + plot_h)
        fill_path.lineTo(left, top + plot_h)
        fill_path.closeSubpath()

        fill_grad = QLinearGradient(0, top + plot_h * 0.52, 0, top + plot_h)
        fill_grad.setColorAt(0.0, QColor(30, 206, 255, 208))
        fill_grad.setColorAt(0.55, QColor(18, 152, 212, 132))
        fill_grad.setColorAt(1.0, QColor(16, 98, 140, 44))
        p.fillPath(fill_path, fill_grad)

        # Мягкие цианово-голубые шлейфы без резкой белой обводки
        total_trails = max(1, len(self.trails))
        for t_idx, trail in enumerate(self.trails):
            ratio = (t_idx + 1) / total_trails
            is_last = t_idx == len(self.trails) - 1
            line_path = build_smooth_path(curve_to_pts(trail))
            if is_last:
                color = QColor(165, 238, 255, 190)
                width = 1.35
            else:
                color = QColor(115, 222, 255, int(36 + ratio * 72))
                width = 1.0
            p.setPen(QPen(color, width))
            p.drawPath(line_path)

        p.end()


class ClickSeekSlider(QSlider):
    """Ультратонкий слайдер в стиле Dopamine с мгновенной перемоткой по клику."""

    seekRequested = pyqtSignal(int)

    def __init__(self, orientation=Qt.Orientation.Horizontal, show_thumb_always: bool = True, parent=None):
        super().__init__(orientation, parent)
        self._dragging = False
        self._hovered = False
        self._show_thumb_always = show_thumb_always
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setMouseTracking(True)

    def _value_from_x(self, x: float) -> int:
        pad = 6.0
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
            self.seekRequested.emit(val)
            self.update()
            event.accept()
            return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event) -> None:
        if self._dragging and (event.buttons() & Qt.MouseButton.LeftButton):
            val = self._value_from_x(event.position().x())
            self.setValue(val)
            self.seekRequested.emit(val)
            self.update()
            event.accept()
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton and self._dragging:
            val = self._value_from_x(event.position().x())
            self.setValue(val)
            self.seekRequested.emit(val)
            self._dragging = False
            self.update()
            event.accept()
            return
        super().mouseReleaseEvent(event)

    def paintEvent(self, event) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)

        pad = 6.0
        cy = self.height() * 0.5
        track_h = 3.0
        track_w = max(1.0, self.width() - pad * 2.0)

        rng = max(1, self.maximum() - self.minimum())
        ratio = max(0.0, min(1.0, (self.value() - self.minimum()) / rng))
        fill_w = track_w * ratio
        hx = pad + fill_w

        # Фоновая тонкая линия
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor("#232a34"))
        p.drawRoundedRect(QRectF(pad, cy - track_h * 0.5, track_w, track_h), 1.5, 1.5)

        # Активная синяя полоса
        if fill_w > 0.5:
            p.setBrush(QColor("#239fff"))
            p.drawRoundedRect(QRectF(pad, cy - track_h * 0.5, fill_w, track_h), 1.5, 1.5)

        # Круглая точка ползунка (как в веб-версии)
        if self._show_thumb_always or self._hovered or self._dragging:
            r = 6.0 if (self._hovered or self._dragging) else 5.0
            p.setBrush(QColor(41, 163, 255, 68 if (self._hovered or self._dragging) else 44))
            p.drawEllipse(QPointF(hx, cy), r + 3.0, r + 3.0)
            p.setBrush(QColor("#2ba3ff"))
            p.drawEllipse(QPointF(hx, cy), r, r)

        p.end()


class TransportIconButton(QPushButton):
    """Чистые векторные иконки управления в стиле Dopamine (без эмодзи и рамок)."""

    def __init__(self, icon_kind: str, size: int = 34, parent=None):
        super().__init__(parent)
        self._kind = icon_kind
        self._active = False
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
            border_c = QColor("#24a1ff") if self._hovered else QColor("#e6ebf2")
            fill_c = QColor(36, 161, 255, 24) if self._hovered else QColor("#0c0f14")
            p.setPen(QPen(border_c, 1.8))
            p.setBrush(fill_c)
            r = min(w, h) * 0.5 - 2.0
            p.drawEllipse(QPointF(cx, cy), r, r)

            fg = QColor("#24a1ff") if self._hovered else QColor("#ffffff")
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            if self._kind == "play":
                tri = QPolygonF([
                    QPointF(cx - 4.0, cy - 6.8),
                    QPointF(cx - 4.0, cy + 6.8),
                    QPointF(cx + 6.8, cy),
                ])
                p.drawPolygon(tri)
            else:
                p.drawRoundedRect(QRectF(cx - 5.2, cy - 6.5, 3.6, 13.0), 1.0, 1.0)
                p.drawRoundedRect(QRectF(cx + 1.6, cy - 6.5, 3.6, 13.0), 1.0, 1.0)
            p.end()
            return

        if self._active:
            fg = QColor("#24a1ff")
        elif self._hovered:
            fg = QColor("#ffffff")
        else:
            fg = QColor("#a5afbe")

        if self._kind == "prev":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            p.drawRoundedRect(QRectF(cx - 7.5, cy - 6.0, 2.1, 12.0), 0.6, 0.6)
            tri = QPolygonF([
                QPointF(cx + 6.5, cy - 6.2),
                QPointF(cx + 6.5, cy + 6.2),
                QPointF(cx - 3.6, cy),
            ])
            p.drawPolygon(tri)

        elif self._kind == "next":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            tri = QPolygonF([
                QPointF(cx - 6.5, cy - 6.2),
                QPointF(cx - 6.5, cy + 6.2),
                QPointF(cx + 3.6, cy),
            ])
            p.drawPolygon(tri)
            p.drawRoundedRect(QRectF(cx + 5.4, cy - 6.0, 2.1, 12.0), 0.6, 0.6)

        elif self._kind == "repeat":
            pen = QPen(fg, 1.7, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)
            p.setPen(pen)
            p.setBrush(Qt.BrushStyle.NoBrush)
            path = QPainterPath()
            path.moveTo(cx - 6.5, cy + 0.5)
            path.lineTo(cx - 6.5, cy - 2.0)
            path.quadTo(cx - 6.5, cy - 4.5, cx - 3.8, cy - 4.5)
            path.lineTo(cx + 6.2, cy - 4.5)
            p.drawPath(path)
            p.drawLine(QPointF(cx + 3.8, cy - 7.0), QPointF(cx + 6.5, cy - 4.5))
            p.drawLine(QPointF(cx + 3.8, cy - 2.0), QPointF(cx + 6.5, cy - 4.5))

            path2 = QPainterPath()
            path2.moveTo(cx + 6.5, cy - 0.5)
            path2.lineTo(cx + 6.5, cy + 2.0)
            path2.quadTo(cx + 6.5, cy + 4.5, cx + 3.8, cy + 4.5)
            path2.lineTo(cx - 6.2, cy + 4.5)
            p.drawPath(path2)
            p.drawLine(QPointF(cx - 3.8, cy + 2.0), QPointF(cx - 6.5, cy + 4.5))
            p.drawLine(QPointF(cx - 3.8, cy + 7.0), QPointF(cx - 6.5, cy + 4.5))

        elif self._kind == "shuffle":
            pen = QPen(fg, 1.7, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)
            p.setPen(pen)
            p.setBrush(Qt.BrushStyle.NoBrush)
            p1 = QPainterPath()
            p1.moveTo(cx - 6.8, cy - 4.2)
            p1.lineTo(cx - 2.5, cy - 4.2)
            p1.lineTo(cx + 2.5, cy + 4.2)
            p1.lineTo(cx + 6.5, cy + 4.2)
            p.drawPath(p1)
            p2 = QPainterPath()
            p2.moveTo(cx - 6.8, cy + 4.2)
            p2.lineTo(cx - 2.5, cy + 4.2)
            p2.lineTo(cx + 2.5, cy - 4.2)
            p2.lineTo(cx + 6.5, cy - 4.2)
            p.drawPath(p2)
            p.drawLine(QPointF(cx + 4.2, cy - 6.4), QPointF(cx + 6.7, cy - 4.2))
            p.drawLine(QPointF(cx + 4.2, cy - 2.0), QPointF(cx + 6.7, cy - 4.2))
            p.drawLine(QPointF(cx + 4.2, cy + 2.0), QPointF(cx + 6.7, cy + 4.2))
            p.drawLine(QPointF(cx + 4.2, cy + 6.4), QPointF(cx + 6.7, cy + 4.2))

        elif self._kind in {"volume", "mute"}:
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            poly = QPolygonF([
                QPointF(cx - 6.8, cy - 2.6),
                QPointF(cx - 3.6, cy - 2.6),
                QPointF(cx + 0.5, cy - 6.2),
                QPointF(cx + 0.5, cy + 6.2),
                QPointF(cx - 3.6, cy + 2.6),
                QPointF(cx - 6.8, cy + 2.6),
            ])
            p.drawPolygon(poly)
            pen = QPen(fg, 1.5, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap)
            p.setPen(pen)
            p.setBrush(Qt.BrushStyle.NoBrush)
            if self._kind == "volume":
                p.drawArc(QRectF(cx - 1.5, cy - 3.5, 5.2, 7.0), -60 * 16, 120 * 16)
                p.drawArc(QRectF(cx - 1.0, cy - 6.2, 8.8, 12.4), -60 * 16, 120 * 16)
            else:
                p.drawLine(QPointF(cx + 3.0, cy - 3.0), QPointF(cx + 7.2, cy + 3.0))
                p.drawLine(QPointF(cx + 7.2, cy - 3.0), QPointF(cx + 3.0, cy + 3.0))

        p.end()


class DopamineSpekWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("Dopamine Spek Player")
        self.resize(1380, 820)
        self.setMinimumSize(1020, 620)

        self.tracks: List[TrackMeta] = []
        self.filtered_tracks: List[TrackMeta] = []
        self.queue: List[TrackMeta] = []
        self.playlists: Dict[str, List[str]] = {}
        self.cover_cache: Dict[str, QPixmap] = {}
        self.current_index = -1
        self.scale_mode = "medium"
        self.shuffle_enabled = False
        self.repeat_enabled = False
        self.is_muted = False
        self.last_volume = 75
        self.analyze_thread: Optional[SpekAnalyzeThread] = None

        # Только встроенный движок PyQt6 QtMultimedia (никакого VLC!)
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
                min-width: 44px;
                max-width: 44px;
                min-height: 30px;
                max-height: 30px;
            }
            QPushButton#NavTab {
                background: transparent;
                color: #9ba5b4;
                border: none;
                border-bottom: 2px solid transparent;
                padding: 8px 10px;
                font-size: 11px;
                font-weight: 600;
                letter-spacing: 0.5px;
            }
            QPushButton#NavTab:hover {
                color: #ffffff;
            }
            QPushButton#NavTab[active="true"] {
                color: #ffffff;
                border-bottom: 2px solid #1692ff;
            }
            QLineEdit#SearchBox {
                background-color: #161a20;
                border: 1px solid #262c36;
                border-radius: 4px;
                padding: 5px 10px;
                color: #eef1f5;
                min-width: 210px;
            }
            QPushButton#BlueBtn {
                background-color: #0d8df0;
                color: white;
                border: none;
                border-radius: 3px;
                padding: 7px 14px;
                font-weight: 600;
            }
            QPushButton#BlueBtn:hover { background-color: #219bf7; }
            QPushButton#DarkBtn {
                background-color: #171b22;
                color: #d6dce5;
                border: 1px solid #2a313d;
                border-radius: 3px;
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
                background-color: #22262e;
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
                border-radius: 3px;
                color: #d6dce5;
            }
            QListWidget::item:hover {
                background-color: #171d26;
            }
            QListWidget::item:selected {
                background-color: #0d8df0;
                color: #ffffff;
            }
            QScrollBar:vertical {
                background: transparent;
                width: 6px;
                margin: 0;
            }
            QScrollBar::handle:vertical {
                background: #2b323d;
                border-radius: 3px;
                min-height: 24px;
            }
            QScrollBar::handle:vertical:hover {
                background: #3f4b5e;
            }
            QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical,
            QScrollBar::add-page:vertical, QScrollBar::sub-page:vertical {
                height: 0;
                background: transparent;
            }
            QScrollBar:horizontal {
                background: transparent;
                height: 6px;
                margin: 0;
            }
            QScrollBar::handle:horizontal {
                background: #2b323d;
                border-radius: 3px;
                min-width: 24px;
            }
            QScrollBar::handle:horizontal:hover {
                background: #3f4b5e;
            }
            QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal,
            QScrollBar::add-page:horizontal, QScrollBar::sub-page:horizontal {
                width: 0;
                background: transparent;
            }
        """)

    def _build_ui(self) -> None:
        root = QWidget()
        self.setCentralWidget(root)
        main_layout = QVBoxLayout(root)
        main_layout.setContentsMargins(0, 0, 0, 0)
        main_layout.setSpacing(0)

        # Верхняя панель как в Dopamine
        top_bar = QFrame()
        top_bar.setFixedHeight(48)
        top_bar.setStyleSheet("background-color: #090b0e; border-bottom: 1px solid #1b2028;")
        tb = QHBoxLayout(top_bar)
        tb.setContentsMargins(12, 0, 12, 0)
        tb.setSpacing(6)

        logo = QPushButton("d")
        logo.setObjectName("LogoBtn")
        logo.clicked.connect(lambda: self._switch_view("split"))
        tb.addWidget(logo)

        self.nav_buttons: Dict[str, QPushButton] = {}
        tabs = [
            ("split", "SPEK + ТРЕКИ"),
            ("tracks", "ТРЕКИ"),
            ("spek", "SPEK"),
            ("playlists", "ПЛЕЙЛИСТЫ"),
            ("settings", "НАСТРОЙКИ"),
        ]
        for key, label in tabs:
            btn = QPushButton(label)
            btn.setObjectName("NavTab")
            btn.setProperty("active", key == "split")
            btn.clicked.connect(lambda _, k=key: self._switch_view(k))
            self.nav_buttons[key] = btn
            tb.addWidget(btn)

        tb.addStretch()

        self.search_input = QLineEdit()
        self.search_input.setObjectName("SearchBox")
        self.search_input.setPlaceholderText("Поиск по всему...")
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

        # Рабочая область
        self.spek_panel = self._create_spek_panel()
        self.tracks_panel = self._create_tracks_panel()
        self.playlists_panel = self._create_playlists_panel()
        self.settings_panel = self._create_settings_panel()

        self.splitter = QSplitter(Qt.Orientation.Horizontal)
        self.splitter.setStyleSheet("QSplitter::handle { background: #1c222b; width: 2px; }")
        self.splitter.addWidget(self.spek_panel)
        self.splitter.addWidget(self.tracks_panel)
        self.splitter.setSizes([640, 740])

        self.stack = QStackedWidget()
        self.stack.addWidget(self.splitter)        # 0: split
        self.stack.addWidget(self.playlists_panel) # 1: playlists
        self.stack.addWidget(self.settings_panel)  # 2: settings

        main_layout.addWidget(self.stack, 1)

        # Нижняя панель плеера (перемотка по одному клику в любое место + тонкая линия как в вебе)
        self.seek_slider = ClickSeekSlider(Qt.Orientation.Horizontal, show_thumb_always=True)
        self.seek_slider.setRange(0, 1000)
        self.seek_slider.setFixedHeight(16)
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
        self.now_artist = QLabel("Добавьте папку или MP3/FLAC файлы")
        self.now_artist.setStyleSheet("font-size: 12px; color: #8b95a5;")
        title_col.addWidget(self.now_title)
        title_col.addWidget(self.now_artist)
        bl.addLayout(title_col, 1)

        # Чистые векторные кнопки управления в стиле Dopamine
        ctrl = QHBoxLayout()
        ctrl.setSpacing(8)
        self.repeat_btn = TransportIconButton("repeat", 32)
        self.prev_btn = TransportIconButton("prev", 32)
        self.play_btn = TransportIconButton("play", 40)
        self.next_btn = TransportIconButton("next", 32)
        self.shuffle_btn = TransportIconButton("shuffle", 32)
        self.repeat_btn.clicked.connect(self._toggle_repeat)
        self.prev_btn.clicked.connect(self._prev_track)
        self.play_btn.clicked.connect(self._toggle_play)
        self.next_btn.clicked.connect(self._next_track)
        self.shuffle_btn.clicked.connect(self._toggle_shuffle)
        for b in [self.repeat_btn, self.prev_btn, self.play_btn, self.next_btn, self.shuffle_btn]:
            ctrl.addWidget(b)
        bl.addLayout(ctrl)

        bl.addStretch(1)

        self.time_label = QLabel("0:00 / 0:00")
        self.time_label.setStyleSheet("font-family: Consolas, monospace; font-size: 12px; color: #aeb7c4;")
        bl.addWidget(self.time_label)

        self.vol_btn = TransportIconButton("volume", 28)
        self.vol_btn.clicked.connect(self._toggle_mute)
        bl.addWidget(self.vol_btn)

        self.vol_slider = ClickSeekSlider(Qt.Orientation.Horizontal, show_thumb_always=True)
        self.vol_slider.setRange(0, 100)
        self.vol_slider.setValue(75)
        self.vol_slider.setFixedSize(98, 16)
        self.vol_slider.valueChanged.connect(self._on_volume_changed)
        self.vol_slider.seekRequested.connect(self._on_volume_changed)
        bl.addWidget(self.vol_slider)

        main_layout.addWidget(bottom)

    def _create_spek_panel(self) -> QWidget:
        panel = QWidget()
        panel.setStyleSheet("background-color: #14171c;")
        lay = QVBoxLayout(panel)
        lay.setContentsMargins(10, 10, 10, 8)
        lay.setSpacing(8)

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
        self.sort_combo.addItems(["По названию (А–Я)", "По исполнителю", "По качеству", "По размеру"])
        self.sort_combo.setStyleSheet("background: #161a20; border: 1px solid #262c36; padding: 5px 10px;")
        self.sort_combo.currentIndexChanged.connect(self._refresh_table)
        toolbar.addWidget(self.sort_combo)
        ll.addLayout(toolbar)

        self.table = QTableWidget(0, 5)
        self.table.setHorizontalHeaderLabels(["Название", "Исполнитель", "Качество", "Размер", "Время"])
        self.table.verticalHeader().setVisible(False)
        self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.table.setShowGrid(False)
        hdr = self.table.horizontalHeader()
        hdr.setSectionResizeMode(0, QHeaderView.ResizeMode.Stretch)
        hdr.setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        hdr.setSectionResizeMode(2, QHeaderView.ResizeMode.ResizeToContents)
        hdr.setSectionResizeMode(3, QHeaderView.ResizeMode.ResizeToContents)
        hdr.setSectionResizeMode(4, QHeaderView.ResizeMode.ResizeToContents)
        self.table.cellDoubleClicked.connect(self._on_row_double_click)
        self.table.cellClicked.connect(self._on_row_click)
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

        # Правая панель Playlist как в Dopamine
        side = QFrame()
        side.setFixedWidth(250)
        side.setStyleSheet("background-color: #101318; border-left: 1px solid #1d222b;")
        sl = QVBoxLayout(side)
        sl.setContentsMargins(12, 12, 12, 12)
        sl.setSpacing(10)

        p_title = QLabel("Playlist")
        p_title.setStyleSheet("font-size: 16px; font-weight: 500; color: #eef1f5;")
        sl.addWidget(p_title)

        self.queue_list = QListWidget()
        self.queue_list.itemDoubleClicked.connect(self._play_queue_item)
        sl.addWidget(self.queue_list, 1)

        btn_row = QHBoxLayout()
        btn_row.setSpacing(8)
        save_btn = QPushButton("Сохранить")
        save_btn.setObjectName("BlueBtn")
        save_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        save_btn.setMinimumHeight(32)
        save_btn.clicked.connect(self._save_playlist)
        clear_btn = QPushButton("Очистить")
        clear_btn.setObjectName("DarkBtn")
        clear_btn.setCursor(Qt.CursorShape.PointingHandCursor)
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
            "Данные библиотеки сохраняются рядом с программой в library_data.json."
        )
        info.setStyleSheet("color: #9ba5b4; line-height: 1.6;")
        lay.addWidget(info)
        clear_lib_btn = QPushButton("Очистить список треков")
        clear_lib_btn.setObjectName("DarkBtn")
        clear_lib_btn.setFixedWidth(220)
        clear_lib_btn.clicked.connect(self._clear_library)
        lay.addWidget(clear_lib_btn)
        lay.addStretch()
        return w

    def _switch_view(self, key: str) -> None:
        for k, btn in self.nav_buttons.items():
            btn.setProperty("active", k == key)
            btn.style().unpolish(btn)
            btn.style().polish(btn)

        if key in {"split", "tracks", "spek"}:
            self.stack.setCurrentIndex(0)
            self.spek_panel.setVisible(key in {"split", "spek"})
            self.tracks_panel.setVisible(key in {"split", "tracks"})
        elif key == "playlists":
            self._refresh_saved_playlists()
            self.stack.setCurrentIndex(1)
        elif key == "settings":
            self.stack.setCurrentIndex(2)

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

    def _add_folder(self) -> None:
        folder = QFileDialog.getExistingDirectory(self, "Выберите папку с музыкой")
        if not folder:
            return
        existing = {t.path for t in self.tracks}
        added = 0
        for root_dir, _, files in os.walk(folder):
            for name in files:
                if Path(name).suffix.lower() in SUPPORTED_EXTS:
                    full = os.path.join(root_dir, name)
                    if full not in existing:
                        self.tracks.append(read_track_meta(full))
                        existing.add(full)
                        added += 1
        if added:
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
        existing = {t.path for t in self.tracks}
        for f in files:
            if f not in existing:
                self.tracks.append(read_track_meta(f))
                existing.add(f)
        self._save_state()
        self._refresh_table()

    def _refresh_table(self) -> None:
        q = self.search_input.text().strip().lower()
        items = [t for t in self.tracks if not q or q in t.title.lower() or q in t.artist.lower()]
        sort_idx = self.sort_combo.currentIndex()
        if sort_idx == 0:
            items.sort(key=lambda x: x.title.lower())
        elif sort_idx == 1:
            items.sort(key=lambda x: x.artist.lower())
        elif sort_idx == 2:
            items.sort(key=lambda x: x.bitrate_kbps, reverse=True)
        elif sort_idx == 3:
            items.sort(key=lambda x: x.size_bytes, reverse=True)

        self.filtered_tracks = items
        row_h = {"small": 34, "medium": 50, "large": 66}[self.scale_mode]
        icon_sz = {"small": 24, "medium": 40, "large": 56}[self.scale_mode]

        self.table.setRowCount(len(items))
        self.table.setIconSize(QSize(icon_sz, icon_sz))
        total_bytes = 0
        total_sec = 0.0

        for r, t in enumerate(items):
            self.table.setRowHeight(r, row_h)
            total_bytes += t.size_bytes
            total_sec += t.duration_sec

            if t.path not in self.cover_cache:
                self.cover_cache[t.path] = extract_cover_pixmap(t.path, 56)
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

    def _on_row_click(self, row: int, _col: int) -> None:
        if 0 <= row < len(self.filtered_tracks):
            t = self.filtered_tracks[row]
            self._start_spek_analysis(t)

    def _on_row_double_click(self, row: int, _col: int) -> None:
        if 0 <= row < len(self.filtered_tracks):
            self.current_index = row
            t = self.filtered_tracks[row]
            self._play_track(t)
            if t.path not in {q.path for q in self.queue}:
                self.queue.append(t)
                self.queue_list.addItem(f"{t.title} — {t.artist}")

    def _play_track(self, meta: TrackMeta) -> None:
        self.player.setSource(QUrl.fromLocalFile(meta.path))
        self.player.play()
        self.now_title.setText(meta.title)
        self.now_artist.setText(meta.artist)
        pix = self.cover_cache.get(meta.path) or extract_cover_pixmap(meta.path, 48)
        self.now_cover.setPixmap(pix.scaled(48, 48, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation))
        self._start_spek_analysis(meta)

    def _start_spek_analysis(self, meta: TrackMeta) -> None:
        if self.analyze_thread and self.analyze_thread.isRunning():
            self.analyze_thread.terminate()
            self.analyze_thread.wait(200)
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
            f"background-color: {bg}; color: #ffffff; padding: 6px 14px; "
            "border-radius: 4px; font-weight: 700; font-size: 12px;"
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
        if not self.filtered_tracks:
            return
        self.current_index = (self.current_index - 1) % len(self.filtered_tracks)
        self.table.selectRow(self.current_index)
        self._play_track(self.filtered_tracks[self.current_index])

    def _next_track(self) -> None:
        if not self.filtered_tracks:
            return
        if self.shuffle_enabled and len(self.filtered_tracks) > 1:
            self.current_index = random.randrange(len(self.filtered_tracks))
        else:
            self.current_index = (self.current_index + 1) % len(self.filtered_tracks)
        self.table.selectRow(self.current_index)
        self._play_track(self.filtered_tracks[self.current_index])

    def _toggle_repeat(self) -> None:
        self.repeat_enabled = not self.repeat_enabled
        self.repeat_btn.set_active(self.repeat_enabled)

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
        if dur > 0:
            self.player.setPosition(int((val / 1000.0) * dur))

    def _on_pos_changed(self, pos: int) -> None:
        dur = self.player.duration()
        if dur > 0 and not self.seek_slider._dragging:
            self.seek_slider.blockSignals(True)
            self.seek_slider.setValue(int((pos / dur) * 1000))
            self.seek_slider.blockSignals(False)
            self.seek_slider.update()
        self.time_label.setText(f"{format_time_sec(pos / 1000.0)} / {format_time_sec(dur / 1000.0)}")

    def _on_dur_changed(self, dur: int) -> None:
        pos = self.player.position()
        self.time_label.setText(f"{format_time_sec(pos / 1000.0)} / {format_time_sec(dur / 1000.0)}")

    def _on_media_status(self, status) -> None:
        if status == QMediaPlayer.MediaStatus.EndOfMedia:
            if self.repeat_enabled and 0 <= self.current_index < len(self.filtered_tracks):
                self._play_track(self.filtered_tracks[self.current_index])
            else:
                self._next_track()

    def _on_state_changed(self, state) -> None:
        playing = state == QMediaPlayer.PlaybackState.PlayingState
        self.play_btn.set_kind("pause" if playing else "play")
        self.spectrum_widget.set_playing(playing)

    def _play_queue_item(self, item: QListWidgetItem) -> None:
        idx = self.queue_list.row(item)
        if 0 <= idx < len(self.queue):
            self._play_track(self.queue[idx])

    def _save_playlist(self) -> None:
        if not self.queue:
            return
        name, ok = QInputDialog.getText(self, "Сохранить плейлист", "Название плейлиста:")
        if ok and name.strip():
            self.playlists[name.strip()] = [t.path for t in self.queue]
            self._save_state()

    def _clear_queue(self) -> None:
        self.queue.clear()
        self.queue_list.clear()

    def _refresh_saved_playlists(self) -> None:
        self.saved_playlists_list.clear()
        for name, paths in self.playlists.items():
            self.saved_playlists_list.addItem(f"{name} ({len(paths)} треков)")

    def _load_saved_playlist(self, item: QListWidgetItem) -> None:
        idx = self.saved_playlists_list.row(item)
        name = list(self.playlists.keys())[idx]
        path_set = set(self.playlists[name])
        self.queue = [t for t in self.tracks if t.path in path_set]
        self.queue_list.clear()
        for t in self.queue:
            self.queue_list.addItem(f"{t.title} — {t.artist}")
        self._switch_view("split")

    def _clear_library(self) -> None:
        self.tracks.clear()
        self._save_state()
        self._refresh_table()

    def _save_state(self) -> None:
        data = {
            "tracks": [t.path for t in self.tracks],
            "playlists": self.playlists,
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
