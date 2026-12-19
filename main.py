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
        grad.setColorAt(0.0, QColor("#181c21"))
        grad.setColorAt(0.65, QColor("#1e2022"))
        grad.setColorAt(1.0, QColor("#2a2220"))
        p.fillRect(self.rect(), grad)

        left, right, top, bottom = 52, 22, 20, 32
        plot_w = max(10, w - left - right)
        plot_h = max(10, h - top - bottom)

        # Рамка и сетка
        grid_pen = QPen(QColor(255, 255, 255, 42), 1)
        p.setPen(grid_pen)

        db_ticks = [0, -12, -24, -36, -48, -60, -72, -84, -96]
        font_mono = QFont("Consolas", 9)
        p.setFont(font_mono)
        for db in db_ticks:
            y = top + ((0 - db) / 96.0) * plot_h
            p.setPen(grid_pen)
            p.drawLine(int(left), int(y), int(left + plot_w), int(y))
            p.setPen(QColor("#b8c0cc"))
            p.drawText(4, int(y - 7), left - 12, 16, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter, str(db))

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
            p.setPen(grid_pen)
            p.drawLine(int(x), int(top), int(x), int(top + plot_h))
            p.setPen(QColor("#b8c0cc"))
            p.drawText(int(x - 18), int(top + plot_h + 6), 36, 18, Qt.AlignmentFlag.AlignCenter, label)

        if self.data is None:
            p.setPen(QColor("#9aa4b2"))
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
            # Линия обнаруженной границы среза
            cutoff_hz = max(20.0, min(20000.0, self.data["cutoff_khz"] * 1000.0))
            cutoff_y = top + (1.0 - (cutoff_hz / 22050.0)) * plot_h
            p.setPen(QPen(QColor("#ffffff"), 1.5, Qt.PenStyle.DashLine))
            p.drawLine(int(left), int(cutoff_y), int(left + plot_w), int(cutoff_y))
            p.end()
            return

        # Режим SPECTRUM: заливка цианом + белые шлейфы пиков как на скрине
        freqs = self.data["freqs"]
        xs = [left + ((math.log10(float(f)) - log_min) / (log_max - log_min)) * plot_w for f in freqs]

        def curve_to_pts(vals: np.ndarray) -> List[Tuple[float, float]]:
            return [(xs[i], top + ((0.0 - float(vals[i])) / 96.0) * plot_h) for i in range(len(vals))]

        pts = curve_to_pts(self.current_curve)
        fill_path = QPainterPath()
        fill_path.moveTo(left, top + plot_h)
        for px, py in pts:
            fill_path.lineTo(px, py)
        fill_path.lineTo(left + plot_w, top + plot_h)
        fill_path.closeSubpath()

        fill_grad = QLinearGradient(0, top + plot_h * 0.45, 0, top + plot_h)
        fill_grad.setColorAt(0.0, QColor(24, 198, 248, 200))
        fill_grad.setColorAt(0.6, QColor(14, 148, 214, 155))
        fill_grad.setColorAt(1.0, QColor(12, 92, 140, 85))
        p.fillPath(fill_path, fill_grad)

        # Шлейфы предыдущих кадров
        for t_idx, trail in enumerate(self.trails):
            alpha = int(75 + (t_idx / max(1, len(self.trails))) * 150)
            t_pts = curve_to_pts(trail)
            line_path = QPainterPath()
            line_path.moveTo(t_pts[0][0], t_pts[0][1])
            for px, py in t_pts[1:]:
                line_path.lineTo(px, py)
            p.setPen(QPen(QColor(215, 248, 255, alpha), 1.2 if t_idx < len(self.trails) - 1 else 2.0))
            p.drawPath(line_path)

        # Вертикальная маркер-линия среза (cutoff)
        cutoff_hz = max(20.0, min(20000.0, self.data["cutoff_khz"] * 1000.0))
        cx = left + ((math.log10(cutoff_hz) - log_min) / (log_max - log_min)) * plot_w
        verdict_color = QColor("#53c93a") if self.data["verdict"] == "true" else (QColor("#ef4444") if self.data["verdict"] == "fake" else QColor("#f59e0b"))
        p.setPen(QPen(verdict_color, 1.5, Qt.PenStyle.DotLine))
        p.drawLine(int(cx), int(top), int(cx), int(top + plot_h))

        p.end()


class ClickSeekSlider(QSlider):
    """Слайдер с мгновенной перемоткой по клику в любое место полосы."""

    seekRequested = pyqtSignal(int)

    def __init__(self, orientation=Qt.Orientation.Horizontal, parent=None):
        super().__init__(orientation, parent)
        self._dragging = False
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def _value_from_x(self, x: float) -> int:
        w = max(1, self.width())
        ratio = max(0.0, min(1.0, x / w))
        return int(round(self.minimum() + ratio * (self.maximum() - self.minimum())))

    def mousePressEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton:
            self._dragging = True
            val = self._value_from_x(event.position().x())
            self.setValue(val)
            self.seekRequested.emit(val)
            event.accept()
            return
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event) -> None:
        if self._dragging and (event.buttons() & Qt.MouseButton.LeftButton):
            val = self._value_from_x(event.position().x())
            self.setValue(val)
            self.seekRequested.emit(val)
            event.accept()
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event) -> None:
        if event.button() == Qt.MouseButton.LeftButton and self._dragging:
            val = self._value_from_x(event.position().x())
            self.setValue(val)
            self.seekRequested.emit(val)
            self._dragging = False
            event.accept()
            return
        super().mouseReleaseEvent(event)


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
                background-color: #12151a;
                border: 1px solid #1e232c;
                outline: none;
            }
            QSlider::groove:horizontal {
                background: #232a35;
                height: 3px;
                border-radius: 1px;
            }
            QSlider::sub-page:horizontal {
                background: #1ea0ff;
                height: 3px;
                border-radius: 1px;
            }
            QSlider::handle:horizontal {
                background: #2ea7ff;
                width: 11px;
                height: 11px;
                margin: -4px 0;
                border-radius: 5px;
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

        # Нижняя панель плеера (перемотка по одному клику в любое место!)
        self.seek_slider = ClickSeekSlider(Qt.Orientation.Horizontal)
        self.seek_slider.setRange(0, 1000)
        self.seek_slider.setFixedHeight(20)
        self.seek_slider.seekRequested.connect(self._seek_to)
        main_layout.addWidget(self.seek_slider)

        bottom = QFrame()
        bottom.setFixedHeight(68)
        bottom.setStyleSheet("background-color: #090b0e;")
        bl = QHBoxLayout(bottom)
        bl.setContentsMargins(14, 6, 14, 8)
        bl.setSpacing(14)

        self.now_cover = QLabel()
        self.now_cover.setFixedSize(48, 48)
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

        # Кнопки управления
        ctrl = QHBoxLayout()
        ctrl.setSpacing(10)
        self.repeat_btn = QPushButton("↻")
        self.prev_btn = QPushButton("⏮")
        self.play_btn = QPushButton("▶")
        self.next_btn = QPushButton("⏭")
        self.shuffle_btn = QPushButton("⇄")
        for b in [self.repeat_btn, self.prev_btn, self.play_btn, self.next_btn, self.shuffle_btn]:
            b.setObjectName("DarkBtn")
            b.setFixedSize(36, 36)
        self.play_btn.setStyleSheet("QPushButton { background: #141921; border: 2px solid #e2e8f0; border-radius: 18px; color: white; font-size: 15px; }")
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

        vol_icon = QLabel("🔊")
        bl.addWidget(vol_icon)
        self.vol_slider = ClickSeekSlider(Qt.Orientation.Horizontal)
        self.vol_slider.setRange(0, 100)
        self.vol_slider.setValue(75)
        self.vol_slider.setFixedSize(100, 18)
        self.vol_slider.valueChanged.connect(lambda v: self.audio_output.setVolume(v / 100.0))
        self.vol_slider.seekRequested.connect(lambda v: self.audio_output.setVolume(v / 100.0))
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
        self.table.setHorizontalHeaderLabels(["Название", "Исполнитель", "Качество", "Размер", "🕒"])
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
        save_btn = QPushButton("Сохранить")
        save_btn.setObjectName("BlueBtn")
        save_btn.clicked.connect(self._save_playlist)
        clear_btn = QPushButton("Очистить")
        clear_btn.setObjectName("DarkBtn")
        clear_btn.clicked.connect(self._clear_queue)
        btn_row.addWidget(save_btn)
        btn_row.addWidget(clear_btn)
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
        self.repeat_btn.setStyleSheet("color: #219bf7;" if self.repeat_enabled else "")

    def _toggle_shuffle(self) -> None:
        self.shuffle_enabled = not self.shuffle_enabled
        self.shuffle_btn.setStyleSheet("color: #219bf7;" if self.shuffle_enabled else "")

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
        self.play_btn.setText("❚❚" if playing else "▶")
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
