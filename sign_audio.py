"""sign_audio.py — 音の装置(WAV ファイルを鳴らす・ピーという音を出す)。Windows と Linux(と macOS)で動く。
仕様に定めの無い拡張で、sign_gfx.py・sign_sys.py・sign_gpio.py・sign_bus.py の装置と同じ位置づけ。付けたときだけ使える(`--sound` か `--sound=バックエンド`)。

    SOUND_BASE = 0x9800000
    base + 0x00  PATH   RW  WAV ファイルの名前を入れたバッファの番地(1 語 = 1 バイト・4 バイト刻み。sign_sys.py と同じ形)
    base + 0x04  PLEN   RW  名前の長さ(バイト)
    base + 0x08  FREQ   RW  音の高さ(Hz、20〜20000。既定 440)
    base + 0x0C  MS     RW  音の長さ(ミリ秒、1〜10000。既定 200)
    base + 0x10  VOL    RW  音量 0〜100(既定 100)。TONE に効く(WAV ファイルは元の音量のまま)
    base + 0x14  GO     W   1 PLAY: PATH・PLEN の WAV ファイルを鳴らす。2 TONE: FREQ・MS・VOL・TIMBRE の音を作って鳴らす。3 STOP: 止める
                            鳴らし始めたらすぐ戻る(鳴り終わるのを待たない)。鳴っている途中で新しい音を始めると、前の音は止まって新しい音になる
    base + 0x18  RET    R   結果。0 なら成功、負なら -エラー番号
    base + 0x1C  BUSY   R   いま鳴っていれば 1、そうでなければ 0
    base + 0x20  TIMBRE RW  TONE の音色(既定 0)。0 正弦波 1 三角波 2 矩形波 3 のこぎり波 4 ピアノ 5 オルガン 6 オルゴール 7 フルート。範囲の外で TONE を鳴らすと 22

  TONE の音: 48000 Hz・16 ビット・モノラル。倍音を足した表を引き、24000 Hz を超える倍音は除く(高い音でもにごらない)。音量の形は音色ごと(下の TIMBRES)。
  WAV ファイルは中身に手を加えず、そのまま再生側へ渡す(24 ビット・96 kHz・ステレオ・浮動小数点の WAV もそのまま。1 GiB まで)。
  音の質を落とさずに鳴らすなら、Linux では --sound=aplay:hw:カード,装置(ALSA の装置を直に使う。速さやビット数の変換をしない)。

  ファイル名は作業フォルダ(インタープリタを起動したフォルダ)の中だけ(sign_sys.py と同じ。`..`・絶対パス・外へのシンボリックリンクは 13)。
  エラー番号(Linux の errno に合わせる): 2 見つからない / 13 作業フォルダの外 / 5 再生に失敗 / 19 音を出す手段が無い(再生用のコマンドが無い・音の装置が無い)/ 22 引数がおかしい・WAV でない。
  WAV の確認は先頭の RIFF/WAVE の印だけ(中身の形式が再生側に合わない場合は、再生側の失敗として 5)。ファイルは 1 GiB まで。

バックエンド(--sound=名前。省くと auto):
    auto     winsound(Windows)→ 再生コマンド(Linux: paplay → pw-play → aplay → ffplay → play(sox)、macOS: afplay)→ pygame → simpleaudio の順で、最初に使えるもの。どれも無ければ fake
    winsound Windows の標準(追加の導入は要らない)
    pygame   pygame.mixer(pip install pygame)。Windows・Linux・macOS どれでも。「鳴っているか」を正確に聞ける。標準出力に出るあいさつ文は消してある
    simpleaudio  simpleaudio(pip install simpleaudio)。こちらも「鳴っているか」を聞ける(新しい Python 向けの配布が無いことがある。その場合は pygame を使う)
    command  Linux/macOS の再生用コマンド(上の順で探す)
    aplay    ALSA の aplay で鳴らす(paplay などを飛ばす。SSH でつないだときにも向く)。aplay:デバイス で -D に渡す(例 aplay:hw:1,0、aplay:plughw:0,0)
    fake     鳴らさない(試験・音の無い環境用)。鳴らした内容を標準エラーに「[sound] play chime.wav」「[sound] tone 440Hz 200ms」と出す。fake:quiet なら出さない
"""
import math, os, shutil, struct, subprocess, sys, tempfile, time, wave, io
from sign_mem import DevMem

SOUND_BASE = 0x9800000
PATH, PLEN, FREQ, MS, VOL, GO, RET, BUSY, TIMBRE = 0x00, 0x04, 0x08, 0x0C, 0x10, 0x14, 0x18, 0x1C, 0x20
PLAY, TONE, STOP = 1, 2, 3
ENOENT, EIO, EACCES, ENODEV, EINVAL = 2, 5, 13, 19, 22
MAXPATH, MAXWAV, RATE = 1024, 1 << 30, 48000


# ---- 音を作る(TONE)。整数だけの決まった手順で作り、コンパイラの --real-dev(sign_realsound.py)も同じ表と同じ手順で、同じバイト列を作る ----
# 48000 Hz・16 ビット・モノラル。波形は 1 周期 1024 点の表(倍音を足して作る)を、32 ビットの位相で引いて隣と線形に補間する。
# 高い音で倍音が 24000 Hz を超えて「にごる」(折り返す)のを防ぐため、高さの帯(40・80・…・20480 Hz までの 10 帯)ごとに、23000 Hz を超える倍音を除いた表を使う。
# 音量の形: 立ち上がり(なめらかな S 字)・減衰(指数で sustain へ)・終わりの立ち下がり(S 字)。ピアノなどは、明るい音色 A から丸い音色 B へ指数で移る。
TN, BANDS, HCAP, HTOP = 1024, [40 << j for j in range(10)], 64, 23000
# 音色: 名前, A の倍音 [(次数, 強さ)], B の倍音(None は A と同じ), 立ち上がり ms, 減衰の時定数 ms(0 は減衰なし), sustain(0〜1), 立ち下がり ms, A→B の時定数 ms(0 は移らない)
TIMBRES = [
    ("正弦波", [(1, 1.0)], None, 5, 0, 1.0, 5, 0),
    ("三角波", [(h, (-1) ** ((h - 1) // 2) / (h * h)) for h in range(1, HCAP + 1, 2)], None, 5, 0, 1.0, 10, 0),
    ("矩形波", [(h, 1.0 / h) for h in range(1, HCAP + 1, 2)], None, 3, 0, 1.0, 10, 0),
    ("のこぎり波", [(h, 1.0 / h) for h in range(1, HCAP + 1)], None, 3, 0, 1.0, 10, 0),
    ("ピアノ", [(h, 1.0 / h ** 1.4) for h in range(1, 17)], [(1, 1.0), (2, 0.25), (3, 0.08)], 2, 900, 0.0, 40, 250),
    ("オルガン", [(1, 1.0), (2, 0.7), (3, 0.5), (4, 0.35), (6, 0.25), (8, 0.2)], None, 10, 0, 1.0, 40, 0),
    ("オルゴール", [(1, 1.0), (3, 0.6), (6, 0.35)], [(1, 1.0)], 1, 500, 0.0, 20, 80),
    ("フルート", [(1, 1.0), (2, 0.3), (3, 0.12), (4, 0.05)], None, 40, 0, 1.0, 60, 0),
]
_SM = [round(32768 * (1 - math.cos(math.pi * j / 256)) / 2) for j in range(257)]      # S 字(0 → 32768)


def band(freq):
    return next(j for j, b in enumerate(BANDS) if freq <= b)


def _table(harm, j):
    hs = [(h, a) for h, a in harm if h * BANDS[j] <= HTOP] or [(1, 1.0)]
    s = [sum(a * math.sin(2 * math.pi * h * k / TN) for h, a in hs) for k in range(TN)]
    peak = max(abs(v) for v in s) or 1.0
    t = [round(32767 * v / peak) for v in s]
    return t + t[:1]                                                   # 補間のために先頭を 1 つ足す(1025 点)


_TCACHE = {}
def wave_table(timbre, j, which):
    """音色 timbre・帯 j の表(which 0 = A、1 = B)。1025 個の整数(-32767〜32767)"""
    name, ha, hb, *_ = TIMBRES[timbre]
    harm = hb if which and hb is not None else ha
    key = (tuple(harm), j)
    if key not in _TCACHE: _TCACHE[key] = _table(harm, j)
    return _TCACHE[key]


def timbre_params(timbre):
    """(立ち上がりの標本数, 立ち下がりの標本数, 減衰の係数 Q30, sustain Q30, A→B の係数 Q30)"""
    _, _, _, att, dec, sus, rel, mor = TIMBRES[timbre]
    k = lambda ms: 0 if ms == 0 else round((1 << 30) * (1 - math.exp(-1000.0 / (RATE * ms))))
    return RATE * att // 1000, RATE * rel // 1000, k(dec), round(sus * (1 << 30)), k(mor)


def tone_samples(freq, ms, vol, timbre=0):
    """TONE の標本(整数の列)。sign_realsound.py の機械語と 1 標本ずつ同じになる手順"""
    n = max(1, RATE * ms // 1000)
    amp = 32767 * max(0, min(100, vol)) // 100 * 4 // 5
    j = band(freq); ta, tb = wave_table(timbre, j, 0), wave_table(timbre, j, 1)
    na, nr, kd, s30, km = timbre_params(timbre)
    inc, ph, d, m, out = (freq << 32) // RATE, 0, 1 << 30, 1 << 30, []
    for i in range(n):
        x, fr = ph >> 22, (ph >> 6) & 0xFFFF
        a0 = ta[x]; va = a0 + (((ta[x + 1] - a0) * fr) >> 16)
        b0 = tb[x]; vb = b0 + (((tb[x + 1] - b0) * fr) >> 16)
        w = vb + (((va - vb) * m) >> 30)
        ea = _SM[(i << 8) // na] if i < na else 32768
        jr = n - 1 - i
        er = _SM[(jr << 8) // nr] if jr < nr else 32768
        e = (((ea * er) >> 15) * (d >> 15)) >> 15
        out.append((((w * amp) >> 15) * e) >> 15)
        d += ((s30 - d) * kd) >> 30
        m -= (m * km) >> 30
        ph = (ph + inc) & 0xFFFFFFFF
    return out


_WCACHE = {}
def tone_wav(freq, ms, vol, timbre=0):
    """TONE の WAV(48000 Hz・16 ビット・モノラル)。同じ音をくり返すことが多いので、最近の 32 個を覚えておく"""
    key = (freq, ms, vol, timbre)
    if key in _WCACHE: _WCACHE[key] = _WCACHE.pop(key); return _WCACHE[key]
    s = tone_samples(freq, ms, vol, timbre)
    buf = io.BytesIO()
    with wave.open(buf, "wb") as w:
        w.setnchannels(1); w.setsampwidth(2); w.setframerate(RATE); w.writeframes(struct.pack("<%dh" % len(s), *s))
    _WCACHE[key] = buf.getvalue()
    while len(_WCACHE) > 32: _WCACHE.pop(next(iter(_WCACHE)))
    return _WCACHE[key]


def wav_info(data=None, path=None):
    """WAV の頭を自分で読む(24 ビット・32 ビット・浮動小数点・WAVE_FORMAT_EXTENSIBLE・ハイレゾも)。
    (形式 1 PCM / 3 浮動小数点, チャンネル数, 標本の速さ, ビット数, データのバイト数, データの始まり) か None"""
    try:
        if data is None:
            with open(path, "rb") as f: data = f.read(1 << 16)
        if data[:4] != b"RIFF" or data[8:12] != b"WAVE": return None
        p, fmt = 12, None
        while p + 8 <= len(data):
            cid, size = data[p:p + 4], struct.unpack("<I", data[p + 4:p + 8])[0]
            if cid == b"fmt ":
                tag, ch, rate, _, _, bits = struct.unpack("<HHIIHH", data[p + 8:p + 24])
                if tag == 0xFFFE and size >= 40: tag = struct.unpack("<H", data[p + 32:p + 34])[0]     # EXTENSIBLE: 中の形式を見る
                fmt = (tag, ch, rate, bits)
            elif cid == b"data" and fmt:
                if path is not None and size in (0, 0xFFFFFFFF): size = os.path.getsize(path) - (p + 8)   # 長さを書いていない(流しながら作った)WAV
                return fmt + (size, p + 8)
            p += 8 + size + (size & 1)
    except Exception: pass
    return None


def wav_seconds(data=None, path=None):
    i = wav_info(data, path)
    if not i or not i[1] or not i[2] or not i[3]: return None
    return i[4] / float(i[1] * i[2] * ((i[3] + 7) // 8))


class FakeBackend:
    name = "fake"
    def __init__(self, quiet=False): self.quiet, self.log, self.end = quiet, [], 0.0
    def say(self, text):
        self.log.append(text)
        if not self.quiet: print("[sound] " + text, file=sys.stderr)
    def play_file(self, path, secs=None): self.say("play " + os.path.basename(path)); self.end = time.monotonic() + (secs or 0)
    def play_bytes(self, data, desc="tone"): self.say(desc); self.end = time.monotonic() + (wav_seconds(data) or 0)
    def stop(self): self.say("stop"); self.end = 0.0
    def busy(self): return time.monotonic() < self.end
    def close(self): self.end = 0.0


class WinsoundBackend:
    name = "winsound"
    def __init__(self):
        import winsound                                # Windows 以外では ImportError
        self.w, self.end, self.tmp = winsound, 0.0, None
    def drop_tmp(self):
        if self.tmp:
            try: os.unlink(self.tmp)
            except OSError: pass                       # まだ鳴っていて消せないときは、そのまま(次に消す)
            else: self.tmp = None
    def play_file(self, path, secs=None):
        self.w.PlaySound(path, self.w.SND_FILENAME | self.w.SND_ASYNC); self.end = time.monotonic() + (secs or 0)
    def play_bytes(self, data, desc="tone"):
        # winsound は「メモリの音を非同期で」鳴らせない(SND_MEMORY と SND_ASYNC は同時に使えず RuntimeError)。
        # 一時ファイルに書いて、ファイルとして非同期に鳴らす(CommandBackend と同じやり方)
        self.w.PlaySound(None, self.w.SND_PURGE); self.drop_tmp()
        fd, path = tempfile.mkstemp(suffix=".wav"); os.write(fd, data); os.close(fd); self.tmp = path
        self.w.PlaySound(path, self.w.SND_FILENAME | self.w.SND_ASYNC); self.end = time.monotonic() + (wav_seconds(data) or 0)
    def stop(self): self.w.PlaySound(None, self.w.SND_PURGE); self.end = 0.0
    def busy(self): return time.monotonic() < self.end           # winsound には「鳴っているか」を聞く手段が無いので、WAV の長さから見積もる
    def close(self): self.stop(); self.drop_tmp()


class CommandBackend:
    name = "command"
    CANDIDATES = [["paplay"], ["pw-play"], ["aplay", "-q"], ["ffplay", "-nodisp", "-autoexit", "-loglevel", "quiet"], ["play", "-q"], ["afplay"]]
    def __init__(self, cmd=None):
        self.cmd = cmd if cmd is not None else next((c for c in self.CANDIDATES if shutil.which(c[0])), None)
        if self.cmd is None or not shutil.which(self.cmd[0]):
            raise ImportError("再生用のコマンド(%s)が見つからない" % ("・".join(c[0] for c in self.CANDIDATES) if cmd is None else cmd[0]))
        self.proc, self.tmp = None, None
    def launch(self, path):                              # (呼ぶ前に stop() しておく)
        self.proc = subprocess.Popen(self.cmd + [path], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    def play_file(self, path, secs=None): self.stop(); self.launch(path)
    def play_bytes(self, data, desc="tone"):
        self.stop()
        fd, self.tmp = tempfile.mkstemp(suffix=".wav"); os.write(fd, data); os.close(fd)
        self.launch(self.tmp)
    def stop(self):
        if self.proc is not None and self.proc.poll() is None:
            self.proc.terminate()
            try: self.proc.wait(1)
            except Exception: self.proc.kill()
        self.proc = None
        if self.tmp:
            try: os.unlink(self.tmp)
            except OSError: pass
            self.tmp = None
    def busy(self): return self.proc is not None and self.proc.poll() is None
    def close(self): self.stop()


class PygameBackend:
    name = "pygame"
    def __init__(self):
        os.environ.setdefault("PYGAME_HIDE_SUPPORT_PROMPT", "1")        # import 時の「Hello from the pygame community」を標準出力に出さない
        import pygame
        self.pg, self.ch, self.snd = pygame, None, None
        if not pygame.mixer.get_init(): pygame.mixer.init(frequency=RATE)       # TONE と同じ 48000 Hz(WAV ファイルは pygame が変換する)
    def play_file(self, path, secs=None): self.snd = self.pg.mixer.Sound(path); self.pg.mixer.stop(); self.ch = self.snd.play()
    def play_bytes(self, data, desc="tone"): self.snd = self.pg.mixer.Sound(file=io.BytesIO(data)); self.pg.mixer.stop(); self.ch = self.snd.play()
    def stop(self): self.pg.mixer.stop(); self.ch = None
    def busy(self): return bool(self.ch is not None and self.ch.get_busy())
    def close(self):
        try: self.pg.mixer.stop(); self.pg.mixer.quit()
        except Exception: pass


class SimpleaudioBackend:
    name = "simpleaudio"
    def __init__(self):
        import simpleaudio
        self.sa, self.po = simpleaudio, None
    def start(self, wo):
        self.stop(); self.po = wo.play()
    def play_file(self, path, secs=None):
        # wave モジュールを通さずに読む(24 ビット・EXTENSIBLE・96 kHz もそのまま渡す。浮動小数点の WAV は simpleaudio が扱えないので 5)
        i = wav_info(path=path)
        if not i or i[0] != 1 or i[3] not in (8, 16, 24, 32): raise OSError(EIO, "simpleaudio で鳴らせない WAV")
        with open(path, "rb") as f: f.seek(i[5]); data = f.read(i[4])
        self.stop(); self.po = self.sa.play_buffer(data, i[1], i[3] // 8, i[2])
    def play_bytes(self, data, desc="tone"): self.start(self.sa.WaveObject.from_wave_read(wave.open(io.BytesIO(data), "rb")))
    def stop(self):
        if self.po is not None: self.po.stop()
        self.po = None
    def busy(self): return bool(self.po is not None and self.po.is_playing())
    def close(self): self.stop()


def make_backend(spec):
    name, _, opt = (spec or "auto").partition(":")
    if name in ("", "auto"):
        for n in ("winsound", "command", "pygame", "simpleaudio"):
            try: return make_backend(n)
            except ImportError: pass
        print("注意: 音を出す手段(paplay・pw-play・aplay・ffplay・play・pygame・simpleaudio)が見つからないので、練習用の fake を使います(音は出ません)", file=sys.stderr)
        return FakeBackend()
    if name == "fake": return FakeBackend(quiet=(opt == "quiet"))
    if name == "winsound": return WinsoundBackend()
    if name == "command": return CommandBackend()
    if name == "aplay": return CommandBackend(["aplay", "-q"] + (["-D", opt] if opt else []))
    if name == "pygame": return PygameBackend()
    if name == "simpleaudio": return SimpleaudioBackend()
    raise ValueError(f"知らない音のバックエンド: {spec}(auto / winsound / command / aplay / pygame / simpleaudio / fake)")


class Sound(DevMem):
    def __init__(self, spec=None, root=None, base=SOUND_BASE, backend=None):
        self.base, self.size = base, 0x24
        self.root = os.path.realpath(root or os.getcwd())
        self.be, self.warned = backend, False
        self.spec = spec
        self.reg, self.ret = {FREQ: 440, MS: 200, VOL: 100, TIMBRE: 0}, 0

    def backend(self):
        if self.be is None: self.be = make_backend(self.spec)
        return self.be

    def read(self, off):
        if off == RET: return self.ret
        if off == BUSY:
            try: return 1 if self.backend().busy() else 0
            except Exception: return 0
        return self.reg.get(off)

    def write(self, off, v):
        if not isinstance(v, int) or isinstance(v, bool): return
        if off in (PATH, PLEN, FREQ, MS, VOL, TIMBRE): self.reg[off] = v
        elif off == GO: self.ret = self.go(v)

    def resolve(self):
        mem, p, n = self.memory(), self.reg.get(PATH), self.reg.get(PLEN, 0)
        if mem is None or not isinstance(p, int) or not 0 < n <= MAXPATH: return -EINVAL
        out = bytearray()
        for i in range(n):
            b = mem.get(p + 4 * i)
            if not isinstance(b, int) or isinstance(b, bool) or not 1 <= b <= 255: return -EINVAL
            out.append(b)
        try: name = out.decode("utf-8")
        except UnicodeDecodeError: return -EINVAL
        full = os.path.realpath(os.path.join(self.root, name))
        try:
            if os.path.commonpath([self.root, full]) != self.root: return -EACCES
        except ValueError: return -EACCES                  # Windows で別のドライブ
        if os.path.isabs(name) and os.path.realpath(name) != full: return -EACCES
        if not os.path.isfile(full): return -ENOENT
        return full

    def go(self, cmd):
        r = self.reg
        try:
            if cmd == STOP: self.backend().stop(); return 0
            if cmd == PLAY:
                full = self.resolve()
                if isinstance(full, int): return full
                if os.path.getsize(full) > MAXWAV: return -EINVAL
                with open(full, "rb") as f: head = f.read(12)
                if len(head) < 12 or head[:4] != b"RIFF" or head[8:12] != b"WAVE": return -EINVAL
                self.backend().play_file(full, wav_seconds(path=full)); return 0
            if cmd == TONE:
                f, ms, vol, tb = r.get(FREQ, 440), r.get(MS, 200), r.get(VOL, 100), r.get(TIMBRE, 0)
                if not 20 <= f <= 20000 or not 1 <= ms <= 10000 or not 0 <= vol <= 100 or not 0 <= tb < len(TIMBRES): return -EINVAL
                self.backend().play_bytes(tone_wav(f, ms, vol, tb), f"tone {f}Hz {ms}ms" + (f" {TIMBRES[tb][0]}" if tb else "")); return 0
            return -EINVAL
        except ImportError: return -ENODEV
        except OSError as e: return -(e.errno if isinstance(e.errno, int) and e.errno > 0 else EIO)
        except Exception as e:
            if not self.warned: self.warned = True; print(f"SOUND: {type(e).__name__}: {e}", file=sys.stderr)
            return -EIO

    def finish(self): self.release()
    def release(self):
        if self.be is not None:
            try: self.be.close()
            except Exception: pass
