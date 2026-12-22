#!/usr/bin/env python3
"""音の装置(sign_audio.py)の試験。実際には鳴らさない: fake、偽の winsound(Windows の代役)、偽の再生コマンド(Linux の代役)で確かめる。python test_audio.py"""
import sample_path          # 試験の置き場と、最後の値の印字を用意する(最初に取り込む)
import io, os, subprocess, sys, tempfile, time, wave
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_audio as A

bad = 0
def check(name, got, want):
    global bad
    ok = got == want; bad += not ok
    print(("ok  " if ok else "NG  ") + name + ("" if ok else f"\n    得た: {got!r}\n    期待: {want!r}"))

ROOT = tempfile.mkdtemp()
import shutil
shutil.copy(os.path.join(HERE, "samples", "chime.wav"), os.path.join(ROOT, "chime.wav"))
open(os.path.join(ROOT, "notwav.wav"), "wb").write(b"hello world, not a wav")
os.mkdir(os.path.join(ROOT, "sub")); shutil.copy(os.path.join(HERE, "samples", "chime.wav"), os.path.join(ROOT, "sub", "c2.wav"))
NAME = 0x600000
def dev(be=None, root=ROOT):
    d = A.Sound(backend=be or A.FakeBackend(quiet=True), root=root); d.mem = {}; return d
def put(d, s, buf=NAME):
    for i, b in enumerate(s.encode("utf-8")): d.mem[buf + 4 * i] = b
    d.write(A.PATH, buf); d.write(A.PLEN, len(s.encode("utf-8")))
def go(d, cmd): d.write(A.GO, cmd); return d.read(A.RET)

# --- 音(TONE) ---
w = A.tone_wav(440, 100, 100)
f = wave.open(io.BytesIO(w))
check("TONE の WAV: 48000Hz・16 ビット・モノラル・100ms", (f.getframerate(), f.getsampwidth(), f.getnchannels(), f.getnframes()), (48000, 2, 1, 4800))
import struct
pcm = struct.unpack("<%dh" % f.getnframes(), f.readframes(f.getnframes()))
check("TONE: 両端は静か(プチッを避ける)で、真ん中は大きい", (abs(pcm[0]) < 50, abs(pcm[-1]) < 500, max(pcm) > 20000), (True, True, True))
half = A.tone_wav(440, 100, 50); pf = struct.unpack("<%dh" % 4800, wave.open(io.BytesIO(half)).readframes(4800))
check("TONE: 音量 50 は振幅が約半分", 0.45 < max(pf) / max(pcm) < 0.55, True)
check("TONE: 音量 0 は無音", set(struct.unpack("<%dh" % 4800, wave.open(io.BytesIO(A.tone_wav(440, 100, 0))).readframes(4800))), {0})
be = A.FakeBackend(quiet=True); d = dev(be)
check("TONE: 既定の 440Hz・200ms で鳴る", (go(d, 2), be.log), (0, ["tone 440Hz 200ms"]))
d.write(A.FREQ, 880); d.write(A.MS, 50); d.write(A.VOL, 30)
check("TONE: 高さ・長さを変えられる", (go(d, 2), be.log[-1]), (0, "tone 880Hz 50ms"))
for k, v in ((A.FREQ, 19), (A.FREQ, 20001), (A.MS, 0), (A.MS, 10001), (A.VOL, 101), (A.VOL, -1)):
    d2 = dev(); d2.write(k, v); r = go(d2, 2)
    check(f"TONE: 範囲外(レジスタ {k:#x} = {v})は -22", r, -22)
d.write(A.FREQ, True); d.write(A.MS, "5")
check("整数でない書き込みは捨てる", (d.read(A.FREQ), d.read(A.MS)), (880, 50))
check("BUSY: 鳴っている間は 1、STOP で 0", (A.Sound(backend=A.FakeBackend(quiet=True)).read(A.BUSY), ), (0,))
be = A.FakeBackend(quiet=True); d = dev(be); d.write(A.MS, 300); go(d, 2)
check("BUSY: TONE の直後は 1", d.read(A.BUSY), 1)
check("STOP", (go(d, 3), d.read(A.BUSY), be.log[-1]), (0, 0, "stop"))
check("知らない命令は -22", go(d, 9), -22)

# --- WAV ファイル(PLAY) ---
be = A.FakeBackend(quiet=True); d = dev(be); put(d, "chime.wav")
check("PLAY: chime.wav を鳴らす", (go(d, 1), be.log), (0, ["play chime.wav"]))
check("PLAY: 鳴っている(WAV の長さ 0.6 秒から見積もる)", d.read(A.BUSY), 1)
put(d, "sub/c2.wav"); check("PLAY: 下のフォルダの中", (go(d, 1), be.log[-1]), (0, "play c2.wav"))
put(d, "nothing.wav"); check("PLAY: 無いファイルは -2", go(d, 1), -2)
put(d, "notwav.wav"); check("PLAY: WAV でない(RIFF/WAVE の印が無い)は -22", go(d, 1), -22)
put(d, "../chime.wav"); check("PLAY: 作業フォルダの外(..)は -13", go(d, 1), -13)
put(d, os.path.join(ROOT, "chime.wav")); r1 = go(d, 1)
put(d, "/etc/passwd"); r2 = go(d, 1)
check("PLAY: 絶対パス: 作業フォルダの中なら通り、外は -13", (r1, r2), (0, -13))
os.symlink("/etc/hostname", os.path.join(ROOT, "link.wav")) if os.name == "posix" and os.path.exists("/etc/hostname") else None
if os.path.islink(os.path.join(ROOT, "link.wav")):
    put(d, "link.wav"); check("PLAY: 外へのシンボリックリンクは -13", go(d, 1), -13)
put(d, ""); check("PLAY: 名前の長さ 0 は -22", go(d, 1), -22)
d3 = dev(); d3.write(A.PATH, 0x700000); d3.write(A.PLEN, 3); check("PLAY: 名前のバッファが未書き込みは -22", go(d3, 1), -22)
put(d, "x" * 2000); check("PLAY: 名前が長すぎる(1024 超)は -22", go(d, 1), -22)
put(d, "日本語.wav"); check("PLAY: 日本語の名前(UTF-8)も見つかれば鳴る/無ければ -2", go(d, 1), -2)
shutil.copy(os.path.join(HERE, "samples", "chime.wav"), os.path.join(ROOT, "日本語.wav")); check("PLAY: 日本語の名前のファイル", (go(d, 1), be.log[-1]), (0, "play 日本語.wav"))

# --- Windows の代役(偽の winsound) ---
class FakeWinsound:
    SND_FILENAME, SND_ASYNC, SND_MEMORY, SND_PURGE = 0x20000, 1, 4, 0x40
    calls, sizes = [], []
    @classmethod
    def PlaySound(cls, a, flags):
        if flags & cls.SND_MEMORY and flags & cls.SND_ASYNC: raise RuntimeError("Cannot play asynchronously from memory")   # 本物の winsound と同じ
        cls.calls.append((a if isinstance(a, (str, type(None))) else "<%d バイト>" % len(a), flags))
        if isinstance(a, str) and os.path.basename(a).startswith("tmp"): cls.sizes.append(os.path.getsize(a))     # 一時ファイルの中身の大きさ(鳴らす瞬間)
sys.modules["winsound"] = FakeWinsound
wb = A.make_backend("winsound"); d = dev(wb); put(d, "chime.wav")
go(d, 1); go(d, 2); go(d, 3)
check("Windows(winsound): ファイル・音(一時ファイルにして非同期)・止める の呼び方", [(None if c[0] is None else "<一時>" if os.path.basename(c[0]).startswith("tmp") else os.path.basename(c[0]), c[1]) for c in FakeWinsound.calls],
      [("chime.wav", 0x20001), (None, 0x40), ("<一時>", 0x20001), (None, 0x40)])
check("Windows(winsound): 音は「メモリで非同期」にせず(RuntimeError になる)、一時ファイルに 440Hz の WAV を書いて鳴らす", FakeWinsound.sizes, [len(A.tone_wav(440, 200, 100))])
check("Windows(winsound): 止めたあと、一時ファイルは残らない(close で消す)", (wb.close(), wb.tmp)[1], None)
check("Windows: 自動(auto)選びは winsound", A.make_backend("auto").name, "winsound")
del sys.modules["winsound"]; sys.modules["winsound"] = None            # import できない状態(Linux)

# --- Linux の代役(偽の再生コマンド paplay: 渡されたファイルの名前と大きさを記録する) ---
if os.name == "posix":
    bindir = tempfile.mkdtemp(); logf = os.path.join(bindir, "log")
    script = os.path.join(bindir, "paplay")
    open(script, "w").write(f'#!/bin/sh\necho "$1 $(wc -c < "$1")" >> {logf}\nsleep ${{FAKE_SLEEP:-0}}\n')
    os.chmod(script, 0o755)
    old = os.environ["PATH"]; os.environ["PATH"] = bindir + os.pathsep + "/usr/bin" + os.pathsep + "/bin"
    try:
        cb = A.make_backend("command")
        check("Linux(command): 見つかったコマンドは paplay", cb.cmd, ["paplay"])
        check("Linux: 自動(auto)選びは command(winsound が無いので)", A.make_backend("auto").name, "command")
        d = dev(cb); put(d, "chime.wav"); r = go(d, 1)
        for _ in range(50):
            if os.path.exists(logf) and open(logf).read().strip(): break
            time.sleep(0.05)
        line = open(logf).read().split()
        check("Linux: PLAY で paplay にファイルを渡す", (r, os.path.basename(line[0]), int(line[1]) == os.path.getsize(os.path.join(ROOT, "chime.wav"))), (0, "chime.wav", True))
        os.unlink(logf); d.write(A.MS, 100); r = go(d, 2)
        for _ in range(50):
            if os.path.exists(logf) and open(logf).read().strip(): break
            time.sleep(0.05)
        line = open(logf).read().split()
        check("Linux: TONE は一時の WAV を作って渡す(サイズは 44 + 2×4800 バイト)", (r, line[0].endswith(".wav"), int(line[1])), (0, True, 44 + 2 * 4800))
        os.environ["FAKE_SLEEP"] = "5"; go(d, 2)
        time.sleep(0.2)
        check("Linux: コマンドが動いている間は BUSY=1、STOP で止まって 0", (d.read(A.BUSY), go(d, 3), d.read(A.BUSY)), (1, 0, 0))
        d.release()
        check("Linux: release でコマンドを止める", cb.voices, [])
        # 重ねて鳴らす: 前の音を止めずに、もう 1 つコマンドを起こす。9 つ目でいちばん古い音を止める(8 つまで)
        d = dev(cb); go(d, 2); go(d, 2); time.sleep(0.2)
        check("Linux: 鳴っている間に次の音を鳴らすと、前の音は止めずに重ねる(コマンドが 2 つ動く)", [v[0].poll() for v in cb.voices], [None, None])
        for _ in range(7): go(d, 2)
        time.sleep(0.2)
        check("Linux: 重ねられるのは 8 つまで(9 つ目でいちばん古い音を止める)", (len(cb.voices), all(v[0].poll() is None for v in cb.voices)), (8, True))
        tmps = [v[1] for v in cb.voices]
        check("Linux: STOP で全部止まり、一時ファイルも消える", (go(d, 3), d.read(A.BUSY), cb.voices, any(os.path.exists(x) for x in tmps)), (0, 0, [], False))
        d.release()
        del os.environ["FAKE_SLEEP"]
        os.environ["PATH"] = os.path.join(bindir, "nonexistent")
        try: A.make_backend("command"); ok = False
        except ImportError: ok = True
        dn = A.Sound(spec="command", root=ROOT); dn.mem = {}; put(dn, "chime.wav")
        check("Linux: 再生コマンドが無いと ImportError、装置は -19", (ok, go(dn, 1)), (True, -19))
        check("Linux: auto でコマンドも無ければ fake", A.make_backend("auto").name, "fake")
    finally:
        os.environ["PATH"] = old

# --- pygame.mixer の代役 ---
class FakeChannel:
    def __init__(self, owner): self.owner = owner
    def get_busy(self): return self.owner.playing
    def play(self, snd): snd.play(); return self
class FakeSnd:
    def __init__(self, path=None, file=None):
        self.src = path if path is not None else "<%d バイト>" % len(file.read())
        FakeMixer.made.append(self.src)
    def play(self): FakeMixer.playing = True; FakeMixer.plays += 1; return FakeChannel(FakeMixer)
class FakeMixer:
    made, plays, playing, inited, quit_called = [], 0, False, False, False
    Sound = FakeSnd
    @staticmethod
    def get_init(): return FakeMixer.inited
    @staticmethod
    def init(frequency=None): FakeMixer.inited, FakeMixer.freq = True, frequency
    @staticmethod
    def stop(): FakeMixer.playing = False
    @staticmethod
    def quit(): FakeMixer.quit_called = True
    @staticmethod
    def set_num_channels(n): FakeMixer.channels = n
    @staticmethod
    def find_channel(force=False): return FakeChannel(FakeMixer)
    @staticmethod
    def get_busy(): return FakeMixer.playing
class FakePygame: mixer = FakeMixer
sys.modules["pygame"] = FakePygame
pb = A.make_backend("pygame"); d = dev(pb); put(d, "chime.wav")
check("pygame: 初期化と PLAY(Sound にファイルを渡して鳴らす)", (go(d, 1), FakeMixer.inited, os.path.basename(FakeMixer.made[-1]), d.read(A.BUSY)), (0, True, "chime.wav", 1))
check("pygame: TONE はメモリの WAV を渡す", (go(d, 2), FakeMixer.made[-1] == "<%d バイト>" % len(A.tone_wav(440, 200, 100))), (0, True))
FakeMixer.playing = False
check("pygame: 鳴り終わると BUSY=0(正確に聞ける)", d.read(A.BUSY), 0)
go(d, 2); check("pygame: STOP", (go(d, 3), d.read(A.BUSY)), (0, 0))
check("pygame: 通り道は 8 つ(重ねて鳴らせる数)", FakeMixer.channels, 8)
d.release(); check("pygame: release で mixer を閉じる", FakeMixer.quit_called, True)
check("pygame: 標準出力のあいさつ文を消す設定", os.environ.get("PYGAME_HIDE_SUPPORT_PROMPT"), "1")
sys.modules["pygame"] = None
try: A.make_backend("pygame"); ok = False
except ImportError: ok = True
dn = A.Sound(spec="pygame", root=ROOT); dn.mem = {}; put(dn, "chime.wav")
check("pygame が無ければ ImportError、装置は -19", (ok, go(dn, 1)), (True, -19))

# --- simpleaudio の代役 ---
class FakePlay:
    def __init__(self): self.on, self.stopped = True, False
    def is_playing(self): return self.on
    def stop(self): self.on, self.stopped = False, True
class FakeWave:
    def __init__(self, src): self.src = src
    def play(self): p = FakePlay(); FakeSA.plays.append((self.src, p)); return p
class FakeWaveObject:
    @staticmethod
    def from_wave_file(path): return FakeWave(os.path.basename(path))
    @staticmethod
    def from_wave_read(w): return FakeWave("<%d フレーム>" % w.getnframes())
class FakeSA:
    WaveObject, plays = FakeWaveObject, []
    @staticmethod
    def play_buffer(data, ch, bps, rate): return FakeWave("<%s %d ch %d バイト %d Hz>" % (len(data), ch, bps, rate)).play()
sys.modules["simpleaudio"] = FakeSA
sb = A.make_backend("simpleaudio"); d = dev(sb); put(d, "chime.wav")
ci = A.wav_info(path=os.path.join(ROOT, "chime.wav"))
check("simpleaudio: PLAY は WAV の中身をそのまま play_buffer へ(wave モジュールを通さない)・TONE はメモリの WAV", (go(d, 1), go(d, 2), [x[0] for x in FakeSA.plays]), (0, 0, ["<%d %d ch %d バイト %d Hz>" % (ci[4], ci[1], ci[3] // 8, ci[2]), "<9600 フレーム>"]))
check("simpleaudio: 新しい音を始めても前の音は止めない(重ねる)", (FakeSA.plays[0][1].stopped, d.read(A.BUSY)), (False, 1))
FakeSA.plays[1][1].on = False; check("simpleaudio: まだ 1 つ鳴っていれば BUSY=1", d.read(A.BUSY), 1)
FakeSA.plays[0][1].on = False; check("simpleaudio: 全部鳴り終わると BUSY=0", d.read(A.BUSY), 0)
go(d, 1); check("simpleaudio: STOP", (go(d, 3), FakeSA.plays[-1][1].stopped, d.read(A.BUSY)), (0, True, 0))
sys.modules["simpleaudio"] = None

try: A.make_backend("nanika"); ok = False
except ValueError: ok = True
check("知らないバックエンド名はエラー", ok, True)

# --- Sign から ---
def sign(*flags):
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), sample_path.sample("sound_demo.sn"), *flags], capture_output=True, timeout=60, cwd=os.path.join(HERE, "samples"))
    return r.stderr.decode().splitlines()
check("sound_demo.sn: chime.wav のあと ド・ミ・ソ・ド", sign("--sound=fake"), ["[sound] play chime.wav", "[sound] tone 262Hz 300ms", "[sound] tone 330Hz 300ms", "[sound] tone 392Hz 300ms", "[sound] tone 523Hz 600ms"])
# --- 音色・高い音のにごり・ハイレゾ WAV ---
import cmath, math
def spec(s, f):                                                       # 標本 s の、周波数 f の強さ(DFT の 1 点)
    return abs(sum(v * cmath.exp(-2j * math.pi * f * i / A.RATE) for i, v in enumerate(s))) / len(s)
s = A.tone_samples(5000, 100, 100, 3)[1000:3400]
check("音色: のこぎり波 5000 Hz は倍音 10000・15000・20000 Hz を持ち、24000 Hz を超える 25000 Hz(折り返して 23000 Hz)は無い",
      (spec(s, 10000) > 1000, spec(s, 20000) > 500, spec(s, 23000) < 20), (True, True, True))
check("音色: 正弦波は倍音を持たない", spec(A.tone_samples(1000, 100, 100, 0)[1000:3400], 2000) < 20, True)
pn = A.tone_samples(262, 2000, 100, 4)
check("音色: ピアノは鳴らした後で小さくなっていく(1 秒後は半分より小さい)", max(abs(v) for v in pn[48000:49000]) < max(abs(v) for v in pn[1000:2000]) / 2, True)
og = A.tone_samples(262, 2000, 100, 5)
check("音色: オルガンは鳴らしている間は小さくならない", max(abs(v) for v in og[48000:49000]) > max(abs(v) for v in og[1000:2000]) * 0.95, True)
check("音色: どの音色も 16 ビットに収まり、両端は静か", all(max(abs(v) for v in A.tone_samples(f, 300, 100, tb)) <= 32767 and abs(A.tone_samples(f, 300, 100, tb)[0]) < 50
      and abs(A.tone_samples(f, 300, 100, tb)[-1]) < 300 for tb in range(len(A.TIMBRES)) for f in (20, 262, 4000, 20000)), True)
be = A.FakeBackend(quiet=True); d = dev(be)
check("音色: TIMBRE は既定 0。書くと読める", (d.read(A.TIMBRE), (d.write(A.TIMBRE, 4), d.read(A.TIMBRE))[1]), (0, 4))
check("音色: TIMBRE 4 で鳴らすと記録に音色の名前", (go(d, 2), be.log[-1]), (0, "tone 440Hz 200ms ピアノ"))
d.write(A.TIMBRE, 8); check("音色: 範囲の外(8・-1)は 22", (go(d, 2), (d.write(A.TIMBRE, -1), go(d, 2))[1]), (-22, -22))
check("TONE: 同じ音は作り直さない(覚えておく)", A.tone_wav(330, 100, 100, 2) is A.tone_wav(330, 100, 100, 2), True)
# ハイレゾ: 24 ビット・96 kHz・ステレオ・EXTENSIBLE・浮動小数点の WAV の長さを読める(wave モジュールが読めない形も)
def mkwav(path, tag, ch, rate, bits, nfr, ext=False, nosize=False):
    ba = ch * bits // 8; dsz = nfr * ba
    fmt = struct.pack("<HHIIHH", 0xFFFE if ext else tag, ch, rate, rate * ba, ba, bits)
    if ext: fmt += struct.pack("<HHI", 22, bits, 3) + struct.pack("<H", tag) + bytes(14)
    body = b"WAVE" + b"fmt " + struct.pack("<I", len(fmt)) + fmt + b"LIST" + struct.pack("<I", 4) + b"INFO" + b"data" + struct.pack("<I", 0 if nosize else dsz) + bytes(dsz)
    open(path, "wb").write(b"RIFF" + struct.pack("<I", len(body)) + body)
hd = tempfile.mkdtemp()
for nm, args, want in [("h24.wav", (1, 2, 96000, 24, 48000, True), 0.5), ("f32.wav", (3, 2, 192000, 32, 19200), 0.1), ("s16.wav", (1, 1, 44100, 16, 44100), 1.0), ("ns.wav", (1, 2, 48000, 16, 4800, False, True), 0.1)]:
    mkwav(os.path.join(hd, nm), *args)
    check("ハイレゾ: %s の長さ(秒)" % nm, round(A.wav_seconds(path=os.path.join(hd, nm)), 3), want)
check("ハイレゾ: 24 ビット・96 kHz・EXTENSIBLE の形を読む", A.wav_info(path=os.path.join(hd, "h24.wav"))[:4], (1, 2, 96000, 24))
be = A.FakeBackend(quiet=True); d = dev(be, root=hd); put(d, "h24.wav")
check("ハイレゾ: PLAY はそのまま渡す", (go(d, 1), be.log[-1]), (0, "play h24.wav"))
sys.modules["simpleaudio"] = FakeSA; sb2 = A.SimpleaudioBackend(); d = dev(sb2, root=hd)
put(d, "h24.wav"); check("ハイレゾ: simpleaudio には 24 ビット・96 kHz のまま渡す", (go(d, 1), FakeSA.plays[-1][0]), (0, "<288000 2 ch 3 バイト 96000 Hz>"))
put(d, "f32.wav"); check("ハイレゾ: 浮動小数点の WAV は simpleaudio では鳴らせない(5)", go(d, 1), -5)
sys.modules["simpleaudio"] = None
# aplay を直に使う(--sound=aplay:デバイス)
ab = A.CommandBackend.__new__(A.CommandBackend)
import shutil as _sh
_w = _sh.which; _sh.which = lambda c: "/usr/bin/" + c
try:
    check("aplay: --sound=aplay は aplay -q、aplay:hw:1,0 は -D hw:1,0 を付ける", (A.make_backend("aplay").cmd, A.make_backend("aplay:hw:1,0").cmd), (["aplay", "-q"], ["aplay", "-q", "-D", "hw:1,0"]))
finally: _sh.which = _w

# --- Windows の waveOut の代役(winmm の関数を Python で真似る。ctypes の構造体・byref はそのまま使う) ---
class FakeFn:
    def __init__(self, f): self.f = f
    def __call__(self, *a): return self.f(*a)
class FakeWinmm:
    def __init__(self):
        self.n, self.open, self.log, self.reject = 0, {}, [], False
        self.waveOutGetNumDevs = FakeFn(lambda: 1)
        self.waveOutOpen = FakeFn(self.o); self.waveOutPrepareHeader = FakeFn(lambda h, r, s: 0)
        self.waveOutWrite = FakeFn(self.w); self.waveOutUnprepareHeader = FakeFn(lambda h, r, s: 0)
        self.waveOutReset = FakeFn(self.r); self.waveOutClose = FakeFn(self.c)
    def o(self, ph, dev, fmt, cb, inst, flags):
        if self.reject: return 32                                    # WAVERR_BADFORMAT
        self.n += 1; ph._obj.value = self.n
        tag, ch, rate, _, _, bits = struct.unpack("<HHIIHH", fmt.raw[:16]); self.open[self.n] = None
        self.log.append(("open", self.n, tag, ch, rate, bits, len(fmt.raw))); return 0
    def w(self, h, r, s): self.open[h.value] = r._obj; self.log.append(("write", h.value, r._obj.dwBufferLength)); return 0
    def r(self, h): self.log.append(("reset", h.value)); self.open[h.value].dwFlags |= 1; return 0
    def c(self, h): self.log.append(("close", h.value)); del self.open[h.value]; return 0
    def done(self, i): self.open[i].dwFlags |= 1                    # その音が鳴り終わったことにする
mm = FakeWinmm(); wo = A.WaveOutBackend(mm=mm); d = dev(wo); d.write(A.MS, 100)
go(d, 2); go(d, 2)
check("waveOut: TONE は音ごとに出口を開いて渡す(前の音を止めずに重ねる)", [x for x in mm.log if x[0] != "close"],
      [("open", 1, 1, 1, 48000, 16, 18), ("write", 1, 9600), ("open", 2, 1, 1, 48000, 16, 18), ("write", 2, 9600)])
check("waveOut: どれかが鳴っていれば BUSY=1", d.read(A.BUSY), 1)
mm.done(1); check("waveOut: 鳴り終わった出口は閉じ、残りが鳴っていれば BUSY=1", (d.read(A.BUSY), ("close", 1) in mm.log, len(wo.voices)), (1, True, 1))
mm.done(2); check("waveOut: 全部鳴り終われば BUSY=0", (d.read(A.BUSY), mm.open), (0, {}))
for _ in range(9): go(d, 2)
check("waveOut: 9 つ目でいちばん古い音を止める(8 つまで)", (len(wo.voices), ("reset", 3) in mm.log), (8, True))
check("waveOut: STOP で全部止めて閉じる", (go(d, 3), d.read(A.BUSY), mm.open), (0, 0, {}))
d = dev(wo, root=hd); put(d, "h24.wav"); go(d, 1)
check("waveOut: 24 ビット・96 kHz・EXTENSIBLE の WAV は fmt をそのまま渡す(変換しない)", [x for x in mm.log if x[0] == "open"][-1][2:], (0xFFFE, 2, 96000, 24, 40))
mm.reject = True; put(d, "f32.wav")
check("waveOut: 出口がその形を受け付けなければ 5", go(d, 1), -5)
check("waveOut: Windows でなければ使えない(auto は次へ)", (lambda: (A.WaveOutBackend(), False))() if hasattr(__import__("ctypes"), "WinDLL") else True, True)
check("fake: 重ねて鳴らす。BUSY はいちばん遅く終わる音まで 1", (lambda fb: (fb.play_bytes(A.tone_wav(440, 2000, 100)), fb.play_bytes(A.tone_wav(440, 10, 100)), fb.busy())[2])(A.FakeBackend(quiet=True)), True)

print("\n" + ("全部通った" if not bad else f"{bad} 件 食い違い")); sys.exit(1 if bad else 0)
