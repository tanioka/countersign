"""webrun.py — ブラウザの中(Pyodide)でゲーム機(sign_console.py)を 1 こまずつ動かす。web/worker.mjs が呼ぶ。
装置・読み込み・出来事・エラーの知らせは、窓で動かす時と同じ sign_console.py の物。違うのは、画面を窓に出す代わりに画素を返すことと、待ちをページの側がすること。"""
import builtins, codecs, importlib, io, json, os, re, sys, time
from array import array
import sign_audio, sign_bus, sign_console as sc, sign_gpio, sign_interp as si

# 再帰の上限。ブラウザはスタックが小さく、3000 では Pyodide ごと落ちる(Chromium 159 で測った)。2000 なら、深い再帰は今までどおり `!_` と知らせになる
LIMIT = 2000
DIR = "/game"
PATH = DIR + "/blocks_game.sn"
SCREEN = "96x96"


class Log:
    """ゲーム機の知らせをためて、次のこまで渡す。"""
    def __init__(self): self.parts = []
    def write(self, s): self.parts.append(s)
    def flush(self): pass
    def take(self): s = "".join(self.parts); self.parts.clear(); return s


class PageSound:
    """音のバックエンド: 何を鳴らすかだけをためて、ページ(web/run.js)に鳴らしてもらう。波形は、ページが sign_audio.py と同じ手順で作る。"""
    name = "page"
    def __init__(self, now): self.now, self.out, self.end = now, [], 0
    def play_tone(self, freq, ms, vol, timbre): self.out.append([freq, ms, vol, timbre]); self.end = max(self.end, self.now() + ms)
    def play_file(self, path, secs=None): raise OSError(sign_audio.ENODEV, "WAV は鳴らせない")
    def stop(self): self.out.append(None); self.end = 0
    def busy(self): return self.now() < self.end
    def close(self): pass
    def take(self): o = self.out[:]; self.out.clear(); return o


def timbres():
    """音色の表。ページが波形を作るのに使う(表は sign_audio.py の 1 つだけにする)。"""
    return json.dumps([{"a": t[1], "b": t[2], "p": sign_audio.timbre_params(i)} for i, t in enumerate(sign_audio.TIMBRES)])


class Run:
    def __init__(self): self.con = None; self.log = Log(); self.src = None; self.sound = self.gpio = self.aht = None; self.pins = {}

    def put(self, src):
        """源を置く。動いていれば、次のこまでゲーム機が読み直す(定義だけが入れ替わる)。"""
        if src == self.src: return
        os.makedirs(DIR, exist_ok=True)
        with open(DIR + "/option.ms", "w", encoding="utf-8") as f: f.write("layer : 1\ncharset : `utf32`\n")       # sign_editor.py の OPTION_MS と同じ
        with open(PATH, "w", encoding="utf-8") as f: f.write(src)
        if self.con is not None: self.con.mtime = None                                                          # 時計の刻みが粗くても、変わったと分かるように
        self.src = src

    def start(self, src, flags=(), virtual=False, script=""):
        """初めから動かす。flags はその作品が使う装置(GEN.consoleFlags の答え)。"""
        self.stop(); sys.setrecursionlimit(LIMIT)
        si.MEMORY.clear(); si.WARNINGS.clear(); si.WARN_LINES.clear(); del si.IMPORT_STACK[:]; si.STRICT_GATES = False
        self.src = None; self.put(src)
        dev = {}
        if "--gpio" in flags: dev["gpio"] = "fake:quiet"                 # 練習用の偽の装置。ページの LED・ボタン・つまみとつなぐ
        if "--i2c" in flags: dev["i2c"] = "aht25:23.5,61"
        if "--sound" in flags: dev["sound"] = "fake:quiet"
        self.disp, self.timer, self.inp = sc.setup("null:" + SCREEN, virtual, script, **dev)
        find = lambda cls: next((d for d in si.DEVICES if isinstance(d, cls)), None)
        g, i, s = find(sign_gpio.Gpio), find(sign_bus.I2c), find(sign_audio.Sound)
        self.gpio, self.aht, self.pins, self.sound = g and g.be, i and i.be, {}, None
        if s: self.sound = s.be = PageSound(lambda: self.timer.fake if virtual else time.monotonic() * 1000)
        self.con = sc.Console(PATH, 60, False, self.log)
        self.con.display, self.con.timer = self.disp, self.timer

    def stop(self):
        if self.con is not None: self.con.close(); self.con = None
        self.log.take()

    def frame(self, events="[]"):
        """1 こま進める。events は [種類, 符号, x, y](キーとマウス)か、["pin", ピン, 電圧]・["air", 温度, 湿度](練習用の装置)。
        {go: 続けるか, paused: 止まって直しを待っているか, reload: 直した物を読み込めたか, log: 知らせ, sound: 鳴らす音, pins: 変わったピン {番号: [向き, 値]}}"""
        for e in json.loads(events):
            if e[0] == "pin":
                if self.gpio: self.gpio.inputs[e[1]] = e[2]
            elif e[0] == "air":
                if self.aht: self.aht.t, self.aht.h = e[1], e[2]
            else: self.inp.push(*e)
        con, n = self.con, self.con.loads
        go = con.frame(); log = re.sub(r"^再読み込み\(\d+ 回目\)\n", "", self.log.take(), flags=re.M)
        log = log.replace("直して保存して", "直して").replace("直して保存すると", "直すと")                          # ここでは保存しなくても、ブロックを直せば届く
        pins = {p: [m, self.gpio.levels.get(p, 0)] for p, m in self.gpio.modes.items()} if self.gpio else {}
        new = {p: v for p, v in pins.items() if self.pins.get(p) != v}; self.pins = pins
        return json.dumps({"sound": self.sound.take() if self.sound else [], "pins": new, "go": bool(go), "paused": con.paused or con.env is None, "reload": con.loads != n and n > 0, "log": log}, ensure_ascii=False)

    def pixels(self): return memoryview(array("I", self.disp.pix))       # 0xRRGGBB が 96×96 個


# --- 「Sign を文字で書く」の頁(web/repl.html): REPL と、ファイルを 1 つ動かすこと ---
WORK = "/work"
MAX_OUT = 200_000                                # 1 回に出す文字の数の上限。終わらずに出し続けても、ページが重くならないように


class Out(io.RawIOBase):
    """標準出力・標準エラーの行き先。UTF-8 のバイト列を文字に直してページへ渡す。"""
    def __init__(self, text, kind): self.text, self.kind, self.dec = text, kind, codecs.getincrementaldecoder("utf-8")("replace")
    def writable(self): return True
    def write(self, b):
        s = self.dec.decode(bytes(b)); t = self.text
        if s and t.left > 0:
            t.emit(self.kind, s[:t.left]); t.left -= len(s)
            if t.left <= 0: t.emit("err", "\n(出す文字が多すぎるので、ここから先は出しません。終わらないときは「止める」を押してください)\n")
        return len(b)


class Text:
    """端末で `python3 sign.py` と打つ時と同じ入口(sign_interp._cli)で動かす。動かすたびに処理系を読み直すので、前の作品の跡は残らない。"""
    def __init__(self): self.emit = lambda kind, s: None; self.left = MAX_OUT; self.env = None; self.mods = {}

    def _cli(self, args):
        for n in [n for n in sys.modules if n.startswith("sign_")]: del sys.modules[n]
        it = importlib.import_module("sign_interp")
        def direct(fn): sys.setrecursionlimit(LIMIT); fn()              # ブラウザの中では、大きいスタックのスレッドを作れない
        it.run_with_big_stack = direct
        def end(prompt=""): raise EOFError
        old, builtins.input, sys.argv = builtins.input, end, ["sign.py", *args]
        try: it._cli()
        except SystemExit: pass
        finally: builtins.input = old
        return it

    def _out(self, fn):
        os.makedirs(WORK, exist_ok=True); os.chdir(WORK); self.left = MAX_OUT; old = sys.stdout, sys.stderr
        sys.stdout, sys.stderr = (io.TextIOWrapper(io.BufferedWriter(Out(self, k)), encoding="utf-8", errors="replace", write_through=True, newline="\n") for k in ("out", "err"))
        try: return fn()
        finally:
            for f in (sys.stdout, sys.stderr): f.flush()
            sys.stdout, sys.stderr = old

    def open(self, flags=()):
        """REPL を始める(前の定義は消える)。"""
        def go(): self.it = self._cli(list(flags)); self.env, self.more = self.it.Env(), None      # 入力が無いので、_cli は指定を読んだだけで戻る
        self._out(go); self.mods = {n: m for n, m in sys.modules.items() if n.startswith("sign_")}

    def line(self, s):
        """1 行を打つ。定義の続きを待っていれば True。続きの読み方は、端末の REPL と同じ(空行か、字下げの無い行まで)。"""
        for n in [n for n in sys.modules if n.startswith("sign_")]: del sys.modules[n]
        sys.modules.update(self.mods)
        def go():
            if self.more is not None:
                if s.strip() and s[0] in " \t]": self.more.append(s); return
                src, self.more = "\n".join(self.more) + "\n", None; self.it.repl_input(src, self.env)
                if not s.strip(): return
            if s.rstrip().endswith(("?", "[", ":")): self.more = [s]; return
            self.it.repl_input(s, self.env)
        self._out(go); return self.more is not None

    def file(self, src, flags=()):
        """`python3 sign.py program.sn` と同じ。"""
        def go():
            with open(os.path.join(WORK, "program.sn"), "w", encoding="utf-8") as f: f.write(src)
            self._cli([*flags, "program.sn"])
        self._out(go)


RUN = Run()
TEXT = Text()
