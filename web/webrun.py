"""webrun.py — ブラウザの中(Pyodide)でゲーム機(sign_console.py)を 1 こまずつ動かす。web/worker.mjs が呼ぶ。
装置・読み込み・出来事・エラーの知らせは、窓で動かす時と同じ sign_console.py の物。違うのは、画面を窓に出す代わりに画素を返すことと、待ちをページの側がすること。"""
import json, os, re, sys
from array import array
import sign_console as sc, sign_interp as si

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


class Run:
    def __init__(self): self.con = None; self.log = Log(); self.src = None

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
        if "--gpio" in flags: dev["gpio"] = "fake:quiet"                 # 練習用の偽の装置
        if "--i2c" in flags: dev["i2c"] = "aht25:23.5,61"
        self.disp, self.timer, self.inp = sc.setup("null:" + SCREEN, virtual, script, **dev)
        self.con = sc.Console(PATH, 60, False, self.log)
        self.con.display, self.con.timer = self.disp, self.timer

    def stop(self):
        if self.con is not None: self.con.close(); self.con = None
        self.log.take()

    def frame(self, events="[]"):
        """1 こま進める。{go: 続けるか, paused: 止まって直しを待っているか, reload: 直した物を読み込めたか, log: 知らせ}"""
        for e in json.loads(events): self.inp.push(*e)
        con, n = self.con, self.con.loads
        go = con.frame(); log = re.sub(r"^再読み込み\(\d+ 回目\)\n", "", self.log.take(), flags=re.M)
        log = log.replace("直して保存して", "直して").replace("直して保存すると", "直すと")                          # ここでは保存しなくても、ブロックを直せば届く
        return json.dumps({"go": bool(go), "paused": con.paused or con.env is None, "reload": con.loads != n and n > 0, "log": log}, ensure_ascii=False)

    def pixels(self): return memoryview(array("I", self.disp.pix))       # 0xRRGGBB が 96×96 個


RUN = Run()
