"""signet-ring の処理系の答え。入出力は root.py と同じ。
比べ方は signet-ring/dt.py をそのまま使う(コンパイラの答えは、要素を 1 つずつ引いて評価器の答えと同じと分かれば、評価器の綴りで返る)。組み立てだけ fork で速くする。"""
import sys, os, json, tempfile, types, subprocess, io, contextlib
here = os.path.dirname(os.path.abspath(__file__)); RING = os.path.join(os.path.dirname(here), "signet-ring")
if sys.path and os.path.abspath(sys.path[0]) == here: sys.path.pop(0)
sys.path.insert(0, RING); W = tempfile.mkdtemp(); os.chdir(W)
import importlib.util
sp = importlib.util.spec_from_file_location("fork", os.path.join(here, "fork.py")); fork = importlib.util.module_from_spec(sp); sp.loader.exec_module(fork)
Q = [json.loads(l) for l in sys.stdin]
with open("q.txt", "w", encoding="utf-8") as f:
    for i, d in enumerate(Q): f.write("%d§%s\n" % (i, d["src"].replace("\n", "⏎").replace("\t", "⇥")))
import sign_interp as S, sign_asm
EMU = compile(open(os.path.join(RING, "a64emu.py"), encoding="utf-8").read(), "a64emu.py", "exec"); real = subprocess.run; SLOW = []


def run(cmd, **k):
    if cmd[:2] == ["python3", "sign_interp.py"]:
        def fn(): sys.argv = cmd[1:]; return S._cli()
    elif cmd[:2] == ["python3", "a64emu.py"]:
        def fn(): sys.argv = cmd[1:]; exec(EMU, {"__name__": "__main__", "__file__": "a64emu.py"})
    else: return real(cmd, **k)
    end, o, e = fork.call(fn, 60)
    return subprocess.CompletedProcess(cmd, 0 if end == "ok" else 1, o, "時間切れ" if end == "時間切れ" else e)


subprocess.run = run; DT = open(os.path.join(RING, "dt.py"), encoding="utf-8").read(); R = {}
os.environ["DT_JSON"] = "1"; os.environ["DT_CHECKINT"] = "1"; OUT = sys.stdout; BAD = {}


class Sink(io.TextIOBase):
    def __init__(self, mode): self.mode, self.b = mode, ""
    def write(self, s):
        self.b += s
        while "\n" in self.b:
            l, self.b = self.b.split("\n", 1)
            if l.startswith("["): x = json.loads(l); R.setdefault(int(x[0]), {})[self.mode] = x
        return len(s)


def kind(v, comp):
    if v.startswith("ERR "): return ["断り", v[4:]]
    if v.startswith("ASMERR"): return ["時間切れ" if "時間切れ" in v else "断り", v[7:]]
    if v.startswith("END trap"): return ["罠", ""]
    if v.startswith(("EMU", "END", "LIST[", "STR[", "SNEST", "FLIST?", "MIX?")): return ["違う", v]                # dt が、評価器の答えと要素が違うと言った物
    return ["値", v]


for mode in ("strict", "default"):
    sys.argv = ["dt.py", "q.txt", mode]; keep = sys.stdout; sys.stdout = Sink(mode)
    try: exec(compile(DT, os.path.join(RING, "dt.py"), "exec"), {"__name__": "dt", "__file__": os.path.join(RING, "dt.py")})
    finally: sys.stdout = keep
for i, d in enumerate(Q):
    r = R.get(i, {}); o = {"k": d["k"]}
    for mode, j in (("strict", 1), ("default", 2)):
        x = r.get(mode); o[mode] = [["壊れ", "dt"], ["壊れ", "dt"]] if x is None else [kind(x[j], False), kind(x[3], True)]
        if x is not None and x[4].startswith("<<<") and o[mode][0][0] == "値" == o[mode][1][0] and x[3] != x[j]: o[mode][1] = ["違う", x[3]]
    print(json.dumps(o, ensure_ascii=False))
