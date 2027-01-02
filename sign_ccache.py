"""sign_ccache.py — コンパイルの結果の覚え(同じ物をもう一度コンパイルする時の待ち時間をなくす。仕様に無い最適化【実装】)。
コマンド行からの `sign.py --asm` だけが使う(sign_asm.cli)。覚えるのは、出せた時のアセンブリと、標準エラーに出した文。

使うのは、次の物がどれも前と同じ時だけ:
  - コンパイラ(sign_*.py・std.sn の中身)と Python の版
  - 指定(オプション・源の名前と場所・書く先)と、SIGN_ で始まる環境変数
  - コンパイルの間に読んだファイルの中身(源・取り込んだファイル・option.ms)と、有るか無いかを尋ねた場所の答え(後から近くに option.ms を置いた時も見分ける)
断った時・途中で止めた時は覚えない。ELF は、覚えたアセンブリから毎回組み立てる。
源を直した時は、途中の結果のうち変わらない物(関数ごとの最適化・取り込むファイルを読んだ木)を使い回す(Shelf)。
置き場は構文木の覚え(sign_interp.py)と同じ: SIGN_CACHE_DIR か ~/.cache/sign。使わないなら SIGN_NO_CACHE=1。古い物から消し、40 個・64 MB までにする。
読めない・壊れている・書けない時は、黙ってふつうにコンパイルする。"""
import hashlib, io, json, os, pickle, re, sys, zlib
HERE = os.path.dirname(os.path.abspath(__file__))
KEEP, KEEP_BYTES, EXT = 40, 64 * 2 ** 20, ".asm.z"
CODE = (".py", ".pyc", ".pyo", ".so", ".pyd", ".dll", ".dylib")      # 読み込んだプログラム。sign_*.py は鍵の側で見る


def on(argv):
    """この指定で覚えを使うか。--list-v2 の関門は時間の限りで答えが変わりうる。PRDBG などは中を見る時の環境変数"""
    return os.environ.get("SIGN_NO_CACHE") != "1" and not any(a in ("-h", "--help") or a.startswith("--list-v2") for a in argv) and not any(os.environ.get(v) for v in ("PRDBG", "SPREADDBG", "FLATDBG", "SIGN_TB"))


def folder(): return os.environ.get("SIGN_CACHE_DIR") or os.path.join(os.path.expanduser("~"), ".cache", "sign")


def state(path):
    """ファイルの今の様子: 中身の印か、"dir"(ファイルでない)か、""(無い)"""
    if os.path.exists(path) and not os.path.isfile(path): return "dir"      # フォルダと装置。Python 3.10 までの random は /dev/urandom を開くので、読むと終わらない
    try:
        with open(path, "rb") as f: return hashlib.sha256(f.read()).hexdigest()
    except OSError: return "dir" if os.path.isdir(path) else ""


def maker():
    """コンパイラの中身・Python の版・環境変数の印"""
    h = hashlib.sha256()
    for n in sorted(os.listdir(HERE)):
        if n.startswith("sign") and n.endswith((".py", ".c")) or n == "std.sn":
            with open(os.path.join(HERE, n), "rb") as f: h.update(n.encode() + b"\0" + hashlib.sha256(f.read()).digest())
    env = sorted((k, v) for k, v in os.environ.items() if k.startswith("SIGN_") and not k.startswith("SIGN_CACHE"))
    h.update(repr((sys.version, HERE, env)).encode("utf-8", "surrogatepass")); return h.hexdigest()


def spot(ext, *what): return os.path.join(folder(), hashlib.sha256(repr(what).encode("utf-8", "surrogatepass")).hexdigest() + ext)


def place(argv, extra):
    """この指定の結果を置くファイル"""
    return spot(EXT, maker(), list(argv), [os.path.abspath(a) for a in argv if not a.startswith("-")], extra)


def load(path):
    """覚えた結果(読んだファイルが今も同じ時だけ)か None"""
    try:
        with open(path, "rb") as f: e = json.loads(zlib.decompress(f.read()).decode("utf-8", "surrogatepass"))
        if not (isinstance(e["text"], str) and isinstance(e["said"], str) and isinstance(e["to"], list) and e["seen"] and all(state(p) == s for p, s in e["seen"])): return None
        os.utime(path); return e
    except (OSError, ValueError, KeyError, TypeError, zlib.error): return None


def save(path, seen, said, text, to):
    if any(state(p) != s for p, s in seen.items()): return      # コンパイルの間に書き換わった物は覚えない
    store(path, json.dumps({"seen": sorted(seen.items()), "said": said, "text": text, "to": to}).encode("utf-8", "surrogatepass"), EXT)


def store(path, data, ext):
    """data を path に置き、同じ種類(ext)の古い物を消す"""
    d = os.path.dirname(path); tmp = path + ".%d.tmp" % os.getpid()
    try:
        os.makedirs(d, mode=0o700, exist_ok=True)
        with open(tmp, "wb") as f: f.write(zlib.compress(data, 6))
        os.replace(tmp, path); all_ = []
        for n in os.listdir(d):
            if n.endswith(ext):
                try: s = os.stat(os.path.join(d, n)); all_.append((s.st_mtime, s.st_size, n))
                except OSError: pass
        size = 0
        for i, (_, z, n) in enumerate(sorted(all_, reverse=True)):
            size += z
            if i and (i >= KEEP or size > KEEP_BYTES):
                try: os.remove(os.path.join(d, n))
                except OSError: pass
    except (OSError, ValueError, TypeError):
        try: os.remove(tmp)
        except OSError: pass


def fetch(path):
    """store で置いた物か None"""
    try:
        with open(path, "rb") as f: data = zlib.decompress(f.read())
        os.utime(path); return data
    except (OSError, zlib.error): return None


LABEL = re.compile(r"(?:\.L|\b__v3h)\d+\b")               # 源の前の方が変わると番号のずれる名前: ラベルと、注釈に出る中の名前
FNS, READ = ".fns.z", ".read.z"
class Shelf:
    """源を直した時のための、途中の結果の棚。
      関数ごとの最適化: 最適化の前の命令列が同じ関数は、前の答えを使う。ラベル `.L12` などの通し番号は、前の関数が変わるとずれるので、出てきた順の番号に直して比べる
      取り込むファイルを読んだ木: 中身と、読み方の旗が同じなら、前の木(sign_asm.read_import の写し)を使う"""
    def __init__(self, argv):
        self.made = maker(); self.path = spot(FNS, self.made, [os.path.abspath(a) for a in argv if not a.startswith("-")]); self.new = {}; self.old = {}; self.used = 0
        try: self.old = json.loads(fetch(self.path) or b"{}")
        except ValueError: pass
        if not isinstance(self.old, dict): self.old = {}

    def optimized(self, lines, optimize):
        names = {}; back = []                              # ラベル → 出てきた順の番号、番号 → ラベル
        def out(m):
            if m[0] not in names: names[m[0]] = "\x01%d\x02" % len(back); back.append(m[0])
            return names[m[0]]
        import sign_opt, sign_peep
        if sign_opt.STAGE[0] is not None or sign_peep.TRACE[0] is not None: return optimize(lines)      # 段ごとの列を見る試験
        key = hashlib.sha256(("%s\n" % sign_peep.OFF[0] + LABEL.sub(out, "\n".join(lines))).encode("utf-8", "surrogatepass")).hexdigest()
        got = self.new.get(key) or self.old.get(key)
        if isinstance(got, str):
            try: res = re.sub("\x01(\\d+)\x02", lambda m: back[int(m[1])], got).split("\n"); self.new[key] = got; self.used += 1; return res
            except IndexError: pass
        n = len(back); res = optimize(lines); text = "\n".join(res)
        if res and not any("\n" in l for l in res): self.new[key] = LABEL.sub(out, text)
        if len(back) != n: self.new.pop(key, None)         # 最適化が新しいラベルを作った(今は無い)
        return res

    def close(self):
        if self.new and self.new != self.old: store(self.path, json.dumps(self.new).encode("utf-8", "surrogatepass"), FNS)

    def read_key(self, *what): return spot(READ, self.made, what)
    def keep(self, path, data): store(path, data, READ)
    def read(self, path):
        """置いた木の綴り(pickle)か None。木に出る型だけなのを確かめる"""
        data = fetch(path)
        if data is None: return None
        try: Trees(io.BytesIO(data)).load(); return data
        except Exception: return None


class Trees(pickle.Unpickler):
    def find_class(self, module, name):
        t = super().find_class(module, name) if (module, name) in (("builtins", "set"), ("builtins", "frozenset")) or module == "sign_interp" and "." not in name else None
        if isinstance(t, type) and issubclass(t, (str, int, float, tuple, list, dict, set, frozenset)): return t      # 木の部品(Char・WInt・Rows)
        raise pickle.UnpicklingError("この型は読まない: %s.%s" % (module, name))


class Watch:
    """コンパイルの間に見たファイルを書き留める。中身は、開く直前に見る(コンパイルの途中で源を書き換えても、前の中身の結果を新しい中身の物として覚えないため)"""
    def __init__(self):
        self.seen = {}; self.live = False; self.here = os.path.join(os.path.abspath(folder()), "")

    def look(self, p):
        if not self.live or isinstance(p, int): return
        try: p = os.path.abspath(os.fsdecode(p))
        except (TypeError, ValueError): return
        if p in self.seen or p.lower().endswith(CODE) or p.startswith(self.here): return
        self.live = False                                  # state も開くので、その間は書き留めない
        try: self.seen[p] = state(p)
        finally: self.live = True

    def __enter__(self):
        def hook(name, args):
            if name == "open" and self.live and not (isinstance(args[1], str) and set(args[1]) & set("wax+")): self.look(args[0])
        def asks(f): return lambda p: (self.look(p), f(p))[1]
        sys.addaudithook(hook); self.old = os.path.exists, os.path.isfile
        os.path.exists, os.path.isfile = map(asks, self.old); self.live = True; return self

    def stop(self): self.live = False

    def __exit__(self, *a): self.live = False; os.path.exists, os.path.isfile = self.old


class Tee:
    """標準エラーに出しながら、出した文を取っておく"""
    def __init__(self, to): self.to = to; self.said = []
    def write(self, s): self.said.append(s); return self.to.write(s)
    def __getattr__(self, n): return getattr(self.to, n)
