"""test_scratch.py — sign_scratch.html(Scratch 風のブロック)の試験。
  1. コード生成(ページの GEN の部分を node で走らせ、できた Sign を本物の処理系・ゲーム機で動かして値を確かめる)
  2. 画面の操作(Playwright と Chromium があれば。ブロックを棚から落とす・穴に入れる・変数をつくる・プレビュー・自動反映)
"""
import sample_path          # 試験の置き場と、最後の値の印字を用意する(最初に取り込む)
import io, json, os, re, shutil, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_interp as si, sign_console as sc

bad = 0
def check(name, got, want):
    global bad
    ok = got == want
    if not ok: bad += 1
    print(("ok  " if ok else "NG  ") + name + ("" if ok else f"\n    得た: {got!r}\n    期待: {want!r}"))

NODE = shutil.which("node")
HTML = open(os.path.join(HERE, "sign_scratch.html"), encoding="utf-8").read()
GENJS = re.search(r'<script id="gen">([\s\S]*?)</script>', HTML).group(1)
RUNNER = GENJS + "\nlet s='';process.stdin.on('data',d=>s+=d).on('end',()=>process.stdout.write(GEN.generate(JSON.parse(s))));"

def gen(proj):
    with tempfile.NamedTemporaryFile("w", suffix=".js", delete=False, encoding="utf-8") as f: f.write(RUNNER); n = f.name
    try: return subprocess.run([NODE, n], input=json.dumps(proj), capture_output=True, text=True, timeout=30, check=True).stdout
    finally: os.unlink(n)

N = lambda v: {"t": "n", "v": str(v)}
V = lambda n: {"t": "v", "v": n}
OP = lambda o, a, b: {"t": "op", "o": o, "a": a, "b": b}
CMP = lambda o, a, b: {"t": "cmp", "o": o, "a": a, "b": b}
SET = lambda v, e: {"t": "set", "v": v, "e": e}
def proj(vars_, init=(), tick=(), ):
    return {"vars": list(vars_), "scripts": [{"id": 1, "x": 0, "y": 0, "hat": "init", "body": list(init)}, {"id": 2, "x": 0, "y": 100, "hat": "tick", "body": list(tick)}]}

def names_of(src):
    """生成した Sign が変数の置き場に付けた名前(proj["vars"] の並び)。"""
    return re.findall(r"^`変数 [^`]*`\n(\w+) : 0x[0-9A-F]+$", src, re.M)

def vcell(i):
    """i 番目の変数の置き場(8 バイトずつ)。"""
    return 0x200000 + 8 * i

def play(p, frames=1, script="", read=()):
    """生成して動かし、変数の値(vars の並び順)を返す。"""
    src = gen(p)
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn")
    open(path, "w", encoding="utf-8").write(src)
    disp, timer, inp = sc.setup("null:96x96", True, script)
    out = io.StringIO(); con = sc.Console(path, 60, False, out); con.display, con.timer = disp, timer
    for _ in range(frames):
        if not con.frame(): break
        timer.write(4, 16)                                   # 仮想の時計を 1 こま分進める
    vals = [si.MEMORY.get(vcell(i)) for i in range(len(p["vars"]))]
    return vals, out.getvalue(), con, src

def ioplay(src, i2c, pressed=False, devices=True, frames=3):
    """計測・制御の作品を、練習用の偽の GPIO・I2C 装置で動かす。(変数 4 つの値, 出したピンの値, 知らせ)"""
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(src)
    disp, timer, inp = sc.setup("null:96x96", True, "", **({"gpio": "fake:quiet", "i2c": i2c} if devices else {}))
    g = [x for x in si.DEVICES if type(x).__name__ == "Gpio"]
    if g and pressed: g[0].be.inputs[27] = 0
    out = io.StringIO(); con = sc.Console(path, 60, False, out); con.display, con.timer = disp, timer
    for _ in range(frames):
        if not con.frame(): break
        timer.write(4, 16)
    return [si.MEMORY.get(vcell(i)) for i in range(4)], (dict(g[0].be.levels) if g else None), out.getvalue()

def fproj0(vs, ls, fs):
    p = proj(vs, init=[SET(vs[0], N(1)), {"t": "lclear", "l": ls[0]}]); p["lists"] = ls; p["funcs"] = fs
    p["scripts"].append({"id": 3, "x": 0, "y": 0, "hat": "def", "f": fs[0]["name"], "body": []}); return p

def sign_text(pg):
    """エディタの「できた Sign」の全部(折りたたんだ道具の部分と、ブロックの部分)。"""
    return pg.text_content("#tools") + pg.text_content("#code")

def main():
    # --- 式 ---
    vals, err, con, src = play(proj(["a", "b", "c", "d", "e", "f", "g", "h"], init=[
        SET("a", OP("*", OP("+", N(7), N(3)), N(2))),            # 20
        SET("b", OP("/", N(7), N(0))),                            # 0 で割ると 0
        SET("c", OP("%", N(17), N(5))),                           # 2
        SET("d", OP("min", N(4), N(-3))),                         # -3
        SET("e", OP("max", N(4), N(-3))),                         # 4
        SET("f", {"t": "abs", "a": N(-9)}),                       # 9
        SET("g", OP("-", N(0), N(5))),                            # -5
        SET("h", OP("%", N(3), N(0))),                            # 0
    ]))
    check("式: 四則・割り算の 0・あまり・大小・絶対値・負の数", vals, [20, 0, 2, -3, 4, 9, -5, 0])
    check("式: 生成が ok(エラーなし。0 で割った所の知らせだけ)", [l.split(":")[1].strip() for l in err.strip().split("\n")], ["zero-division"])
    # --- 変数は、8 バイトずつ離した番地に付けた名前(仕様の書ける形。`$名前 # 値` は値の名前では !_ なので使わない) ---
    vp = proj(["px", "点", "x", "rect", "a b"], init=[SET("px", N(5)), SET("点", N(7)), SET("x", N(1))], tick=[{"t": "change", "v": "px", "e": V("点")}])
    vsrc = gen(vp); vn = names_of(vsrc)
    check("変数: 半角英数字の名前はそのまま(px)", vn[0], "px")
    check("変数: 日本語・部品の名前・仮引数の名前・空白入りは英語の名前(部品・仮引数と重なれば var_ を付ける。どれも重ならない)", (vn[1:], len(set(vn))), (["point", "var_x", "var_rect", "a_b"], 5))
    check("変数: 8 バイトずつ離した番地に名前を付ける(`px : 0x200000`、書くのは `px # 値`、読むのは `@px`)", ("\npx : 0x200000\n" in vsrc, "\tpx # (@px + @point)\n" in vsrc, "\npoint : 0x200008\n" in vsrc, "$px" in vsrc), (True, True, True, False))
    check("変数: 日本語の名前はコメントで元の名前を示す", "`変数 点(Sign の名前は point)`" in vsrc, True)
    # --- 英語の名前の表(日本語 → 英語)・重なり・生徒が付けた名前 ---
    nn = lambda vs, **k: names_of(gen({**proj(vs), **k}))
    check("英語: 表の語・語に分けてつなぐ・「を」は動詞を前に・かなはローマ字・決められない漢字は v1", nn(["温度", "敵の速さ", "最高点", "窓2", "枠を描く", "じゃんけん", "まっちゃ", "魔王", "ℎ❓"]),
          ["temperature", "enemy_speed", "high_score", "window2", "draw_frame", "janken", "matcha", "v8", "v9"])
    check("英語: 同じ英語になる名前は後ろに数。部品の名前と重なれば var_", nn(["秒", "びょう", "数", "かず"]), ["second", "second2", "var_number", "var_number2"])
    check("英語: 生徒が付けた名前(eng)が先。使えない字・ゲーム機が呼ぶ名前・u と 16 進の字の名前はそのままは使わない", nn(["点", "秒", "数", "差", "和"], eng={"点": "score", "秒": "a b", "数": "tick", "差": "on_key", "和": "uff"}), ["score", "second", "var_tick", "var_on_key", "var_uff"])
    mx = {**fproj0(["点"], ["点", "記録"], [{"name": "点", "params": ["点", "数"], "val": False}]), "eng": {}}; ms = gen(mx)
    check("英語: 変数・リスト・関数・引数が同じ日本語でも、名前は重ならない", ("`変数 点(Sign の名前は point)`" in ms, "`関数「点 点 数」を定義する(手続き)(Sign の名前は func_point arg_point arg_number)`" in ms), (True, True))
    words = re.search(r"const WORDS = `([^`]*)`", HTML).group(1); ent = [e.strip() for e in re.split(r"[/\n]", words) if e.strip()]
    jw = [j for e in ent for j in e.split("=")[0].split()]
    check("英語: 表の形(英語は Sign の名前・段は A1〜B2・日本語の重なりなし)と出典", ([e for e in ent if not re.fullmatch(r"[^=:]+=[A-Za-z][A-Za-z0-9_]*(:(A1|A2|B1|B2))?", e)], len(jw) - len(set(jw)), "『CEFR-J Wordlist Version 1.6』 東京外国語大学投野由紀夫研究室" in HTML), ([], 0, True))
    stale, numbered = [], []
    for f in sorted(os.listdir(os.path.join(HERE, "sign_projects"))):
        if not re.fullmatch(r"jr.*\.json", f): continue
        pj0 = json.load(open(os.path.join(HERE, "sign_projects", f), encoding="utf-8"))
        have = open(os.path.join(HERE, "sign_projects", f[:-5] + ".sn"), encoding="utf-8").read()
        if "nodes" not in pj0 and gen(pj0) != have: stale.append(f)                      # フロー型の作品(nodes)は、変換がページの側にある
        numbered += [(f, x) for x in re.findall(r"Sign の名前は ((?:v|L|f)\d+)\b", have)]
    check("作品: 置いてある .sn は今の生成と同じで、番号だけの名前(v1・L1・f1)が無い", (stale, numbered), ([], []))
    # --- 括弧と説明の置き場所 ---
    ps = gen({**proj(["a", "b"], init=[SET("a", OP("-", N(0), V("b"))), {"t": "if", "c": {"t": "gpbtn", "p": N(27)}, "then": [SET("a", N(1))], "else": []}],
                     tick=[{"t": "rect", "x": V("a"), "y": OP("+", V("b"), N(2)), "w": N(3), "h": N(4), "c": {"t": "c", "v": "#ffffff"}}, {"t": "if", "c": CMP("<", V("a"), N(0)), "then": [SET("a", N(0))], "else": []}])})
    pb = ps[ps.index("`変数の置き場"):]
    check("括弧: 行全体・枝の条件と値・@名前 は包まない。計算の順を示す括弧は残す", ("\tvar_a # (0 - @var_b)\n" in pb, "\trect @var_a (@var_b + 2) 3 4 0rFFFFFF\n" in pb, "\t@var_a < 0 : var_a # 0\n" in pb, re.findall(r"^\t\([^()]*\)$|\(@\w+\)", pb, re.M)), (True, True, True, []))
    check("括弧: 比べの左の呼びは、括弧を残す(外すと alpha1 と alpha2 で読みが分かれる)", "\t(gpbtn 27) = 1 : var_a # 1\n" in pb, True)
    def after_head(src):
        """関数の頭のすぐ下(字下げの深くなる所)に置いた説明の数"""
        ls = src.split("\n"); dp = lambda l: len(l) - len(l.lstrip("\t")); n = 0
        for i, l in enumerate(ls):
            j = i + 1
            while j < len(ls) and ls[j][:1] == "`": j += 1
            if l and l[0] != "`" and j > i + 1 and j < len(ls) and dp(ls[j]) > dp(l): n += 1
        return n
    check("説明: 関数の頭のすぐ下には置かない(式の途中にコメントは置けない)。頭の上に「1 行目」と書く", (after_head(ps), after_head("f : x ?\n`c`\n\tx\n"), "`1 行目: そうなら、a を 0 にする`\nblk" in pb), (0, 1, True))
    # --- 使わない道具は出さない。使う物は、道具の中でたどって使う物まで残る ---
    def tools_of(src):
        """(どこからも使われない道具の定義, 定義が無いのに使っている元の道具の名前)"""
        bare = re.sub(r"`[^`\n]*`", " ", src); ds = re.findall(r"^(\w+) :", bare, re.M)
        used = lambda n: len(re.findall(rf"(?<![0-9A-Za-z_]){n}(?![0-9A-Za-z_])", bare))
        mine = set(names_of(src)) | {"init", "tick"} | {n for n in ds if n.startswith("on_")} | set(re.findall(r"^`関数「.*\n(\w+) :", src, re.M)) | set(re.findall(r"^`リスト [^`]*`\n(\w+) :", src, re.M))
        return [n for n in ds if used(n) < 2 and n not in mine]
    empty = gen(proj([])); one = gen(proj([], tick=[{"t": "num", "v": {"t": "rand", "a": N(6)}, "x": N(1), "y": N(2), "c": {"t": "c", "v": "#ffffff"}}]))
    has = lambda src, n: bool(re.search(rf"^{n} :", src, re.M))
    check("道具: 何も積まなければ、四角・数字・乱数などの道具は出ない", [n for n in ["rect", "line", "number", "digit", "rnd", "mx2", "seq10", "KEY_LEFT"] if has(empty, n)], [])
    check("道具: 数字を描くと、その中で使う道具(digit・seg・mask・rect)も出る。使わない線・大小は出ない", ([n for n in ["number", "digit", "seg", "mask", "rect"] if has(one, n)], [n for n in ["line", "mx2"] if has(one, n)]), (["number", "digit", "seg", "mask", "rect"], []))
    left = {f: tools_of(open(os.path.join(HERE, "sign_projects", f), encoding="utf-8").read()) for f in sorted(os.listdir(os.path.join(HERE, "sign_projects"))) if re.fullmatch(r"jr.*\.sn", f)}
    check("道具: 作品のどれにも、使わない道具の定義が残っていない", {f: v for f, v in left.items() if v}, {})
    hp = {"vars": ["a"], "msgs": ["m"], "sprites": [{"name": "s", "w": 8, "h": 8, "costumes": [["........"] * 8]}], "scripts": [
        {"id": 1, "x": 0, "y": 0, "hat": "onclone", "s": "s", "body": [SET("a", N(77))]}, {"id": 2, "x": 0, "y": 0, "hat": "onmsg", "m": "m", "me": "", "body": [SET("a", N(78))]},
        {"id": 3, "x": 0, "y": 0, "hat": "onnet", "tp": "t/in", "body": [SET("a", N(79))]}, {"id": 4, "x": 0, "y": 0, "hat": "key", "k": "←", "body": [SET("a", N(80))]}]}
    hsrc = gen(hp)
    check("道具: 呼ぶブロックがまだ無い帽子(クローン・メッセージ・ネット・キー)の中身は消えない", [f"# {n}\n" in hsrc for n in (77, 78, 79, 80)], [True] * 4)
    vals, err, _, _ = play({**hp, "scripts": hp["scripts"][:1]}, frames=3)
    check("クローン: 帽子だけの作品も動く(クローンは作られないので、変数は 0 のまま。エラーなし)", (vals, err), ([0], ""))
    check("道具: ブロックを足しても、変数の名前は変わらない(数は、数字の道具が無い作品でも var_number)", names_of(gen(proj(["数"]))), ["var_number"])
    vals, err, con, src = play(vp, frames=3)
    check("変数: 動かして値が入る(px = 5 + 7×3, 点 = 7)", (vals[:2], err), ([26, 7], ""))
    # --- 設計者の流儀: 条件の無い行だけの関数(手続き、R76)に、1 行に 1 つの文。前の行にブロックの文言のコメント ---
    IFB = {"t": "if", "c": CMP(">", V("px"), N(3)), "then": [SET("px", N(1)), {"t": "change", "v": "px", "e": N(2)}], "else": [SET("px", N(9))]}
    cp = proj(["px"], init=[SET("px", N(5))], tick=[{"t": "rect", "x": V("px"), "y": N(1), "w": N(2), "h": N(3), "c": {"t": "c", "v": "#ff0000"}}, IFB])
    csrc = gen(cp)
    check("手続き: 文ごとに、前の行にブロックの文言のコメント(1 行に 1 つの文。seq も | 0 も使わない)", ("`1 行目: 四角 x px y 1 幅 2 高さ 3 #ff0000`\ntick : z ?\n\trect @px 1 2 3 0rFF0000\n" in csrc, "`px を 5 にする`\n\tpx # 5\n" in csrc), (True, True))
    tk = csrc[csrc.index("tick : z ?"):]
    check("手続き: tick は seqN も | 0 も無い(行が並ぶだけ)", ("seq" in tk, "| 0" in tk, tk.startswith("tick : z ?\n")), (False, False, True))
    check("手続き: もし の中身が複数の文なら、枝の無い小さな関数(blkN_then)に分け、1 つなら枝の行にそのまま書く", ("blk1_then : z ?" in csrc, "`1 行目: px を 1 にする`\nblk1_then : z ?\n\tpx # 1\n`px を 2 ずつ変える`\n\tpx # (@px + 2)\n" in csrc, "\t@px > 3 : blk1_then 0\n" in csrc, "\tpx # 9\n" in csrc), (True, True, True, True))
    check("手続き: もし のブロックは、文言・「そうなら」「そうでなければ」・中の文のコメントつき", all(x in csrc for x in ["`ブロック「もし px > 3 なら」`", "`1 行目: そうなら`", "`そうでなければ`", "`1 行目: px を 1 にする`", "`px を 2 ずつ変える`", "`px を 9 にする`"]), True)
    vals, err, con, src = play(cp, frames=1)
    check("手続き: 動かしてもとの意味のまま(px=5>3 → 1 → 3)", (vals, err), ([3], ""))
    many = proj(["px"], init=[], tick=[{"t": "change", "v": "px", "e": N(1)}] * 30)
    vals, err, con, src = play(many, frames=1)
    check("手続き: 文が 30 個でも、行を並べるだけで動く(seq の個数の上限に当たらない)", (vals, err, "seq" in gen(many)[gen(many).index("tick : z ?"):]), ([30], "", False))
    fb = proj(["px", "s"], init=[], tick=[{"t": "for", "v": "s", "n": N(4), "body": [{"t": "change", "v": "px", "e": V("s")}, {"t": "change", "v": "px", "e": N(10)}]}])
    vals, err, con, src = play(fb, frames=1)
    check("手続き: くり返し(blkN の i を 1 ずつ。blkN_step が行を順に行う)  s = 0..3 → px = 6 + 40", (vals[0], err, "blk1_step : i ?" in gen(fb)), (46, "", True))
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", (lambda d: (open(os.path.join(d, "c.sn"), "w", encoding="utf-8").write(csrc), os.path.join(d, "c.sn"))[1])(tempfile.mkdtemp())], capture_output=True, text=True, timeout=60, input="")
    check("手続き: 生成した Sign は --strict でも構文エラーなし(R130 の「枝のある本体の裸の行」も出ない)", ("エラー" in r.stderr, "body-bare-row-between" in r.stderr), (False, False))
    # --- 変数の初期化: 準備で全部 0(ブロックではない)。変数の行の前にコメント。見本はどれも、ブロックでも 0 にする ---
    ip = gen(proj(["px", "s"], init=[SET("px", N(5))]))
    check("初期化: 準備で変数をすべて 0 にし、その行の前に「ブロックではありません」のコメント", ("`変数をすべて 0 にする(ブロックではありません。自分で 0 にするブロックを置くのが手本)`\n\tpx # 0\n\tvar_s # 0\n" in ip, ip.index("\tpx # 0") < ip.index("\tpx # 5")), (True, True))
    m = re.search(r"function example\(\) \{[\s\S]*?\n\}\n", HTML).group(0)
    check("初期化: ボールの見本は、使う変数(点も)を はじめに のブロックで 0 や初期値にする", all(('{t: "set", v: "%s"' % v) in m.split("hat: \"tick\"")[0] for v in ["x", "y", "vx", "vy", "点"]), True)
    # --- マウスの動きが続いても、クリックは押し出されない(動きは 1 つにまとめる) ---
    import sign_gfx as _g
    _i = _g.Input()
    for k in range(300): _i.push(_g.MM, 0, k, k)
    _i.push(_g.MD, 1, 9, 9)
    check("マウス: 動きが続いても行列は 動き 1 + クリック 1", [e[0] for e in _i.q], [_g.MM, _g.MD])
    pj2 = proj(["a"], tick=[]); pj2["scripts"].append({"id": 3, "x": 0, "y": 200, "hat": "mouse", "body": [SET("a", OP("+", V("a"), N(1)))]})
    vals, err, con, src = play(pj2, frames=30, script=",".join(f"{100 + k}:mm:{k}:{k}" for k in range(5)))
    check("マウス: 動いたとき帽子が動く(1 こまにまとめて 1 回以上)", (vals[0] >= 1, err), (True, ""))
    # --- マウスの部品は、帽子がなくても効く ---
    pm = proj(["a", "b", "c"], tick=[SET("a", {"t": "mx"}), SET("b", {"t": "my"}), SET("c", {"t": "mb"})])
    vals, err, con, src = play(pm, frames=20, script="100:mm:5:6")
    check("マウス: 帽子がなくても「マウスの x y」が動く", (vals[:2], err), ([5, 6], ""))
    vals, err, con, src = play(pm, frames=20, script="100:md:3:7:8")
    check("マウス: 帽子がなくても「マウスのボタン」が効く(右ボタン 3)", (vals, err), ([7, 8, 3], ""))
    vals, err, con, src = play(pm, frames=20, script="100:md:1:7:8,200:mu:1:7:8")
    check("マウス: ボタンを離すと 0 に戻る", (vals[2], err), (0, ""))
    # --- 「クリックされたとき」は左ボタンだけ ---
    pc = proj(["a"]); pc["scripts"].append({"id": 3, "x": 0, "y": 200, "hat": "click", "body": [SET("a", OP("+", V("a"), N(1)))]})
    for btn, want in ((1, 1), (3, 0), (2, 0)):
        vals, err, con, src = play(pc, frames=8, script=f"100:md:{btn}:10:20")
        check(f"クリック: ボタン {btn} で帽子が{'動く' if want else '動かない'}", (vals, err), ([want], ""))
    # --- 条件 ---
    def branch(cond, then=1, els=2):
        return play(proj(["r"], tick=[{"t": "if", "c": cond, "then": [SET("r", N(then))], "else": [SET("r", N(els))]}]))[0][0]
    check("もし: 真", branch(CMP("<", N(1), N(2))), 1)
    check("もし: 偽 → でなければ", branch(CMP(">", N(1), N(2))), 2)
    check("もし: = が等しい", branch(CMP("=", N(3), N(3))), 1)
    check("もし: ≠ が違う", branch(CMP("!=", N(3), N(4))), 1)
    check("もし: ≠ が等しい", branch(CMP("!=", N(3), N(3))), 2)
    check("もし: ≦ ≧", (branch(CMP("<=", N(3), N(3))), branch(CMP(">=", N(2), N(3)))), (1, 2))
    check("もし: かつ", (branch({"t": "and", "a": CMP("<", N(1), N(2)), "b": CMP("<", N(2), N(3))}), branch({"t": "and", "a": CMP("<", N(1), N(2)), "b": CMP(">", N(2), N(3))})), (1, 2))
    check("もし: または", (branch({"t": "or", "a": CMP(">", N(1), N(2)), "b": CMP("<", N(2), N(3))}), branch({"t": "or", "a": CMP(">", N(1), N(2)), "b": CMP(">", N(2), N(3))})), (1, 2))
    check("もし: でない(比較・かつ・または・二重)",
          (branch({"t": "not", "a": CMP("<", N(1), N(2))}), branch({"t": "not", "a": {"t": "and", "a": CMP("<", N(1), N(2)), "b": CMP("<", N(2), N(3))}}),
           branch({"t": "not", "a": {"t": "or", "a": CMP(">", N(1), N(2)), "b": CMP(">", N(2), N(3))}}), branch({"t": "not", "a": {"t": "not", "a": CMP("<", N(1), N(2))}}),
           branch({"t": "not", "a": CMP("=", N(3), N(3))})), (2, 2, 1, 1, 2))
    check("もし: 空の条件は偽", branch(None), 2)
    check("もし: 空の枝", play(proj(["r"], tick=[{"t": "if", "c": CMP("<", N(1), N(2)), "then": [], "else": []}, SET("r", N(7))]))[0], [7])
    # --- 入れ子の もし ---
    inner = {"t": "if", "c": CMP(">", V("r"), N(5)), "then": [SET("r", N(100))], "else": [SET("r", N(-100))]}
    check("入れ子の もし", play(proj(["r"], init=[SET("r", N(9))], tick=[{"t": "if", "c": CMP("<", N(1), N(2)), "then": [inner], "else": []}]))[0], [100])
    # --- くりかえし ---
    check("くりかえし: 0 から n 未満", play(proj(["i", "s"], init=[SET("s", N(0))], tick=[SET("s", N(0)), {"t": "for", "v": "i", "n": N(5), "body": [{"t": "change", "v": "s", "e": V("i")}]}]))[0], [4, 10])
    check("くりかえし: 0 回", play(proj(["i", "s"], tick=[SET("s", N(3)), {"t": "for", "v": "i", "n": N(0), "body": [SET("s", N(99))]}]))[0][1], 3)
    check("くりかえし: 入れ子(3×4=12 回)", play(proj(["i", "j", "s"], tick=[SET("s", N(0)), {"t": "for", "v": "i", "n": N(3), "body": [{"t": "for", "v": "j", "n": N(4), "body": [{"t": "change", "v": "s", "e": N(1)}]}]}]))[0][2], 12)
    check("くりかえし: 長い(300 回)", play(proj(["i", "s"], tick=[SET("s", N(0)), {"t": "for", "v": "i", "n": N(300), "body": [{"t": "change", "v": "s", "e": N(1)}]}]))[0][1], 300)
    # --- 並びが長い(seq の入れ子) ---
    check("文が 25 個", play(proj(["a"], init=[SET("a", N(0))], tick=[{"t": "change", "v": "a", "e": N(1)}] * 25))[0], [25])
    # --- 描く(画面の画素) ---
    p = proj(["x"], tick=[{"t": "clear", "c": {"t": "c", "v": "#000000"}}, {"t": "rect", "x": N(3), "y": N(4), "w": N(2), "h": N(2), "c": {"t": "c", "v": "#ff0000"}},
                          {"t": "line", "x": N(0), "y": N(0), "x2": N(9), "y2": N(0), "c": {"t": "c", "v": "#00ff00"}}, {"t": "num", "e": N(1234), "x": N(20), "y": N(20), "c": {"t": "c", "v": "#ffffff"}}])
    vals, err, con, src = play(p)
    d = con.display
    W = d.w
    check("描く: 四角・線・画面の色", (d.pix[4 * W + 3], d.pix[5 * W + 4], d.pix[0 * W + 5], d.pix[50 * W + 50]), (0xFF0000, 0xFF0000, 0x00FF00, 0))
    check("描く: 数字(1234 の 1 の縦棒)", d.pix[20 * W + 22] in (0xFFFFFF, 0), True)
    # --- 文字(5×7 のフォント) ---
    COL = lambda v: {"t": "c", "v": v}
    FA = [".###.", "#...#", "#...#", "#####", "#...#", "#...#", "#...#"]
    FB = ["####.", "#...#", "#...#", "####.", "#...#", "#...#", "####."]
    p = proj(["x"], tick=[{"t": "clear", "c": COL("#000000")}, {"t": "text", "txt": "AB a", "x": N(3), "y": N(4), "k": N(1), "c": COL("#ffff00")},
                          {"t": "text", "txt": "A", "x": N(3), "y": N(20), "k": N(2), "c": COL("#00ffff")}, {"t": "rect", "x": N(60), "y": N(60), "w": N(2), "h": N(2), "c": COL("#ff0000")}])
    vals, err, con, src = play(p)
    d = con.display; W = d.w
    cell = lambda x0, y0, w, h, c: ["".join("#" if d.pix[(y0 + j) * W + x0 + i] == c else "." for i in range(w)) for j in range(h)]
    check("文字: 生成が ok(エラーなし)", err, "")
    check("文字: 'A' の形(倍率 1)", cell(3, 4, 5, 7, 0xFFFF00), FA)
    check("文字: 次の字は 6 画素右('B')", cell(9, 4, 5, 7, 0xFFFF00), FB)
    check("文字: 空白をはさんで 'a' は 18 画素右(a の形の一部がある)", sum(r.count("#") for r in cell(21, 4, 5, 7, 0xFFFF00)) > 5, True)
    check("文字: 倍率 2(A の 1 行目が 2×2、2 行目 #...# は ##......##)", (cell(3, 20, 10, 2, 0x00FFFF), cell(3, 22, 10, 1, 0x00FFFF)), (["..######..", "..######.."], ["##......##"]))
    check("文字: 後の命令(四角)も効く・SCALE は元に戻る", (d.pix[60 * W + 60], d.reg.get(0x30)), (0xFF0000, 1))
    check("文字: 使った字の形だけを出力に入れる(A・B・a。全部は入れない)", (src.count("\tc = ") , "fglyph" in src), (3, True))
    check("毎こまの終わりに画面が出る(present)", d.reg[0x24], 1)
    # 字の形は 1 回だけ並べる: 並べた後に番地の中身を書き換えると、次のこまの絵にその点が出る(毎こま並べ直していれば、元の形に戻る)
    dot = lambda c, i: 0x1E0000 + 4 * (c * 36 + i)
    check("文字: 描いた字(A・B・a)は並べ終わった印が 1、描いていない字(C)には触らない", [si.MEMORY.get(dot(c, 35)) for c in (65, 66, 97, 67)], [1, 1, 1, None])
    si.MEMORY[dot(65, 0)] = 1; con.frame()
    check("文字: 字の形は 1 回だけ並べる(2 こま目は並べ直さない)", cell(3, 4, 5, 7, 0xFFFF00), ["####."] + FA[1:])
    p["scripts"][-1]["body"].append({"t": "text", "txt": "B", "x": N(40), "y": N(4), "k": N(1), "c": COL("#00ff00")})      # 動かしたまま、文字のブロックを足す(init は走らない)
    p["scripts"][-1]["body"].append({"t": "text", "txt": "C", "x": N(50), "y": N(4), "k": N(1), "c": COL("#00ff00")})
    open(con.path, "w", encoding="utf-8").write(gen(p)); con.frame()
    check("文字: 動かしたまま足した字も出る(B・C)", (con.loads, cell(40, 4, 5, 7, 0x00FF00), cell(50, 4, 5, 7, 0x00FF00)), (2, FB, [".###.", "#...#", "#....", "#....", "#....", "#...#", ".###."]))
    src0 = gen(proj(["x"], tick=[{"t": "clear", "c": COL("#000000")}]))
    check("文字: 使わなければフォントを出力しない", ("fglyph" in src0, "fch" in src0), (False, False))
    check("文字: 文字が空・範囲外だけなら何も描かない(エラーなし)", play(proj(["x"], tick=[{"t": "text", "txt": "日本", "x": N(3), "y": N(4), "k": N(1), "c": COL("#ffffff")}]))[1], "")
    # --- 乱数・キー・おわる ---
    vals, err, con, src = play(proj(["r"], tick=[SET("r", {"t": "rand", "a": N(10)})]), frames=50)
    check("乱数: 0〜9 の範囲", 0 <= vals[0] < 10, True)
    seen = set()
    for k in range(30):
        v, *_ = play(proj(["r"], init=[], tick=[SET("r", {"t": "rand", "a": N(10)})]), frames=k + 1); seen.add(v[0])
    check("乱数: 値がばらつく", len(seen) >= 5, True)
    check("乱数: 0 未満の幅は 0", play(proj(["r"], tick=[SET("r", {"t": "rand", "a": N(0)})]), frames=3)[0], [0])
    keyp = lambda k: {"t": "key", "k": k}
    kp = proj(["r"], tick=[{"t": "if", "c": keyp("left"), "then": [SET("r", N(1))], "else": [SET("r", N(2))]}])
    check("キー: 押されていない", play(kp)[0], [2])
    check("キー: 押されている(台本)", play(kp, frames=3, script="0:kd:28")[0], [1])
    check("キー: 文字キー a", play(proj(["r"], tick=[{"t": "if", "c": keyp("a"), "then": [SET("r", N(1))], "else": [SET("r", N(2))]}]), frames=3, script="0:kd:a")[0], [1])
    check("キー: でない", play(proj(["r"], tick=[{"t": "if", "c": {"t": "not", "a": keyp("left")}, "then": [SET("r", N(1))], "else": [SET("r", N(2))]}]))[0], [1])
    vals, err, con, src = play(proj(["r"], tick=[{"t": "change", "v": "r", "e": N(1)}, {"t": "if", "c": CMP(">", V("r"), N(2)), "then": [{"t": "stop"}], "else": []}]), frames=50)
    check("ゲームをおわる: tick が -1 を返して止まる", (vals, con.frames), ([3], 3))
    # --- 変数の自動追加(棚に無い名前でも動く) ---
    check("棚に無い変数名でも動く", play({"vars": [], "scripts": [{"id": 1, "x": 0, "y": 0, "hat": "tick", "body": [SET("ふしぎ", N(5))]}]})[0] == [], True)
    # --- 帽子が無い積み重ねは動かない・複数の帽子は上から順 ---
    p2 = {"vars": ["a"], "scripts": [{"id": 1, "x": 0, "y": 50, "hat": "tick", "body": [SET("a", N(2))]}, {"id": 2, "x": 0, "y": 10, "hat": "tick", "body": [SET("a", N(1))]},
                                        {"id": 3, "x": 0, "y": 200, "hat": None, "body": [SET("a", N(99))]}]}
    check("帽子の無い積み重ねは動かない・上の帽子から順", play(p2)[0], [2])
    # --- イベントの帽子 ---
    def hat(h, body, k=None, y=0):
        d = {"id": 9, "x": 0, "y": y, "hat": h, "body": body}
        if k: d["k"] = k
        return d
    ev = lambda scripts, vars_=("r", "s"): {"vars": list(vars_), "scripts": [hat("tick", [])] + scripts}
    check("イベント: キーが押されたとき(1 回ずつ。押しっぱなしの繰り返しは数えない)",
          play(ev([hat("key", [{"t": "change", "v": "r", "e": N(1)}], "left")]), frames=40, script="100:kd:28,110:kd:28,120:kd:28,130:ku:28,300:kd:28")[0][0], 2)
    check("イベント: 違うキーは呼ばない", play(ev([hat("key", [SET("r", N(5))], "left")]), frames=20, script="100:kd:29")[0][0], 0)
    check("イベント: キーごとに別の帽子", play(ev([hat("key", [SET("r", N(1))], "left"), hat("key", [SET("s", N(2))], "a")]), frames=30, script="100:kd:a,200:kd:28")[0], [1, 2])
    check("イベント: 同じキーの帽子は上から順に続く", play(ev([hat("key", [SET("r", N(2))], "a", y=50), hat("key", [SET("r", N(1))], "a", y=10)]), frames=20, script="100:kd:a")[0][0], 2)
    check("イベント: キーが離されたとき", play(ev([hat("keyup", [SET("r", N(7))], "a")]), frames=30, script="100:kd:a,200:ku:a")[0][0], 7)
    vals, err, con, src = play(ev([hat("click", [SET("r", {"t": "mx"}), SET("s", {"t": "my"})])]), frames=30, script="100:md:1:33:44")
    check("イベント: クリックされたとき(マウスの x y)", vals, [33, 44])
    check("イベント: クリックのボタン", play(ev([hat("click", [SET("r", {"t": "mb"})])]), frames=30, script="100:md:1:5:6")[0][0], 1)
    check("イベント: マウスが動いたとき", play(ev([hat("mouse", [SET("r", {"t": "mx"}), SET("s", {"t": "my"})])]), frames=30, script="100:mm:12:34")[0], [12, 34])
    check("イベント: マウスの位置は毎こまの帽子からも読める", play({"vars": ["r"], "scripts": [hat("tick", [SET("r", {"t": "my"})]), hat("mouse", [])]}, frames=30, script="100:mm:12:34")[0][0], 34)
    vals, err, con, src = play(ev([hat("key", [{"t": "stop"}], "q")]), frames=50, script="100:kd:q")
    check("イベント: 「ゲームをおわる」で終わる", con.frames < 50, True)
    vals, err, con, src = play(ev([hat("key", [SET("r", N(1))], "a")]), frames=50, script="100:close")
    check("イベント: 帽子があれば閉じるで終わる", con.frames < 50, True)
    check("イベント: 帽子の中の もし・くりかえしも動く", play(ev([hat("key", [{"t": "for", "v": "s", "n": N(4), "body": [{"t": "change", "v": "r", "e": N(1)}]}], "a")]), frames=30, script="100:kd:a")[0][0], 4)
    check("イベント: 帽子が無ければ従来どおり(q で終わる)", play(proj(["r"], tick=[]), frames=50, script="100:kd:q")[2].frames < 50, True)
    # --- スプライト(絵を番地に置き、装置の BLIT で描く) ---
    YEL, RED, BLU = 0xF5D90A, 0xE0453A, 0x2AA8E0
    SPR = lambda name, rows, *more, w=None: {"name": name, "w": w or len(rows[0]), "h": len(rows), "costumes": [rows, *more]}
    SD = lambda n: {"t": "spdraw", "s": n}
    SS = lambda n, x, y: {"t": "spset", "s": n, "x": N(x), "y": N(y)}
    def shot(p, frames=2):
        vals, err, con, src = play(p, frames=frames)
        d = con.display; return (lambda x, y: d.pix[y * d.w + x]), vals, err, src
    def sprj(sprites, init=(), tick=(), vars_=()):
        q = proj(list(vars_), init=list(init), tick=list(tick)); q["sprites"] = sprites; return q
    BG = {"t": "clear", "c": {"t": "c", "v": "#000000"}}
    two = SPR("a", ["e.", ".c"])
    px, vals, err, src = shot(sprj([two], init=[SS("a", 10, 20)], tick=[BG, SD("a")]))
    check("スプライト: 描く(位置と色。透明は描かない)", (px(10, 20), px(11, 20), px(10, 21), px(11, 21), err), (YEL, 0, 0, RED, ""))
    px, *_ = shot(sprj([two], init=[SS("a", 10, 20), {"t": "spscale", "s": "a", "e": N(3)}], tick=[BG, SD("a")]))
    check("スプライト: 大きさ 3 倍", (px(10, 20), px(12, 22), px(13, 20), px(13, 23), px(15, 25), px(16, 25)), (YEL, YEL, 0, RED, RED, 0))
    px, *_ = shot(sprj([two], init=[SS("a", 10, 20), {"t": "spflip", "s": "a", "f": "1"}], tick=[BG, SD("a")]))
    check("スプライト: 左右反転", (px(10, 20), px(11, 20), px(10, 21), px(11, 21)), (0, YEL, RED, 0))
    px, *_ = shot(sprj([two], init=[SS("a", 10, 20), {"t": "spflip", "s": "a", "f": "2"}], tick=[BG, SD("a")]))
    check("スプライト: 上下反転", (px(10, 20), px(11, 20), px(10, 21), px(11, 21)), (0, RED, YEL, 0))
    two2 = SPR("a", ["e.", ".c"], ["h.", ".h"], ["cc", "cc"])
    px, *_ = shot(sprj([two2], init=[SS("a", 5, 5), {"t": "spcost", "s": "a", "e": N(2)}], tick=[BG, SD("a")]))
    check("スプライト: 見た目を 2 番にする", (px(5, 5), px(6, 6), px(6, 5)), (BLU, BLU, 0))
    px, *_ = shot(sprj([two2], init=[SS("a", 5, 5)], tick=[BG, SD("a"), {"t": "spnext", "s": "a"}]), frames=3)
    check("スプライト: 見た目を次にする(毎こま 1 → 2 → 3 番)", (px(6, 5), px(5, 5)), (RED, RED))
    px, *_ = shot(sprj([two2], init=[SS("a", 5, 5)], tick=[BG, SD("a"), {"t": "spnext", "s": "a"}]), frames=4)
    check("スプライト: 見た目は 1 周して戻る", (px(5, 5), px(6, 5)), (YEL, 0))
    px, *_ = shot(sprj([two2], init=[SS("a", 5, 5), {"t": "spshow", "s": "a", "show": "0"}], tick=[BG, SD("a")]))
    check("スプライト: かくすと描かない", px(5, 5), 0)
    px, *_ = shot(sprj([two], init=[SS("a", 10, 20)], tick=[BG, SD("a"), {"t": "spmove", "s": "a", "x": N(2), "y": N(-1)}]), frames=3)
    check("スプライト: ずつ動かす(毎こま x+2 y-1。3 こまめは (14,18))", (px(14, 18), px(10, 20), px(12, 19)), (YEL, 0, 0))
    px, *_ = shot(sprj([two], init=[SS("a", -1, -1)], tick=[BG, SD("a")]))
    check("スプライト: 画面の外へはみ出しても落ちない", px(0, 0), RED)
    ref = lambda p_, k: {"t": "sp", "s": "a", "p": p_}
    vals, err, con, src = play(sprj([SPR("a", ["ee", "ee", "ee"]), ], init=[SS("a", 7, 9), {"t": "spscale", "s": "a", "e": N(4)}, {"t": "spcost", "s": "a", "e": N(1)},
                                      SET("p", ref("x", 0)), SET("q", ref("y", 0)), SET("r", ref("scale", 0)), SET("s", ref("w", 0)), SET("t", ref("h", 0)), SET("u", ref("costume", 0))],
                                tick=[], vars_=list("pqrstu")), frames=1)
    check("スプライト: x y 大きさ 幅 高さ 見た目の番号を読める", vals, [7, 9, 4, 8, 12, 1])
    two_sp = [SPR("a", ["ee", "ee"]), SPR("b", ["cc", "cc"])]
    TOUCH = {"t": "touch", "a": "a", "b": "b"}
    def touching(ax, ay, bx, by, extra=(), neg=False):
        c = {"t": "not", "a": TOUCH} if neg else TOUCH
        return play(sprj(two_sp, init=[SS("a", ax, ay), SS("b", bx, by), *extra], tick=[{"t": "if", "c": c, "then": [SET("r", N(1))], "else": []}], vars_=["r"]), frames=2)[0][0]
    check("スプライト: 触れた(重なる)", touching(10, 10, 11, 11), 1)
    check("スプライト: 触れた(同じ位置)", touching(10, 10, 10, 10), 1)
    check("スプライト: 触れない(辺が接するだけ・離れている)", (touching(10, 10, 12, 10), touching(10, 10, 30, 40)), (0, 0))
    check("スプライト: 大きさを掛けて触れる", touching(10, 10, 15, 10, extra=[{"t": "spscale", "s": "a", "e": N(4)}]), 1)
    check("スプライト: でない(触れていなければ 1)", (touching(10, 10, 30, 30, neg=True), touching(10, 10, 10, 10, neg=True)), (1, 0))
    check("スプライト: かくした物には触れない", touching(10, 10, 10, 10, extra=[{"t": "spshow", "s": "b", "show": "0"}]), 0)
    check("スプライト: 触れた(上下の離れ)", touching(10, 10, 11, 12), 0)
    vals, err, con, src = play(sprj([], init=[{"t": "spset", "s": "x", "x": N(1), "y": N(2)}], tick=[{"t": "spdraw", "s": "x"}, SET("r", {"t": "sp", "s": "x", "p": "x"})], vars_=["r"]), frames=2)
    check("スプライト: 1 つも無いときブロックは何もしない(落ちない)", (vals, err), ([0], ""))
    # 絵を直して保存 → 続きから動いたまま絵が変わる(init は走らない)
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn")
    base = sprj([SPR("a", ["e"])], init=[SS("a", 3, 3), SET("r", N(0))], tick=[BG, SD("a"), {"t": "change", "v": "r", "e": N(1)}], vars_=["r"])
    open(path, "w", encoding="utf-8").write(gen(base)); rn = vcell(0)
    disp, timer, inp = sc.setup("null:96x96", True, ""); out = io.StringIO()
    con = sc.Console(path, 60, False, out); con.display, con.timer = disp, timer
    for _ in range(3): con.frame(); timer.write(4, 16)
    before = disp.pix[3 * 96 + 3]
    base["sprites"] = [SPR("a", ["h"])]
    open(path, "w", encoding="utf-8").write(gen(base)); os.utime(path, (time.time() + 5, time.time() + 5))
    for _ in range(3): con.frame(); timer.write(4, 16)
    check("スプライト: 絵を直すと続きから変わる(変数 r は 0 に戻らない)", (before, disp.pix[3 * 96 + 3], si.MEMORY.get(rn), out.getvalue().count("エラー")), (YEL, BLU, 6, 0))
    big = SPR("a", ["e" * 16] * 16)
    px, *_ = shot(sprj([big], init=[SS("a", 0, 0)], tick=[BG, SD("a")]))
    check("スプライト: 16×16 まで", (px(0, 0), px(15, 15), px(16, 16)), (YEL, YEL, 0))
    px, *_ = shot(sprj([SPR("a", ["eXe", "e.."])], init=[SS("a", 0, 0)], tick=[BG, SD("a")]))
    check("スプライト: 知らない文字は透明", (px(0, 0), px(1, 0), px(2, 0)), (YEL, 0, YEL))
    sp_src = gen(sprj(two_sp, init=[SS("a", 1, 1)], tick=[SD("a"), {"t": "if", "c": TOUCH, "then": [{"t": "spnext", "s": "b"}], "else": []}]))
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(sp_src)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", path], capture_output=True, text=True, timeout=60)
    check("スプライト: 生成した Sign は --strict でもエラーなし", ("エラー" in r.stderr, r.returncode), (False, 0))
    # --- 時計のアラーム(n ミリ秒ごと・はじまって n ミリ秒後) ---
    TH = lambda kind, ms, body, y=0: {"id": 9 + y, "x": 0, "y": y, "hat": kind, "ms": N(ms), "body": body}
    def tm(hats, frames=40, vars_=("r", "s")):
        q = {"vars": list(vars_), "scripts": [{"id": 1, "x": 0, "y": 0, "hat": "tick", "body": []}, *hats]}
        return play(q, frames=frames)
    inc = lambda v: [{"t": "change", "v": v, "e": N(1)}]
    check("時計: 100 ミリ秒ごと(640 ミリ秒で 6 回)", tm([TH("every", 100, inc("r"))])[0][0], 6)
    check("時計: はじまって 200 ミリ秒後に 1 回だけ", tm([TH("after", 200, inc("r"))])[0][0], 1)
    check("時計: 帽子ごとに別の周期", tm([TH("every", 100, inc("r"), 0), TH("every", 320, inc("s"), 50)])[0], [6, 1])
    check("時計: 0 や負の周期でも固まらない(毎こま)", tm([TH("every", 0, inc("r"))], frames=10)[0][0] >= 8, True)
    check("時計: 帽子の中の もし・おわる", tm([TH("every", 50, [{"t": "stop"}])], frames=40)[2].frames < 40, True)
    vals, err, con, src = tm([TH("every", 100, inc("r"))])
    check("時計: エラーなし", err, "")
    # 周期を直して保存 → 付け直される(変数は続きから)
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn")
    q = {"vars": ["r"], "scripts": [{"id": 1, "x": 0, "y": 0, "hat": "tick", "body": []}, TH("every", 100, inc("r"))]}
    open(path, "w", encoding="utf-8").write(gen(q)); rn = vcell(0)
    disp, timer, inp = sc.setup("null:96x96", True, ""); out = io.StringIO()
    con = sc.Console(path, 60, False, out); con.display, con.timer = disp, timer
    for _ in range(20): con.frame(); timer.write(4, 16)
    r1 = si.MEMORY.get(rn)
    q["scripts"][1] = TH("every", 20, inc("r")); open(path, "w", encoding="utf-8").write(gen(q)); os.utime(path, (time.time() + 5, time.time() + 5))
    for _ in range(20): con.frame(); timer.write(4, 16)
    r2 = si.MEMORY.get(rn)
    check("時計: 周期を直して保存すると付け直される(r は戻らない)", (r1, r2 - r1 >= 14, out.getvalue().count("エラー")), (3, True, 0))
    tsrc = gen(q); open(path, "w", encoding="utf-8").write(tsrc)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", path], capture_output=True, text=True, timeout=60)
    check("時計: 生成した Sign は --strict でもエラーなし", "エラー" in r.stderr, False)
    # --- メッセージ(送る → 待ち行列 → 次のこまの頭に受け取る帽子) ---
    MH = lambda m, body, me="", y=0: {"id": 20 + y, "x": 0, "y": y, "hat": "onmsg", "m": m, "me": me, "body": body}
    SEND = lambda m, to="": {"t": "send", "m": m, "to": to}
    def msgp(msgs, init=(), tick=(), hats=(), vars_=("r", "s", "t"), sprites=()):
        q = proj(list(vars_), init=list(init), tick=list(tick)); q["msgs"] = list(msgs); q["scripts"] += list(hats)
        if sprites: q["sprites"] = list(sprites)
        return q
    chg = lambda v: {"t": "change", "v": v, "e": N(1)}
    check("メッセージ: 送ると次のこまの頭に受け取る(1 回だけ)", (play(msgp(["go"], init=[SEND("go")], hats=[MH("go", [chg("r")])]), frames=1)[0][0], play(msgp(["go"], init=[SEND("go")], hats=[MH("go", [chg("r")])]), frames=6)[0][0]), (1, 1))
    check("メッセージ: 同じ名前の帽子は全部走る", play(msgp(["go"], init=[SEND("go")], hats=[MH("go", [chg("r")]), MH("go", [chg("s")], y=50)]), frames=3)[0][:2], [1, 1])
    check("メッセージ: 違う名前は走らない", play(msgp(["a", "b"], init=[SEND("a")], hats=[MH("b", [chg("r")])]), frames=4)[0][0], 0)
    chain = msgp(["a", "b"], init=[SEND("a")], hats=[MH("a", [SEND("b")]), MH("b", [chg("s")], y=50)])
    check("メッセージ: 受け取った帽子がまた送れる(1 こまに 1 段ずつ)", (play(chain, frames=1)[0][1], play(chain, frames=2)[0][1]), (0, 1))
    check("メッセージ: 毎こま送ると毎こま受け取る(10 こまで 9 回)", play(msgp(["p"], tick=[SEND("p")], hats=[MH("p", [chg("r")])]), frames=10)[0][0], 9)
    check("メッセージ: 待ち行列は 64 個まで", play(msgp(["p"], init=[{"t": "for", "v": "s", "n": N(100), "body": [SEND("p")]}], hats=[MH("p", [chg("r")])]), frames=3)[0][0], 64)
    sp2 = [SPR("a", ["e"]), SPR("b", ["c"])]
    hats3 = [MH("hit", [chg("r")], me="a", y=0), MH("hit", [chg("s")], me="b", y=40), MH("hit", [chg("t")], me="", y=80)]
    check("メッセージ: スプライト宛て(宛先の帽子と宛先を決めない帽子だけが走る)", play(msgp(["hit"], init=[SEND("hit", "a")], hats=hats3, sprites=sp2), frames=3)[0], [1, 0, 1])
    check("メッセージ: みんな宛てなら全部走る", play(msgp(["hit"], init=[SEND("hit", "")], hats=hats3, sprites=sp2), frames=3)[0], [1, 1, 1])
    check("メッセージ: 触れたら送る", play(msgp(["bump"], init=[SS("a", 5, 5), SS("b", 5, 5)], tick=[{"t": "if", "c": {"t": "touch", "a": "a", "b": "b"}, "then": [SEND("bump", "b")], "else": []}],
                                              hats=[MH("bump", [chg("s")], me="b")], sprites=sp2), frames=3)[0][1], 2)
    check("メッセージ: 受け取る帽子の中で「ゲームをおわる」", play(msgp(["q"], init=[SEND("q")], hats=[MH("q", [{"t": "stop"}])]), frames=20)[2].frames < 20, True)
    check("メッセージ: エラーなし", play(msgp(["go"], init=[SEND("go")], hats=[MH("go", [chg("r")])]), frames=3)[1], "")
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(gen(hats3 and msgp(["hit"], init=[SEND("hit", "a")], hats=hats3, sprites=sp2)))
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", path], capture_output=True, text=True, timeout=60)
    check("メッセージ: 生成した Sign は --strict でもエラーなし", "エラー" in r.stderr, False)
    # --- クローン ---
    CM = lambda sp, x, y: {"t": "clmake", "s": sp, "x": N(x), "y": N(y)}
    CF = lambda sp, body: {"t": "clfor", "s": sp, "body": list(body)}
    CLP = lambda p_: {"t": "cl", "p": p_}
    CNT = lambda sp: {"t": "clcount", "s": sp}
    def clp(init=(), tick=(), hats=(), sprites=None, vars_=("r", "s", "t")):
        q = proj(list(vars_), init=list(init), tick=list(tick)); q["scripts"] += list(hats)
        q["sprites"] = sprites or [SPR("a", ["ee", "ee"]), SPR("b", ["cc", "cc"])]; return q
    check("クローン: 作ると数が増える", play(clp(init=[CM("a", 1, 1), CM("a", 5, 5), SET("r", CNT("a"))]), frames=1)[0][0], 2)
    check("クローン: 1 つのスプライトにつき 16 個まで", play(clp(init=[{"t": "for", "v": "s", "n": N(30), "body": [CM("a", 0, 0)]}, SET("r", CNT("a"))]), frames=1)[0][0], 16)
    check("クローン: 別のスプライトの数は別", play(clp(init=[CM("a", 1, 1), CM("b", 1, 1), CM("b", 2, 2), SET("r", CNT("a")), SET("s", CNT("b"))]), frames=1)[0][:2], [1, 2])
    mv = clp(init=[CM("a", 10, 20)], tick=[CF("a", [{"t": "clmove", "x": N(2), "y": N(1)}, SET("r", CLP("x")), SET("s", CLP("y"))])])
    check("クローン: 各クローンについて動かす(3 こまで x+6 y+3)", play(mv, frames=3)[0][:2], [16, 23])
    px, *_ = shot(clp(init=[CM("a", 10, 20), CM("a", 40, 50)], tick=[BG, CF("a", [{"t": "cldraw"}])]))
    check("クローン: 描く(2 つとも。元のスプライトは描かない)", (px(10, 20), px(11, 21), px(40, 50), px(0, 0)), (YEL, YEL, YEL, 0))
    px, *_ = shot(clp(init=[SS("a", 70, 70), {"t": "spscale", "s": "a", "e": N(3)}, CM("a", 10, 10)], tick=[BG, CF("a", [{"t": "cldraw"}])]))
    check("クローン: 元の大きさ・向き・見た目を受け継ぐ(3 倍)", (px(10, 10), px(15, 15), px(16, 16), px(70, 70)), (YEL, YEL, 0, 0))
    dl = clp(init=[CM("a", 0, 0), CM("a", 0, 50)], tick=[CF("a", [{"t": "if", "c": CMP(">", CLP("y"), N(30)), "then": [{"t": "cldel"}], "else": []}]), SET("r", CNT("a"))])
    check("クローン: このクローンを消す(条件に合う物だけ)", play(dl, frames=2)[0][0], 1)
    check("クローン: 消した枠はまた使える", play(clp(init=[CM("a", 0, 0), CF("a", [{"t": "cldel"}]), CM("a", 1, 1), CM("a", 2, 2), SET("r", CNT("a"))]), frames=1)[0][0], 2)
    check("クローン: ぜんぶ消す", play(clp(init=[CM("a", 0, 0), CM("a", 1, 1), {"t": "cldelall", "s": "a"}, SET("r", CNT("a"))]), frames=1)[0][0], 0)
    hat = {"id": 30, "x": 0, "y": 0, "hat": "onclone", "s": "a", "body": [{"t": "clset", "x": N(50), "y": N(60)}, {"t": "change", "v": "s", "e": N(1)}]}
    px, vals, err, src = shot(clp(init=[CM("a", 0, 0)], tick=[BG, CF("a", [{"t": "cldraw"}])], hats=[hat]))
    check("クローン: クローンができたとき(初期化が走る)", (px(50, 60), px(0, 0), vals[1], err), (YEL, 0, 1, ""))
    check("クローン: できたときの中でも別のクローンを作れる", play(clp(init=[CM("a", 0, 0), SET("r", CNT("b"))], hats=[{"id": 31, "x": 0, "y": 0, "hat": "onclone", "s": "a", "body": [CM("b", 1, 1), {"t": "clset", "x": N(7), "y": N(8)}]},
                                                                                  {"id": 32, "x": 0, "y": 50, "hat": "onclone", "s": "b", "body": []}], tick=[CF("a", [SET("s", CLP("x"))])]), frames=2)[0][:2], [1, 7])
    tb = clp(init=[SS("b", 10, 10), CM("a", 10, 10), CM("a", 60, 60)], tick=[CF("a", [{"t": "if", "c": {"t": "cltouch", "s": "b"}, "then": [chg("r")], "else": []}])])
    check("クローン: このクローンが [スプライト] に触れた(重なる 1 つだけ)", play(tb, frames=1)[0][0], 1)
    tn = clp(init=[SS("b", 10, 10), CM("a", 60, 60)], tick=[CF("a", [{"t": "if", "c": {"t": "not", "a": {"t": "cltouch", "s": "b"}}, "then": [chg("r")], "else": []}])])
    check("クローン: でない(触れていない)", play(tn, frames=1)[0][0], 1)
    tc = clp(init=[CM("a", 10, 10), CM("a", 60, 60), CM("b", 11, 11), CM("b", 90, 90)], tick=[CF("a", [{"t": "if", "c": {"t": "cltouchc", "s": "b"}, "then": [chg("r")], "else": []}])])
    check("クローン: このクローンが [スプライト] のクローンに触れた", play(tc, frames=1)[0][0], 1)
    nest = clp(init=[CM("a", 0, 0), CM("a", 1, 1), CM("a", 2, 2), CM("b", 0, 0), CM("b", 1, 1)], tick=[CF("a", [CF("b", [chg("r")])])])
    check("クローン: 入れ子(3 × 2 = 6 回)", play(nest, frames=1)[0][0], 6)
    check("クローン: 枠の外では何も起きない(落ちない)", play(clp(init=[{"t": "clmove", "x": N(1), "y": N(1)}, {"t": "cldel"}, SET("r", CLP("x")), CM("a", 0, 0)]), frames=1)[1:2], ("",))
    sp3 = [SPR("a", ["ee"], ["cc"])]
    check("クローン: 見た目を次にする(各クローンごと)", play(clp(init=[CM("a", 0, 0), CM("a", 1, 1)], tick=[CF("a", [{"t": "clnext"}, SET("r", CLP("costume"))])], sprites=sp3), frames=1)[0][0], 2)
    check("クローン: 幅・高さ・大きさ", play(clp(init=[SS("a", 0, 0), {"t": "spscale", "s": "a", "e": N(3)}, CM("a", 0, 0), CF("a", [SET("r", CLP("w")), SET("s", CLP("h")), SET("t", CLP("scale"))])]), frames=1)[0], [6, 6, 3])
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(gen(nest))
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", path], capture_output=True, text=True, timeout=60)
    check("クローン: 生成した Sign は --strict でもエラーなし", "エラー" in r.stderr, False)
    # --- リスト(1 番目から数える。範囲の外は何もしない・0) ---
    LST = lambda t_, **k: dict({"t": t_, "l": "L"}, **k)
    lp = {"vars": ["a", "b", "c", "d", "e", "f"], "lists": ["L"], "scripts": [{"id": 1, "x": 0, "y": 0, "hat": "init", "body": [
        LST("lclear"), *[LST("ladd", e=N(v)) for v in (262, 330, 392)], LST("lins", e=N(9), k=N(2)), LST("ldel", k=N(4)), LST("lset", k=N(1), e=N(7)),
        LST("ldel", k=N(9)), LST("lins", e=N(5), k=N(9)), LST("lset", k=N(0), e=N(1)),
        SET("a", {"t": "llen", "l": "L"}), SET("b", {"t": "litem", "l": "L", "k": N(2)}), SET("c", {"t": "lfind", "l": "L", "e": N(330)}),
        SET("d", {"t": "litem", "l": "L", "k": N(9)}), SET("e", {"t": "lfind", "l": "L", "e": N(4)}),
        {"t": "if", "c": {"t": "lhas", "l": "L", "e": N(9)}, "then": [SET("f", N(1))], "else": [SET("f", N(2))]}]}]}
    vals, err, con, src = play(lp)
    check("リスト: 追加・入れる・削除・置き換え・長さ・番目・場所・入っている(範囲の外は何もしない)", (vals, err), ([3, 9, 3, 0, 0, 1], ""))
    check("リスト: 置き場は名前 L の番地(先頭に長さ)。名前はコメントで示す", ("`リスト L`\nL : 0x300000" in src, "\tladd L 262\n" in src), (True, True))
    big = {"vars": ["a"], "lists": ["L"], "scripts": [{"id": 1, "x": 0, "y": 0, "hat": "init", "body": [{"t": "for", "v": "a", "n": N(600), "body": [LST("lins", e=V("a"), k=N(1))]}, SET("a", {"t": "llen", "l": "L"})]}]}
    vals, err, con, src = play(big)
    check("リスト: 511 個まで(それより後の追加は何もしない)。先頭に入れても深くならない", (vals, err), ([511], ""))
    # --- 音(--sound=fake で、鳴らした内容を確かめる) ---
    sp_ = {"vars": [], "scripts": [{"id": 1, "x": 0, "y": 0, "hat": "init", "body": [{"t": "note", "f": "440", "ms": N(120)}, {"t": "svol", "e": N(30)}, {"t": "tone", "f": N(5), "ms": N(50)}, {"t": "sstop"}, {"t": "stimbre", "w": "6"}, {"t": "note", "f": "523", "ms": N(80)}, {"t": "stimbre", "w": "99"}, {"t": "note", "f": "262", "ms": N(80)}, {"t": "wav", "txt": "zz_no_such.wav"}]}]}
    ssrc = gen(sp_); d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(ssrc)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign_console.py"), path, "--display=null:96x96", "--timer=virtual", "--frames=2", "--sound=fake"], capture_output=True, text=True, timeout=60, cwd=d)
    check("音: 音符・高さ(20 Hz に丸める)・止める・音色(知らない番号は正弦波)。無いファイルは鳴らさない(落ちない)", [l for l in r.stderr.split("\n") if l.startswith("[sound]")], ["[sound] tone 440Hz 120ms", "[sound] tone 20Hz 50ms", "[sound] stop", "[sound] tone 523Hz 80ms オルゴール", "[sound] tone 262Hz 80ms"])
    check("音: 音のブロックがあると、生成した Sign の頭に --sound の案内", ("--sound" in ssrc.split("gfx :")[0], "--sound" in gen(proj(["a"]))), (True, False))
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign_console.py"), path, "--display=null:96x96", "--timer=virtual", "--frames=2"], capture_output=True, text=True, timeout=60, cwd=d)
    check("音: --sound を付けなくても、鳴らないだけでエラーなし", (r.returncode, "エラー" in r.stderr), (0, False))
    # --- ペン(画面と別の層に描き、ぬりつぶしたすぐ後に重ねる) ---
    PENB = 0x480000
    pen_sp = [{"name": "p", "w": 2, "h": 2, "costumes": [["bb", "bb"]]}]
    pp = {"vars": ["a"], "sprites": pen_sp, "scripts": [{"id": 1, "x": 0, "y": 0, "hat": "init", "body": [
        {"t": "spset", "s": "p", "x": N(10), "y": N(10)}, {"t": "pcolor", "s": "p", "c": {"t": "c", "v": "#ff0000"}}, {"t": "pdown", "s": "p"},
        {"t": "spmove", "s": "p", "x": N(20), "y": N(0)}, {"t": "pup", "s": "p"}, {"t": "spset", "s": "p", "x": N(50), "y": N(50)}, {"t": "pstamp", "s": "p"},
        {"t": "spset", "s": "p", "x": N(70), "y": N(70)}, {"t": "psize", "s": "p", "e": N(3)}, {"t": "pdown", "s": "p"}, {"t": "spmove", "s": "p", "x": N(0), "y": N(10)}]},
        {"id": 2, "x": 0, "y": 100, "hat": "tick", "body": [{"t": "clear", "c": {"t": "c", "v": "#000000"}}]}]}
    vals, err, con, src = play(pp)
    pix = lambda x, y: (lambda v: -1 if v == 0xFFFFFFFF else v)(si.MEMORY.get(PENB + 4 * (y * 96 + x)))      # 透明は -1(4 バイトの語に入れると 0xFFFFFFFF)
    check("ペン: 下ろして動かすと中心どうしを線で結ぶ。上げて動かすと引かない。スタンプは今の見た目を写す。太さ 3", (pix(11, 11), pix(31, 11), pix(32, 11), pix(40, 30), pix(50, 50), pix(51, 51), pix(70, 76), pix(72, 76), err),
          (0xFF0000, 0xFF0000, -1, -1, 0xFFFFFF, 0xFFFFFF, 0xFF0000, 0xFF0000, ""))
    check("ペン: 画面をぬりつぶしたすぐ後にペンの層を重ねる(毎こま、画面に残る)", (con.display.pix[11 * 96 + 20], con.display.pix[0]), (0xFF0000, 0))
    vals, err, con, src = play({**pp, "scripts": pp["scripts"][:1] + [{"id": 2, "x": 0, "y": 100, "hat": "tick", "body": [{"t": "pclear"}]}]})
    check("ペン: ぜんぶ消す", (pix(11, 11), pix(50, 50), err), (-1, -1, ""))
    vals, err, con, src = play({"vars": [], "scripts": [{"id": 1, "x": 0, "y": 0, "hat": "init", "body": [{"t": "pdown", "s": ""}, {"t": "pclear"}]}]})
    check("ペン: スプライトが無ければ何もしない(エラーなし)", err, "")
    for nm, pj_ in [("リスト", lp), ("ペン", pp), ("音", sp_)]:
        d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(gen(pj_))
        r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", path], capture_output=True, text=True, timeout=120)
        check(f"{nm}: 生成した Sign は --strict でもエラーなし", ("エラー" in r.stderr, r.returncode), (False, 0))
    # --- 関数(作品で作る手続き・値を返す関数。帽子「定義 …」の下が中身。引数はその関数の中だけで使える) ---
    A = lambda f, a: {"t": "arg", "f": f, "a": a}
    def fproj(vars_, funcs, init=(), defs=()):
        sc = [{"id": 1, "x": 0, "y": 0, "hat": "init", "body": list(init)}, {"id": 2, "x": 0, "y": 100, "hat": "tick", "body": []}]
        sc += [dict({"id": 10 + k, "x": 300, "y": 100 * k, "hat": "def"}, **d) for k, d in enumerate(defs)]
        return {"vars": list(vars_), "funcs": funcs, "scripts": sc}
    fact = {"f": "階乗", "body": [], "e": {"t": "ifv", "c": CMP("<", A("階乗", "n"), N(2)), "a": N(1), "b": OP("*", A("階乗", "n"), {"t": "fcall", "f": "階乗", "a0": OP("-", A("階乗", "n"), N(1))})}}
    fp = fproj(["数", "r", "s"], [{"name": "階乗", "params": ["n"], "val": True}, {"name": "たす", "params": ["x", "y"], "val": False}, {"name": "jump", "params": ["h", "i"], "val": False}],
               init=[SET("数", N(5)), SET("r", {"t": "fcall", "f": "階乗", "a0": V("数")}), {"t": "call", "f": "たす", "a0": N(3), "a1": N(4)}, {"t": "call", "f": "jump", "a0": N(2), "a1": N(3)}],
               defs=[fact,
                     {"f": "たす", "body": [SET("s", OP("+", A("たす", "x"), A("たす", "y"))),
                                           {"t": "if", "c": CMP(">", A("たす", "x"), N(1)), "then": [{"t": "change", "v": "s", "e": A("たす", "y")}, {"t": "change", "v": "s", "e": N(100)}], "else": []}]},
                     {"f": "jump", "body": [{"t": "for", "v": "数", "n": A("jump", "h"), "body": [{"t": "change", "v": "s", "e": A("jump", "i")}]}]}])
    vals, err, con, fsrc = play(fp)
    check("関数: 値を返す関数が自分を呼ぶ(階乗 5 = 120)。手続きの引数が、中の もし・くりかえし にも届く(3+4 → +4 → +100 → +3 を 2 回)", (vals, err), ([1, 120, 117], ""))
    check("関数: 値を返す関数の「もし … なら … でなければ」は、そのまま枝の行になる(小さな関数に分けない)", "`1 行目から: 値は もし n < 2 なら 1 でなければ (n × (階乗 (n − 1)))`\nfactorial : n ?\n\tn < 2 : 1\n\tn * (factorial (n - 1))\n" in fsrc, True)
    check("関数: 日本語の関数の名前は英語にし、コメントに元の名前(引数の名前は、半角ならそのまま)", ("`関数「階乗 n」を定義する(値を返す関数)(Sign の名前は factorial n)`" in fsrc, "`関数「たす x y」を定義する(手続き)(Sign の名前は add x y)`" in fsrc), (True, True))
    check("関数: 半角の名前はそのまま。中で作る小さな関数の引数(i)と重なる引数は arg_i のような別名", ("\njump : h arg_i ?\n" in fsrc, "\tjump 2 3\n" in fsrc), (True, True))
    check("関数: 中の もし・くりかえし の小さな関数には、引数をそのまま渡す", ("blk1 : z x y ?" in fsrc, "\tblk1 0 x y\n" in fsrc, "blk2 : i h arg_i ?" in fsrc, "\tblk2 (i + 1) h arg_i\n" in fsrc), (True, True, True, True))
    check("関数: 呼ぶブロックの前の行に、ブロックの文言のコメント", ("`たす 3 4`\n\tadd 3 4\n" in fsrc, "`r を 階乗 数 にする`\n\tr # (factorial @var_number)\n" in fsrc), (True, True))
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(fsrc)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", path], capture_output=True, text=True, timeout=120)
    check("関数: 生成した Sign は --strict でもエラーなし", ("エラー" in r.stderr, r.returncode), (False, 0))
    # 互いに呼び合う関数(後ろで定義した関数も呼べる)・引数の無い関数・中身のある値の関数
    ev = lambda nm, ot: {"f": nm, "body": [], "e": {"t": "ifv", "c": CMP("=", A(nm, "n"), N(0)), "a": N(1 if nm == "偶数" else 0), "b": {"t": "fcall", "f": ot, "a0": OP("-", A(nm, "n"), N(1))}}}
    vals, err, _, _ = play(fproj(["a", "b", "c", "d"], [{"name": "偶数", "params": ["n"], "val": True}, {"name": "奇数", "params": ["n"], "val": True},
                                                     {"name": "リセット", "params": [], "val": False}, {"name": "二倍たす", "params": ["k"], "val": True}],
                                 init=[SET("a", {"t": "fcall", "f": "偶数", "a0": N(7)}), SET("b", {"t": "fcall", "f": "偶数", "a0": N(10)}), SET("c", N(9)), {"t": "call", "f": "リセット"},
                                       SET("d", {"t": "fcall", "f": "二倍たす", "a0": N(5)})],
                                 defs=[ev("偶数", "奇数"), ev("奇数", "偶数"), {"f": "リセット", "body": [SET("c", N(0))]},
                                       {"f": "二倍たす", "body": [SET("c", OP("*", A("二倍たす", "k"), N(2)))], "e": OP("+", V("c"), N(1))}]))
    check("関数: 互いに呼び合う(偶数 7 = 0・偶数 10 = 1)・引数の無い手続き(c を 0 に)・中身を行ってから値を返す(5×2+1)", (vals, err), ([0, 1, 10, 11], ""))
    # 定義の無い関数・関数の外の引数は 0(エラーにしない)。もし … なら … でなければ は関数の外でも使える
    vals, err, _, nsrc = play(fproj(["a", "b", "c"], [{"name": "g", "params": ["x"], "val": True}, {"name": "p", "params": [], "val": False}],
                                    init=[SET("a", OP("+", {"t": "fcall", "f": "g", "a0": N(3)}, N(1))), {"t": "call", "f": "p"}, SET("b", A("g", "x")),
                                          SET("c", {"t": "ifv", "c": CMP("<", N(1), N(2)), "a": N(5), "b": N(6)})]))
    check("関数: 定義の帽子が無い関数の呼び・関数の外の引数は 0(エラーなし)。「もし … なら … でなければ」は関数の外でも選んだ方の値", (vals, err, bool(re.search(r"^(g|f1) : ", nsrc, re.M))), ([1, 0, 5], "", False))
    check("関数: on_ で始まる名前(ゲーム機が呼ぶ名前)は関数に使わない", "\nfunc_on_click : z ?\n" in gen(fproj([], [{"name": "on_click", "params": [], "val": False}], init=[{"t": "call", "f": "on_click"}], defs=[{"f": "on_click", "body": []}])), True)
    # --- ネット(MQTT。練習用のブローカー iot_broker.py に、ネットワーク装置 sign_net.py でつなぐ) ---
    import socket as _so
    _s = _so.socket(); _s.bind(("127.0.0.1", 0)); bport = _s.getsockname()[1]; _s.close()
    npj = {"vars": ["a", "b"], "scripts": [
        {"id": 1, "x": 0, "y": 0, "hat": "init", "body": [{"t": "netcon", "host": "127.0.0.1", "port": N(bport)}, {"t": "netpub", "tp": "t/out", "e": N(-42)},
                                                      {"t": "if", "c": {"t": "neton"}, "then": [SET("b", N(1))], "else": [SET("b", N(2))]}]},
        {"id": 2, "x": 0, "y": 100, "hat": "tick", "body": []},
        {"id": 3, "x": 300, "y": 0, "hat": "onnet", "tp": "t/in", "body": [SET("a", {"t": "netv"}), {"t": "netpub", "tp": "t/echo", "e": OP("*", {"t": "netv"}, N(2))}]}]}
    nsrc = gen(npj)
    def netplay(src, sec, net="local"):
        d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(src)
        disp, timer, inp = sc.setup("null:96x96", True, "", net=net)
        out = io.StringIO(); con = sc.Console(path, 60, False, out); con.display, con.timer = disp, timer
        t0 = time.time()
        while time.time() - t0 < sec:
            if not con.frame(): break
            timer.write(4, 16); time.sleep(0.02)
        return [si.MEMORY.get(vcell(i)) for i in range(2)], out.getvalue()
    br = subprocess.Popen([sys.executable, os.path.join(HERE, "iot_broker.py"), "--port", str(bport), "--inject", "1.5:t/in:21"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    time.sleep(0.5)
    try: vals, err = netplay(nsrc, 3.5)
    finally:
        time.sleep(0.3); br.terminate(); blog = br.communicate()[0]
    check("ネット: つないで送る(t/out = -42)・届いた数で帽子が走る(t/in = 21 → a = 21)・帽子の中から送る(t/echo = 42)・つながっている",
          (vals, err, "t/out = -42" in blog, "t/echo = 42" in blog), ([21, 1], "", True, True))
    vals, err = netplay(nsrc, 0.3)
    check("ネット: ブローカーが無ければ、つながっていないだけ(エラーなし)", (vals, err), ([0, 2], ""))
    vals, err = netplay(nsrc, 0.3, net=None)
    check("ネット: --net を付けなければ、つながっていないだけ(エラーなし)", (vals, err), ([0, 2], ""))
    check("ネット: 動かし方の案内に --net。使わない作品には、ネットの部品を出さない", ("--display=window:5:96x96 --net`" in nsrc, "ntcall" in gen(proj(["a"], init=[SET("a", N(1))]))), (True, False))
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(nsrc)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", path], capture_output=True, text=True, timeout=120)
    check("ネット: 生成した Sign は --strict でもエラーなし", ("エラー" in r.stderr, r.returncode), (False, 0))
    # --- 計測・制御(GPIO 装置 sign_gpio.py と I2C 装置 sign_bus.py。練習用の偽の装置で確かめる) ---
    T_ = lambda k, **kw: dict({"t": k}, **kw)
    iop = {"vars": ["温度", "湿度", "b", "v"], "scripts": [
        {"id": 1, "x": 0, "y": 0, "hat": "init", "body": [T_("ahtm"), SET("温度", T_("ahtt")), SET("湿度", T_("ahth")),
            {"t": "if", "c": CMP(">=", V("温度"), N(20)), "then": [T_("gpout", p=N(17), v="1")], "else": [T_("gpout", p=N(17), v="0")]},
            {"t": "if", "c": T_("gpbtn", p=N(27)), "then": [SET("b", N(1))], "else": [SET("b", N(2))]},
            SET("v", T_("gpin", p=N(22))), T_("gppwm", p=N(18), e=N(50))]},
        {"id": 2, "x": 0, "y": 100, "hat": "tick", "body": []}]}
    iosrc = gen(iop)
    check("計測・制御: 温度・湿度を四捨五入した整数で読む(23.5 ℃ → 24)。20 ℃以上でピン 17 が ON。ボタンを押していない。明るさ 50 % はピン 18 に 500",
          ioplay(iosrc, "aht25:23.5,61"), ([24, 61, 2, 0], {17: 1, 18: 500}, ""))
    check("計測・制御: 18.4 ℃ならピン 17 は OFF。ピン 27 を GND につなぐ(0)と、ボタンが押されている", ioplay(iosrc, "aht25:18.4,40", pressed=True), ([18, 40, 1, 0], {17: 0, 18: 500}, ""))
    check("計測・制御: 装置が無ければ、温度・湿度は 0、ボタンは押されていない、ピンの値は 0(エラーなし)", ioplay(iosrc, None, devices=False), ([0, 0, 2, 0], None, ""))
    check("計測・制御: 動かし方の案内に --gpio --i2c と、パソコンでの練習の付け方。使わない作品には部品を出さない",
          ("--display=window:5:96x96 --gpio --i2c`" in iosrc, "--gpio=fake --i2c=aht25:23.5,61" in iosrc, "GPIO :" in gen(proj(["a"], init=[SET("a", N(1))]))), (True, True, False))
    check("計測・制御: ピンだけなら --gpio だけ(温湿度センサーの部品は出さない)", (lambda c: ("96x96 --gpio`" in c, "ahtmeas" in c))(gen(proj([], init=[T_("gpout", p=N(17), v="1")]))), (True, False))
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(iosrc)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", path], capture_output=True, text=True, timeout=120)
    check("計測・制御: 生成した Sign は --strict でもエラーなし", ("エラー" in r.stderr, r.returncode), (False, 0))
    # --- 流れ(リストを Sign の流れ xs~ にして、写像 [* 2,]・絞り込み [>= 28,]・畳み込み [+] の段に通す) ---
    sb = [{"t": "lclear", "l": "A"}] + [{"t": "ladd", "e": N(x), "l": "A"} for x in [20, 25, 31, 29]] + [
        {"t": "smap", "l": "A", "o": "*", "k": N(2), "l2": "B"}, {"t": "sfilt", "l": "A", "o": ">=", "k": N(28), "l2": "C"}, SET("k", N(25)),
        {"t": "sfilt", "l": "A", "o": "!=", "k": V("k"), "l2": "D"}, {"t": "smap", "l": "A", "o": "/", "k": N(3), "l2": "E"},
        {"t": "lclear", "l": "Z"}, {"t": "smap", "l": "Z", "o": "+", "k": N(1), "l2": "F"},
        SET("s", {"t": "sfold", "l": "A", "f": "sum"}), SET("mx", {"t": "sfold", "l": "A", "f": "max"}), SET("mn", {"t": "sfold", "l": "A", "f": "min"}),
        SET("av", {"t": "sfold", "l": "A", "f": "avg"}), SET("z", {"t": "sfold", "l": "Z", "f": "max"}),
        SET("b4", {"t": "litem", "l": "B", "k": N(4)}), SET("cn", {"t": "llen", "l": "C"}), SET("c1", {"t": "litem", "l": "C", "k": N(1)}),
        SET("dn", {"t": "llen", "l": "D"}), SET("e1", {"t": "litem", "l": "E", "k": N(1)}), SET("fn", {"t": "llen", "l": "F"}),
        {"t": "sfilt", "l": "A", "o": ">=", "k": N(28), "l2": "A"}, SET("an", {"t": "llen", "l": "A"})]
    sp_ = {"vars": ["k", "s", "mx", "mn", "av", "z", "b4", "cn", "c1", "dn", "e1", "fn", "an"], "lists": ["A", "B", "C", "D", "E", "Z", "F"],
           "scripts": [{"id": 1, "x": 0, "y": 0, "hat": "init", "body": sb}, {"id": 2, "x": 0, "y": 100, "hat": "tick", "body": []}]}
    vals, err, _, ssrc = play(sp_)
    check("流れ: 合計 105・最大 31・最小 20・平均 26、空のリストの最大は 0。× 2 の 4 番目 58、28 以上は 2 個(先頭 31)、≠ k(変数)は 3 個、÷ 3 の先頭 6、空を写すと空、自分へ絞り込むと 2 個",
          (vals, err), ([25, 105, 31, 20, 26, 0, 58, 2, 31, 3, 6, 0, 2], ""))
    check("流れ: 数を書いた段は Sign の演算子の節(写像 [* 2,]・絞り込み [>= 28,])、畳み込みは [+]・[mx2]。リストは lv で List にし、~ で流れにする",
          all(x in ssrc for x in ["lfrom B ([* 2,] (lv A 1 @A)~)", "lfrom C ([>= 28,] (lv A 1 @A)~)", "([+] (lv A 1 @A)~) | 0", "([mx2] (lv A 1 @A)~) | 0", "lv : b k n ?"]), True)
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(ssrc)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", path], capture_output=True, text=True, timeout=120)
    check("流れ: 生成した Sign は --strict でもエラーなし", ("エラー" in r.stderr, r.returncode), (False, 0))
    # --- 厳格モード ---
    srcs = [gen(proj(["a"], init=[SET("a", N(1))], tick=[{"t": "if", "c": CMP("<", V("a"), N(5)), "then": [{"t": "change", "v": "a", "e": N(1)}], "else": []},
                                                        {"t": "for", "v": "a", "n": N(3), "body": []}])),
            gen({"vars": ["a"], "scripts": [{"id": 1, "x": 0, "y": 0, "hat": "tick", "body": []}, {"id": 2, "x": 0, "y": 0, "hat": "key", "k": "left", "body": [SET("a", N(1))]},
                                             {"id": 3, "x": 0, "y": 0, "hat": "click", "body": [SET("a", {"t": "mx"})]}, {"id": 4, "x": 0, "y": 0, "hat": "mouse", "body": []},
                                             {"id": 5, "x": 0, "y": 0, "hat": "keyup", "k": "a", "body": []}]})]
    for k, src in enumerate(srcs):
        d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(src)
        r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", path], capture_output=True, text=True, timeout=60)
        check(f"生成した Sign は --strict でもエラーなし({'イベントあり' if k else '基本'})", ("エラー" in r.stderr, r.returncode), (False, 0))

def ui():
    try:
        from playwright.sync_api import sync_playwright
    except ImportError:
        print("(Playwright が無いので、画面の操作の試験は飛ばします)"); return
    import socket
    s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
    srv = subprocess.Popen([sys.executable, os.path.join(HERE, "sign_editor.py"), "--port", str(port), "--no-open"], stdout=subprocess.DEVNULL)
    time.sleep(1.0)
    game = os.path.join(HERE, "sign_projects", "blocks_game.sn"); had = os.path.exists(game)
    old = open(game, encoding="utf-8").read() if had else None
    try:
        with sync_playwright() as p:
            b = p.chromium.launch(); pg = b.new_page(viewport={"width": 1500, "height": 1000})
            errs = []; pg.on("pageerror", lambda e: errs.append(str(e)))
            pg.goto(f"http://127.0.0.1:{port}/scratch"); pg.wait_for_timeout(400)
            cb = pg.evaluate("""() => [...document.querySelectorAll('#palette .cblk')].map(w => { const h = w.querySelector('.head'), f = w.querySelector('.foot'), r = w.querySelector('.arm'); const cs = e => getComputedStyle(e); return [h.textContent.trim(), cs(h).backgroundColor, cs(f).backgroundColor, cs(r).borderLeftColor]; })""")
            check("画面: 棚の C 形のブロック(もし・くりかえし・各クローンについて)は、頭・腕・足が同じ色", [(n, h == f == r) for n, h, f, r in cb if "各クローン" in n or "もし" in n], [(n, True) for n, h, f, r in cb if "各クローン" in n or "もし" in n])
            check("画面: 棚に「各クローンについて」がある", any("各クローン" in n for n, *_ in cb), True)
            full = sign_text(pg); pj_now = gen(json.loads(pg.evaluate("localStorage.getItem('sign_scratch_project')")) ) if pg.evaluate("localStorage.getItem('sign_scratch_project')") else None
            check("画面: できた Sign に、ブロックの文言の説明の行も出る(色つき。生成したコードと同じ)", ("`変数 点(Sign の名前は point)`\npoint : 0x" in full, pg.locator("#code .cm").count() > 0, pj_now is None or full.rstrip("\n") == pj_now.rstrip("\n")), (True, True, True))
            fold = [pg.locator("#toolsBox").get_attribute("open") is None, pg.is_visible("#tools"), "gfx : " in pg.text_content("#tools"), "gfx : " in pg.text_content("#code"), pg.text_content("#code").startswith("`変数の置き場"), "tick : z ?" in pg.text_content("#code")]
            check("画面: 道具の部分は折りたたまれ、欄はブロックの部分(変数の置き場)から始まる", fold, [True, False, True, False, True, True])
            pg.click("#toolsSum"); pg.wait_for_timeout(100); vis = pg.is_visible("#tools"); pg.reload(); pg.wait_for_timeout(500); vis2 = pg.is_visible("#tools"); pg.click("#toolsSum"); pg.wait_for_timeout(100)
            check("画面: 見出しを押すと道具が開き、開いたことは開き直しても覚えている", (vis, vis2, pg.is_visible("#tools")), (True, True, False))
            pg.uncheck("#showCm"); pg.wait_for_timeout(100)
            check("画面: 「説明の行も見せる」を外すと、説明の行だけが消える", (re.findall(r"^`", sign_text(pg), re.M), [l for l in sign_text(pg).split("\n") if l] == [l for l in full.split("\n") if l and not l.startswith("`")]), ([], True))
            check("clone 直後: 置いてあるゲーム(blocks_game.sn)は、エディタを開いた直後のコードと同じ(古いままだと、ゲーム機がすぐ終わる)", (open(game, encoding="utf-8").read() if had else None) == (sign_text(pg).rstrip("\n") + "\n"), True)
            pg.reload(); pg.wait_for_timeout(500); check("画面: 説明を隠したことは、開き直しても覚えている", pg.is_checked("#showCm"), False)
            pg.check("#showCm"); pg.wait_for_timeout(100)
            code = lambda: sign_text(pg)
            def drag(src, dst_xy, offset=(8, 8)):
                src.scroll_into_view_if_needed(); pg.wait_for_timeout(80)
                bb = src.bounding_box(); sx, sy = bb["x"] + offset[0], bb["y"] + offset[1]
                pg.mouse.move(sx, sy); pg.mouse.down(); pg.mouse.move(sx + 40, sy + 20, steps=3); pg.mouse.move(*dst_xy, steps=12); pg.mouse.up(); pg.wait_for_timeout(250)
            check("画面: 見本が読み込まれ Sign ができている", ("tick : z ?" in code(), "\trect " in code()), (True, True))
            n0 = code().count("\trect ")
            tgt = pg.locator("#wsin .blk.cmd", has_text="数字").first; tb = tgt.bounding_box()
            drag(pg.locator("#palette .blk.cmd", has_text="四角").first, (tb["x"] + 12, tb["y"] + tb["height"] + 10))
            check("画面: 棚の「四角」を積み重ねの下へ落とすと増える", code().count("\trect "), n0 + 1)
            rects = pg.locator("#wsin .blk.cmd", has_text="四角"); last = rects.nth(rects.count() - 1)
            last.scroll_into_view_if_needed(); slot = last.locator(".slot").first; sb = slot.bounding_box()
            drag(pg.locator("#palette .blk.num", has_text="乱数").first, (sb["x"] + sb["width"] / 2, sb["y"] + sb["height"] / 2), (6, 8))
            check("画面: 乱数の部品を穴へ入れると式になる", "(rnd " in code().split("tick :")[1], True)
            pg.fill("#palette .varbox input", "たま"); pg.click("#palette .varbox button"); pg.wait_for_timeout(200)
            check("画面: 変数をつくる", "たま" in " ".join(pg.locator("#palette .chip").all_inner_texts()), True)
            # 棚へ戻すと消える
            blk = pg.locator("#wsin .blk.cmd", has_text="四角").last; blk.scroll_into_view_if_needed(); bb = blk.bounding_box()
            pg.mouse.move(bb["x"] + 8, bb["y"] + 8); pg.mouse.down(); pg.mouse.move(bb["x"] - 100, bb["y"], steps=4); pg.mouse.move(120, 300, steps=8); pg.mouse.up(); pg.wait_for_timeout(250)
            check("画面: ブロックを棚へ戻すと消える", code().count("\trect "), n0)
            # 置いたブロックをクリック・ダブルクリックしても(動かさなければ)消えない
            blk = pg.locator("#wsin .blk.cmd", has_text="四角").first; blk.scroll_into_view_if_needed(); bb = blk.bounding_box()
            n1 = code().count("\trect "); nb1 = pg.locator("#wsin .blk").count()
            pg.mouse.click(bb["x"] + 8, bb["y"] + 8); pg.wait_for_timeout(200)
            check("画面: 置いたブロックをクリックしても消えない", (code().count("\trect "), pg.locator("#wsin .blk").count()), (n1, nb1))
            blk = pg.locator("#wsin .blk.cmd", has_text="四角").first; bb = blk.bounding_box()
            pg.mouse.dblclick(bb["x"] + 8, bb["y"] + 8); pg.wait_for_timeout(250)
            check("画面: 置いたブロックをダブルクリックしても消えない", (code().count("\trect "), pg.locator("#wsin .blk").count()), (n1, nb1))
            # 数の穴へ打ち込む
            inp = pg.locator("#wsin .blk.cmd", has_text="四角").first.locator("input[type=text]").first
            inp.fill("33"); pg.wait_for_timeout(200)
            check("画面: 穴に数を打つと Sign に出る", "33" in code(), True)
            n_hats = pg.locator("#wsin .blk.hat").count()
            wb = pg.locator("#ws").bounding_box()
            drag(pg.locator("#palette .blk.hat", has_text="押されたとき").first, (wb["x"] + wb["width"] - 140, wb["y"] + 40), (10, 10))
            check("画面: イベントの帽子を置くと増える", pg.locator("#wsin .blk.hat").count(), n_hats + 1)
            newhat = pg.locator("#wsin .blk.hat", has_text="押されたとき").last
            newhat.locator("select").select_option("space"); pg.wait_for_timeout(100)
            nb = newhat.bounding_box()
            drag(pg.locator("#palette .blk.cmd", has_text="ゲームをおわる").first, (nb["x"] + 14, nb["y"] + nb["height"] + 12), (10, 10))
            check("画面: 帽子の下にブロックを積むと on_key に入る", "code = KEY_SPACE :" in code() and "KEY_SPACE : 32" in code() and "QUIT # 1" in code(), True)
            hn = pg.locator("#wsin .blk.hat").count()
            drag(pg.locator("#palette .blk.hat", has_text="ミリ秒ごと").first, (wb["x"] + wb["width"] - 140, wb["y"] + 330), (10, 10))
            check("画面: 「ミリ秒ごと」の帽子を置くと増える", pg.locator("#wsin .blk.hat").count(), hn + 1)
            eh = pg.locator("#wsin .blk.hat", has_text="ミリ秒ごと").last; eh.locator("input[type=text]").fill("250"); pg.wait_for_timeout(150)
            eb = eh.bounding_box()
            drag(pg.locator("#palette .blk.cmd", has_text="ゲームをおわる").first, (eb["x"] + 14, eb["y"] + eb["height"] + 12), (10, 10))
            check("画面: 時計の帽子の下に積むと on_timer と周期が出る", ("on_timer : id ?" in code(), "(tmevery # 250)" in code()), (True, True))
            pg.fill("#msgName", "あたり"); pg.click("#msgMake"); pg.wait_for_timeout(200)
            check("画面: メッセージをつくる", "あたり" in " ".join(pg.locator("#palette .chip").all_inner_texts()), True)
            hn = pg.locator("#wsin .blk.hat").count()
            drag(pg.locator("#palette .blk.hat", has_text="受け取ったとき").first, (wb["x"] + wb["width"] - 140, wb["y"] + 450), (10, 10))
            mh = pg.locator("#wsin .blk.hat", has_text="受け取ったとき").last; mb = mh.bounding_box()
            drag(pg.locator("#palette .blk.cmd", has_text="に送る").first, (mb["x"] + 14, mb["y"] + mb["height"] + 12), (10, 10))
            check("画面: 受け取る帽子と送るブロックで mh1・msend が出る", (pg.locator("#wsin .blk.hat").count(), "mh1 : v ?" in code(), "\tmsend " in code(), "\tmdisp 0\n" in code()), (hn + 1, True, True, True))
            hn = pg.locator("#wsin .blk.hat").count()
            drag(pg.locator("#palette .blk.hat", has_text="クローンができたとき").first, (wb["x"] + wb["width"] - 140, wb["y"] + 560), (10, 10))
            ch = pg.locator("#wsin .blk.hat", has_text="クローンができたとき").last; cb = ch.bounding_box()
            drag(pg.locator("#palette .blk.cmd", has_text="このクローンを消す").first, (cb["x"] + 14, cb["y"] + cb["height"] + 12), (10, 10))
            tb = pg.locator("#wsin .blk.cmd", has_text="数字").first.bounding_box()
            drag(pg.locator("#palette .cblk .head", has_text="各クローンについて").first, (tb["x"] + 12, tb["y"] + tb["height"] + 10))
            check("画面: クローンの帽子・各クローンについて を置くと clhat と foreach の関数が出る", (pg.locator("#wsin .blk.hat").count(), "clhat1 : z ?" in code(), "CK0 # i" in code()), (hn + 1, True, True))
            pg.click("#btnPrev"); pg.wait_for_function("!document.querySelector('#stage').hidden", timeout=30000)
            check("画面: プレビューの画像が出る", pg.evaluate("document.querySelector('#stage').src.startsWith('data:image/png')"), True)
            pg.check("#auto"); pg.wait_for_timeout(900)
            check("画面: 自動反映でゲームのファイルができる", os.path.exists(game) and "tick : z ?" in open(game, encoding="utf-8").read(), True)
            # --- スプライト ---
            check("画面: 見本のおばけが棚に出る", pg.locator("#palette .sprow", has_text="おばけ").count(), 1)
            pg.click("#spNew"); pg.wait_for_selector("#spdlg[open]")
            check("画面: 新しいスプライトで絵のエディタが開く", pg.input_value("#spName"), "スプライト")
            cvb = pg.locator("#spcv").bounding_box()
            def cell(x, y): return (cvb["x"] + (x + .5) * cvb["width"] / 8, cvb["y"] + (y + .5) * cvb["height"] / 8)
            pg.click("#spSw .sw[data-ch=c]"); pg.mouse.click(*cell(1, 2))
            pg.click("#spSw .sw[data-ch=h]"); pg.mouse.move(*cell(3, 3)); pg.mouse.down(); pg.mouse.move(*cell(5, 3), steps=6); pg.mouse.up()
            pg.wait_for_timeout(200)
            check("画面: ドットをぬる(クリック・ドラッグ)", pg.evaluate("(()=>{const p=JSON.parse(localStorage.getItem('sign_scratch_project'));const r=p.sprites.at(-1).costumes[0];return [r[2],r[3]]})()"), [".c......", "...hhh.."])
            pg.click("#tEr"); pg.mouse.click(*cell(4, 3)); pg.wait_for_timeout(100)
            check("画面: 消しゴムで透明にする", pg.evaluate("JSON.parse(localStorage.getItem('sign_scratch_project')).sprites.at(-1).costumes[0][3]"), "...h.h..")
            pg.click("#tFill"); pg.click("#spSw .sw[data-ch=e]"); pg.mouse.click(*cell(7, 7)); pg.wait_for_timeout(100)
            filled = pg.evaluate("JSON.parse(localStorage.getItem('sign_scratch_project')).sprites.at(-1).costumes[0]")
            check("画面: バケツで同じ色のつながりをぬる(囲まれた所は残る)", (filled[0], filled[2].count("e"), filled[3]), ("e" * 8, 7, "eeehehee"))
            pg.click("#spAddC"); pg.click("#spDupC"); pg.wait_for_timeout(100)
            check("画面: 見た目を足す・複製する", pg.locator("#spTabs .btn").count(), 3)
            pg.click("#spDelC"); pg.wait_for_timeout(50)
            check("画面: 見た目を消す", pg.locator("#spTabs .btn").count(), 2)
            pg.fill("#spW", "6"); pg.fill("#spH", "5"); pg.press("#spH", "Tab"); pg.wait_for_timeout(100)
            check("画面: 大きさを変えると全部の見た目が合う", pg.evaluate("(()=>{const s=JSON.parse(localStorage.getItem('sign_scratch_project')).sprites.at(-1);return [s.w,s.h,s.costumes.every(c=>c.length===5&&c.every(r=>r.length===6))]})()"), [6, 5, True])
            pg.fill("#spName", "ほし"); pg.press("#spName", "Tab"); pg.click("#spClose"); pg.wait_for_selector("#spdlg", state="hidden"); pg.wait_for_timeout(250)
            check("画面: 名前を変えて閉じる→棚に出る", pg.locator("#palette .sprow", has_text="ほし").count(), 1)
            # ブロックを置く: 「ほしを描く」を毎こまの積み重ねの下へ
            tb = pg.locator("#wsin .blk.cmd", has_text="数字").first.bounding_box()
            drag(pg.locator("#palette .blk.cmd", has_text="を描く").first, (tb["x"] + 12, tb["y"] + tb["height"] + 10))
            check("画面: 「スプライトを描く」を積むと sdraw が出る", "\tsdraw" in code().split("tick :")[1], True)
            check("画面: 絵が Sign に入る(状態の番地と BLIT)", ("ART" in code(), "cmd # 6" in code(), "loadart" in code()), (True, True, True))
            # 名前を変えるとブロックの指定も追いかける
            sel = pg.locator("#wsin .blk.sprite select").last; names = sel.locator("option").all_inner_texts()
            check("画面: ブロックのスプライトの選びに名前が並ぶ", ("ほし" in names, "おばけ" in names), (True, True))
            sel.select_option("おばけ"); pg.wait_for_timeout(100)
            pg.locator("#palette .sprow", has_text="おばけ").locator("button", has_text="絵").click(); pg.wait_for_selector("#spdlg[open]")
            pg.fill("#spName", "ghost"); pg.press("#spName", "Tab"); pg.click("#spClose"); pg.wait_for_selector("#spdlg", state="hidden"); pg.wait_for_timeout(250)
            check("画面: 名前を変えるとブロックの指定も追いかける", pg.locator("#wsin .blk.sprite select").last.input_value(), "ghost")
            dr = pg.evaluate("document.querySelector('#spdlg').open"); check("画面: エディタは閉じている", dr, False)
            pg.locator("#palette .sprow", has_text="ほし").locator("button", has_text="×").click(); pg.wait_for_timeout(150)
            check("画面: スプライトを消す", pg.locator("#palette .sprow", has_text="ほし").count(), 0)
            pg.click("#btnPrev"); pg.wait_for_function("!document.querySelector('#stage').hidden", timeout=30000)
            check("画面: スプライトを使ったゲームもプレビューできる", pg.evaluate("document.querySelector('#stage').src.startsWith('data:image/png')") and "エラー" not in pg.inner_text("#status"), True)
            # 帽子を棚へドラッグすると、壁に止められず棚の上まで持っていけて消える
            hh = pg.locator("#wsin .blk.hat").first; hh.scroll_into_view_if_needed(); hb = hh.bounding_box(); nh = pg.locator("#wsin .blk.hat").count()
            pg.mouse.move(hb["x"] + 8, hb["y"] + 8); pg.mouse.down(); pg.mouse.move(hb["x"] - 40, hb["y"] + 8, steps=4); pg.mouse.move(40, hb["y"] + 8, steps=6)
            gb = pg.locator("#ghost").bounding_box(); pb = pg.locator("#palette").bounding_box()
            check("画面: 帽子のゴーストが壁を越えて棚の上まで来る", gb is not None and gb["x"] < pb["x"] + pb["width"] - 20, True)
            pg.mouse.up(); pg.wait_for_timeout(250)
            check("画面: 帽子を棚まで持っていくと消える", pg.locator("#wsin .blk.hat").count(), nh - 1)
            # 音・ペン・リスト: 棚に節とブロックがある。リストをつくると選びに出る
            heads = pg.locator("#palette h3").all_inner_texts()
            check("画面: 棚に「音」「ペン」「リスト」の節がある", all(h in heads for h in ["音", "ペン", "リスト"]), True)
            check("画面: 棚の音・ペン・リストのブロックの数", (pg.locator("#palette .blk.sound").count(), pg.locator("#palette .blk.pen").count(), pg.locator("#palette .blk.list").count()), (6, 6, 12))   # リストは 9 + 流れの 3(写像・絞り込み・畳み込み)
            pg.fill("#listName", "てすと"); pg.click("#listMake"); pg.wait_for_timeout(200)
            check("画面: リストをつくると、リストのブロックの選びに出る", "てすと" in pg.locator("#palette .blk.list select").first.inner_text(), True)
            # 並べる: 重ねて置いたスクリプトを、重ならないように置き直す
            pg.evaluate("document.querySelectorAll('#wsin > .script').forEach(b => { b._script.x = 20; b._script.y = 20; b.style.left = '20px'; b.style.top = '20px'; })")
            pg.click("#btnTidy"); pg.wait_for_timeout(200)
            check("画面: 「並べる」で重なりが無くなる", pg.evaluate("""(() => { const bs = [...document.querySelectorAll('#wsin > .script')].map(b => b.getBoundingClientRect()); let o = 0;
                for (let i = 0; i < bs.length; i++) for (let j = i + 1; j < bs.length; j++) { const a = bs[i], c = bs[j]; if (a.left < c.right && c.left < a.right && a.top < c.bottom && c.top < a.bottom) o++; } return o; })()"""), 0)
            # 見本に戻す: エラーなく、変数・ブロックが見本どおりになる
            pg.click("#btnEx"); pg.wait_for_timeout(400)
            check("画面: 見本に戻すと変数が見本の5個になる", pg.locator("#palette .chip").count(), 5)
            check("画面: 見本に戻すとスクリプトが5本になる", pg.locator("#wsin .blk.hat").count(), 5)
            check("画面: 見本に戻すと追加した変数が消える", "たま" in " ".join(pg.locator("#palette .chip").all_inner_texts()), False)
            # 見本のゲーム: 選ぶと開き、どれも Sign ができて動く
            ids = pg.evaluate("[...document.querySelectorAll('#exSel option')].map(o => o.value)")
            check("画面: 見本が 10 こ選べる", ids, ["ball", "catch", "ghost", "watch", "shoot", "draw", "func", "net", "sense", "stream"])
            for ex in ids:
                pg.select_option("#exSel", ex); pg.wait_for_timeout(1300)
                pj = json.loads(pg.evaluate("localStorage.getItem('sign_scratch_project')"))
                ov = pg.evaluate("""(() => { const bs = [...document.querySelectorAll('#wsin > .script')].map(b => b.getBoundingClientRect()); let o = 0;
                    for (let i = 0; i < bs.length; i++) for (let j = i + 1; j < bs.length; j++) { const a = bs[i], c = bs[j]; if (a.left < c.right && c.left < a.right && a.top < c.bottom && c.top < a.bottom) o++; } return o; })()""")
                check("見本 %s: スクリプトどうしが重ならない(測って並べる)" % ex, ov, 0)
                vals, err, con, src = play(pj, frames=120, script="100:kd:28,300:md:1:30:30,400:mm:20:20")
                check(f"見本 {ex}: 120 こま動いてエラーなし", (err, "tick" in src), ("", True))
                if ex == "catch":
                    # 台の速さ: 人の反応(約 0.25 秒)のあとで押しはじめても、いちばん遠い所から受けられる(1 こま 2 画素)。1 画素では受けられない
                    def far(px0, bx0, key, step=None, delay=250):
                        q = json.loads(json.dumps(pj))
                        q["scripts"][0]["body"][0]["e"] = {"t": "n", "v": str(px0)}; q["scripts"][0]["body"][1]["e"] = {"t": "n", "v": str(bx0)}
                        if step is not None:
                            for st in q["scripts"][1]["body"][:2]: st["then"][0]["e"] = {"t": "n", "v": str(step if key == 29 and st is q["scripts"][1]["body"][0] else -step)}
                        return play(q, frames=81, script=f"{delay}:kd:{key}")[0][3]
                    check("見本 catch: 台が左端・四角が右端でも、0.25 秒おくれて → を押しつづければ受けられる", far(0, 87, 29), 1)
                    check("見本 catch: 台が右端・四角が左端でも、0.25 秒おくれて ← を押しつづければ受けられる", far(80, 0, 28), 1)
                    check("見本 catch: 0.5 秒おくれても受けられる(余裕)", (far(0, 87, 29, delay=500), far(80, 0, 28, delay=500)), (1, 1))
                    check("見本 catch: 1 こま 1 画素では(0.25 秒おくれると)間に合わない", (far(0, 87, 29, 1), far(80, 0, 28, 1)), (0, 0))
                    check("見本 catch: 押さなければ受けられない", play(pj, frames=1, script="")[0][3], 0)
                    # 台(px)を動かさないと、落ちるたびに点は 0 に戻る。台の上で受ければ点が増える
                    vals2, err2, _, _ = play(pj, frames=300, script="")
                    check("見本 catch: 動かさなくても落ちない・エラーなし", err2, "")
                    check("見本 catch: 変数が px bx by 点", pj["vars"], ["px", "bx", "by", "点"])
                if ex == "draw":
                    check("見本 draw: 変数・リスト・絵", (pj["vars"], pj["lists"], [s["name"] for s in pj["sprites"]]), (["i"], ["メロディ"], ["ふで"]))
                    v8, e8, _, _ = play(pj, frames=60, script="100:mm:10:10,150:md:1:10:10,300:mm:40:10,500:mu:1:40:10")
                    check("見本 draw: ボタンを押して動かした所にペンの線が残る(青、太さ 2 で 2 行)。メロディは 0.4 秒ごとに次の音へ", ([y for y in range(5, 16) if si.MEMORY.get(0x480000 + 4 * (y * 96 + 25)) == 0x2155D4], v8[0], e8), ([9, 10], 3, ""))
                if ex == "ghost":
                    vals3, err3, _, _ = play(pj, frames=20, script="100:md:1:30:30,200:md:1:31:31")
                    check("見本 ghost: クリックのたびに点が増える", vals3, [2])
                if ex == "shoot":
                    check("見本 shoot: 変数とメッセージと絵", (pj["vars"], pj["msgs"], [s["name"] for s in pj["sprites"]]), (["px", "点", "かず", "おわり"], ["あたり", "ゲームオーバー", "もういちど"], ["てき", "たま"]))
                    v6, e6, _, s6 = play(pj, frames=300, script="")
                    check("見本 shoot: 何もしなければ、てきが下まで来てゲームオーバー(おわり = 1)。エラーなし", (v6[3], e6), (1, ""))
                    q = json.loads(json.dumps(pj)); q["scripts"][0]["body"].append({"t": "clmake", "s": "てき", "x": N(40), "y": N(30)})
                    v7, e7, _, _ = play(q, frames=40, script="100:kd:32")
                    check("見本 shoot: スペースでうったたまがてきに当たると、あたりのメッセージで点が 1 になる", (v7[1], e7), (1, ""))
                    v8, e8, _, _ = play(pj, frames=300, script="4600:md:1:5:5")
                    check("見本 shoot: ゲームオーバーのあとクリックすると、もういちどのメッセージで最初に戻る", (v8[1], v8[2] < 40, v8[3], e8), (0, True, 0, ""))
                    check("見本 shoot: 生成した Sign は --strict でも構文エラーなし", "エラー" in subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", (lambda d: (open(os.path.join(d, "s.sn"), "w", encoding="utf-8").write(s6), os.path.join(d, "s.sn"))[1])(tempfile.mkdtemp())], capture_output=True, text=True, timeout=60).stderr, False)
                if ex == "stream":
                    vq, eq, _, sq = play(pj, frames=30, script="100:md:1:30:30,150:mu:1:30:30,200:md:1:30:30,250:mu:1:30:30,300:md:1:30:30")
                    check("見本 stream: クリック 3 回で値が 3 個。平均は 0〜99、最大は平均以上。エラーなし", (0 <= vq[0] <= 99, vq[1] >= vq[0], eq, "[>= 50,]" in sq, "[* 2,]" in sq), (True, True, "", True, True))
                if ex == "sense":
                    vs_, gs_, es_ = ioplay(gen(pj), "aht25:30.2,55", frames=90)
                    check("見本 sense: 測った温度・湿度(30 ℃・55 %)を出し、28 ℃以上なのでピン 17 の LED が点く", (vs_[:2], gs_.get(17), es_), ([30, 55], 1, ""))
                if ex == "net":
                    vn_, en_, _, sn_ = play(pj, frames=20, script="100:md:1:30:30,150:mu:1:30:30,200:md:1:30:30")
                    check("見本 net: つながっていなくても、クリックで点が増える(送るのは何もしない)。エラーなし", (vn_, en_, "ntcon1 1883" in sn_), ([2, 0], "", True))
                if ex == "func":
                    vf, ef, _, sf = play(pj, frames=20, script="100:md:1:30:30,150:mu:1:30:30,200:md:1:30:30,250:mu:1:30:30,300:md:1:30:30")
                    check("見本 func: クリック 3 回で 数 = 4、答え = 階乗 4 = 24。枠は手続き draw_frame で描く", (vf, ef, sf.count("\tdraw_frame 4 "), "factorial : n ?" in sf), ([4, 24], "", 2, True))
                if ex == "watch":
                    vals4, err4, _, _ = play(pj, frames=300, script="")
                    check("見本 watch: 1 秒ごとに増える(300 こま ≒ 数秒)", (vals4[0] >= 1, err4), (True, ""))
                    vals5, err5, _, _ = play(pj, frames=300, script="4000:md:1:5:5")
                    check("見本 watch: クリックで 0 に戻る", (vals5[0] < vals4[0], err5), (True, ""))
            # 見本を切り替えると、ゲーム機が init をやり直せるよう、再起動の目印が変わる。ブロックの編集では変わらない
            rid = lambda: json.loads(pg.evaluate("localStorage.getItem('sign_scratch_project')"))["restart"]
            pg.select_option("#exSel", "catch"); pg.wait_for_timeout(1300); r1 = rid()
            pg.select_option("#exSel", "ghost"); pg.wait_for_timeout(1300); r2 = rid()
            check("画面: 見本を切り替えると再起動の目印が変わる", r1 != r2, True)
            check("画面: 生成した Sign に再起動の目印が入る", f"`再起動: {r2}`" in gen(json.loads(pg.evaluate("localStorage.getItem('sign_scratch_project')"))), True)
            pg.fill("#palette .varbox input", "ぼう"); pg.click("#palette .varbox button"); pg.wait_for_timeout(400)
            check("画面: ブロックを編集しても再起動の目印は変わらない", rid(), r2)
            pg.click("#btnEx"); pg.wait_for_timeout(1300)
            check("画面: 見本に戻すと再起動の目印が変わる", rid() != r2, True)
            pg.select_option("#exSel", "ball"); pg.wait_for_timeout(500)
            # 関数: 名前と引数を書いて「手続きをつくる」→ 定義の帽子が置かれ、棚に呼ぶブロックと引数のブロックが出る
            pg.fill("#fnName", "ふやす"); pg.fill("#fnParams", "k"); pg.click("#fnMakeProc"); pg.wait_for_timeout(400)
            dh = pg.locator("#wsin .blk.hat.fndef", has_text="ふやす")
            check("画面: 関数をつくると、定義の帽子が置かれ、棚に呼ぶブロックと引数がある", (dh.count(), pg.locator("#palette .blk.fn.cmd", has_text="ふやす").count(),
                  pg.locator("#palette .blk.fn.num").filter(has_text=re.compile(r"^k$")).count(), "関数「ふやす k」を定義する(手続き)" in gen(json.loads(pg.evaluate("localStorage.getItem('sign_scratch_project')")))), (1, 1, 1, True))
            dh.first.scroll_into_view_if_needed(); pg.wait_for_timeout(100); hb = dh.first.bounding_box()
            drag(pg.locator("#palette .blk.cmd", has_text="ずつ変える").first, (hb["x"] + 14, hb["y"] + hb["height"] + 12))
            ch = pg.locator("#wsin .script", has=pg.locator(".blk.hat.fndef", has_text="ふやす")).locator(".blk.cmd", has_text="ずつ変える").first; ch.scroll_into_view_if_needed()
            sb = ch.locator(".slot").first.bounding_box()
            drag(pg.locator("#palette .blk.fn.num").filter(has_text=re.compile(r"^k$")).first, (sb["x"] + sb["width"] / 2, sb["y"] + sb["height"] / 2), (4, 6))
            check("画面: 定義の帽子の下に積んだブロックが中身になり、引数のブロックは引数の名前になる", bool(re.search(r"\nincrease : k \?\n\t\w+ # \(@\w+ \+ k\)\n", code())), True)
            ih = pg.locator("#wsin .blk.hat", has_text="はじめに").first; ih.scroll_into_view_if_needed(); pg.wait_for_timeout(100); ib = ih.bounding_box()
            drag(pg.locator("#palette .blk.fn.cmd", has_text="ふやす").first, (ib["x"] + 14, ib["y"] + ib["height"] + 6))
            check("画面: 呼ぶブロックを積むと、関数を呼ぶ行になる", "\n\tincrease 0\n" in code().split("init : z ?")[1].split("tick :")[0], True)
            # 英語の名前の欄: 自動で入り、書き直せて、保存され、空にすると自動に戻る
            ei = lambda n: pg.locator(f'#palette input[aria-label="{n} の英語の名前"]')
            pg.fill("#palette .varbox input", "温度"); pg.click("#palette .varbox button"); pg.wait_for_timeout(400)
            got = [ei("温度").input_value(), pg.locator("#palette .chip", has_text="温度").locator(".neweng").count()]
            ei("温度").fill("temp"); ei("温度").press("Enter"); pg.wait_for_timeout(600)
            got += [ei("温度").input_value(), json.loads(pg.evaluate("localStorage.getItem('sign_scratch_project')"))["eng"].get("温度"), "\ntemp : 0x" in code()]
            ei("温度").fill("1 2"); ei("温度").press("Enter"); pg.wait_for_timeout(300); got.append(ei("温度").input_value())
            ei("温度").fill(""); ei("温度").press("Enter"); pg.wait_for_timeout(600); got.append(ei("温度").input_value())
            check("画面: 英語の名前が自動で入り(A1 より上は「新しい語」)、書き直せて保存され、使えない字は断り、空にすると自動に戻る", got, ["temperature", 1, "temp", "temp", True, "temp", "temperature"])
            pg.fill("#fnName", "二乗"); pg.fill("#fnParams", "n"); pg.click("#fnMakeVal"); pg.wait_for_timeout(400)
            check("画面: 値の関数をつくると、帽子に「の値は」の穴があり、棚に数の部品として出る", (pg.locator("#wsin .blk.hat.fndef", has_text="の値は").count(), pg.locator("#palette .blk.fn.num", has_text="二乗").count()), (1, 1))
            pg.locator("#palette .chip", has_text="ふやす").locator("button").click(); pg.wait_for_timeout(400)
            check("画面: 関数を消すと、定義と呼ぶブロックも消える", (pg.locator("#wsin .blk.hat.fndef", has_text="ふやす").count(), "increase 0" in code(), "ふやす" in code()), (0, False, False))
            check("画面: 棚に ネット(MQTT)の帽子・つなぐ・送る・届いた数・つながっている がある", [pg.locator("#palette .blk.net, #palette .blk.nethat", has_text=x).count() >= 1 for x in ["に数が届いたとき", "番につなぐ", "を送る", "届いた数", "ネットにつながっている"]], [True] * 5)
            check("画面: 棚に 計測・制御 のブロック(ON/OFF・明るさ・測る・ボタン・ピンの値・温度・湿度)がある", [pg.locator("#palette .blk.io", has_text=x).count() >= 1 for x in ["にする", "の明るさを", "温湿度センサーで測る", "のボタンが押されている", "の値", "温度(℃)", "湿度(%)"]], [True] * 7)
            check("画面: 棚に 流れ のブロック(写像・絞り込み・畳み込み)がある", [pg.locator("#palette .blk.list", has_text=x).count() >= 1 for x in ["の各要素に", "の要素だけを"]] + [pg.locator("#palette .blk.list select option", has_text="平均").count() >= 1], [True] * 3)
            check("画面: ページにエラーがない", errs, [])
            b.close()
    finally:
        srv.terminate()
        if had: open(game, "w", encoding="utf-8").write(old)
        elif os.path.exists(game): os.unlink(game)

if NODE is None:
    print("(node が無いので、コード生成の試験は飛ばします)")
else:
    def guarded():
        global bad
        try: main()
        except Exception as e:                          # 試験の途中の例外も食い違いに数える
            import traceback; traceback.print_exc(); bad += 1
    si.run_with_big_stack(guarded)
    if os.environ.get("SIGN_NO_UI") != "1": ui()

def _overlaps(src):
    a = sorted((int(m.group(2), 16), m.group(1)) for m in re.finditer(r"^(\w+) : 0x([0-9A-F]+)$", src, re.M) if int(m.group(2), 16) < 0x400000)
    return [(x[1], y[1]) for x, y in zip(a, a[1:]) if y[0] - x[0] < 8]
check("番地: 道具の置き場(SEED・MX・CK・スプライトの状態など)は 8 バイトずつ離れていて、語(8 バイト)と重ならない",
      _overlaps(open(os.path.join(HERE, "sign_projects", "blocks_game.sn"), encoding="utf-8").read()), [])

_g = open(os.path.join(HERE, "sign_projects", "blocks_game.sn"), encoding="utf-8").read()
check("番地: 装置の欄(gfx・inp・時計)は 4 バイトの語として 4x で宣言する(0x だと 8 バイトで隣と重なる)",
      [("gfx : 4x9100000" in _g), ("inp : 4x9300000" in _g), all(f"{n} : 4x92000" in HTML for n in ["tmid", "tmafter", "tmevery", "tmcancel"]), "gfx : 0x" in _g, "inp : 0x" in _g, "(ldart 4x" in _g, "(ldart 0x" in _g], [True, True, True, False, False, True, False])

def _alive(path, sec=4):
    try:
        subprocess.run([sys.executable, os.path.join(HERE, "sign_console.py"), path, "--display=none"], capture_output=True, timeout=sec); return False
    except subprocess.TimeoutExpired:
        return True
check("clone 直後: 置いてある blocks_game.sn を sign_console.py で動かすと、すぐ終わらず動き続ける", _alive(os.path.join(HERE, "sign_projects", "blocks_game.sn")), True)

print("\n" + ("全部通った" if not bad else f"{bad} 件 食い違い")); sys.exit(1 if bad else 0)
