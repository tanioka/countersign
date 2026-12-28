#!/usr/bin/env python3
"""check_books.py — 本の例を今の処理系で走らせ、書いてある結果と比べる。
使い方: python3 books/check_books.py [巻のファイル…] [--all] [-v] [--skip=巻のファイル]
  巻を書かなければ、直し終えた巻(DONE)を全部見る。--all は直していない巻も見る(印の無い塊は数だけ出す)。

コードの塊(```)の直前に、画面には出ない印(HTML の注釈)を 1 つ書く。直し終えた巻では、印の無い塊は誤りにする。
  <!-- 例 => 7 -->            REPL に貼り付けて、最後に出る値が 7。--strict で読んでも同じ値(違う例は 例(既定) と書く)
  <!-- 例 出力 -->            ファイルとして走らせ、出力が、次の <!-- 出力 --> の塊と同じ
  <!-- 例 出力 1\\n2 -->       出力をここに書く(改行は \\n)
  <!-- 例 断り G19 -->        断られ、文面に G19 が入る
  <!-- 例 知らせ name-cycle -->  走って、知らせに name-cycle が入る(=> や 出力 と並べてよい: 例 => !_ 知らせ …)
  <!-- 続き => 8 -->          直前の 例 の塊に続けて貼り付けた時(出力・断りも同じ書き方)
  <!-- 式 -->                 塊なら 1 行ずつ「式  ` => 値」、表なら 1 列目の式と 2 列目の値。直前の 例 の定義が使える
  <!-- ファイル m/x.sn -->     この塊を、あとの例が取り込むファイルとして置く
  <!-- 引用 samples/a.sn -->   塊の行が、そのままの並びでファイルにある(`...`・`…` だけの行は、間を飛ばす)
                              例 の後ろの ( ) は走らせ方: (既定) --strict では見ない、(日本語) charset が utf32 の置き場で走らせる
  <!-- 文面 -->               上の 例 の 断り・知らせ の文面。「…」は略した所
  <!-- 画面 まとめて -->      塊の全部が 1 つの bash の台本。出る行は、次の <!-- 出力 --> の塊
  <!-- 画面 -->               命令を打つと、空行の後ろの行(無ければ、次の <!-- 出力 --> の塊)がこの順に出る。画面 3秒 なら 3 秒で止める。
                              画面 前に 命令 なら、その命令(相手のサーバー)を裏で動かしておく。画面 枚数 sp*.png 45 なら、できた絵が 45 枚。画面 順不同 … なら、行の順は見ない
  <!-- 見ない わけ -->        走らせない(わけを書く)
走らせる場所には samples/ の写しと option.ms(layer : 1)がある。"""
import contextlib, glob, os, re, shutil, signal, subprocess, sys, tempfile, threading, time, concurrent.futures as cf
LOCK = threading.Lock()          # 相手のサーバーの番号(8081・1883)を取り合わないように、1 つずつ
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE); SIGN = os.path.join(ROOT, "sign.py")
DONE = ["00_sign-nyumon.md", "01_recipes.md", "02_network-and-storage.md", "03_draw-and-game.md", "04_sound-parts-files.md", "05_blocks-game.md", "06_stdlib-and-checks.md", "07_reading-suika.md", "08_spec-vs-impl.md", "09_messages-and-errors.md", "10_resource-limits.md", "11_raspberry-pi.md", "12_compiler.md", "optimization/01_sign-language.md", "optimization/02_three-routes.md", "optimization/03_observation.md", "optimization/07_fast-path-run-pure.md", "optimization/09_tail-calls-evaluator.md", "optimization/10_memoize-pure.md", "optimization/11_why-ir.md", "optimization/12_rewrite-correctness.md", "optimization/13_cases-rewrite.md", "optimization/14_dead-code.md", "optimization/15_tail-calls-machine-code.md", "optimization/16_overflow-checks.md", "optimization/17_peephole.md", "optimization/18_container-placement.md", "optimization/19_cse-hoisting.md", "optimization/20_independence.md", "optimization/21_par-thread-pool.md", "optimization/22_speculation-rewind.md", "optimization/23_light-work.md", "optimization/24_three-way-agreement.md", "optimization/25_classify-mismatch.md", "optimization/26_check-on-hardware.md", "optimization/27_spec-as-language-lawyer.md", "optimization/28_no-opt-where-undecided.md", "optimization/29_kept-and-not-built.md", "optimization/30_beyond.md", "optimization/appendix-a_glossary.md", "optimization/appendix-b_measurements.md", "optimization/appendix-c_using-the-tests.md", "optimization/appendix-d_spec-correspondence.md", "junior/01_first-picture.md", "junior/02_order-if-repeat.md", "junior/03_variables-lists.md", "junior/04_functions.md", "junior/05_streams.md", "junior/06_game.md", "junior/07_network.md", "junior/08_sensor-led.md", "junior/09_flow.md", "junior/10_write-sign.md", "junior/11_problem-solving.md", "junior/12_society.md", "junior/appendix.md"]
MARK = re.compile(r"^\s*(?:> ?)?<!-- (例|続き|式|出力|文面|ファイル|引用|画面|見ない)(.*?) ?-->\s*$")
FENCE = re.compile(r"^(\s*(?:> ?)?)```(\w*)\s*$")

def items(path):
    """(行, 種類, 言い分, 中身) の並び。種類 "" は印の無い塊"""
    L = open(path, encoding="utf-8").read().split("\n"); out = []; mark = None; i = 0
    while i < len(L):
        m = MARK.match(L[i])
        if m: mark = (i + 1, m.group(1), m.group(2).strip()); i += 1; continue
        f = FENCE.match(L[i])
        if f:
            j = i + 1
            while not re.match(r"^\s*(?:> ?)?```\s*$", L[j]): j += 1
            body = "\n".join(l[len(f.group(1)):] if l.startswith(f.group(1)) else l.lstrip("> ") for l in L[i + 1:j])
            out.append((i + 1,) + ((mark[1], mark[2]) if mark else ("", "")) + (body,)); mark = None; i = j + 1; continue
        if mark and mark[1] == "式" and L[i].lstrip("> ").startswith("|"):
            j = i
            while j < len(L) and L[j].lstrip("> ").startswith("|"): j += 1
            out.append((i + 1, "表", mark[2], "\n".join(L[i + 2:j]))); mark = None; i = j; continue
        if L[i].strip() and mark: out.append((mark[0], "迷子", mark[1] + " " + mark[2], "")); mark = None
        i += 1
    return out

def workdir():
    d = tempfile.mkdtemp(); shutil.copytree(os.path.join(ROOT, "samples"), d, dirs_exist_ok=True)
    shutil.copytree(os.path.join(ROOT, "samples"), os.path.join(d, "samples")); os.makedirs(os.path.join(d, "日本語"))
    shutil.copytree(os.path.join(ROOT, "sign_projects"), os.path.join(d, "sign_projects"))
    open(os.path.join(d, "option.ms"), "w").write("layer : 1\n"); open(os.path.join(d, "日本語", "option.ms"), "w").write("layer : 1\ncharset : `utf32`\n"); return d

def sh(args, d, text="", env=None):
    try: r = subprocess.run(args, cwd=d, input=text, capture_output=True, text=True, timeout=600, env=dict(os.environ, **(env or {})))
    except subprocess.TimeoutExpired: return "", "時間切れ", 99
    return r.stdout, r.stderr, r.returncode

def repl(src, d, strict=False):
    """REPL に貼り付けた時に出る行"""
    o, e, _ = sh([sys.executable, SIGN] + (["--strict"] if strict else []), d, src.rstrip("\n") + "\n\n")
    return [l for l in (re.sub(r"^(?:sign> |  \.\.\. )+", "", l) for l in o.split("\n")) if l.strip() and l.strip() != "sign>"], e

def words(arg):
    """`(既定) => 7 知らせ x` を {"=>": "7", "知らせ": "x"} に"""
    w = {}; only = False
    m = re.match(r"^\((.*?)\)\s*(.*)$", arg)
    if m:
        arg = m.group(2); only = "既定" if "既定" in m.group(1) else "厳" if "--strict" in m.group(1) else False
        if "日本語" in m.group(1): w["utf32"] = True
    ps = re.split(r"(?:^|\s)(=>|出力|断り|知らせ)(?:\s|$)", arg)
    for k, v in zip(ps[1::2], ps[2::2]): w[k] = v.strip()
    return w, only, ps[0].strip()

def run_here(c, pre=""): return re.sub(r"python3 (?:\.\./)?((?:sign\w*|a64emu|tools/thermometer|tools/asm_count)\.py)", lambda k: pre + sys.executable + " " + os.path.join(ROOT, k.group(1)), c)

def trim(s): return "\n".join(l.rstrip() for l in s.rstrip().split("\n"))

def says(want, got):
    """エラーや知らせの文面。ファイルの名前は比べない。「…」は略した所"""
    n = lambda s: re.sub(r"[^\s:]+\.sn(?=:\d)", "x.sn", s); G = [l.rstrip() for l in n(got).split("\n")]; pos = 0
    for l in n(want).split("\n"):
        if not l.strip(): continue
        r = ".*".join(re.escape(x) for x in l.rstrip().split("…")); k = next((i for i in range(pos, len(G)) if re.fullmatch(r, G[i])), None)
        if k is None: return False
        pos = k + 1
    return True

def expr_checks(ctx, pairs, d):
    bad = []
    for ex, want in pairs:
        for st in (False, True):
            got, err = repl(ctx + "\n\n" + ex, d, st)
            if not got or got[-1] != want: bad.append("%s は %r のはずが %r%s%s" % (ex, want, got[-1] if got else None, "(--strict)" if st else "", " " + err.strip()[:200] if not got else "")); break
    return bad

def check(it, ctx, nxt, d):
    ln, kind, arg, body = it
    if kind == "見ない": return [] if arg else ["見ないわけを書いてください"]
    if kind in ("ファイル", "出力", "文面"): return []
    if kind == "迷子": return ["印の後ろに塊がありません: " + arg]
    if kind == "": return ["印がありません"]
    if kind == "引用":
        T = [l.rstrip() for l in open(os.path.join(ROOT, arg), encoding="utf-8").read().split("\n")]; pos = 0
        for part in re.split(r"(?m)^\s*(?:\.\.\.|…)\s*$\n?", body):
            P = [l.rstrip() for l in part.strip("\n").split("\n")]
            if P == [""]: continue
            k = next((i for i in range(pos, len(T) - len(P) + 1) if T[i:i + len(P)] == P), None)
            if k is None: return ["%s に、この並びの行がありません(頭は %r)" % (arg, P[0])]
            pos = k + len(P)
        return []
    if kind == "式":
        ps = [re.match(r"^(.*?)\s*` => (.*?)(?:\s*[((].*)?$", l) for l in body.split("\n") if l.strip()]
        if not all(ps): return ["「式  ` => 値」の形でない行があります"]
        return expr_checks(ctx, [(m.group(1), m.group(2).strip()) for m in ps], d)
    if kind == "表":
        c = [int(x) for x in arg.split()] or [1, 2]; ps = []
        for l in body.split("\n"):
            cs = [x.strip().replace("\\|", "|") for x in re.split(r"(?<!\\)\|", l.strip().lstrip("> "))]
            q = [re.match(r"^(`+) ?(.*?) ?\1", cs[k]) for k in c]
            if all(q): ps.append((q[0].group(2), q[1].group(2)))
        return expr_checks(ctx, ps, d) if ps else ["表に式がありません"]
    if kind == "画面":
        cmds, _, want = (body, "", "") if arg == "まとめて" else body.partition("\n\n"); m = re.match(r"(\d+)秒", arg); out = ""
        if not want and nxt and nxt[1] == "出力": want = nxt[3]
        pre = re.search(r"前に (.*)$", arg)
        with (LOCK if pre else contextlib.nullcontext()):
          srv = subprocess.Popen(["bash", "-c", "exec 2>&1; " + pre.group(1).replace("python3 iot_broker.py", "exec " + sys.executable + " " + os.path.join(ROOT, "iot_broker.py"))], cwd=d, stdout=subprocess.DEVNULL, start_new_session=True) if pre else None
          if srv: time.sleep(1.5)
          for c in [cmds] if arg == "まとめて" else cmds.split("\n"):
            c = run_here(c, ("timeout -s INT %s " % m.group(1)) if m else "")
            o, e, _ = sh(["bash", "-c", "( " + c + "\n) 2>&1"], d, env={"PYTHONUNBUFFERED": "1"}); out += o + e
          if srv: os.killpg(srv.pid, signal.SIGTERM); srv.wait()
        n_ = re.search(r"枚数 (\S+) (\d+)", arg)
        if n_ and len(glob.glob(os.path.join(d, n_.group(1)))) != int(n_.group(2)): return ["%s は %s 枚のはずが %d 枚\n%s" % (n_.group(1), n_.group(2), len(glob.glob(os.path.join(d, n_.group(1)))), out[:800])]
        O = [l.rstrip() for l in out.split("\n")]; pos = 0
        if "順不同" in arg:                         # 相手が別に動いていて、行の前後が機械の速さで入れ替わる例: 同じ行が同じ数だけ出ればよい
            A, B = sorted(l for l in O if l), sorted(l.rstrip() for l in want.split("\n") if l.strip())
            return [] if A == B else ["出た行が違います\n%s" % out[:1500]]
        for w in want.split("\n"):
            if not w.strip() or w.strip() in ("...", "…"): continue
            k = next((i for i in range(pos, len(O)) if O[i] == w.rstrip()), None)
            if k is None: return ["出るはずの行がありません: %r\n%s" % (w, out[:1500])]
            pos = k + 1
        return []
    w, only, rest = words(arg); src = (ctx + "\n\n" if kind == "続き" else "") + body; bad = []
    if rest or not w: return ["印の言い分が読めません: " + arg]
    w = {k: v for k, v in w.items()}; flag = {"既定": [[]], "厳": [["--strict"]]}.get(only, [[], ["--strict"]])
    if "=>" in w:
        for st in {"既定": [False], "厳": [True]}.get(only, [False, True]):
            got, err = repl(src, d, st)
            if not got or got[-1] != w["=>"]: bad.append("値は %s のはずが %s%s\n%s" % (w["=>"], got[-1] if got else None, "(--strict)" if st else "", err[:600]))
            if "知らせ" in w and w["知らせ"] not in err: bad.append("知らせ %s が出ません: %s" % (w["知らせ"], err[:400]))
        return bad
    f = tempfile.NamedTemporaryFile("w", suffix=".sn", dir=os.path.join(d, "日本語") if "utf32" in w else d, delete=False, encoding="utf-8"); f.write(src + "\n"); f.close()
    for a in flag:
        o, e, rc = sh([sys.executable, SIGN] + a + [f.name], os.path.dirname(f.name)); m = "(--strict)" if a else ""
        if "断り" in w:
            if rc == 0 or w["断り"] not in o + e: bad.append("%s で断られるはずが%s rc=%d %s" % (w["断り"], m, rc, (o + e)[:400]))
            elif nxt and nxt[1] == "文面" and (a or flag == [[]] or len(flag) == 2 and "両方" in nxt[2]) and not says(nxt[3], o + e): bad.append("文面が違います%s\n--- 本\n%s\n--- 今\n%s" % (m, nxt[3], (o + e)[:900]))
            continue
        want = nxt[3] if w.get("出力") == "" and nxt and nxt[1] == "出力" else w.get("出力", "").replace("\\n", "\n")
        if "出力" in w and trim(o) != trim(want): bad.append("出力が違います%s\n--- 本\n%s\n--- 今\n%s\n%s" % (m, trim(want), trim(o)[:1500], e[:600]))
        if "知らせ" in w and nxt and nxt[1] == "文面" and not says(nxt[3], e): bad.append("文面が違います%s\n--- 本\n%s\n--- 今\n%s" % (m, nxt[3], e[:900]))
        if "知らせ" in w and w["知らせ"] not in e: bad.append("知らせ %s が出ません%s: %s" % (w["知らせ"], m, e[:400]))
        if "知らせ" not in w and e.strip() and not a: bad.append("余分な知らせ%s: %s" % (m, e[:600]))
    return bad

def book(path, ex):
    its = items(path); d = workdir(); ctx = ""; jobs = []
    for i, it in enumerate(its):
        if it[1] == "ファイル":
            p = os.path.join(d, it[2]); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, "w", encoding="utf-8").write((run_here(it[3]) if p.endswith(".sh") else it[3]) + "\n")
    for i, it in enumerate(its):
        jobs.append((it, ex.submit(check, it, ctx, its[i + 1] if i + 1 < len(its) else None, d)))
        if it[1] == "例": ctx = it[3]
        elif it[1] == "続き": ctx += "\n\n" + it[3]
    return its, [(it, j.result()) for it, j in jobs]

def main():
    args = [a for a in sys.argv[1:] if not a.startswith("-")]; v = "-v" in sys.argv
    names = [os.path.relpath(os.path.abspath(a), HERE) if os.path.exists(a) else a for a in args] or (sorted(f for f in os.listdir(HERE) if re.match(r"\d\d_", f)) if "--all" in sys.argv else DONE); ng = 0
    names = [n for n in names if "--skip=" + n not in sys.argv]
    with cf.ThreadPoolExecutor(os.cpu_count() or 2) as ex:
        for n in names:
            its, rs = book(os.path.join(HERE, n), ex); none = [it for it, b in rs if it[1] == ""]; k = 0
            for it, bad in rs:
                if it[1] == "" and n not in DONE and not args: continue
                for b in bad: k += 1; print("NG  %s:%d %s" % (n, it[0], b))
            ran = sum(1 for it in its if it[1] in ("例", "続き", "式", "表", "画面", "引用")); ng += k
            print("%s  %s: 走らせた・照らした %d、見ない %d、印なし %d" % ("NG" if k else "ok", n, ran, sum(1 for it in its if it[1] == "見ない"), len(none)))
            if v:
                for it in its:
                    if it[1] == "見ない": print("    %d 見ない: %s" % (it[0], it[2]))
    return 1 if ng else 0
if __name__ == "__main__": sys.exit(main())
