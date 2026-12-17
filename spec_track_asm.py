"""コンパイラ(--asm --strict)の、仕様の見本に対する充足。spec_track.py と同じ見本を、疑似 CPU(test_asm.py の Cpu)で動かして値を突き合わせる。
使い方: python3 spec_track_asm.py [仕様リポジトリのパス(既定 ../sign-spec)] [-v]
数え方(見本ごと): 一致=値が仕様の期待と同じ / 出せない=コンパイラが断った(範囲外。間違いではない) / 食い違い=出せて動いたが値が違う /
 断り一致=仕様が断りを期待し、コンパイラも(読み・書き換え・出力のどこかで)断った(断りの名前は比べない) / 対象外=知らせだけを期待する見本(コンパイラは知らせを出さない)・読めず。"""
import sys, os, re, signal, importlib.util
sys.setrecursionlimit(30000)
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
verbose = "-v" in sys.argv
src_t = open(os.path.join(here, "spec_track.py"), encoding="utf-8").read()
ns = {"__name__": "st", "__file__": os.path.join(here, "spec_track.py")}
sys.argv = [a for a in sys.argv if a != "-v"]
exec(compile(src_t[:src_t.index("res = []; skips")], "spec_track_head", "exec"), ns)
A, items, rev = ns["A"], ns["items"], ns["rev"]
emu_src = open(os.path.join(here, "test_asm.py"), encoding="utf-8").read()
emu = {"__file__": os.path.join(here, "test_asm.py"), "__name__": "emu"}
exec(compile(emu_src[:emu_src.index("# ---------------- 処理系の答え")], "emu", "exec"), emu)
import sign_guard, sign_asm, sign_interp as S
sign_asm.STRICT[0] = True

class TO(Exception): pass
def on_alarm(*_): raise TO()
signal.signal(signal.SIGALRM, on_alarm)

def compile_run(prog):
    """('ok', 出力) / ('refuse', 理由) / ('trap', None) / ('crash', 理由)"""
    signal.alarm(40)
    try:
        S.STRICT_GATES = True
        tree = S.parse_source(prog)
        tree, _g = sign_guard.check(tree, True)
        if _g: return ("refuse", _g[:70])                              # 実コマンドと同じく、評価器と違う値になる形は断る
        tree, _rest = sign_asm.strict_rewrite(tree)
        if _rest: return ("refuse", _rest[0][1][:70])                  # 実コマンドと同じく、直せなかった形は断る
        asm = sign_asm.generate(tree, "linux")
        r = emu["run_asm"](asm, linux=True)
        if r[0] == "trap": return ("trap", None)
        return ("ok", r[1].strip())
    except TO: return ("crash", "時間切れ")
    except sign_asm.AsmError as e: return ("refuse", str(e).split("\n")[0][:70])
    except BaseException as e:
        m = str(e).split("\n")[0][:70]
        # 読み・strict の断り(G・名前つき)は断り。それ以外の例外は壊れ
        return ("refuse", m) if re.match(r"^(G\d+|[a-z]+(-[a-z]+)+)\b", m) or "断" in type(e).__name__ else ("crash", type(e).__name__ + ": " + m)
    finally: signal.alarm(0)

def used_pre(text, names):
    """§4 の前書きの共通の定義(A.PRE)のうち、見本が名前で使う物だけ。コンパイラは全部を出そうとして `i : _` などで断るので、使わない定義は付けない"""
    words = set(re.findall(r"[A-Za-z_][\w']*", text)); blocks = []; cur = None
    for l in A.PRE.splitlines():
        if not l.strip(): cur = None; continue
        if l[0] in " \t" and cur is not None: cur.append(l); continue
        cur = [l]; blocks.append(cur)
    out = ""
    for b in blocks:
        nm = re.match(r"[\w']+", b[0]).group(0)
        if nm in words and nm not in names: out += "\n".join(b) + "\n\n"
    return out

stat = {"一致": 0, "表記違い": 0, "出せない": 0, "食い違い": 0, "断り一致": 0, "断り食い違い": 0, "壊れ": 0, "対象外": 0}
rows = []
for doc in ns["HEAD"]:
    for n, rule, srcx, defs, right, kind, pre_skip in items(doc):
        if pre_skip: stat["対象外"] += 1; continue
        exp, warns, none_w = A.expect(right)
        if exp is None: stat["対象外"] += 1; continue
        names = {re.match(r"#?([\w']+)", d).group(1) for d in defs if re.match(r"#?([\w']+)", d)}
        pre = used_pre(srcx + "\n" + "\n".join(defs), names)
        prog = A.fixblank(pre + "\n\n".join(defs) + ("\n\n" if defs else "") + srcx) + "\n"
        st, out = compile_run(prog)
        if exp[0] == "val":
            if st == "ok":
                got = A.norm_out(out); want = exp[1]
                if got == want or (want == ["!_"] and got in ([], ["__"], ["!_"])): k = "一致"
                elif len(want) == 1 and re.fullmatch(r"0x[0-9A-Fa-f]+", want[0]) and len(got) == 1 and re.fullmatch(r"-?\d+", got[0]) and int(got[0]) == int(want[0], 16): k = "表記違い"      # 値は同じで、番地を 10 進で出している
                else: k = "食い違い"
            elif st == "refuse": k = "出せない"
            else: k = "壊れ"
        else:
            if st == "refuse": k = "断り一致"
            elif st == "ok": k = "断り食い違い"
            else: k = "壊れ"
        stat[k] += 1; rows.append((doc, rule, n, srcx[:70].replace("\n", " ⏎ "), k, out if st != "refuse" else out, exp))
cmp_ = stat["一致"] + stat["表記違い"] + stat["出せない"] + stat["食い違い"] + stat["断り一致"] + stat["断り食い違い"] + stat["壊れ"]
print("仕様リポジトリ HEAD %s" % rev)
print("コンパイラ(--asm --strict)× 仕様の見本: " + " / ".join("%s %d" % (k, v) for k, v in stat.items()) + "  (突き合わせた見本 %d)" % cmp_)
by = {}
for doc, rule, n, s, k, o, _e in rows: by.setdefault(rule, {}).setdefault(k, 0); by[rule][k] += 1
if verbose:
    for doc, rule, n, s, k, o, e_ in rows:
        if k in ("食い違い", "断り食い違い", "壊れ"): print("%s L%d %s [%s] → %s(仕様: %s)" % (rule, n, s, k, str(o)[:40], str(e_[1])[:40] if e_ else "?"))
