import sys, subprocess, re, os, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))          # 処理系はこのファイルと同じ場所(リポジトリの根)
import sign_interp as S
S.DEF_END_BLANK[0] = True          # CLI と同じく、定義の終わりの空行を見る(試験の源も空行を置く)
VIA_SIR = os.environ.get("DT_VIA_SIR") == "1"           # コンパイラを --via-sir(SIR を通す別の道)で走らせる
CHECKINT = os.environ.get("DT_CHECKINT") == "1"          # 既定のモードのインタープリタを --check-int で走らせる(コンパイラと比べる時の約束)
_ARITH, _FAST = S.arith, S.FAST[0]
def needs_utf32(src):                                          # ASCII でない文字(日本語など)を使う源は --charset=utf32 を付けて走らせる(仕様: 既定の ascii では U+0080 以上はコンパイルエラー。option_ms_schema.md §4.2)
    return any(ord(c) > 127 for c in src)
LISTV2 = os.environ.get("DT_LIST_V2") == "1"            # インタープリタとコンパイラの両方を --list-v2 で走らせる(リスト操作チートシートの読み)
def wl(ls, fmt):
    """最後の行の答えを調べ直す式を足したプログラム。fmt の `{}` が最後の行の答え。普通は `(行)` と括る。
    --list-v2 では括りの中の並びが要素の席になり、行と意味が変わるので、名前 1 つ・括り 1 つの行はそのまま、ほかは名前に入れてから引く"""
    last = ls[-1]
    if not LISTV2: return '\n'.join(ls[:-1] + [fmt.replace('{}', '(%s)' % last)])
    t = last.strip()
    if re.fullmatch(r"[A-Za-z_]\w*", t): return '\n'.join(ls[:-1] + [fmt.replace('{}', '(%s)' % t)])
    if t[:1] in "[(" and t[-1:] in "])":
        d = 0; whole = True
        for i, ch in enumerate(t):
            d += ch in "[("; d -= ch in "])"
            if d == 0 and i < len(t) - 1: whole = False; break
        if whole and "`" not in t: return '\n'.join(ls[:-1] + [fmt.replace('{}', t)])
    return '\n'.join(ls[:-1] + ['dt_last__ : ' + last, fmt.replace('{}', 'dt_last__')])
def interp(src, strict):
    S.LIST_V2[0] = LISTV2
    S.CHARSET[0] = "utf32" if needs_utf32(src) else "ascii"; S.CHARSET_CLI[0] = S.CHARSET[0]
    S.STRICT_GATES = strict
    ci = CHECKINT and not strict
    S.INTCHK[0] = ci; S.arith = S.arith_checked if ci else _ARITH
    S.MEMORY.clear()                                           # 試験ごとに記憶を空にする(前の試験の書き込みを持ち越さない。コンパイラは毎回まっさらな機械)
    try:
        S.DVS[0] = False
        S.PARSE_FILE = os.path.abspath("t.sn"); S.CURFILE[0] = S.PARSE_FILE      # CLI と同じく、ファイルの置き場で layer が決まる(R62)
        with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
            if strict:
                n_ = len(S.IMPORT_STACK); S.IMPORT_STACK.append(S.PARSE_FILE)
                try: r = S.run(src)
                finally: del S.IMPORT_STACK[n_:]
            else:
                n_ = len(S.IMPORT_STACK)
                try: r = S.run_default(src, "t.sn")[0]      # 既定のモードは CLI と同じ道(run_default)
                finally: del S.IMPORT_STACK[n_:]
        S.DVS[0] = False
        v = r[-1] if r else None
        if S.is_unit(v): return "!_"
        return S.show(v)
    except BaseException as e: return "ERR " + str(e)[:50].replace("\n", " ")
S0 = {}; W0 = {}; TK = {}; RR = {}
def asm(src, strict):
    open('t.sn', 'w').write(src)
    cmd = ['python3', 'sign_interp.py', '--asm'] + (['--strict'] if strict else []) + (['--via-sir'] if VIA_SIR else []) + (['--charset=utf32'] if needs_utf32(src) else []) + os.environ.get("SIGN_ASM_FLAGS", "").split() + (["--list-v2"] if LISTV2 else [])      # SIGN_ASM_FLAGS: 組み立てに足すオプション(--intmin などを照らす時)

    r = subprocess.run(cmd + ['t.sn'], capture_output=True, text=True, timeout=300)
    if VIA_SIR:                                                # どちらの道で出したかの 1 行は比べから外す(DT_SIR_LOG があればそこへ書く)
        route_ = [l for l in r.stderr.split('\n') if '--via-sir:' in l]
        if os.environ.get("DT_SIR_LOG"):
            with open(os.environ["DT_SIR_LOG"], "a", encoding="utf-8") as f_: f_.write((route_[0] if route_ else "(道の行が無い)") + "\n")
        r = subprocess.CompletedProcess(r.args, r.returncode, r.stdout, '\n'.join(l for l in r.stderr.split('\n') if '--via-sir:' not in l))
    if r.returncode != 0: r = subprocess.CompletedProcess(r.args, r.returncode, r.stdout, next((l + "\n" for l in r.stderr.split("\n") if "出せません: " in l or "読めません" in l), r.stderr))      # 前の知らせと、下に続く場所・直し方・案内は、断りの比べから外す
    if r.returncode != 0 or not r.stdout.strip(): return "ASMERR " + (r.stderr or r.stdout)[:60].replace("\n", " ")
    open('t.s', 'w').write(r.stdout)
    e = subprocess.run(['python3', 'a64emu.py', 't.s', '/dev/null', '30000000'], capture_output=True, text=True, timeout=600)
    m = re.search(r"end=(\S+) x0=(-?\d+) x2=(\d+)", e.stdout)
    if not m: return "EMU " + (e.stdout + e.stderr)[-60:].replace("\n", " ")
    if m.group(1) == "trap" and re.search(r" x16=7 ", e.stdout): return "MINTRAP"      # V5(alpha1): Int の最小値に着いて止まった(機械語は最小値をまだ運べない。段階 1)
    if m.group(1) != "ret": return "END " + m.group(1)
    x = int(m.group(2))
    ms = re.search(r" x1=(\d+) m0=\S+ s0=([0-9a-f]+)", e.stdout)
    if ms: S0[(src, strict)] = bytes.fromhex(ms.group(2))
    mw = re.search(r" w0=(-?[0-9,-]+)(\s|$)", e.stdout)
    if mw: W0[(src, strict)] = [int(v) for v in mw.group(1).split(',')]      # 答えの番地から x1 語(Int のリストの答えを語で比べる: listchk)         # 答えの番地から x1 バイト(文字列の答えをバイトで比べる: strchk)
    mf = re.search(r" x1=(\d+) m0=(-?\d+)", e.stdout)
    if mf and "// FLAGGED:" in r.stdout and int(m.group(3)) == 1 and int(mf.group(1)) == 1: x = int(mf.group(2))      # 旗つきの長さ1の器: 処理系は値(印字も要素を出す)
    mk = re.search(r"// TOPKIND: (\S+)", r.stdout); mx1 = re.search(r" x1=(\d+)", e.stdout)
    TK[(src, strict)] = mk.group(1) if mk else None      # 根の答えの種類(要素 1 個の Float のリストの表示を見分ける: flist1ok)
    if mk and mk.group(1) == "R":                        # 規則の答え {x0 = start, x1 = step, x2 = end}(listchk が要素を `' k` で 1 つずつ引かずに比べる)
        mr_ = re.search(r" x1=(-?\d+)", e.stdout)
        sg_ = lambda v: v - (1 << 64) if v >= (1 << 63) else v
        if mr_: RR[(src, strict)] = (sg_(int(m.group(2)) & ((1 << 64) - 1)), sg_(int(mr_.group(1)) & ((1 << 64) - 1)), sg_(int(m.group(3)) & ((1 << 64) - 1)))
    mf0 = re.search(r" f0=(\d+)", e.stdout)
    if "_neon_" in r.stdout and mf0 and "\n.LN" in r.stdout and re.search(r"_neon_\S+_F\S*:", r.stdout) is None or False: pass
    if "_neon_" in r.stdout and mf0 and re.search(r"bl _neon_\S+\n(?:\tmov sp, x29[^\n]*\n)?\tldp x29, x30", r.stdout):      # NEON の道の Float の答え: d0(x0 は `!_` の旗)
        import struct
        if x == 1: return "!_"
        return S.float_text(struct.unpack("<d", struct.pack("<Q", int(mf0.group(1))))[0])
    if mk and mk.group(1) == "M":                              # 文字と数の混ざる並び: 語(w0)と印のバイト(t0。1 = 文字)を処理系の綴り `[\a, 1, 2]` に
        mt = re.search(r" t0=([0-9a-f]+)", e.stdout)
        n_ = int(mx1.group(1)) if mx1 else 0
        if n_ == 0: return "!_"
        if not (mw and mt): return "MIX?"
        ws_ = [int(v) for v in mw.group(1).split(',')]; ts_ = bytes.fromhex(mt.group(1))
        def fl_(w_):
            import struct
            w_ &= (1 << 64) - 1
            return "-0.0" if w_ == 0x7FF0000000000002 else S.float_text(struct.unpack("<d", struct.pack("<Q", w_))[0])
        els_ = [fl_(w_) if t_ == 2 else "\\" + chr(w_) if t_ else str(w_) for w_, t_ in zip(ws_, ts_)]
        return els_[0] if len(els_) == 1 else "[" + ", ".join(els_) + "]"
    if mk and mk.group(1) == "G":                              # Float のリスト(要素は binary64 のビット列の語)
        import struct
        n_ = int(mx1.group(1)) if mx1 else 0
        if n_ == 0: return "!_"
        if not mw: return "FLIST?"
        ws_ = [int(v) & ((1 << 64) - 1) for v in mw.group(1).split(',')]
        els_ = ["-0.0" if w_ == 0x7FF0000000000002 else "!_" if w_ == 1 << 63 else S.float_text(struct.unpack("<d", struct.pack("<Q", w_))[0]) for w_ in ws_]      # 素の -0.0 のビット列は `!_` の要素(-0.0 は別の印で持つ)
        return els_[0] if len(els_) == 1 else "[" + ", ".join(els_) + "]"
    if mk and mk.group(1) == "V" and mw:                       # Vector(4 レーンの binary64): 処理系の綴り `[a b c d]`
        import struct
        ws_ = [int(v) & ((1 << 64) - 1) for v in mw.group(1).split(',')]
        return "[" + ", ".join(S.float_text(struct.unpack("<d", struct.pack("<Q", w_))[0]) for w_ in ws_) + "]"
    if mk and mk.group(1) == "Q":                              # Int か Float かが実行で決まる答え: x1 が種類の印(1 = Float)
        if x == -(1 << 63): return "!_"
        if mx1 and int(mx1.group(1)) == 1:
            import struct
            if (x & ((1 << 64) - 1)) == 0x7FF0000000000002: return "-0.0"
            return S.float_text(struct.unpack("<d", struct.pack("<Q", x & ((1 << 64) - 1)))[0])
        return str(x)
    if mk and mk.group(1) == "D":                              # Float(binary64 のビット列。`!_` は niche、-0.0 は NEGZ)
        import struct
        if x == -(1 << 63): return "!_"
        if (x & ((1 << 64) - 1)) == 0x7FF0000000000002: return "-0.0"
        return S.float_text(struct.unpack("<d", struct.pack("<Q", x & ((1 << 64) - 1)))[0])
    if mk and mk.group(1) == "C" and x == 0: return "!_"      # 文字の答えの 0 は `!_`(文字の `!_` は 0 で持つ約束。文字コード 0 は出さない)
    if mk and mk.group(1) == "T": return "!_" if mx1 and int(mx1.group(1)) == 0 else "SNEST %d" % int(mx1.group(1) if mx1 else 0)      # 文字列の入れ子: 要素は deepchk が1つずつ引いて比べる
    if mk and mk.group(1) in ("L", "S", "N") and mx1 and int(mx1.group(1)) == 0 and int(m.group(3)) != 1: return "!_"      # 器の答えの長さ 0 は `__`(処理系の `!_`)
    if x == -(1 << 63) and int(m.group(3)) == 0x55: return str(1 << 63)
    if x == -(1 << 63) and int(m.group(3)) == 0x56: return str(-(1 << 63))     # 根の答えの Int の最小値(値。V5 の段階 2)     # 根の答えが `!_` になりえない UInt の 2^63(コンパイラが x2 に印を置く)
    return "!_" if x == -(1 << 63) else str(x)
def minflag(src, iv, sa):
    """V5(alpha1)の段階 1 で分かっている違い: 機械語は Int の最小値を `!_` の印と同じビット列で持つので、計算が最小値に着くと止まり(罠 7)、
    最小値の字面は断る。処理系の答えが最小値か、源に 2^62 ほどの大きな字面がある(途中で最小値を通る見込み)時だけ食い違いから外す"""
    MN = str(-(1 << 63))
    if sa == "MINTRAP" and iv == MN: return "  (最小値: 出す側は止まる)"
    if sa == "MINTRAP" and re.search(r"\d{18}", src) and not iv.startswith("ERR"): return "  (最小値を通る: 出す側は止まる)"
    if sa.startswith("ASMERR") and ("Int の最小値" in sa or "9223372036854775808" in sa) and MN in iv: return "  (最小値の字面: 出す側はまだ断る)"
    return None
TEXT = r"(?:`[^`\r\n]*`|\\[`\r\n])(?: (?:`[^`\r\n]*`|\\[`\r\n]))*"      # 文字列の外部表現(区切りと改行は `\` の文字にして並べる。docs/external_form.md)
def untext(t):
    """文字列の外部表現を中身へ。文字列でなければ None"""
    if not re.fullmatch(TEXT, t) or len(t) == 2 and t[0] == "\\": return None
    return "".join(x[1:-1] if x[0] == "`" else x[1] for x in re.findall(r"`[^`\r\n]*`|\\[`\r\n]", t))
def plain_uint(t):
    """`0r…`(UInt の外部表現)を 10 進に直した綴り(文字列の中は変えない)。出す側の答えは語なので、数で比べる。型は見ない"""
    return re.sub(TEXT + r"|\\.|\b0r([0-9A-F]+)", lambda m: str(int(m.group(1), 16)) if m.group(1) else m.group(0), t)
def relist(t, sep, to):
    """リストの外部表現の区切りを sep から to に替えた綴り(構造体の欄の `, `・文字列・文字・番地の中は変えない)。インタープリタの表示は空白、ここの比べは `, ` で持つ"""
    out = []; st = []; i = 0
    while i < len(t):
        m = re.match(r"`[^`]*`|\\.|\$?<fn[^>]*>|\$\[[^]]*\]|\[\S+ ~[-+*/^] [^]]*\]", t[i:], re.S)
        if m: out.append(m.group(0)); i += m.end(); continue
        if t[i] == "[": st.append("" if re.match(r"\[\w+: ", t[i:]) else "l")
        elif t[i] == "(": st.append("")
        elif t[i] in "])" and st: st.pop()
        elif st and st[-1] == "l" and t.startswith(sep, i): out.append(to); i += len(sep); continue
        if t[i] not in "()" or to == " ": out.append(t[i])
        i += 1
    return "".join(out)
def inner(t): return t if t.startswith("ERR") else relist(plain_uint(t), " ", ", ")
mode = sys.argv[2] if len(sys.argv) > 2 else "all"
def main_():                                                  # CLI と同じ大きいスタックで(入れ子の深さの上限を CLI と揃える。V10)
    for line in open(sys.argv[1], encoding='utf-8'):
        line = line.rstrip('\n')
        if not line or '§' not in line: continue
        k, src = line.split('§', 1)
        src = src.replace('⏎', '\n').replace('⇥', '\t') + '\n'
        si = interp(src, True); di = interp(src, False)
        def listchk(src, iv, strict):
            """答えがリストの時: 最後の行を `(行) ' k` にして、要素ごとに比べる(長さは、1つ先が `!_` かで見る)"""
            iv2 = re.sub(r"\$(<fn/\d+>|[A-Za-z_][\w$]*)", "'F'", iv)      # 関数の番地(`$inc`)は、出す側では印の数(利用者の決め 2026-11-29): 正の数なら通す
            iv2 = re.sub(r"(?<![\w`])!_(?![\w`])", "None", iv2)                 # 要素の `!_`: 器には残らない(写像の答えの `!_` も、2026-12-31 から消える)。もし残れば、出す側では niche の要素で、`(行) ' k` が `!_`
            try: vals = eval(iv2)
            except Exception: return None
            if not isinstance(vals, list) or not all(isinstance(v, int) or v == 'F' or v is None for v in vals): return None
            if all(isinstance(v, int) for v in vals) and W0.get((src, strict)) == vals: return iv      # 答えの番地の x1 語がリストそのもの(印字と同じ所を見る)
            r_ = RR.get((src, strict))
            if r_ is not None and all(isinstance(v, int) for v in vals) and r_[1] != 0:      # 規則の答え: start・step・end から要素を作って比べる(等比 {a, 0, k} は数えない)
                st_, sp_, en_ = r_
                n_ = (en_ - st_) // sp_ + 1 if (en_ - st_) * sp_ >= 0 else 0
                if 0 <= n_ <= 10 ** 7 and n_ == len(vals) and all(v == st_ + sp_ * i_ for i_, v in enumerate(vals)): return iv
            M_ = (1 << 64) - 1
            if all(isinstance(v, int) for v in vals) and any(v >= (1 << 63) for v in vals) and W0.get((src, strict)) is not None \
                    and len(W0[(src, strict)]) == len(vals) and all((w_ & M_) == (v & M_) for w_, v in zip(W0[(src, strict)], vals)): return iv      # UInt の要素(2^63 以上)は語のビット列で比べる
            ls = src.rstrip('\n').split('\n'); last = ls[-1]
            for k in range(len(vals) + 1):
                s2 = wl(ls, "{} ' %d" % k) + '\n'
                a = asm(s2, strict); want = ("!_" if vals[k] is None else str(vals[k])) if k < len(vals) else "!_"
                if k < len(vals) and vals[k] == 'F' and a.isdigit() and int(a) > 0: continue
                if a != want: return "LIST[%d]=%s want %s" % (k, a, want)
            return iv
        def strchk(src, iv, strict):
            """答えが文字・文字列の時: 文字は文字コード、文字列は `(行) ' k` で 1 文字ずつ文字コードを比べる(出す側は文字・文字列を番地と数で持つ)"""
            ls = src.rstrip('\n').split('\n'); last = ls[-1]
            if len(iv) == 2 and iv[0] == '\\': return iv
            body = untext(iv)
            if body is None: return None
            if body.isascii() and S0.get((src, strict)) == body.encode('ascii'): return iv      # 答えのバイトがそのまま綴り(`\` を含む綴りも、処理系はそのまま刷る)
            if '\\' in body: return None
            if '`' in body: return None                      # 1 文字ずつの読み直しは、綴りの中の ` を区切りと取り違えるのでしない(答えのバイトで比べた物だけ)      # 答えの番地の x1 バイトが文字列そのもの(出す側の文字列はバイトの並び)
            for k in range(len(body)):
                s2 = wl(ls, "{} ' %d" % k) + '\n'
                a = asm(s2, strict)
                if a != str(ord(body[k])): return "STR[%d]=%s want %d" % (k, a, ord(body[k]))
            return iv
        def fnok(iv, sa): return re.fullmatch(r"\$(<fn/\d+>|[A-Za-z_][\w$]*)", iv) is not None and sa.isdigit() and int(sa) > 0
        def charok(iv, sa): return len(iv) == 2 and iv[0] == '\\' and sa == str(ord(iv[1]))
        def unitok(src, iv, sa, strict):
            """答えが `!_` で、出す側が 0(器の `__` は長さ 0 の器、x0 = 0): `(行) ' 0` も `!_` なら同じ答え(Int の 0 なら 0 になる)。
            出す側が 0 でない数なら、空の器(要素が全部消えた器。x0 は置き場の番地)かを `(行) ' 0` が `!_` で `||(行)||` が 0 かで見る(Int なら長さは絶対値)"""
            if iv != "!_" or not sa.lstrip("-").isdigit(): return False
            ls = src.rstrip('\n').split('\n')
            if asm(wl(ls, "{} ' 0") + '\n', strict) != "!_": return False
            return sa == "0" or asm(wl(ls, "||{}||") + '\n', strict) == "0"
        def flist1ok(src, iv, sa, strict):
            """答えが要素 1 個の Float のリスト(`[1.5]`): dt は根の種類 G の長さ 1 を括らずに表示するので、括って同じなら同じ答え"""
            return TK.get((src, strict)) == "G" and iv == "[%s]" % sa
        def oneok(src, iv, sa, strict):
            """答えが Int で、出す側が器(長さ 1 になりうる器の番地。根の印字では旗 x2 で Int として出す): `||(行)||` が 1 で `(行) ' 0` が同じ数なら同じ答え(R24 の [x] ≅ x)"""
            if not iv.lstrip("-").isdigit() or not sa.lstrip("-").isdigit() or iv == sa: return False
            ls = src.rstrip('\n').split('\n')
            return asm(wl(ls, "||{}||") + '\n', strict) == "1" and asm(wl(ls, "{} ' 0") + '\n', strict) == iv
        def addrok(iv, sa): return iv.startswith("0x") and sa.lstrip("-").isdigit() and int(iv, 16) == int(sa)
        def parse_show(t):
            """インタープリタの表示(`[x: 3, y: [a: 7]]`・`[[1, 2], 3]`・数・`!_`)を読む。読めなければ None"""
            t = t.strip(); i = [0]
            def val():
                while i[0] < len(t) and t[i[0]] == ' ': i[0] += 1
                if t.startswith('!_', i[0]): i[0] += 2; return ('u',)
                ms_ = re.match(TEXT, t[i[0]:]) if t[i[0]:i[0] + 2] != '\\`' or t[i[0] + 2:i[0] + 3] == ' ' else None      # `\` を含む文字列も(葉は strchk がバイトで比べる)
                if ms_: i[0] += len(ms_.group(0)); return ('s', ms_.group(0))
                if t[i[0]:i[0] + 1] == '\\' and i[0] + 1 < len(t) and t[i[0] + 1] not in ' ,]':      # 文字の葉 `\a`
                    i[0] += 2; return ('c', t[i[0] - 1])
                m = re.match(r'-?(?:\d+\.\d*(?:e[-+]?\d+)?|inf|nan)', t[i[0]:])      # Float の葉(`[[1.0], [2.5, 3.5]]`)
                if m: i[0] += len(m.group(0)); return ('f', m.group(0))
                m = re.match(r'-?\d+', t[i[0]:])
                if m: i[0] += len(m.group(0)); return int(m.group(0))
                if t[i[0]:i[0] + 1] != '[': raise ValueError
                i[0] += 1; items = []; keys = []
                if t[i[0]:i[0] + 1] == ']': i[0] += 1; return []
                while True:
                    while t[i[0]] == ' ': i[0] += 1
                    m = re.match(r'([A-Za-z_]\w*): ', t[i[0]:])
                    if m: keys.append(m.group(1)); i[0] += len(m.group(0))
                    items.append(val())
                    if t[i[0]] == ',': i[0] += 1; continue
                    if t[i[0]] == ']': i[0] += 1; break
                    raise ValueError
                if keys:
                    if len(keys) != len(items): raise ValueError
                    return dict(zip(keys, items))
                return items
            try:
                v = val()
                return v if i[0] == len(t) else None
            except (ValueError, IndexError): return None
        DEEPERR = [None]
        def deepchk(src, iv, sa, strict):
            """構造体と入れ子のリスト: 出す側は置き場の番地を返すので、欄(`' 名前`)・要素(`' k`)を1つずつ引いて比べる(2026-12-01)。
            数の葉だけ比べ、長さは1つ先が `!_` かで見る(構造体は欄の名前で引くので長さを見ない)"""
            if not (iv.startswith('[') and ('[' in iv[1:] or ':' in iv or '`' in iv)): return False
            if sa.startswith(("ASMERR", "EMU", "END")): return False
            v = parse_show(iv)
            if v is None:
                if ':' in iv: DEEPERR[0] = "ASMERR 構造体の表示(文字の欄など)を dt が読めない"      # 欄を引いて比べられない: 答えは確かめられない(断りとして扱う)
                return False
            ls = src.rstrip('\n').split('\n'); last = ls[-1]; n_ = [0]; err_ = []
            def ok_(r, want):                                   # 欄・要素を引く式を出す側が断った: 比べられない(印を残して先を見る)
                if isinstance(r, str) and r.startswith("ASMERR"): err_.append(r); return True
                return r == want
            if ls and ls[-1].strip() == ']':                    # 最後の式が複数行にまたがる(`f [⏎⇥bar : 20⏎]`): 字下げの無い最後の始まりの行から括る
                st_ = next((j for j in range(len(ls) - 1, -1, -1) if ls[j] and not ls[j][0].isspace() and ls[j].strip() != ']'), None)
                if st_ is not None: last = '\n'.join(ls[st_:]); ls = ls[:st_] + [last]
            def walk(v, path):
                if n_[0] > 40: return False
                if isinstance(v, tuple) and v[:1] == ('s',):           # 文字列の葉: 1 文字ずつ比べる(strchk)
                    n_[0] += 1
                    s1 = wl(ls, "{}" + path) + '\n'
                    a1_ = asm(s1, strict)                       # 答えのバイト(S0)を先に読む
                    if a1_.startswith("ASMERR"): return ok_(a1_, v[1])
                    r1_ = strchk(s1, v[1], strict)
                    if r1_ is None: err_.append("ASMERR 文字列の欄を 1 文字ずつ比べられない"); return True
                    return ok_(r1_, v[1])
                if isinstance(v, tuple) and v[:1] == ('c',):             # 文字の葉: 出す側は文字コード
                    n_[0] += 1
                    return ok_(asm(wl(ls, "{}" + path) + '\n', strict), str(ord(v[1])))
                if isinstance(v, int) or v == ('u',) or (isinstance(v, tuple) and v[:1] == ('f',)):
                    n_[0] += 1
                    want = "!_" if v == ('u',) else (v[1] if isinstance(v, tuple) else str(v))      # Float の葉は処理系の綴りのまま比べる
                    return ok_(asm(wl(ls, "{}" + path) + '\n', strict), want)
                if isinstance(v, dict): return all(walk(x, path + " ' " + k) for k, x in v.items())
                if path and isinstance(v, list) and len(v) > 8 and all(type(x) is int for x in v):      # 長い Int の行は、行を丸ごと引いて刷った綴りで比べる(葉ごとに引くと 40 を超える)
                    n_[0] += 1
                    s3 = wl(ls, "{}" + path) + '\n'
                    asm(s3, strict)
                    return TK.get((s3, strict)) == "L" and W0.get((s3, strict)) == list(v)
                if not all(walk(x, path + " ' %d" % k) for k, x in enumerate(v)): return False
                n_[0] += 1
                s2 = wl(ls, "{}" + path + " ' %d" % len(v)) + '\n'
                a2 = asm(s2, strict)
                return a2 == "!_" or ok_(a2, "!_") or unitok(s2, "!_", a2, strict)          # 範囲の外の器の要素は、出す側では長さ 0 の器(器の `!_`)
            r_ = walk(v, "")
            if r_ and err_: DEEPERR[0] = err_[0]; return False      # 違う値は無いが、断った引き方がある: 答えは断り(番地の数を出さない)
            return r_
        def collok(src, iv, sa, strict):
            """答えが Int で、出す側が器の番地を返した: 書いた並びで `!_` が消えて1つ残った答え(仕様では値、operator_table 10.0)を、
            出す側は長さ1の器で持つ。値として使う所(算術)で同じ値になるかを `(行) + 0` で見る(本当の器なら `!_` になるので見逃さない)"""
            if not re.fullmatch(r"-?\d+", iv) or sa.startswith(("ASMERR", "EMU", "END")) or sa == iv: return False
            ls = src.rstrip('\n').split('\n')
            return asm('\n'.join(ls[:-1] + ['(%s) + 0' % ls[-1]]) + '\n', strict) == iv
        def str1ok(iv, sa): return len(iv) == 3 and iv[0] == iv[2] == '`' and sa == str(ord(iv[1]))      # 1 文字の文字列は、その文字(R24: `[x] ≅ x`)
        def deflast(src, iv, sa):
            """ファイルの最後の行が関数の定義(`double : x ? …`)で、インタープリタの答えがその関数: 最後の行の値は出さない(V9)ので比べない。
            コンパイラは前の式の値を x0 に残す(2026-12-01)"""
            last = src.rstrip('\n').split('\n')[-1]
            return iv.startswith("<fn") and re.match(r"[A-Za-z_][\w$]* :", last) is not None and not sa.startswith(("ASMERR", "EMU", "END"))
        def uintok(iv, sa): return iv.isdigit() and sa.lstrip("-").isdigit() and (1 << 63) <= int(iv) < (1 << 64) and int(iv) - (1 << 64) == int(sa)    # UInt の 2^63 以上は、x0 の 64 ビットを符号つきで読むと負
        if mode == "default":
            sa = asm(src, False); dp = inner(di)
            if dp.startswith("[") and not sa.startswith(("ASMERR", "EMU", "END")): sa = listchk(src, dp, False) or sa
            DEEPERR[0] = None
            if uintok(dp, sa) or deflast(src, dp, sa) or str1ok(dp, sa) or flist1ok(src, dp, sa, False) or deepchk(src, dp, sa, False) or collok(src, dp, sa, False): sa = dp
            if DEEPERR[0] and sa != dp: sa = "ASMERR 確かめられない: " + DEEPERR[0][7:]
            if not sa.startswith(("ASMERR", "EMU", "END")) and (charok(dp, sa) or fnok(dp, sa) or addrok(dp, sa) or unitok(src, dp, sa, False) or oneok(src, dp, sa, False) or (dp[:1] in ("`", "\\") and strchk(src, dp, False) == dp)): sa = dp
            sa = di if sa == dp else sa if sa.startswith(("ASMERR", "EMU", "END")) else relist(sa, ", ", " ")
            flag = "" if sa == di or (di.startswith("<fn") and sa.startswith("ASMERR")) else "  (両方断る)" if di.startswith("ERR") and sa.startswith("ASMERR") \
                else "  (処理系は解釈できない形。出す側は打ち切りで !_)" if di.startswith("ERR interpret-not-yet") and sa == "!_" \
                else minflag(src, di, sa) or "  <<<"      # 両方断る形は食い違いでない(断りの文だけが違う)
        else:
            sa = asm(src, True) if mode != "noasm" else "-"; sp = inner(si)
            if sp.startswith("[") and not sa.startswith(("ASMERR", "EMU", "END", "-")): sa = listchk(src, sp, True) or sa
            DEEPERR[0] = None
            if uintok(sp, sa) or deflast(src, sp, sa) or str1ok(sp, sa) or flist1ok(src, sp, sa, True) or deepchk(src, sp, sa, True) or collok(src, sp, sa, True): sa = sp
            if DEEPERR[0] and sa != sp: sa = "ASMERR 確かめられない: " + DEEPERR[0][7:]
            if not sa.startswith(("ASMERR", "EMU", "END", "-")) and (charok(sp, sa) or fnok(sp, sa) or addrok(sp, sa) or unitok(src, sp, sa, True) or oneok(src, sp, sa, True) or (sp[:1] in ("`", "\\") and strchk(src, sp, True) == sp)): sa = sp
            sa = si if sa == sp else sa if sa.startswith(("ASMERR", "EMU", "END")) else relist(sa, ", ", " ")
            flag = "" if sa == si else "  (両方断る)" if si.startswith("ERR") and sa.startswith("ASMERR") \
                else "  (処理系は解釈できない形。出す側は打ち切りで !_)" if si.startswith("ERR interpret-not-yet") and sa == "!_" \
                else minflag(src, si, sa) or "  <<<"
        if os.environ.get("DT_JSON"):                           # 根の cross/(両方の処理系の照合)が読む形
            import json; print(json.dumps([k, si, di, sa, flag.strip()], ensure_ascii=False), flush=True); continue
        print(f"{k}: strict={si:12} default={di:12} sasm={sa:14}{flag}")
S.run_with_big_stack(main_)
