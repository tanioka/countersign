"""手書きの試験(tests/cases*.txt の 1 行 1 件)の最後の行の整数の字面を `(@番地)` に置き換え、前に `番地 # 値` を書く。
字面だけの式はコンパイラが前もって処理系で解く(pure_stack_fold・FOLD_ALL)ので、機械語の道そのものは確かめられない。
メモリを通した実行時の値にすると機械語の道を通る。使い方: python3 opaquify_cases.py 入力.txt 出力.txt [種]  → 出力を dt.py に掛ける。
UInt の字面(`…r`)の数字・最後の行に `#`・`@` がある件・字下げ・定義の行は触らない。"""
import sys, re, random
random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
out = open(sys.argv[2], "w")
TOK = re.compile(r"`[^`]*`|\\.|0x[0-9a-fA-F]+|[0-9]+\.[0-9]+|[A-Za-z_$][A-Za-z_0-9$]*|[0-9]+|.", re.S)
n_ = 0
for line in open(sys.argv[1]):
    if "§" not in line: continue
    key, src = line.rstrip("\n").split("§", 1)
    ls = src.split("⏎")
    while ls and ls[-1].strip() == "": ls.pop()
    if not ls: continue
    last = ls[-1]
    if last[:1] in ("\t", " ") or re.match(r"^[A-Za-z_][A-Za-z_0-9]*\s*:", last) or "#" in last or "@" in last: continue
    pre, toks, ch = [], TOK.findall(last), False
    for i, t in enumerate(toks):
        nxt = toks[i + 1] if i + 1 < len(toks) else ""
        if re.fullmatch(r"[0-9]+", t) and int(t) < 2**63 and not re.match(r"[rRuU]", nxt) and not (i and re.fullmatch(r"[0-9A-Za-z_]+", toks[i - 1])) and random.random() < .7:
            prev = toks[i - 1] if i else ""
            if prev in ("-",) and (i < 2 or toks[i - 2] in ("(", " ", "")): pass
            a = 0x10000 + 8 * len(pre); pre.append("0x%x # %s" % (a, t)); toks[i] = "(@0x%x)" % a; ch = True
    if not ch: continue
    n_ += 1
    out.write("%s§%s\n" % (key, "⏎".join(pre + ls[:-1] + ["".join(toks)])))
print(n_)
