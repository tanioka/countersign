# 照合用: 今のインタープリタを既定のモードで走らせ、V9 より前の CLI と同じく最後の行の値を出す
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
sys.setrecursionlimit(100000)
import sign_interp as S
src = open(sys.argv[1], encoding="utf-8").read()
out = []
def main():
    try:
        S.IMPORT_STACK.append(os.path.abspath(sys.argv[1]))
        res, _ = S.run_default(src, sys.argv[1])
        if res: out.append(S.show(res[-1]))
    except Exception as e:
        out.append(f"エラー: {e}")
S.run_with_big_stack(main)
for x in out: print(x)
for kind, msg in S.WARNINGS:
    if S.DVS[0] and kind not in S.DEFAULT_NOTE_KINDS: continue
    print(f"{'知らせ' if kind in S.INFO_KINDS else '警告'}: {kind}: {msg}", file=sys.stderr)
