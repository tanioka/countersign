"""仕様 coproduct_spec R144: 括りの欄の左に後置 `~` の名前を書いた `[k~ : v]` は、k が運ぶ文字列を鍵にする欄(実行時の鍵)。
鍵は文字列だけ。文字列でない物が来れば値は `!_` と warning(知らせの名 `field-key-not-string` は実装で決めた仮の名: OPEN_QUESTIONS)。
使い方: python3 test_rt_key.py"""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
env = dict(os.environ, SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
MK = "mk : [~k] v ? [k~ : v]\n"
CASES = [      # (源, 最後の値, stderr に warning が出るか)
    (MK + "mk `a` 5", "[a: 5]", False),                 # 欄 a が 5 の構造体
    (MK + "(mk `a` 5) ' a", "5", False),
    (MK + "mk 1 5", "__", True),                        # 文字列でない鍵は `!_` と warning
    ("k : `bc`\n[k~ : 7]", "[bc: 7]", False),           # 2 文字以上の鍵
    ("k : `bc`\np : [k~ : 7]\np ' bc", "7", False),
    ("k : 5\n[k~ : 7]", "__", True),
]
fails = 0
D = tempfile.mkdtemp()
for i, (src, want, warns) in enumerate(CASES):
    f = os.path.join(D, f"c{i}.sn"); open(f, "w", encoding="utf-8").write(src + "\n")
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), f], capture_output=True, text=True, env=env, timeout=60)
    got = (r.stdout.strip().split("\n") or [""])[-1]
    w = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", f], capture_output=True, text=True, env=env, timeout=60).stderr
    ok = got == want and (("field-key-not-string" in w) == warns) and "Traceback" not in r.stderr + w
    print(("ok  " if ok else "NG  ") + repr(src[-30:]), "" if ok else (got, w[-150:])); fails += not ok
# コンパイラは断る(枝の読みで出すと解釈器と答えが違うので、黙って出さない)。ほかの形は今までどおり出る
import contextlib, io
sys.path.insert(0, HERE)
import sign_asm
def asm(src, *fl):
    p = os.path.join(D, "m.sn"); open(p, "w", encoding="utf-8").write("`std.sn`@~\n\n" + src + "\n")
    o, e = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([p, "--no-lint", *fl])
    return rc, e.getvalue()
for fl in ([], ["--strict"], ["--strict", "--via-sir"]):
    rc, err = asm(MK + "println_int ((mk `a` 5) ' a)", *fl)
    ok = rc != 0 and "R144" in err; print(("ok  " if ok else "NG  ") + f"コンパイラは断る {fl}", "" if ok else (rc, err[-150:])); fails += not ok
    rc, err = asm("println_int (1 + 2)", *fl)
    ok = rc == 0; print(("ok  " if ok else "NG  ") + f"ほかの形は出る {fl}", "" if ok else (rc, err[-150:])); fails += not ok
print(f"{fails} 件 NG" if fails else "全部 ok"); sys.exit(1 if fails else 0)
