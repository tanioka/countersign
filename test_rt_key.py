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
print(f"{fails} 件 NG" if fails else "全部 ok"); sys.exit(1 if fails else 0)
