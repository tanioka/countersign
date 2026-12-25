#!/usr/bin/env python3
"""同じファイルのいちばん外(と、同じクラスの中)で、関数・クラスを 2 回定義していないか。
後の定義が前の物を黙って隠し、前の物を使っていた所が別の関数を呼ぶ。`place_of` が 2 つになって、種類を跨ぐ書き込みの確かめ(R62)が
働かなくなっていたことがある。if・try の枝に分けた定義は数えない。使い方: python3 test_dup_def.py"""
import ast, collections, glob, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); bad = n = 0
for f in sorted(glob.glob(os.path.join(HERE, "*.py"))):
    tree = ast.parse(open(f, encoding="utf-8").read(), f); n += 1
    for where, body in [("", tree.body)] + [(c.name + ".", c.body) for c in ast.walk(tree) if isinstance(c, ast.ClassDef)]:
        at = collections.defaultdict(list)
        for d in body:
            if isinstance(d, (ast.FunctionDef, ast.ClassDef)) and not (where and d.decorator_list): at[d.name].append(d.lineno)      # @property の setter などは同じ名前で書く
        for k, ls in at.items():
            if len(ls) > 1: bad += 1; print("NG  %s: %s%s が %s 行目で定義されています" % (os.path.basename(f), where, k, "・".join(map(str, ls))))
print("ok  %d 本のファイル" % n if not bad else "%d 件 NG" % bad); sys.exit(1 if bad else 0)
