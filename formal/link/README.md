# 設計者の Lean との橋

設計者の Lean(johnny-shaman/Sign の `formal/lean/SignMath/Scope/Core.lean`。1 つの関数の木と、大きい歩みの意味 `Eval`)と、こちらの Lean(`formal/lean`。SIR → AArch64 の命令列の意味保存)を 1 本の定理につなぐ。設計者の意味の答えと、翻訳した命令列の答えが同じ、と言う。

## 組み立て方

```
python3 formal/lean/build_tree.py /tmp/olean 2      # こちらの Lean(約 15 分。既にあれば要らない)
python3 formal/link/build_link.py                   # 橋(約 20 秒)
```

- `/tmp/olean` に無い物は `build_link.py` が組み立てるので、橋だけを見たい時は 2 行目だけでよい。`/tmp/olean` が古い時は、先に 1 行目を走らせる。
- Lean の版は `formal/lean/lean-toolchain`。Mathlib は要らない。CI(`tests.yml` の lean の job)が毎回走らせる。

## 設計者のファイル

このリポジトリには写さない。版(コミット)と SHA-256 を `sign_version.json` に決めておき、組み立ての時に取ってくる。中身が違えば止まる。

- 設計者の main で変わったかを見る: `python3 formal/link/build_link.py --latest`
- 版を上げる: `sign_version.json` の `commit` と SHA-256 を書き換え、組み立て直す。橋が通らなければ、設計者の意味が変わったということなので、橋(こちら)を合わせる。設計者のファイルは直さない。

## 中身

| ファイル | 定理 | 言うこと |
| --- | --- | --- |
| `SignLink.lean` | `compileR_designer`・`sem_ne_chain_iff` | 呼びの無い式・条件・枝の並び。`(c & v) \| 残り` の読みと答えが割れる条件 |
| `SignLinkCall.lean` | `compileS2_designer` | 引数 1・2 個の呼びと再帰(本体は 1 つの式) |
| `SignLinkRows.lean` | `fnR_eval`・`compileR2G_designer` | 本体が枝の並びで、枝の値に呼び(自分・互いへの再帰を含む)のある関数の表。呼びは `bl` |
| `SignLinkTail.lean` | `compileT_designer` | 同じ関数の表を、今のコンパイラと同じく、末尾の呼びを飛び(ループ・`b g`)にした翻訳 |

どれも sorry は無く、公理は propext・Classical.choice・Quot.sound だけ(`build_link.py` が確かめる)。翻訳がコンパイラの出力と同じ列かは、`test_sirzt_lean.py` が乱数の例で照らす。

## 言えないこと

- 設計者の `prim` は演算の中身を決めない。`+` や `<` の意味(64 ビット、溢れは `!_`、比べは左を返す)は、こちらの定義を入れた物で、設計者の定理から来た物ではない。
- 相手は `SirZT`(前の既定の形、値域 `[-M, M]`。最適化・深さの検査なし)。今の既定の形(最小値を対で運ぶ `SirZP`)は、行・関数に持ち上がっていない。
- 実引数の根の呼びに `!_` を渡す形(`add (inc (3 < 2)) 5`)は除く(前提 `RootV`)。設計者の模型が、そこに規則を置いていない。
- 条件は呼びを含まない形だけ。停止は「燃料 `k` 段の内で止まる」と仮定する。
- 並び・既定値・番地・括りの口・後置 `~`・手続き・入れ子の枝はまだ。
