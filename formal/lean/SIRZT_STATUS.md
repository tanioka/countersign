# SirZT: 今の処理系の SIR → AArch64 の意味保存(2026-12-21)

前の版の処理系(`old/`)についての証明 `old/formal/lean/SirZAsm.lean` を写し、今の処理系(根の `sign_asm.py`)の命令の形に合わせて改めた物。
論文(PPL 2027)の「今の版への移し」の節の元。

## 言えること(公理は propext・Classical.choice・Quot.sound のみ、sorry なし)

- `SirZT.lean`: 式(`compileS_ok`)・条件(`compileC_ok`)・行(`compileR_ok`。R128)・関数(`fcode_ok`)・呼び(`call_ok`・`call_fcode_ok`)・
  再帰のループ(`loop_ok`・`loopS_ok`)など、前の版の `SirZAsm.lean` の定理がすべて、今の処理系の命令の上で成り立つ。
- `SirZTOut.lean`: `lower_steps`。冷たい道(溢れの道)を関数の後ろに置いた実の配置でも、模型と同じ状態に着く(溢れた印・x12・x13 まで)。
  冷たい道の置き場は問わない(今の処理系はテンプレートごとに出てきた順に詰める)。
- 実 asm との照合(`test_sirzt_lean.py`): 乱数の式・条件・行・呼び・呼びを含む式・呼びを含む関数・入れ子の呼び先で、Lean の翻訳の命令列と
  `sign_asm.py` の出力が同じ並び。冷たい道の中身と戻り先が `Lowered` の前提どおりかも見る。
  手元で種 1〜6(各 60〜150 本 × 7 種類)の食い違い 0。わざと壊すと落ちる(Lean の側・処理系の側の両方で確かめた)。
- テンプレートの生成(`sirzt_gen.py --check`): 24 個の命令列が今の処理系の出力と同じ。

## 前の版の模型から改めた所

| 所 | 前の版 | 今の版 |
| --- | --- | --- |
| 溢れ(`+ - *`) | `movz x13; adds; csel x0, x13, x9, vs` | `adds; ccmp xzr, x9, #1, vc; b.vs 冷; mov x0, x9`(掛け算は `ccmp …, eq`) |
| 溢れた印 | 無し | 冷たい道で `_sign_iovf` に 1(V11 の information) |
| 行(R128) | 条件が成り立てば値 | 値が `!_` になりうる行は `movz x13; cmp x0, x13; b.eq 次の行` |

テンプレート 24 個のうち、違うのは溢れの所の 12 個だけ(割り算・余りの 12 個は前の版と同じ)。
式・条件・呼び・呼びを含む関数は、溢れの形を除けば前の版の処理系の出力と一字一句同じだった(乱数 200 本で確かめた)。

## 言えないこと(正直に)

- **照合は最適化を切った命令列について**: `--no-peephole --no-opt --no-range`、深さの検査なし(`SIGN_DEPTH_CHECK=0`)、
  `SIGN_MAYBE_RANGE=0`(`!_` になりうるかの見積もりで、枝の条件・実引数の範囲を使わない)。
  - `SIGN_MAYBE_RANGE` は 2026-12-21 に確かめ用に足した切り替え(既定は使う)。模型の `mb` は式の形と `nov`(どの環境でも溢れない)だけで決まり、
    枝の文脈の範囲を持たない。見本 44 本のうち 20 本は、この切り替えで出力が変わる(よく効く最適化なので、次に模型へ入れる候補)。
- **模型に無い形**: 条件の `&`・`|` の辺に変数を含まない式を置くと、今の処理系は木の段で畳む。照合の試験では生成しない。
- **前の版の下流のファイル**(実機への橋 `SirZBridge`・呼びの鎖 `SirZCall*`・ループの実例 `SirZLoop*`・9 個以上の引数の `SirZArg*` ほか、
  約 99 ファイル)は、まだ今の版へ移していない。前の版の結果として述べる。
- 呼びを含む行(`compileR2`)は R128 に合わせていない(下流のファイルで使う)。
- 「Sign 言語仕様そのものの証明」ではない。SIR 部分言語の模型について。

## 走らせ方

```
cd formal/lean && mkdir -p /tmp/olean && export LEAN_PATH=/tmp/olean
lean -o /tmp/olean/SirZT.olean SirZT.lean && lean -o /tmp/olean/SirZTOut.olean SirZTOut.lean
cd ../.. && python3 sirzt_gen.py --check
SIRZ_LEAN=$(which lean) python3 test_sirzt_lean.py 80 1
```
`SirZT.lean` の組み立ては手元(2 コア)で約 1 分。CI は tests.yml の `lean` の job。
