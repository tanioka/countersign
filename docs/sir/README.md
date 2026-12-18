# SIR の道(`--via-sir`)

SIR(`sign_sir.py`)は countersign で作られた、`--strict` の読みを木の形に書き出した中間表現です。signet-ring では、コンパイラの**別の道**として入れました(2026-12-01)。既定のコンパイルは SIR を通しません。

```bash
python3 sign_interp.py --asm --strict --via-sir file.sn > out.s
```

- `--via-sir` を付けた時だけ、木を SIR へ下げ(`sign_sir.lower`)、木へ戻してから(`sign_sir.raise_ast`)、ふつうの道と同じ下げ(`pre_lower` ほか)と生成器で出します。
- SIR に下げられない形と、SIR の木を生成器が断った形は、ふつうの道で出します。どちらの道で出したかを、標準エラーに 1 行出します。
- `--strict` の値の読みで出す源だけが対象です(既定のモードでも、`--strict` の読む段が通る源は対象)。

このフォルダの `SIR_SUBSET.md`・`SIR_VALUES.md`・`SIR_SCOPE.md`・`STAGE2_STRICT_IR.md` は、countersign の文書をそのまま写しました。countersign の作り(`strict_rewrite`・`StrictRefusal`・`test_asm.py`・既定で SIR を通す)を前提に書いてある所は、signet-ring には当てはまりません。

## signet-ring で変えた所

signet-ring の読みと SIR の読みが分かれる形は、SIR に下げずに(`Unsup`)ふつうの道へ回します。

| 形 | わけ |
| --- | --- |
| Int でない数の字面(`0x…` の Address、`0r…`・`0b…` の UInt) | SIR は Int だけを持つ。signet-ring は字面の種類を木に持つ |
| 口の数より少ない実引数の呼び(部分適用) | signet-ring は残りの口を開けた関数を値として運ぶ |
| 値の口に器(リスト・文字列・並び・欄ブロック)を渡しうる呼び | signet-ring は器を口へ撒く(list_model §2.2 の平らに繋ぐ読み)。SIR は器を 1 つの値として口に入れる。見分けは控えめで、分からなければ器と見る |
| 関数の呼びを含む並び(余りの実引数) | countersign では生成器の `strict_call_check` が実行時の場合分けをしていたが、signet-ring の生成器はそれを持たない |
| `lower` は木の写しを下げる | 下げが木を書き換えることがあり、ふつうの道へ戻る時に元の木が要る |

## 確かめ

- `test_sir.py`: SIR の評価と signet-ring のインタープリタ(`--strict`)を乱数(`fuzz_sir.py` の全部のモード)と見本で比べる。上の形を下げないこと、`--via-sir` の道の機械語(`a64emu.py`)がインタープリタと同じ答えになること(乱数)、旗の動きも見る。
- `dt.py` は `DT_VIA_SIR=1` で、コンパイラを `--via-sir` で走らせる。2026-12-01 の時点で、全件(`--strict` と既定の `--check-int`)が `tests/baseline` と一致する(SIR 経由で出したのは 264 回、残りはふつうの道)。
- `fuzz_sir.py --asm` は signet-ring のコンパイラと `a64emu.py`(bare)で観測する。bare では x0 だけを見るので、整数と `!_` の答えだけを比べる(文字列・文字の `!_` は長さ 0 の器で x0 = 0 になり、整数の 0 と見分けられない)。`--sir-only` で、ふつうの道の比べを省く。

## Lean

`formal/lean/SirZ.lean`(整数の核)と `formal/lean/SirZCall.lean`(呼び)は、SIR の評価器(`sign_sir.evaluate`)の意味を Lean で書いた物で、`test_sirz_lean.py`・`test_sirzc_lean.py` が乱数で `evaluate` と突き合わせます(`lean` が PATH か `SIRZ_LEAN` に無ければ飛ばす)。signet-ring で変えたのは下げ(`lower`)と戻し(`raise_ast`)だけで、`evaluate` は countersign と同じです。この環境には Lean が無く、signet-ring で Lean の検査はまだ走らせていません。

countersign の `SirZAsm.lean`・`SirZBridge.lean`・`SirZHeap.lean` は入れていません。これらは countersign の生成器が出す命令列についての証明で、signet-ring の生成器は違う命令列を出します(`sirzasm_gen.py --check` で、Int の溢れの道の `ccmp xzr, x9, #1, vc` などが合わない)。
