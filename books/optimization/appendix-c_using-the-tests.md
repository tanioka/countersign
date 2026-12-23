# 付録C テストの使い方

> 2026-12-20 に、リポジトリの根で走らせて確かめた物です。

## 直した時に走らせる物

| 直した所 | 走らせる物 |
| --- | --- |
| 何でも | `bash ci_dt.sh cases2`(組の名前は `tests/cases*.txt`)。前の結果と違えば、差を出す |
| 枝の並びを扱う所、範囲の推論 | `python3 test_range_check.py` |
| インタープリタの速い道 | `python3 test_fast_paths.py`、`python3 test_strict_fast.py` |
| 書き込みのある式・呼びを扱う所 | `python3 test_memory.py`(`個数 種` で増やせる) |
| 命令列の最適化 | `python3 test_opt.py`、`python3 test_peep.py`、`python3 test_share.py` |
| 割り算と余り | `python3 test_div_pow2.py`、`python3 test_div_magic.py`(lean があれば証明も検査する) |
| 写像 `[f,]`・撒く実引数 | `python3 test_map_fn.py` |
| 関数の番地を渡す写像・畳み込み、残りを受ける口 | `python3 test_higher_order.py` |
| 番地の幅 | `python3 test_widths.py` |
| 証明器 | `python3 test_prove.py` |
| 並列・投機 | `python3 test_asm_par.py`(10 分ほど)、`python3 test_asm_spec.py`(4 分ほど) |
| 名前の範囲 | `python3 test_name_clash.py`(`--all` で、std.sn の名前を全部) |
| 取り込みと同名 | `python3 test_dup_import.py` |
| 知らせの文 | `python3 test_beginner.py`、`python3 test_error_hints.py` |
| 本の例をコンパイルした答え | `python3 test_books_compile.py`、`python3 test_book_forms.py` |
| 本 | `python3 books/check_books.py` |

全部を手元で走らせると 1 時間以上かかる。GitHub では、枝を送ると全部が走る(40 分ほど)。

## 比べる道具

| 道具 | 使い方 |
| --- | --- |
| `fuzz_sir.py 件数 種 --asm` | 整数の関数を乱数で作り、インタープリタ・SIR・機械語を比べる |
| `spec_track.py` | 仕様の文書の例と比べる。隣に仕様のリポジトリが要る |
| `tools/asm_count.py ファイル base noopt …` | 命令の数を、最適化の段ごとに比べる |
| `sign_plan.py ファイル` | 並列にできる所を、言葉で出す |

## 誤りを疑う時のスイッチ

答えがおかしい時は、段を 1 つずつ切って、どこで変わるかを見る。

| スイッチ | 切る物 |
| --- | --- |
| `SIGN_NO_PURE=1`・`SIGN_NO_FAST=1`・`SIGN_NO_TCO=1`(環境変数) | インタープリタの速い道・整数の輪・末尾の輪 |
| `--no-opt`・`--no-peephole` | 命令列の最適化の全部・窓の置き換えだけ |
| `--no-range` | 溢れの検査を省く段 |
| `--no-share`・`--no-hoist`・`--no-fuse`・`--no-scalar` | 使い回し・置き場・器の融合・レコードをばらす段 |

切って答えが変われば、その段か、その段に渡した物に誤りがある。**切って直ったら終わりではない。** 小さい例にして `tests/` に足し、それから直す。

## 実機

`python3 tools/pi-kit/build.py` でキットを作り、Pi で `sh run.sh`(第26章)。
