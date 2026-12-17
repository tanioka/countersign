# 仕様の例の充足率(2026-12-05 00:41 JST)

仕様書(johnny-shaman/Sign 54acc07f の documents/ja-jp)に書かれた「式とその答え」の例を、インタープリタとコンパイラで走らせて、仕様の答えと比べた表。例は `tests/spec/examples.txt`、走らせ方は `python3 tools/spec_check.py`(試験と同じ dt.py の走らせ方)。

- 例は、文書の表(「例」「結果」の列)、`sign` の囲みの「` → 答え」「` 評価結果: 答え」の注、本文の「`式` は `答え`」から、値として比べられる物を手で選んだ。型の話・機械語の話・答えが文の説明だけの物は入れていない。
- 文書が手で書いた `!_`(説明の綴り、R138)は `(3 < 2)` に置き換えた(文書が「実行時に `!_` が来ても同じ」と述べている所だけ)。
- impl/ は実装の仕様(規範)、guide/ は手引き(説明。古い書き方が残ることがある)として分けて数える。
- 注の [遅れ] は、文書の答えより新しい設計者の答えがある物。仕様の答えは新しい方にした(率に入れる)。[食い違い]（文書どうしで答えが違う）と [要確認]（新しい答えがありそうだが言い切れない）は率から外し、下の表に挙げる。
- 仕様と比べるので、既定のモードは `--check-int`(Int を 64 ビットにし、溢れは `!_`)を付けて走らせる。付けない既定のモードの Int は桁無し(【実装】の決め)で、溢れの例は仕様と違って当然。
- 【実装】コンパイラの「断る」は、出せない形を名指しで断った物(違う値は出していない)。

## 充足率

| 範囲 | 例の数 | インタープリタ `--strict` | インタープリタ 既定 `--check-int` | コンパイラ `--strict --asm` |
| --- | --- | --- | --- | --- |
| impl/(規範) | 68 | 68/68(100%) | 68/68(100%) | 68/68(100%) |
| guide/(手引き) | 67 | 67/67(100%) | 67/67(100%) | 67/67(100%) |
| 合計 | 135 | 135/135(100%) | 135/135(100%) | 135/135(100%) |

率から外した例(食い違い・要確認): 7 個。

## 合わなかった例

| 番号 | 出どころ | プログラム | 仕様の答え | `--strict` | 既定 `--check-int` | コンパイラ | 注 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| r16 | guide/reference.md:632 | `length : [~xs] ? ⏎ ⇥!xs : 0 ⏎ ⇥1 + (length (xs ' 1~)) ⏎  ⏎ length 1 2 3` | `3` | !_ | !_ | ASMERR t.sn: 出せません: リスト・文字列・文字を値として使う形(返す・足す・比べる)はまだ出せません。出せ | [要確認] 底で `length !_` の実引数が消え、関数に `+` が当たる。U 2026-11-16「関数に演算子が当たってる段階で !_」なら全体が `!_` |
| f07 | guide/function_guide.md:354 | `pair : [a ~as] [b ~bs] ? a + b ⏎  ⏎ pair [1 2 3] [10 20]` | `11` | 3 | 3 | 3 | [要確認] list_cheat_sheet.md の注は「最後でない括りの口は前から要素を取る。器のまま渡すときは pair [xs , ys]」 |
| o10 | impl/syntax/operator_table.md:333 | `~1 2 3` | `[1, 2, 3]` | [[1, 2, 3]] | [[1, 2, 3]] | [[1, 2, 3]] | [食い違い] guide/list_cheat_sheet.md の前置 ~ は1段上げる |
| l02 | impl/type/list_model.md:264 | `[+] ([* 2,] 1 2 3 4 5)` | `[2, 4, 6, 8, 10]` | 30 | 30 | 30 | [食い違い] operator_table.md:115 は「器を渡すと畳む2項の点なしは並びを丸ごと受けて畳む」(答え 30) |
| t11 | impl/type/type_system.md:1823 | `~[1 2 3]` | `[1, 2, 3]` | [[1, 2, 3]] | [[1, 2, 3]] | [[1, 2, 3]] | 「器に当てれば恒等」[食い違い] guide/list_cheat_sheet.md:27 は1段上げる |
| t13 | impl/type/type_system.md:1823 | `~~5` | `[5]` | [[5]] | [[5]] | ASMERR t.sn: 出せません: まだ出せない形です(lift) | 「~~5 は ~5」[食い違い] 前置 ~ の読み(guide/list_cheat_sheet.md:27・alpha1 R79) |

## すべての例

| 番号 | 出どころ | プログラム | 仕様の答え | `--strict` | 既定 `--check-int` | コンパイラ |
| --- | --- | --- | --- | --- | --- | --- |
| c01 | guide/list_cheat_sheet.md:5 | `\|\|1 2 3\|\|` | `3` | 一致 | 一致 | 一致 |
| c02 | guide/list_cheat_sheet.md:6 | `0 [1 2 3]` | `[0, 1, 2, 3]` | 一致 | 一致 | 一致 |
| c03 | guide/list_cheat_sheet.md:7 | `[1 2 3] 4` | `[1, 2, 3, 4]` | 一致 | 一致 | 一致 |
| c04 | guide/list_cheat_sheet.md:8 | `ts : `cd` , `ef` ⏎ `ab` ts` | `[`ab`, `cd`, `ef`]` | 一致 | 一致 | 一致 |
| c05 | guide/list_cheat_sheet.md:9 | `m : 1 2 , 3 4 ⏎ m [5 6]` | `[[1, 2], [3, 4], [5, 6]]` | 一致 | 一致 | 一致 |
| c06 | guide/list_cheat_sheet.md:10 | `xs : 1 2 ⏎ ys : 3 4 ⏎ xs ys` | `[1, 2, 3, 4]` | 一致 | 一致 | 一致 |
| c07 | guide/list_cheat_sheet.md:11 | `[1 2 3] ' 0` | `1` | 一致 | 一致 | 一致 |
| c08 | guide/list_cheat_sheet.md:12 | `0 @ [1 2 3]` | `1` | 一致 | 一致 | 一致 |
| c09 | guide/list_cheat_sheet.md:13 | `[1 2 3] ' -1` | `3` | 一致 | 一致 | 一致 |
| c10 | guide/list_cheat_sheet.md:14 | `-1 @ [1 2 3]` | `3` | 一致 | 一致 | 一致 |
| c11 | guide/list_cheat_sheet.md:15 | `[1 2 3] ' 1~` | `[2, 3]` | 一致 | 一致 | 一致 |
| c12 | guide/list_cheat_sheet.md:16 | `[1 2 3] ' 2~` | `[3]` | 一致 | 一致 | 一致 |
| c13 | guide/list_cheat_sheet.md:17 | `1~ @ [1 2 3]` | `[2, 3]` | 一致 | 一致 | 一致 |
| c14 | guide/list_cheat_sheet.md:18 | `i : 1 ⏎ [1 2 3] ' @i~` | `[2, 3]` | 一致 | 一致 | 一致 |
| c15 | guide/list_cheat_sheet.md:19 | `i : 1 ⏎ @i~ @ [1 2 3]` | `[2, 3]` | 一致 | 一致 | 一致 |
| c16 | guide/list_cheat_sheet.md:20 | `[1 2 3] ' 1` | `2` | 一致 | 一致 | 一致 |
| c17 | guide/list_cheat_sheet.md:21 | `i : 1 ⏎ [1 2 3] ' @i` | `2` | 一致 | 一致 | 一致 |
| c18 | guide/list_cheat_sheet.md:22 | `1 @ [1 2 3]` | `2` | 一致 | 一致 | 一致 |
| c19 | guide/list_cheat_sheet.md:23 | `[1 2 3 4] ' [1 ~ 3]` | `[2, 3, 4]` | 一致 | 一致 | 一致 |
| c20 | guide/list_cheat_sheet.md:24 | `[1 ~ 3] @ [1 2 3 4]` | `[2, 3, 4]` | 一致 | 一致 | 一致 |
| c21 | guide/list_cheat_sheet.md:25 | `[0 1] * 3` | `[0, 1, 0, 1, 0, 1]` | 一致 | 一致 | 一致 |
| c22 | guide/list_cheat_sheet.md:26 | `[0 1] ^ 3` | `[[0, 1], [0, 1], [0, 1]]` | 一致 | 一致 | 一致 |
| c23 | guide/list_cheat_sheet.md:27 | `~[1 2]` | `[[1, 2]]` | 一致 | 一致 | 一致 |
| c24 | guide/list_cheat_sheet.md:28 | `[1 2 , 3 4]~` | `[1, 2, 3, 4]` | 一致 | 一致 | 一致 |
| c25 | guide/list_cheat_sheet.md:29 | `1 2 3 , 4 5 6` | `[[1, 2, 3], [4, 5, 6]]` | 一致 | 一致 | 一致 |
| c26 | guide/list_cheat_sheet.md:30 | `[1 2 3 4] / 2` | `[[1, 2], [3, 4]]` | 一致 | 一致 | 一致 |
| c27 | guide/list_cheat_sheet.md:31 | `[1 ~ 5]` | `[1, 2, 3, 4, 5]` | 一致 | 一致 | 一致 |
| c28 | guide/list_cheat_sheet.md:32 | `[* 2,] [1 2 3]` | `[2, 4, 6]` | 一致 | 一致 | 一致 |
| c29 | guide/list_cheat_sheet.md:33 | `[< 3,] [1 2 3]` | `[1, 2]` | 一致 | 一致 | 一致 |
| c30 | guide/list_cheat_sheet.md:34 | `[+] [1 2 3 4]` | `10` | 一致 | 一致 | 一致 |
| c31 | guide/list_cheat_sheet.md:41 | `m : 1 2 , 3 4 ⏎ m 5 6` | `[[1, 2], [3, 4], [5], [6]]` | 一致 | 一致 | 一致 |
| c32 | guide/list_cheat_sheet.md:42 | `[[1 2] [3 4]]` | `[1, 2, 3, 4]` | 一致 | 一致 | 一致 |
| c33 | guide/list_cheat_sheet.md:52 | `m : 1 2 , 3 4 ⏎ m~` | `[1, 2, 3, 4]` | 一致 | 一致 | 一致 |
| c34 | guide/list_cheat_sheet.md:61 | `add : x y ? x + y ⏎  ⏎ add [1 2]` | `3` | 一致 | 一致 | 一致 |
| c35 | guide/list_cheat_sheet.md:76 | `pairs : [a b ~rest] ? ⏎ ⇥rest : [a b] (pairs rest) ⏎ ⇥a : ~[a b] ⏎  ⏎ pairs [1 2 3 4 5 6]` | `[[1, 2], [3, 4], [5, 6]]` | 一致 | 一致 | 一致 |
| c36 | guide/list_cheat_sheet.md:79 | `[1 2 3 4 5 6] / 3` | `[[1, 2], [3, 4], [5, 6]]` | 一致 | 一致 | 一致 |
| c37 | guide/list_cheat_sheet.md:111 | `p : [ ⏎ ⇥a : 1 ⏎ ⇥b : 2 ⏎ ] ⏎ p ' a` | `1` | 一致 | 一致 | 一致 |
| g01 | guide/README.md:72 | `add : x y ? x + y ⏎  ⏎ add 3 5` | `8` | 一致 | 一致 | 一致 |
| g02 | guide/README.md:87 | `[* 2,] [1 2 3 4 5]~` | `[2, 4, 6, 8, 10]` | 一致 | 一致 | 一致 |
| g03 | guide/README.md:91 | `[> 0,] [1 -2 3 -4 5]~` | `[1, 3, 5]` | 一致 | 一致 | 一致 |
| g04 | guide/README.md:95 | `[+] [1 2 3 4 5]~` | `15` | 一致 | 一致 | 一致 |
| g05 | guide/README.md:104 | `sum : [x ~xs] ? ⏎ ⇥xs & x + (sum xs) \| x ⏎  ⏎ sum [1 2 3 4 5]` | `15` | 一致 | 一致 | 一致 |
| r01 | guide/reference.md:448 | `exp2fn : x y ? (x + y) ^ 2 ⏎  ⏎ exp2fn 2 3` | `25` | 一致 | 一致 | 一致 |
| r02 | guide/reference.md:454 | `[x y ? (x + y) ^ 2] 2 3` | `25` | 一致 | 一致 | 一致 |
| r03 | guide/reference.md:471 | `add : x y ? x + y ⏎ add_three : add 3 _ ⏎  ⏎ add_three 5` | `8` | 一致 | 一致 | 一致 |
| r04 | guide/reference.md:481 | `add : x y ? x + y ⏎  ⏎ add 3 (3 < 2)` | `!_` | 一致 | 一致 | 一致 |
| r05 | guide/reference.md:488 | `add : x y ? x + y ⏎  ⏎ add 2 3 (3 < 2)` | `5` | 一致 | 一致 | 一致 |
| r06 | guide/reference.md:513 | `g : ⏎ ⇥⇥x ⏎ ⇥⇥y : x + 1 ⏎ ⇥⇥z : y + 1 ⏎ ⇥? x y z ⏎  ⏎ g 3` | `[3, 4, 5]` | 一致 | 一致 | 一致 |
| r07 | guide/reference.md:522 | `g : ⏎ ⇥⇥x ⏎ ⇥⇥y : x + 1 ⏎ ⇥⇥z : y + 1 ⏎ ⇥? x y z ⏎  ⏎ g 1 (3 < 2)` | `[1, 2, 3]` | 一致 | 一致 | 一致 |
| r08 | guide/reference.md:540 | `sum_list : [x ~xs] ? xs & x + (sum_list xs) \| x ⏎  ⏎ sum_list [1 2 3 4 5]` | `15` | 一致 | 一致 | 一致 |
| r09 | guide/reference.md:554 | `func_mixed : ⏎ ⇥⇥[ ⏎ ⇥⇥⇥x ⏎ ⇥⇥⇥y : x + 1 ⏎ ⇥⇥⇥~z ⏎ ⇥⇥] ⏎ ⇥? ⏎ ⇥⇥x > 3 : x - y ⏎ ⇥⇥y ⏎  ⏎ func_mixed [5]` | `ERR` | 一致 | 一致 | 一致 |
| r10 | guide/reference.md:556 | `func_mixed : ⏎ ⇥⇥[ ⏎ ⇥⇥⇥x ⏎ ⇥⇥⇥y : x + 1 ⏎ ⇥⇥⇥~z ⏎ ⇥⇥] ⏎ ⇥? ⏎ ⇥⇥x > 3 : x - y ⏎ ⇥⇥y ⏎  ⏎ func_mixed [2]` | `ERR` | 一致 | 一致 | 一致 |
| r11 | guide/reference.md:558 | `func_mixed : ⏎ ⇥⇥[ ⏎ ⇥⇥⇥x ⏎ ⇥⇥⇥y : x + 1 ⏎ ⇥⇥⇥~z ⏎ ⇥⇥] ⏎ ⇥? ⏎ ⇥⇥x > 3 : x - y ⏎ ⇥⇥y ⏎  ⏎ func_mixed [2 10]` | `ERR` | 一致 | 一致 | 一致 |
| r12 | guide/reference.md:579 | `calc_diff : [foo bar ~obj] ? foo - bar ⏎  ⏎ calc_diff [ ⏎ ⇥bar : 20 ⏎ ⇥foo : 100 ⏎ ]` | `80` | 一致 | 一致 | 一致 |
| r13 | guide/reference.md:594 | `func_mixed : ⏎ ⇥⇥[ ⏎ ⇥⇥⇥foo ⏎ ⇥⇥⇥bar : foo * 2 ⏎ ⇥⇥⇥~obj ⏎ ⇥⇥] ⏎ ⇥? ⏎ ⇥⇥foo > 3 : foo - bar ⏎ ⇥⇥bar ⏎  ⏎ func_mixed [ ⏎ ⇥foo : 4 ⏎ ]` | `ERR` | 一致 | 一致 | 一致 |
| r14 | guide/reference.md:609 | `ABS : x ? ⏎ ⇥x >= 0 : x ⏎ ⇥x < 0 : -x ⏎  ⏎ ABS -5` | `5` | 一致 | 一致 | 一致 |
| r15 | guide/reference.md:623 | `reverse : [x ~y] ? (reverse y)~ x ⏎  ⏎ reverse [1 2 3]` | `[3, 2, 1]` | 一致 | 一致 | 一致 |
| r16 | guide/reference.md:632 | `length : [~xs] ? ⏎ ⇥!xs : 0 ⏎ ⇥1 + (length (xs ' 1~)) ⏎  ⏎ length 1 2 3` | `3` | 違う | 違う | 断る |
| r17 | guide/reference.md:647 | `[_!] 5` | `120` | 一致 | 一致 | 一致 |
| r18 | guide/reference.md:654 | `[7 -] [* 5] 3` | `20` | 一致 | 一致 | 一致 |
| r19 | guide/reference.md:669 | `[+] 1 2 3 4` | `10` | 一致 | 一致 | 一致 |
| r20 | guide/reference.md:671 | `[* 2,] 1 2 3 4` | `[2, 4, 6, 8]` | 一致 | 一致 | 一致 |
| r21 | guide/reference.md:678 | `map : f [h ~t] ? @f h  map f t ⏎  ⏎ map $[+ 2] [1 2 3 4]` | `[3, 4, 5, 6]` | 一致 | 一致 | 一致 |
| f01 | guide/function_guide.md:312 | `add : a b ? a + b ⏎ f : add _ 10 ⏎  ⏎ f 3` | `13` | 一致 | 一致 | 一致 |
| f02 | guide/function_guide.md:323 | `g : ⏎ ⇥⇥x ⏎ ⇥⇥y : x + 1 ⏎ ⇥⇥z : y + 1 ⏎ ⇥? x y z ⏎  ⏎ g 3` | `[3, 4, 5]` | 一致 | 一致 | 一致 |
| f03 | guide/function_guide.md:328 | `add : a b ? a + b ⏎  ⏎ add 3 < 2 1` | `!_` | 一致 | 一致 | 一致 |
| f04 | guide/function_guide.md:332 | `g : ⏎ ⇥⇥x ⏎ ⇥⇥y : x + 1 ⏎ ⇥⇥z : y + 1 ⏎ ⇥? x y z ⏎  ⏎ g 1 3 < 2` | `[1, 2, 3]` | 一致 | 一致 | 一致 |
| f05 | guide/function_guide.md:350 | `m : ⏎ ⇥say : x ? x * 2 ⏎  ⏎ hello : [say] ? say 21 ⏎  ⏎ hello m` | `42` | 一致 | 一致 | 一致 |
| f06 | guide/function_guide.md:352 | `inc : x ? x + 1 ⏎ twice : f x ? @f (@f x) ⏎  ⏎ twice $inc 5` | `7` | 一致 | 一致 | 一致 |
| f07 | guide/function_guide.md:354 | `pair : [a ~as] [b ~bs] ? a + b ⏎  ⏎ pair [1 2 3] [10 20]` | `11` | 違う | 違う | 違う |
| k01 | impl/appendix/categorical_truth.md:147 | `2 < 3` | `2` | 一致 | 一致 | 一致 |
| k02 | impl/appendix/categorical_truth.md:60 | `1 < 3 < 5` | `3` | 一致 | 一致 | 一致 |
| k03 | impl/appendix/categorical_truth.md:151 | `3 < 2` | `!_` | 一致 | 一致 | 一致 |
| k04 | impl/appendix/categorical_truth.md:155 | `!(2 < 3)` | `!_` | 一致 | 一致 | 一致 |
| k05 | impl/appendix/categorical_truth.md:183 | `3 = 3` | `3` | 一致 | 一致 | 一致 |
| k06 | impl/appendix/categorical_truth.md:185 | `3 = 4` | `!_` | 一致 | 一致 | 一致 |
| k07 | impl/appendix/categorical_truth.md:189 | `[1 2 3] = [1 2 3]` | `!_` | 一致 | 一致 | 一致 |
| k08 | impl/appendix/categorical_truth.md:195 | `[1 2 3] == [1 2 3]` | `[1, 2, 3]` | 一致 | 一致 | 一致 |
| k09 | impl/appendix/categorical_truth.md:197 | `[1 2 3] == [1 2 4]` | `!_` | 一致 | 一致 | 一致 |
| k10 | impl/appendix/categorical_truth.md:199 | `[1 2] == [1 2 3]` | `!_` | 一致 | 一致 | 一致 |
| e01 | impl/core/execution_model.md:80 | `add : x y ? x + y ⏎ add3 : add 3 ⏎  ⏎ add3 5` | `8` | 一致 | 一致 | 一致 |
| n01 | impl/appendix/kan_extensions.md:407 | `[[+] 1 2]` | `3` | 一致 | 一致 | 一致 |
| n02 | impl/appendix/kan_extensions.md:407 | `xs : [1 2] ⏎ [+] 1 xs~ 3` | `7` | 一致 | 一致 | 一致 |
| n03 | impl/appendix/kan_extensions.md:409 | `[+] 1 (3 < 2) 3` | `4` | 一致 | 一致 | 一致 |
| n04 | impl/appendix/kan_extensions.md:409 | `[* 2,] 1 (3 < 2) 3` | `[2, 6]` | 一致 | 一致 | 一致 |
| n05 | impl/appendix/kan_extensions.md:409 | `1 + (3 < 2)` | `1` | 一致 | 一致 | 一致 |
| n06 | impl/appendix/kan_extensions.md:410 | `[+] [1 (3 < 2) 3]` | `4` | 一致 | 一致 | 一致 |
| n07 | impl/appendix/kan_extensions.md:411 | `add : x y ? x + y ⏎  ⏎ (add (3 < 2)) 3` | `!_` | 一致 | 一致 | 一致 |
| n08 | impl/appendix/kan_extensions.md:411 | `add : x y ? x + y ⏎  ⏎ add (3 < 2) 3` | `!_` | 一致 | 一致 | 一致 |
| n09 | impl/appendix/kan_extensions.md:412 | `[&] 1 2 3` | `3` | 一致 | 一致 | 一致 |
| n10 | impl/appendix/kan_extensions.md:412 | `[&] 1 (3 < 2) 3` | `!_` | 一致 | 一致 | 一致 |
| n11 | impl/appendix/kan_extensions.md:412 | `[\|] (3 < 2) 5` | `5` | 一致 | 一致 | 一致 |
| n12 | impl/appendix/kan_extensions.md:412 | `[\|] 3 5` | `3` | 一致 | 一致 | 一致 |
| n13 | impl/appendix/kan_extensions.md:412 | `[\|] 5 (3 < 2)` | `5` | 一致 | 一致 | 一致 |
| n14 | impl/appendix/kan_extensions.md:412 | `[\|] (3 < 2) (3 < 2)` | `!_` | 一致 | 一致 | 一致 |
| n15 | impl/appendix/kan_extensions.md:412 | `[\|] [1 2 3]` | `1` | 一致 | 一致 | 一致 |
| n16 | impl/appendix/kan_extensions.md:412 | `[&] [1 2 3]` | `3` | 一致 | 一致 | 一致 |
| n17 | impl/appendix/kan_extensions.md:415 | `[\| 0,] 1 (3 < 2) 3` | `[1, 0, 3]` | 一致 | 一致 | 一致 |
| n18 | impl/appendix/kan_extensions.md:415 | `z : n ? n > 0 & n ⏎  ⏎ \|\|[\| 0,] 1 (z 0) 3\|\|` | `3` | 一致 | 一致 | 一致 |
| n19 | impl/appendix/kan_extensions.md:415 | `[& 0,] 1 (3 < 2) 3` | `[0, 0]` | 一致 | 一致 | 一致 |
| o01 | impl/syntax/operator_table.md:72 | `(3 < 2) + 3` | `3` | 一致 | 一致 | 一致 |
| o02 | impl/syntax/operator_table.md:112 | `[+] [1 (3 < 2) 3]` | `4` | 一致 | 一致 | 一致 |
| o03 | impl/syntax/operator_table.md:115 | `add : x y ? x + y ⏎  ⏎ add [1 2]` | `3` | 一致 | 一致 | 一致 |
| o04 | impl/syntax/operator_table.md:135 | `0 [1 2 3]` | `[0, 1, 2, 3]` | 一致 | 一致 | 一致 |
| o05 | impl/syntax/operator_table.md:135 | `m : 1 2 , 3 4 ⏎ m [5 6]` | `[[1, 2], [3, 4], [5, 6]]` | 一致 | 一致 | 一致 |
| o06 | impl/syntax/operator_table.md:241 | `1 (3 < 2) 3` | `[1, 3]` | 一致 | 一致 | 一致 |
| o07 | impl/syntax/operator_table.md:251 | `f : x ? x + 1 ⏎ g : x ? x * 2 ⏎  ⏎ (f g) 5` | `12` | 一致 | 一致 | 一致 |
| o08 | impl/syntax/operator_table.md:298 | `[1 , (3 < 2) , 2]` | `[1, 2]` | 一致 | 一致 | 一致 |
| o09 | impl/syntax/operator_table.md:301 | `x : 5 ⏎ x , (3 < 2)` | `[5]` | 一致 | 一致 | 一致 |
| o10 | impl/syntax/operator_table.md:333 | `~1 2 3` | `[1, 2, 3]` | 違う | 違う | 違う |
| o11 | impl/syntax/operator_table.md:464 | `[1 2 3] ' [1]` | `2` | 一致 | 一致 | 一致 |
| l01 | impl/type/list_model.md:247 | `[* 2,] [+] 1 2 3 4 5` | `30` | 一致 | 一致 | 一致 |
| l02 | impl/type/list_model.md:264 | `[+] ([* 2,] 1 2 3 4 5)` | `[2, 4, 6, 8, 10]` | 違う | 違う | 違う |
| l03 | impl/type/list_model.md:266 | `[+] ([* 2,] 1 2 3 4 5)~` | `30` | 一致 | 一致 | 一致 |
| t01 | impl/type/type_system.md:1171 | `f : x y ? x + y ⏎  ⏎ f 3 5` | `8` | 一致 | 一致 | 一致 |
| t02 | impl/type/type_system.md:1173 | `f : x y ? x + y ⏎  ⏎ f 3 (3 < 2)` | `!_` | 一致 | 一致 | 一致 |
| t03 | impl/type/type_system.md:1175 | `f : x y ? x + y ⏎  ⏎ f (3 < 2) 5` | `!_` | 一致 | 一致 | 一致 |
| t04 | impl/type/type_system.md:1177 | `f : x y ? x + y ⏎  ⏎ f 3 (2 < 1)` | `!_` | 一致 | 一致 | 一致 |
| t05 | impl/type/type_system.md:1190 | `g : ⏎ ⇥⇥x ⏎ ⇥⇥y : x + 1 ⏎ ⇥? x + y ⏎  ⏎ g 3` | `7` | 一致 | 一致 | 一致 |
| t06 | impl/type/type_system.md:1192 | `g : ⏎ ⇥⇥x ⏎ ⇥⇥y : x + 1 ⏎ ⇥? x + y ⏎  ⏎ g 3 (3 < 2)` | `7` | 一致 | 一致 | 一致 |
| t07 | impl/type/type_system.md:1194 | `g : ⏎ ⇥⇥x ⏎ ⇥⇥y : x + 1 ⏎ ⇥? x + y ⏎  ⏎ g (3 < 2) 5` | `11` | 一致 | 一致 | 一致 |
| t08 | impl/type/type_system.md:692 | `1 , 2.5` | `[1.0, 2.5]` | 一致 | 一致 | 一致 |
| t09 | impl/type/type_system.md:957 | `[1 2 3 4] / 3` | `[[1], [2], [3, 4]]` | 一致 | 一致 | 一致 |
| t10 | impl/type/type_system.md:1570 | `\1 + \2` | `\c` | 一致 | 一致 | 一致 |
| t11 | impl/type/type_system.md:1823 | `~[1 2 3]` | `[1, 2, 3]` | 違う | 違う | 違う |
| t12 | impl/type/type_system.md:910 | ``ab` * 3` | ``ababab`` | 一致 | 一致 | 一致 |
| t13 | impl/type/type_system.md:1823 | `~~5` | `[5]` | 違う | 違う | 断る |
| u01 | impl/core/unit.md:549 | `map_double : [* 2,] ⏎ map_double [1 2 3 4]` | `[2, 4, 6, 8]` | 一致 | 一致 | 一致 |
| u02 | impl/core/unit.md:568 | `safe_divide : x y ? ⏎ ⇥y = 0 & (3 < 2) \| [x / y] ⏎  ⏎ safe_divide 10 0` | `!_` | 一致 | 一致 | 一致 |
| u03 | impl/core/unit.md:570 | `safe_divide : x y ? ⏎ ⇥y = 0 & (3 < 2) \| [x / y] ⏎  ⏎ safe_divide 10 2` | `5` | 一致 | 一致 | 一致 |
| a01 | impl/memory/stack_abi.md:56 | `[1 ~ 5]` | `[1, 2, 3, 4, 5]` | 一致 | 一致 | 一致 |
| a02 | impl/memory/stack_abi.md:73 | `[0 ~+ 2 ~ 10]` | `[0, 2, 4, 6, 8, 10]` | 一致 | 一致 | 一致 |
| d01 | impl/0_design_principles.md:331 | `5 ' 0` | `5` | 一致 | 一致 | 一致 |
| d02 | impl/0_design_principles.md:348 | `[5]` | `5` | 一致 | 一致 | 一致 |
| i01 | impl/core/integer_overflow.md:214 | `9223372036854775807 + 1` | `!_` | 一致 | 一致 | 一致 |
| i02 | impl/core/integer_overflow.md:345 | `0rFFFFFFFFFFFFFFFF + 0r01` | `0` | 一致 | 一致 | 一致 |
| i03 | impl/core/integer_overflow.md:350 | `0xFFFFFFFFFFFFFFFF + 1` | `!_` | 一致 | 一致 | 一致 |
| i04 | impl/core/integer_overflow.md:393 | `0xFFFFFFFFFFFFFF00 + 256` | `!_` | 一致 | 一致 | 一致 |
| i05 | impl/core/integer_overflow.md:398 | `l : 10 20 30 ⏎ l ' 9` | `!_` | 一致 | 一致 | 一致 |
| t14 | impl/type/type_system.md:1862 | `\a = `a`` | `\a` | 一致 | 一致 | 一致 |
| t15 | impl/type/type_system.md:1862 | ``a` < `ab`` | ``a`` | 一致 | 一致 | 一致 |
| t16 | impl/type/type_system.md:1862 | ``ab` < `b`` | ``ab`` | 一致 | 一致 | 一致 |
