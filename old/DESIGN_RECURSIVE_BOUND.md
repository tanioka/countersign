# 設計の検討: 再帰のたびに増える結果の器の上界(`sign_asm.py`)

状態: **段 A を実装済み**(2026-12-02、`down_index`・`str_cost`・`solve_str_slot`、§7)。段 B・リスト(`L`)の返り・Lean との照合は未着手。仕様は変えない。仕様は上界を見積もりで足りるとしており、これは処理系が出せない形(`出せません: 返す器の大きさの上界が収束しません(再帰のたびに増える形)`)を出せるようにする話。

## 1. なぜ要るか

`SirZHeap.lean` の再帰の定理(`exCaller_ok`・`exCaller_closedN`・`exCaller_finalN`)は、自己再帰する関数 `g`(`exSC`、深さ `n` で結果が `A` を `n + 1` 個)を呼ぶ関数全体の機械語を扱う。対応する Sign は次の形:

```
g : n ?
	n < 1 : `a`
	(g (n - 1)) `a`
```

実コンパイラはこれを断るので、再帰の定理に対応する asm の照合ができない(`SIR_SUBSET.md` §9)。

## 2. 今の実装(調べた結果)

- 上界は `self.bound[f] = (定数, {鍵: 係数})`(`sign_asm.py` 3002 行)。鍵は仮引数の番号 `j`(器なら長さ、Int なら値)と入れ子の `("m", j)`。呼ぶ側 `emit_slot`(1675 行)が `定数 + Σ 係数 × 鍵の値` を実行時に計算して `sub sp` する。
- **`emit_slot` は Int の引数を鍵にできる**(値、負なら 0。「Int の引数で回る回数を見積もる」)。つまり実行時の側に、Int の深さで増える上界を扱う足場がもうある。
- 上界の決め方は `self.bound` の固定点(4620〜4850 行)。各関数の `new` を何度も計算し、変わらなくなれば収束。収束しなければ `上界が収束しません` で断る。
- 再帰で増える形のうち、今通るのは「累積を伸ばす」(`grow`・`ring_grow`: 回る回数が**食われる器の長さ**以下で、1 回に `d` 個伸びる)と相互再帰の輪だけ。回る回数が **Int の深さ** で決まる形には、上界を出す道が無い。

### 実験(2026-12-02、`--no-opt` なし相当の既定、ascii)

| 形 | 結果 |
|---|---|
| `g : n ? n < 1 : \`a\` / (g (n - 1)) \`a\``(結果 n+1 文字) | 断る(収束しない) |
| `g : s n ? n < 1 : s / (g s (n - 1)) s`(結果 (n+1)×‖s‖) | 断る |
| `g : s n ? n < 1 : s / (g s (n - 1)) \`a\``(結果 ‖s‖ + n) | 断る |
| `g : s n ? n < 1 : s / g (s \`a\`) (n - 1)`(累積。末尾呼び) | 出せる |

つまり足りないのは、**自分を末尾でない位置で呼び、その結果に 1 段ごとに一定量を足す再帰で、段数の上界が Int の引数で決まる形**。

## 3. 提案

### 3.1 上界の表現を足す(`self.bound`)

今の `(定数, {鍵: 係数})` は 1 次(鍵 1 つにつき係数 1 つ)。2 段で足す:

- **段 A(深さが Int、1 段で足す量が定数)**: 鍵は今のまま。`bound[f] = (k0 + k1, {n: k1})` の形(`k0` = 底の枝、`k1` = 1 段の足し分、`n` = 深さを決める Int の仮引数)。表現は変えず、固定点の側で「`n` で増える」を閉じた形で出す。上の 1 行目(`n + 1` 文字)と 3 行目(`‖s‖ + n`)がこれ。
- **段 B(1 段で足す量が器の長さ)**: 積 `‖s‖ × n` が要る。鍵に積 `("x", j1, j2)` を足し、`emit_slot` は 2 つの値を `mul` する(Int は負なら 0、`+1` は定数側に入れる)。2 行目がこれ。

### 3.2 固定点の側: 深さの上界を先に出す

`self.bound` の固定点は、増える形を何度回しても収束しない(単調に増えるだけ)ので、**反復をやめて閉じた形で置く**:

1. `f` の自己呼びを数え上げる(`self_calls(f)` が既にある)。末尾でない自己呼びがちょうど 1 つ、かつ各枝で 1 回以下であることを確かめる(複数なら指数的に増えるので断る = 今の断り方を保つ)。
2. 深さ `D` を出す: 呼びの引数に `n - c`(`c ≥ 1` の定数)が渡り、底の枝の条件が `n < 1` / `n <= 0` / `n = 0`(とその等価)で、`n` が呼ばれた時点で 0 以上と分かる。既存の `lbound`・`ubound`・Fourier-Motzkin(`lb_facts`・`int_facts`・`rel`、IMPLEMENTATION_NOTES 1862〜2004 行)と `state_bound`(2059 行)が、同じ種類の事実(Int が下がって底に着く)を既に扱っている。`D ≤ max(n, 0) / c + 1`。証明できなければ、今の断りのまま(見積もれない)。
3. 1 段の足し分 `step` は、自己呼びを除いた枝の `size_of`(今ある)。`step` が定数なら段 A、器の長さを含めば段 B。
4. `bound[f] = base + step × D`(`base` = 底の枝の上界の最大)。

**入れ子や相互再帰とは混ぜない**(今の「二次になりうるのでまだ出せません」の断りをそのまま残す)。

### 3.3 実行時の側(`emit_slot`)

段 A は今の仕組みのまま(Int の鍵の値を、負なら 0 にして係数を掛ける)。段 B だけ `mul x9, x9, x10`(2 つの値の積)を足す。**【2026-12-02 対応済み(罠まで)】** `emit_slot` は積(`umulh`)・係数との積・和(`adds`)の溢れと、置き場が 2^40 語を超える場合を検査し、呼び全体の `!_`(引数が `!_` のときと同じ `unit_l`。置き場は取らずに抜ける)へ落とすさらに linux では「置き場 + 深さ × 呼び先の枠(`_frame_<名前>`)」が残りのスタック(`_sign_stack_limit` まで)に収まらなければ同じく `!_`(n=100000 の SIGSEGV を解消)。(qemu で n=10^12・9×10^18 が `!_`=長さ 0 になることを確認。information の出力は未実装)。**【Lean の模型との関係(2026-12-02 検査コードの Lean 化)】** 検査(`umulh`・`adds`+`b.cs`・`lsr`+`cbnz`・`bl` の後の `b done` と `!_` の飛び越し)は Lean の模型に入った(`I3.umulh`/`addsC`/`bhs`/`cbnzF`、`boundL`・`stkSkipL`・`stkCntBlk`・`hCodeG`、`hCallerG_ok`・`hFinal`)。Lean 照合の試験は検査ありの既定の出力と突き合わせる(`--no-guard` は使わない)。**証明の範囲**: 検査が通る場合(積・和が 2^64 未満、全体が 2^40 未満。前提 `d < 2^40`・`d·Σ長さ < 2^40`)だけ。検査が働いて `!_` に落ちる道は前提で除外しており、Lean では未証明。スタックの検査(linux の `_frame_`/`_sign_stack_limit`)も未モデル(試験は素のターゲット)。以下は対応前の記述: 以前の実装の `emit_slot`(段 B の分岐)は `mul x9, x9, x10` → `add x11` → `lsl #3` → `sub sp` を無検査で行う。積が 2^64 を越えて巻くと置き場が小さく取れ、書き込みが置き場の外へ出る。巻かなくても巨大なら `sub sp` が限界を越える(入口の V10 検査は `sub sp` の前の `sp` しか見ない)。同じ性質は係数つきの和にもある。要る対策: `umulh` での積の溢れ検査、`adds` での和の検査、`sp − 限界` との比べ。落ち先は `_sign_deep` では足りない(入口専用で、枠の途中からは使えない)ので、途中から `!_` と information で抜ける道を別に決める必要がある。
溢れは、既存の上界計算と同じく `x11` の語数が 2^63 を超えたら、置き場が取れないとして `!_` へ落とす経路が要る(今の係数つきの和も同じ問題を持つ。要確認)。

### 3.4 呼ばれる側(再帰する関数本体)

呼ばれる側は結果を呼ぶ側の置き場(`x8`・`x15`)へ書く。自己呼びの結果は、同じ置き場の続きへ書かれる形にする(`grow` の道の「累積をそのまま置き場へ写す」と、器を組み立てて返す `builder_call` の道を再利用)。自分の枠を積んで呼ぶので、深さ `D` ぶんのスタック(1 段あたりの枠 + 置き場)が要る。これは Lean の `hroom`・`hsp`(`exCaller_closedR` の `出力先 + 2n + 17 ≤ sp`)と同じ種類の条件で、実行時の側でスタックの上限の検査(`sub sp` の前の比べ)が要る。

## 4. Lean の側との対応

`exSC` は `d := n + 1`(深さ `n` で `n + 1` 個)、本体は `[BIt.chr A; BIt.call 自分]`、呼び元の `boundL` は `movi 10 (n+1)`。段 A の形(`n + 1` 文字)が、そのまま実 asm の対応になる。段 A が通れば、`test_sirzbuild_lean.py` に再帰を含む関数の行を足せる(呼び元の `bl g` の `t` と `boundL` の `movi 10 (n+1)` の位置 10 の写しは、`exCaller_closedN` の `codeN_get`・`Pn_10` が既に抑えている)。段 B は Lean の側に対応する定理が無い(`exSC` の本体は定数の文字だけ)ので、後回しでよい。

## 5. 段階と検収

1. **段 A のみ**: 深さが Int で、1 段の足し分が定数の再帰(上の表の 1・3 行目)。検収: 実験の 2 形が出せる。既存の全テスト(`test_asm.py` の表・`bench/`)が変わらない(**特に、今断っている形が出せる側にしか変わらない**こと: 断っていた形が出る分には回帰ではない)。出た asm を `sign_interp.py` と一致させる(値の一致、`--asm` 対 interp)。
2. **照合**: 段 A の関数を呼ぶ関数を `test_sirzbuild_lean.py` に足し、`exCaller_closedN` の `Pn` の形(位置 10 の `movi 10 (n+1)`)との一致を見る(`n` を 2 以外にもして)。
3. **段 B**: 積の鍵。段 A の後。
4. 相互再帰・入れ子との組は、今の断りのまま。

## 6. 危険・未確認

- 最適化(`--no-opt` なし)との相互作用: 上界が `n` に依ると、呼ぶ側が実行時に置き場を計算する経路(`emit_slot` の `else` 側)に必ず入る。速い道・インライン展開(`DESIGN_INLINE_SPECIALIZE.md`)が上界を定数と仮定していないか確かめる。
- 深さの上界の証明が弱いと、見積もりが大きすぎて置き場が取れず `!_` になる(今も同じ性質。仕様は見積もりで足りるとする)。
- `n` が巨大(2^20 以上)のときのスタック: `exCaller_closedR` は `n < 2^20`・`sp ≤ 2^60` を前提にしている。実装も同じ上限(例: 深さが上限を超えると `resource-depth` の知らせと `!_`、V10)で止める必要がある。
- 仕様との整合: 仕様は再帰の深さの上限を実装の都合とする(V10)。深さ `D` の上界が上限を超えるときの扱いは、既存の `resource-depth` に合わせる。
- 規模の見積もり: 固定点の置き換え(3.2)は `sign_asm.py` の 4620〜4850 行の周辺で、既存の `grow` の道の旁に 1 つの分岐を足す形。作り直しではなく**足す**設計にした(今の固定点は触らず、閉じた形を先に試して、通らなければ今の道へ落とす)。

## 7. 段 A の実装(2026-12-02)

- `sign_asm.py`: `down_index(x, f)`(自己呼びが Int のカウンタ `n` を `n - c` で渡し、ほかは同じ物のまま渡し、`counter_down` が呼びの回数を証明できる)を足し、`str_cost` で、器を食う自己呼び(`eat_index`)と同じ位置で使った。1 段で足す物が定数だけなら、枝の上界 = `{n の番号: 1 段の足し分}` と定数 `足し分 × (max(-L,0) + 1)`(`counter_down` が返す)。`solve_str_slot` は、枝ごとの定数の最大に、この定数を足す(底の枝の定数と別に積む)。
- 結果: `g : n ? n < 1 : \`a\` / (g (n - 1)) \`a\`` と `g : s n ? n < 1 : s / (g s (n - 1)) \`a\``(足し分が定数)が出る。`(g s (n - 1)) s`(足し分が器の長さ。段 B)・カウンタが下がらない形・1 枝で 2 回呼ぶ形は、今までどおり断る(断りの文は「深さが数で決まる再帰で別の器も撒く枝は…二次になりうる」)。
- 検収: `test_asm.py` 段 76(長さ・最後の文字・器 + n・2 つの呼び × n = 0, 1, 2, 7, 40, -3)で、エミュレータの答えが処理系と一致。既存の全テストは変わらない。
- **Lean との照合は、この変更だけでは足りない**: 出た `g` の asm は、引数 `n - 1` を `subs`・`csel`・`cmp`・`b.eq`(「引数が `__` なら呼び全体が `__`」)で作り、`bl g` へ直に書かせる形で、`SCall.args`(`argsCode` = `ldr ldr str str ldr ldr` + `boundL`)の形と違う。`exCaller_closedN` の呼び元(`exCall`)は `argsCode` の形の呼びを扱うので、Int の引数を計算して渡す呼びを `SCall` が表せるようにする Lean の側の拡張(`SCall` に実引数の列を持たせる、`stkFn_ok` の `hsub`・`hobsr` などの対応)が要る。コンパイラの側は、これで照合できる asm が出るところまで。

## 8. Lean の側の拡張(2026-12-02、段階)

出た `g` の asm を調べた結果、本体(`n ≥ 1` の枝)は今の `buildCode`(`[BIt.call …, BIt.str …]`)と**そのまま一致する**(ascii・utf32、呼びの中身は置き物)。違うのは外側と呼びの中身:

1. **外側**: `fnFrame`(枝が無い)でなく、`enter`・前処理・**枝の判定**(`ldr x9,[n]; mov x10,#1; cmp x9,x10; b.ge`)・**底の枝**(`adrp; add; mov x1,#1; b`)・本体・`leave`・`ret`。
2. **呼びの中身**: 実引数 `n - 1` を `subs`・`csel … vs` で作り、`cmp x9, x13 ; b.eq`(引数が `__` なら `x0 = x1 = 0` で飛ばす)、`ldr x8,[書く位置]; ldr x15,[残り]; bl g`。Lean の `condCall`(`ldr x9,[k0]; mov x1,#0; cbz x9,…`)と形が違う。

段階:

- **段 1(済)**: `brGuard`(枝の判定 4 命令)・`guard_ok`(判定の意味: `n ≥ 1` なら本体の頭 `b + 5 + nb`、でなければ底の枝の頭 `b + 4`、メモリ・ヒープ・スタックは不変、`x9`・`x10` と旗だけが変わる)・`gFrame`(全体の形)を `SirZHeap.lean` に足した。実 asm の照合: `test_sirzbuild_lean.py` の `rec_frame_check`・行 `recframe`(`g` の全体 = `gFrame` + 本体 `buildCode`、ascii・utf32)。公理は propext・Classical.choice・Quot.sound。
- **段 2(済)**: `intCall`・`intCall_ok`。呼びの中身の `CallOkT`(`condCall_ok` の兄弟): 引数 `n - 1` の計算(`subs`・`csel`)・`__` の判定・直に書かせる `bl`。`n ≥ 1` の枝では `n - 1` は溢れないので `__` の道は起きない(`hskip` は `n ≥ 1` から出る)。
- **段 3(済、`gK_all`)**: `gFrame` の上の自己再帰の契約(`callSelf_callee`・`exSelf_ok` の兄弟): 深さの帰納法で、底は `guard_ok`(`n < 1`)+ 底の枝の命令、再帰は `guard_ok`(`n ≥ 1`)+ `build_okQ`(本体)+ 段 2 の呼び。
- **段 4(済、`hCaller_ok`)**: 呼び元(`SCall`・`stkFn_ok`・`exCaller_ok`)に、Int の引数を計算して渡す呼び(`argsCode` の形でない実引数の列)を持たせ、`exCaller_closedN`・`exCaller_finalN` の対応を作る。呼び元の呼びの実 asm 照合(`call_site_check` は今 `argsCode` の形だけを見る)も、Int の引数の形に広げる。

段 2〜4 は、再帰の契約をもう一度 `gFrame` の上で組む作業で、今までの再帰の証明(`SIR_SUBSET.md` §9 の再帰の項目群)と同じ規模になる(段ごとに数百行の見積もり)。

**実装中に見つけたコンパイラの誤り**: 底の枝が文字列を返すとき、返すポインタが書き先の領域を指さず中身が違っていた(`rec_str` で修正、`test_asm.py` 段 76 に内容検査)。Lean の照合(底の枝を `buildCode` の形で見る)で初めて表に出た。

**段 4 の結果**: 呼び元は `SCall`・`stkFn_ok` の拡張ではなく、`h` 専用の閉じた定理 `hCaller_ok` として作った(`h` の asm は `stkBuildCode` の形でなく、上界の計算・置き場・`bl`・長さの取り出しが並ぶだけ。`g` の契約(`gHB`)を `bl` から直に使う `g_call_ok` で足りる)。一般の `SCall` への組み込み(別の呼び元の形・複数の呼び)は未了。

## 9. 続き(2026-12-02): 全体の合流・L・段 B

- **全体の合流**: `hFinal`(具体の配置と初期状態で前提なし)。実 asm の並び(`g`・`h`・`main`)での合流は未了(`ht`・`hG` を並びごとに出す)。
- **L の返り**: `solve_slots` の L の枝に、`str_cost` と同じ `down_index` の場合分けを足すだけで出た(コード生成は既存の「器を食う自己呼びの展開」と同じ直接書きの道に乗った)。底の枝の定数と段ごとの足し分が定数のときだけ。段 B の L 版(足し分が器の長さ)は断る。
- **段 B**: 上界の鍵を `("x", s, n)` の積として持ち、`emit_slot` が `ldr` 2 つと `mul` で作る。積を含む上界は、呼び先として別の関数へ引き継げない(`argof` が断る)ので、安全。1 段で足す物は文字列の仮引数(`s`・`s ' a~` の切り出し・文字・字面)の和まで。
- **段 B の Lean(2026-12-03)**: 呼ばれ側 `g : s n ? …`(器 `s`・深さ `n`。自己呼びは変数の文字列 `s` を渡す)は `b_call_ok` まで、呼び元 `h : n ? ||g `ab` n||`(字面の文字列 + Int)は検査入りの全体 `hCodeB`・`hCallerB_ok`・`hFinalB`(`formal/lean/SirZB.lean`)まで証明した。上界は `n × ‖s‖ + 2 × ‖s‖`。試験は `reccallerB` が実 asm の `h`(49 命令)と `hCodeB` の一致を見る。呼び元が文字列の仮引数をそのまま渡す形 `h : s n ? ||g s n||`(上界 `(n + 2) × ‖s‖`)も `hCodeV`・`hCallerV_ok`・`hFinalV` で証明し、`reccallerV` が実 asm(50 命令)と照合する。**未了**: L の `gFrame` 版(要素 `BIt.int`/リストの項)・`recframe` の L 版の照合行。
- **語幅の要素(sh = 3)への一般化(2026-12-03)**: `SirZHeap.lean`・`SirZB.lean` の `hsh` を `sh = 0 ∨ sh = 2 ∨ sh = 3`(要素 1・4・8 バイト)へ広げ、`hFinal`・`hFinalB`・`hFinalV` が `sh = 3` でも通る(sorry なし)。広げるときに要ったこと: 読み出しの幅 `w ≤ 8`、置き場の定数 `× 8`、`BIt.int`(10 進の綴りの項)を 8 バイト幅へ広げる写し(`copyLoopSW`・`copyBytesW`・`stkWrBlkW_ok`・`wrb_nar8`)。段 B の変数文字列の形は `(n+2)·‖s‖·8` が 2^64 を越えうるので、前提を `(n+2)·‖s‖ < 2^38` に絞った(`hCallerV_ok`・`hFinalV`。検査が働く道は従来どおり未証明)。**これは Lean の側だけの一般化**: 本物の L の `g`(底の枝が `.Llist0` の像を返し `mov x12, x1` で書き先へ写す、末尾の要素が `mov x0,#5; str x0,[x9]`)は、文字列の `g`(字面を枝の中で直に写す)と形が違い、`rec_frame_check` は `adrp x0, .Llist0` で未対応のまま。L の呼び元 `h` は `hCodeG 3` と**上界の定数 1 命令(文字列版は 2、L は底の像が置き場の外なので 1)を除いて一致する**(`reccallerL`。qemu で n=0,1,2,5 の答えが処理系と一致)ので、次は L の `g` の本体(底の枝・`chr` の項で終わる並び)の Lean の模型と照合行。
- **L の `g` の本体の調べ(2026-12-03)**: `g : n ? n < 1 : 7 n / (g (n - 1))~ 5`(底が置き場へ直に書く形)の asm は、文字列の `g`(`gBodyAll`)と 2 点で違う。(1) 本体の呼びの後に `ldr x9,[書く位置]; cbz x1,.L; cmp x0,x9; b.eq .L; mov x11,x0; mov x12,x1; …写しのループ…; b .M` が入り、`.L` で `add x9,x9,x1,lsl #3`(文字列版は無条件に後者だけ)。直に書いてきたなら `x0 = 書く位置` なので `b.eq` で `.L` へ行く。証明するには呼びの契約 `CallOkT` が `r = 0 ∨ x0 = 呼ぶ前の書く位置` を出す必要がある(提供側 約 70 か所に波及)。(2) 底が字面だけの `7 8` だと、底の枝は `adrp x0,.Llist0; mov x1,#2; b` で像を返し(置き場に書かない)、呼び元が写す。まず(1)の形(底が変数を含む)から証明し、(2)は像のアドレスと中身を前提に足して続ける。
- **L の `g` の Lean の模型(2026-12-03、`formal/lean/SirZL.lean`)**: #218 で L の再帰の底も置き場へ直に書くようにし、自己呼びの後の像の写しの分岐は無くなった(上の(1)(2)は解消)。残った違いは組み立ての形だけ: L の `gen_build` は要る個数を最初に定数でまとめて数え(`mov x9,#k`)、要素は `mov x0,#c` + `blockT`(`ldr x9,[書く位置]; strC; add; str`)で書く。文字列の `buildCode`(文字の項は 1 つずつ数え、`blockS` は `cbzI` で空を飛ばす)とは別なので、`LIt`(定数の要素・自己呼び)・`lBuild`・`lBase`・`lBodyC`・`lBodyAll`・`lFrame` を `SirZL.lean` に起こした(呼びの中身は文字列の `g` と同じ `gCall`)。試験 `reclframeL`・`reclframeL2`(底 `7 8`・`3 4 9`、本体の末尾 `5`・`1 2`)で、実 asm の全命令(`bl` の距離は 0)が `lFrame 3 …` と一致。**証明は未着手**(`lBuild` の正しさ → `lBase`/`lBodyC` の契約 → `g` の深さの帰納法 → 呼び元 `h`(上界の定数は `底の要素数 + 1`)の一般化)。底が変数を含む形(`7 n`)は要素の写しが違うので別の項が要る。
- **`lBase` の契約の証明(2026-12-03、`SirZL.lean`、sorry なし)**: `lBuildSc_ok`(定数 `cs` の並びの組み立て)を証明し、`lBase_ok` として底の枝へ具体化した。内容: 個数 `≤ slim` かつ `sdest + 個数 × 2^sh < 2^64` なら、`bhi` は通らず、先頭 `sdest` から `2^sh` バイトずつ `cs` を書き(`wrAll`)、`x0 = sdest`・`x1 = 個数`・`scur = sdest + 個数 × 2^sh`・`tot = 個数` で `b 3` を抜けて末尾へ着く。他のバイト領域・語メモリ・`sp`・`stk`・`lr`・旗・`x0,x1,x9,x10` 以外のレジスタは不変。部品: `lSc_run`(定数 1 つの書き)・`lWrSc_run`(並びの帰納法)・`guarded_ok`(`bhi` を挟む並び)・`shiftBlk_run`・`sub_of`。**未了**: 自己呼びを含む `lBodyC` の契約(`call` の項 + `CallOkT`/`intCall_ok` の接続、`addL` で戻りの個数ぶん位置を進める)、`g` の深さの帰納法、呼び元 `h` の一般化。入らない側(`bhi` の先)は従来どおり未証明。
- **`lBodyC` の契約の証明(2026-12-03、`SirZL.lean`、sorry なし)**: 自己呼びを含む本体の組み立て `lBuildCall_ok` を証明し、`lBodyC_ok`(`gCall t` への具体化)とした。流れ: 前置き `lPre_ok`(個数を置く・`bhi` を通らない)→ `cap := slim − 個数` と `scur := sdest` → 呼びは `CallOkT` の契約をそのまま使う(置き場の先頭 `sdest` から `r × 2^sh` バイトに像 `ob` を書き、`x1 = r`)→ `scur += x1 << sh`(`shl_ofNat`)→ 定数を `lWrSc_run` で書く → 後始末 `lTail_ok`(`x0 = sdest`・`x1 = r + 個数`)。結論: `y.hb = wrAll … hb1 (sdest + r·2^sh) ct`(`hb1` は呼びが書いた後の領域)・`scur = sdest + (r+個数)·2^sh`・`tot`・`cap` の値・`Tmp`/`scur`/`tot`/`cap` 以外のセルは不変。前提は `r + 個数 ≤ slim`・`sdest + (r+個数)·2^sh < 2^64`。**未了**: `g` の深さの帰納法(`lBase_ok`・`lBodyC_ok`・`brGuard`・`intCall_ok` の合流で `g` 全体の契約 `gHB` の L 版)、呼び元 `h` の一般化と `hFinal` の L 版。
- **L の `g` の深さの帰納法(2026-12-03、`SirZL.lean`、sorry なし)**: 文字列版の `gHB`・`gKC`・`gK_all` の L 版 `lHB`・`lKC`・`lK_all`(任意の底 `cb`・足し分 `ct`)。深さ `v` の像は個数 `lcnt = |cb| + v·|ct|`、バイト列 `lob`(`lbytes`)。溢れの条件は `lPr`(`番地 + 個数 × 2^sh < 2^64`)で、深さ `v+1` の条件が `v` の条件を含むので帰納法がそのまま回る。部品: `lBodyBase`(`brGuard` → `lBase_ok` → `b`)、`lHB_succ`(`brGuard` → `lBodyC_ok`。呼びの契約は `lCallOk` = `intCall_ok` + `lKC`)、`lKC_of_HB`(`callFnQ_ok`)、`lEnv_on`、書き込みの補題 `wrAll_lt`・`wrAll_ge`・`wrAll_at`。**文字列版との違い**: 呼びの命令列の一意性 `lUniq` は、定数の長さが任意なので `decide` でなく、目印の命令 `bc eq` が枠の中の本物の呼びの位置にだけあることを(`append_uniq`・`lFrame_split`・`lBase_notgt`・`lWr_notgt` で)示した。**未了**: 呼び元 `h` の一般化(上界の定数 = 底の要素数 + 1)と `hFinal` の L 版、`lFrame` と実 asm の照合を深さの定理へつなぐこと、入らない側 `bhi` の先。

- **L の呼び元と全体の合流(2026-12-03、`SirZL.lean`、sorry なし)**: `lK_all` から、呼び元 `h : n ? ||g n||` まで `hFinal` の L 版を出した。`lCode c sh t`(`hCodeG` の上界定数 `movi 11 2` を `c` に一般化したもの。実 asm の `reccallerL` 行はこの `lCode 3 3 t` と一致を見る)、`lPrefix_ok`(前置部。`x15 = n + c`、置き場 `x8 = sp - stkBytes (n + c)`)、`lg_call_ok`(`g_call_ok` の L 版。個数 `lcnt cb ct v`、`gSr` は無い)、`lCaller_ok`、`lFinal`(`lP0 c sh cb ct = lCode c sh 9 ++ lFr`、`hx0 n` から `pc = 0`・`x0 = lcnt cb ct n = |cb| + n`・`sp = x29` で戻る)。前提は `|ct| = 1`(上界 `n + c`、`c = |cb| + 1` が個数 `|cb| + n` を覆う)・`c ≤ 2^20`・`n < 2^20`・`sh ∈ {0,2,3}`。公理は `propext`・`Classical.choice`・`Quot.sound` のみ(`lg_call_ok` は `Classical.choice` も使わない)。未了: `|ct| ≥ 2` の上界(コンパイラの出す上界の形を先に確かめる)、`lFrame` と実 asm の `g` の全体の合流、ガードが働く `!_` の道、器に入らない `bhi` の枝、変数入りの底(`7 n`)と `.Llist0` を返す底。
- **L の呼び元の一般化 `|ct| = k`(2026-12-03、`SirZL.lean`、sorry なし)**: 実 asm は末尾が 2 語以上のとき上界に積(`mov x10,#k; umulh x12,x9,x10; cbnz x12,.L16; mul x9,x9,x10`)を入れる(`c + n·k`、`c = |cb| + k`)。`lCodeK c k sh t`(35 命令)・`kblk_steps`(積の 4 命令)・`lTailK_ok`(和・上限の検査と `stkPreL`)・`lPrefixK_ok`・`lCallerK_ok`・`lFinalK` を証明(`k ≤ 2^15`・`n < 2^20`。積・和・上限の検査が通ることを示す)。実 asm の `reccallerL2` 行が `lCodeK 5 2 3 t` と一致。
- **実 asm の並び全体 `lProgFinal`・`lProgFinal1`(2026-12-03)**: `g` → `h` → `_.main` の並び(`lProg`・`lProg1`。`h → g` の `bl` は `-(|g| + 26)`(`k = 1` は 22)、`main → h` は `-(35 + 2)`(`k = 1` は `-(31 + 2)`)。`main` の `enter; mov x0,#n; bl h; leave; ret`)を `lFr` ・`lCodeK`・`lMainC` で並べ、`main` から走らせると `x0 = |cb| + n·|ct|` で戻り元の `lr` へ戻る。`lprogL`・`lprogL2` 行が、実 asm 全体の命令列が `lProg1`・`lProg` と一致することを見る。
- **自己呼びの `bl` の距離の照合(2026-12-03)**: これまで `l_frame_check`・`rec_frame_check` は `bl` の距離を任意(0)で比べていたので、模型の `lT`・`gT`・`bT` が実 asm の距離と一致することは見ていなかった(証明が実 asm に当たらない隙があった)。`l_frame_check` は実 asm の距離を数えて `lT` と一致させ、`selfblA`・`selfblB` 行で `gT`・`bT` が実測(ascii: -72・-77、utf32: -73・-78)と一致することを見る。

### L の呼び出し側の全域化(lCallerG_total)

`h` の前置部を積の枠 `blk`(`[]` か `blkK k`)について一般化し(`BlkSpec`: 通る側・`2^64` 超えで失敗側)、`lPrefixG_ok`/`lPrefixG_fail` と、全体の `lCallerG_total` を証明した(いずれも標準公理のみ)。

- `wOf V * k + c < 2^40` なら `r0 = lcnt cb ct (wOf V)`(`V` が負なら `wOf V = 0`)。大きい引数も含む(`lK_all` は `v + 1 < 2^62` で足りる)。
- そうでなければ(上界の検査 `.L16` へ落ちる、または積が `2^64` を越える)`r0 = 0` で戻り、`sp = r29`、スタックと `m` は呼び出し前と同じ。
- 残る環境の仮定: 置き場が取れること(`hroom`、成功側のみ)と `x.sp ≤ 2^60`。`k ≥ 1`(再帰側の `ct` が空でない)。
- `lCodeG c [] sh t = lCode c sh t`、`lCodeG c (blkK k) sh t = lCodeK c k sh t` を示した。

### プログラム全体の全域版(lProgTotal)

`lProgG c sh cb ct blk n`(枠 ++ `lCodeG` ++ `main`、`n : Int` は任意)について、`lProgTotal` を証明した(標準公理のみ)。`main` から `h` を呼び、`wOf (ofInt n)·k + c < 2^40` なら `r0 = lcnt cb ct (wOf n)`、そうでなければ `r0 = 0` で `y.lr` へ戻る。`lProgG c sh cb ct (blkK k) n = lProg c k sh cb ct n`(`lProgG_blkK`)。前提は置き場の余地(成功側)と `sp ≤ 2^60`。これで `lProgFinal` は `|n| < 2^20` の特別な場合になる(別証明のまま残してある)。

### 底が変数を含む形(`7 n`)(2026-12-03、`SirZL.lean`、#226 の基礎 → 深さの帰納法まで通した)

実 asm(`g : n ? n < 1 : 7 n / (g (n - 1))~ 5`)の底の枝は、定数の要素 `mov x0,#7` の後に変数の要素 `ldr x0,[x29,#16]`(`n`)を同じ `blockT` で書く。命令の種類が `movi` → `ldr` に変わるだけで、命令数・並びは同じ。

- 変数の要素は `cb` の中の目印 `varMark = 2^64`(64 ビットの定数としては現れず、`BitVec.ofInt 64 varMark = 0`)で表す。コードでは `LIt.ofC`(`varMark` なら `LIt.var gN` = `ldr x0,[gN]` + `blockT`、それ以外は `LIt.sc`)、内容では `substV cb v`(`varMark` を `gN` の値 `v` に置き換えた並び)。定数だけの底(`varMark` を含まない)では `substV cb v = cb`(`substV_id`)で、従来の定理はそのまま使える。
- 証明した: `lWrC_run`(`x.m gN = v` なら、`varMark` を `v.toInt` に置いた定数のときと同じ結果)・`lBuildC_ok`・`lBase_ok`(内容 `substV cb (x.m gN).toInt`)・`lBase_notgt`・`lBodyBase`(内容 `lob sh (substV cb V.toInt) ct 0`)。再帰の底では引数が 0 に達するので `gN = 0`、`lob` の内容は `varMark` のままで同じ(`lbytes_substV0`・`lob_substV0`)。したがって `lHB_zero`・`lK_all` と、その上の `lFinal`・`lFinalK`・`lProgFinal`・`lProgFinal1`・`lCallerG_total`・`lProgTotal` は、`cb` が `varMark` を含んでいてもそのまま成り立つ。負の入力は `lHBV`(内容 `substV cb V.toInt`)・`lgN_call_ok` で、`n` 自身が像に入る。
- 実例: `lProgFinal_7n`(`g` の底が `7 n` の全体、`h n = 2 + n`)。実 asm の `g` 全体・プログラム全体と一致を照合した(`reclframeLV`・`lprogLV`、ascii・utf32)。
- 残る底の形: 字面だけで像のアドレスを返す形(`7 8` を `.Llist0` で返す形。コンパイラの `--no-opt` では出ない)。
