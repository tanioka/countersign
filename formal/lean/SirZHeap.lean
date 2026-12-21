/-
  作業領域(器)の模型(`pre_alloca` の中身)。`SirZT.lean` の機械 `St`・`I2` は変えず、`HSt` が `St` を包んで
  語単位のメモリ `h`(番地 / 8 が添字)・`sp`・桁上がりの旗 `c` を足す。命令 `I3` は `I2` に、メモリ・`sp` を触る命令
  (`lsl`/`lsr`/`add #n`/`sub sp`/`add xd, sp, #n`/`ldr xd,[xa,xi,lsl #3]`/`str`/`cmp`(符号なし)/`b.hs`)を足したもの。
  Mathlib なし。先に `lean -o SirZT.olean SirZT.lean` を作り、`LEAN_PATH=<olean のある場所> lean SirZHeap.lean` で検査する。

  * `copyLoop_ok`: 語の写しのループ(`pre_grow` の `l1: cmp x14,x1; b.hs l2; ldr; str; add; b l1`)。元と先が重ならず、番地が 8 の倍数・桁あふれなしなら、
    終わると先の `[i, len)` が元と同じ、ほかのメモリは変わらない(個数 `len - i` についての帰納法)。
  * `growEntry_ok`: `pre_grow`(リストの累積、食う器は 1 つ)の入口の全体。作業領域の語数 `n = ||acc|| + d × ||食う器||` から
    `sp` を `((8n+15)/16)×16 + 16` バイト下げ、先頭の 8 バイト前に `n` を置き、累積を写し、仮引数の枠を作業領域へ向ける。
    元の領域(`sp` より上)・ほかの枠・`lr`・フレームは変わらない。
  * `fcodeH_ok_at`(`fcodeA` との接続): 入口の `alloca` を `growCode`(24 命令)に置き換えた関数 `fcodeH`(I3 の列: `enter`・仮引数の `str`・
    `growCode`・`b 本体`・`.rec` の入口・本体 `B`・`leave`・`ret`)の契約。本体 `B` は `I2` の機械の証明(`SirZT` の `*_ok`)をそのまま使う
    (`lift2`: `growCode` の領域を `jmp 自分` で埋めた `I2` の写し `Q`(`shadowQ`)での実行を `Steps3` へ持ち上げる)。結果・枠・`lr`・フレームは
    `fcodeA_ok_at` と同じで、`sp` が `((8n+15)/16)×16+16` 下がる。`leave` のあとの `mov sp, x29` はこの模型の外。
  * `append_ok`・`append_inv`・`append_rounds`(ループの中の append、`commit_grow`): I3 に `ldr xd,[xa,#-n]`・`str xd,[xa,#n]`・`add xd,xa,xb`・
    `cmp`(`b.hi` 用)・`b.hi` を足し、累積(リスト)の末尾へ `k` 個の要素を書く 1 回ぶん(`t1 = ptr`・`t2 = len + k` の setup、
    入る個数の検査、末尾へ書き、仮引数 `ps`・`pl` の更新)を証明した。入らなければ溢れの行き先へ(`h`・`sp`・`lr`・フレームは元のまま)、
    入れば語 `ptr/8 + len + i` に要素が書かれ `len` が `len + k` に(`AccInv`)。`append_rounds` は、各回の要素の評価(`refill`)を挟んだ `r` 回で、
    器の内容が `L ++ (各回の要素)` になることを帰納法で示す。
  * 文字列と輪(`copyLoopS_ok`・`growTailS_ok`・`growTailL_ok`・`sumPre_ok`・`ringEntryL_ok`・`ringEntryS_ok`): `HSt` にバイト単位の領域 `hb` を足し、
    `ldrS`/`strS`(ascii 1 バイト・utf32 4 バイト)を入れた。文字列の写しのループ(`pre_grow` の `ldrb/strb`・`ldr w/str w, lsl #2`)は、
    元と先が重ならなければ先の `[0, 長さ×幅)` バイトが元と同じ(幅 `w = 2^sh ≤ 4`)。作業領域を取る後ろ半分は `x9 = n`(要素数)から
    `((n·w+15)/16)×16+16` バイトを取り、輪では `n = ||acc|| + d × Σ(食う器の長さ)` を `x9` に足し上げる前半(`sumPre_ok`)をつける
    (食う器が 1 つなら `growPre` の前半と同じ)。リストの輪 `ringEntryL_ok`、文字列の輪 `ringEntryS_ok`。
  * `loopH_ok`(ループの中の append の接続): `loop_ok` と同じ形の自分への末尾呼びで、条件が偽の回に、実引数 `as`(累積の仮引数 `ps`(ptr)=`var ps`・`pl`(len)=`var pl + lit kk`)に加え
    累積へ足す要素 `elems`(`kk` 個)も評価して枠 `2n+i` に置き、`appendCode`(`append_inv`)で器の末尾へ書き、実引数を仮引数へ並べ替えて(`stI`+`bk`)次の回へ戻る。
    コードの並びは `part1H`(条件・値・`b`・実引数・要素)・append の領域(`jmp 自分` で埋めた `Q` の上では動かない: `stuck_eq`・`lift2x`)・`stH`(並べ替え)。
    結論: 止まる条件 `LDom`・`LOk`(各回の `elems` も値を持ち `Term`)のもとで、`r0 = encode (LΦ k ρ)`・`AccInv` が `L ++ appVals k ρ`(各回の要素の値を並べたもの)・
    `ps` の枠・器の `ptr/8 - 1` の語(容量)・`sp`・`stk` が元のまま。`append_ok`/`append_inv` には「`t1,t2,ps,pl` 以外の枠は変わらない」を足した。
  * `fcodeH3_ok_at`・`selftailHA_fn_ok`(関数全体の契約): `fcodeH` の本体を `I3` の列にした `fcodeH3`(本体が器・メモリを触れる)と、
    入口の `growCode` が作る器に対する契約 `fcodeH3_ok_at`(本体には `AccInv y cp cl L`・容量・`ptr` の余地が渡る)。これに `loopH_ok` を載せ
    (`loopBody3` = `part1H`・append の領域・`stH`)、結果・枠・`lr`・フレームが元のまま・`sp` が下がる、を `selftailH_fn_ok` と同じ形で示した。
    `lift2x` の条件は「`Q` の命令は `jmp 自分` か `I3.base`」の 1 つにした。
  * `copyResCode`・`copyRes_ok`・`copyRes_fail`・`copyRes_acc`(`gen_copy_result`): 累積(器 `cp`/`cl`)を置き場 `sd`(入る個数 `slim`)へ語で写して `x0 = 置き場`・`x1 = 長さ` で返す
    18 命令(`copyLoop` を再利用)。入る(`len ≤ slim`)なら置き場の語が元と同じ・他のメモリと枠は変わらない、入らなければ `x0 = x1 = 0`(`__`)。
    `copyRes_acc` は器の不変条件 `AccInv x cp cl L` から「置き場の語 = `L`・`x1 = L.length`」を出す(`loopH_ok` の出力 `AccInv y ps pl (L ++ appVals)` にそのまま使える)。
  * `loopHG_ok`・`loopBodyC`・`loopHC_ok`・`selftailHC_fn_ok`(値の枝を累積の写しに置き換えた全体): ループの値の枝(今まで `compileS2` の Int 値)を
    `copyResCode` に置き換えた本体 `loopBodyC`(条件 `compileC`・`copyResCode`・`b`・実引数・要素・append・並べ替え)を I3 で作り、`loopH_ok` の値の枝を
    差し替え可能にした一般形 `loopHG_ok`(値の枝のコード長 `vsz` と、その枝の仮定 `hVB` を引数に取る)から、`copyRes_ok/fail` で `hVB` を示して合成した。
    出力は `CopyOut`(入る: `x0 = 置き場`・`x1 = 長さ`・置き場の語 = `L ++ appVals`、入らない: `x0 = x1 = 0`)。関数全体 `selftailHC_fn_ok` は
    `fcodeH3_out_at`(`fcodeH3_ok_at` の結論を `Out r h` に一般化したもの。`fcodeH3_ok_at` はその系)に載せた。
  * `copyLoopSR_ok`・`copyBytesCode`・`copyBytes_ok`(`copy_bytes`): 文字列の写しのループ `copyLoopS_ok` をレジスタを引数にした一般形 `copyLoopSR`(元・個数・先・一時)にし、
    `sign_asm.py` の `copy_bytes`(`ldr x9,[cur]; mov x14,#0; ループ(元 x11・個数 x12・一時 x13); add x9,x9,x12,lsl #sh; str x9,[cur]`。10 命令)を写した。
    結論: `cur` が持つ位置 `dst` から `len × w` バイトが元と同じ・`cur` は `dst + len × w` に進む・他のセル、他の文字列領域・`h`・`sp`・`lr`・`stk` は元のまま。
    仮定: 元と先が重ならない・桁あふれなし。
  * `copyLoopSN_ok`・`copyBytesNCode`・`copyBytesN_ok`(`copy_bytes` の `narrow`): ascii の元を utf32 の先へ(`ldrb w13,[x11,x14]; str w13,[x9,x14,lsl #2]`。`ldrS 0`・`strS 2`)。
    先の `i` 文字目の 4 バイトは「元の 1 バイト,0,0,0」(`wrb_nar`)、`cur` は `dst + len × 4` に進む。元と先が重ならない・桁あふれなし。
  * `digLoop_ok`・`spellCode`・`spell_ok`(`gen_build_str` の数の項の 10 進の綴り): `udiv`/`msub`/`strb`/`cbnz` の桁のループ、`cneg`(絶対値)・`tbz`(符号の判定)・`-` の書き、先頭 `x9`・長さ `x12`。
  * `build_ok`(`gen_build_str` の連結全体: 文字列・文字の項): 初期化 `tot := 0` → 数える段(`cnt_ok`: 文字列は `tot += 長さ`、文字は 0 なら飛ばし `tot += 1`、文字の値は `cc` のセルに預ける) → 入る個数の判定(`ldr tot; ldr slim; cmp; b.hi fail`) → `cur := dest` → 書く段(`wr_ok`: 文字列は `copy_bytes`、文字は `blockS`) → 結果(`x0 = dest`、`x1 = (cur - dest) >> sh`、`b done`)。入るとき(`cnt ≤ slim`)は `x0 = dest`・`x1 = cnt`・`dest` から `cnt × w` バイトが `outB`(項を並べたバイト列)・他のバイトは元のまま。入らないとき(`slim < cnt`)は `x0 = x1 = 0`・バイトは元のまま。`I3.subR` を追加。数の項・ビルダ呼びの項は未対応。
  * `ccUpd_int`・`hbUpd_buf`・`wr_ok`/`cnt_ok` の `int` ケース(`build_ok` の数の項): 数える段で綴り(`spellCode`)・先頭と長さをセル `c0`/`c1` へ預けて `tot += 長さ`、書く段でセルから読んで `copy_bytes`(`sh = 2` は narrow)。項ごとの枠 `[end-21, end)` は互いに素・出力先・文字列の元と重ならない。
  * 範囲: 累積 1 つ。文字列の `commit_grow`(U+0000 を飛ばす append)、複数の累積、`ringcall`(`.rec` を通る関数をまたいだ累積)、
    `gen_copy_result` の呼び出し側との接続(`sign_asm.py` が出す実際の関数の並び)。
-/
import SirZT
open SirZT
namespace SirZH

/-! 作業領域(器)の模型: `SirZT` の機械 `St`・`I2` に、語単位のメモリ `h`(番地 / 8 が添字)・`sp`・桁上がりの旗 `c` を足す。
`SirZT` の側は変えず、`HSt` が `St` を包む。メモリを触らない命令(`base`)は `St` の側だけを進める。 -/

structure HSt where
  s : St
  h : Nat → W                          -- 語のメモリ(添字 = 番地 / 8)
  sp : W
  c : Bool                             -- 桁上がり(`cmp` の C。`b.hs` が読む)
  hb : Nat → BitVec 8                  -- 文字列の領域(バイト単位。添字 = 番地)。リストの語のメモリ `h` とは別の領域として扱う

/-- メモリを触る命令を足した命令の集合 -/
inductive I3
  | base (i : I2)
  | lslI (d a k : Nat)                 -- lsl xd, xa, #k
  | lsrI (d a k : Nat)                 -- lsr xd, xa, #k
  | addI (d a : Nat) (n : Nat)         -- add xd, xa, #n
  | subSp (a : Nat)                    -- sub sp, sp, xa
  | spAdd (d : Nat) (n : Nat)          -- add xd, sp, #n
  | ldrX (d a i : Nat)                 -- ldr xd, [xa, xi, lsl #3]
  | strX (d a i : Nat)                 -- str xd, [xa, xi, lsl #3]
  | strN (d a : Nat) (n : Nat)         -- str xd, [xa, #-n]
  | cmpU (a b : Nat)                   -- cmp xa, xb(符号なしの比べ: C = (xa ≥ xb))
  | bhs (t : Nat)                      -- b.hs(C なら今の命令から t 先へ。前向き)
  | ldrN (d a : Nat) (n : Nat)         -- ldr xd, [xa, #-n]
  | strP (d a : Nat) (n : Nat)         -- str xd, [xa, #n]
  | addR (d a b : Nat)                 -- add xd, xa, xb
  | subR (d a b : Nat)                 -- sub xd, xa, xb(旗は変えない)
  | cmpH (a b : Nat)                   -- cmp xa, xb(続く `b.hi` が読む: 旗は「xa > xb(符号なし)」)
  | bhi (t : Nat)                      -- b.hi(旗なら今の命令から t 先へ。前向き)
  | ldrS (sh d a i : Nat)              -- ascii(sh=0): ldrb wd,[xa,xi] / utf32(sh=2): ldr wd,[xa,xi,lsl #2]
  | strS (sh d a i : Nat)              -- ascii: strb wd,[xa,xi] / utf32: str wd,[xa,xi,lsl #2]
  | strC (sh d a : Nat)                -- ascii: strb wd,[xa] / utf32: str wd,[xa]
  | addL (d a b sh : Nat)              -- add xd, xa, xb, lsl #sh
  | cbzI (a t : Nat)                   -- cbz xa, 今の命令から t 先(前向き)
  | udiv (d a b : Nat)                 -- udiv xd, xa, xb(符号なしの割り算)
  | cnegLt (d a : Nat)                 -- cneg xd, xa, lt(直前の `cmp` で「符号つきで <」なら 0 - xa、さもなくば xa)
  | subI (d a n : Nat)                 -- sub xd, xa, #n
  | tbzI (a k t : Nat)                 -- tbz xa, #k, 今の命令から t 先(前向き。ビット k が 0 なら飛ぶ)
  | cbnzB (a t : Nat)                  -- cbnz xa, 今の命令から t 戻る(0 でなければ飛ぶ)
  | alnC (d a : Nat)                   -- and xd, xa, #0xfffffffffffffff0(16 バイトへ丸める)
  | spMov (a : Nat)                    -- mov sp, xa(`mov sp, x29` = 置き場を捨てて枠の底へ戻す。x29 は `r 29` に持つ)
  | umulh (d a b : Nat)                -- umulh xd, xa, xb(積の上の 64 ビット。溢れの検査)
  | cbnzF (a t : Nat)                  -- cbnz xa, 今の命令から t 先(前向き。0 でなければ飛ぶ)
  | addsC (d a b : Nat)                -- adds xd, xa, xb(桁上がりを旗 `c` に立てる。続く `b.cs` = `bhs` が読む)

/-- 番地 `a + 8 i` の語の添字 -/
def widx (a i : W) : Nat := (a + (i <<< 3)).toNat / 8

/-- `p` から `w` バイトを小さい位から読んだ数(リトルエンディアン) -/
def rdb (hb : Nat → BitVec 8) (p : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => (hb p).toNat + 256 * rdb hb (p + 1) w

/-- `p` から `w` バイトに `v` の下位バイトを書く -/
def wrb (hb : Nat → BitVec 8) (p w v : Nat) : Nat → BitVec 8 :=
  fun k => if p ≤ k ∧ k < p + w then BitVec.ofNat 8 (v / 256 ^ (k - p)) else hb k

def step3 (i : I3) (x : HSt) : HSt :=
  let s := x.s
  match i with
  | .base j => { x with s := step2 j s }
  | .lslI d a k => { x with s := { (s.set d (s.r a <<< k)) with pc := s.pc + 1 } }
  | .lsrI d a k => { x with s := { (s.set d (s.r a >>> k)) with pc := s.pc + 1 } }
  | .addI d a n => { x with s := { (s.set d (s.r a + BitVec.ofNat 64 n)) with pc := s.pc + 1 } }
  | .subSp a => { x with sp := x.sp - s.r a, s := { s with pc := s.pc + 1 } }
  | .spMov a => { x with sp := s.r a, s := { s with pc := s.pc + 1 } }
  | .spAdd d n => { x with s := { (s.set d (x.sp + BitVec.ofNat 64 n)) with pc := s.pc + 1 } }
  | .ldrX d a i => { x with s := { (s.set d (x.h (widx (s.r a) (s.r i)))) with pc := s.pc + 1 } }
  | .strX d a i => { x with h := fun k => if k = widx (s.r a) (s.r i) then s.r d else x.h k, s := { s with pc := s.pc + 1 } }
  | .strN d a n => { x with h := fun k => if k = (s.r a - BitVec.ofNat 64 n).toNat / 8 then s.r d else x.h k, s := { s with pc := s.pc + 1 } }
  | .cmpU a b => { x with c := decide ((s.r b).toNat ≤ (s.r a).toNat), s := { s with pc := s.pc + 1 } }
  | .ldrN d a n => { x with s := { (s.set d (x.h ((s.r a - BitVec.ofNat 64 n).toNat / 8))) with pc := s.pc + 1 } }
  | .strP d a n => { x with h := fun k => if k = (s.r a + BitVec.ofNat 64 n).toNat / 8 then s.r d else x.h k, s := { s with pc := s.pc + 1 } }
  | .addR d a b => { x with s := { (s.set d (s.r a + s.r b)) with pc := s.pc + 1 } }
  | .subR d a b => { x with s := { (s.set d (s.r a - s.r b)) with pc := s.pc + 1 } }
  | .cmpH a b => { x with c := decide ((s.r b).toNat < (s.r a).toNat), s := { s with pc := s.pc + 1 } }
  | .bhi t => if x.c then { x with s := { s with pc := s.pc + t } } else { x with s := { s with pc := s.pc + 1 } }
  | .ldrS sh d a i => { x with s := { (s.set d (BitVec.ofNat 64 (rdb x.hb (s.r a + (s.r i <<< sh)).toNat (2 ^ sh)))) with pc := s.pc + 1 } }
  | .strS sh d a i => { x with hb := wrb x.hb (s.r a + (s.r i <<< sh)).toNat (2 ^ sh) (s.r d).toNat, s := { s with pc := s.pc + 1 } }
  | .strC sh d a => { x with hb := wrb x.hb (s.r a).toNat (2 ^ sh) (s.r d).toNat, s := { s with pc := s.pc + 1 } }
  | .addL d a b sh => { x with s := { (s.set d (s.r a + (s.r b <<< sh))) with pc := s.pc + 1 } }
  | .cbzI a t => if s.r a = 0 then { x with s := { s with pc := s.pc + t } } else { x with s := { s with pc := s.pc + 1 } }
  | .udiv d a b => { x with s := { (s.set d (s.r a / s.r b)) with pc := s.pc + 1 } }
  | .cnegLt d a => { x with s := { (s.set d (if s.n != s.v then 0 - s.r a else s.r a)) with pc := s.pc + 1 } }
  | .subI d a n => { x with s := { (s.set d (s.r a - BitVec.ofNat 64 n)) with pc := s.pc + 1 } }
  | .tbzI a k t => if (s.r a).getLsbD k = false then { x with s := { s with pc := s.pc + t } } else { x with s := { s with pc := s.pc + 1 } }
  | .cbnzB a t => if s.r a ≠ 0 then { x with s := { s with pc := s.pc - t } } else { x with s := { s with pc := s.pc + 1 } }
  | .bhs t => if x.c then { x with s := { s with pc := s.pc + t } } else { x with s := { s with pc := s.pc + 1 } }
  | .alnC d a => { x with s := { (s.set d (s.r a &&& ~~~(15 : W))) with pc := s.pc + 1 } }
  | .umulh d a b => { x with s := { (s.set d (BitVec.ofNat 64 ((s.r a).toNat * (s.r b).toNat / 2 ^ 64))) with pc := s.pc + 1 } }
  | .cbnzF a t => if s.r a ≠ 0 then { x with s := { s with pc := s.pc + t } } else { x with s := { s with pc := s.pc + 1 } }
  | .addsC d a b => { x with c := decide (2 ^ 64 ≤ (s.r a).toNat + (s.r b).toNat), s := { (s.set d (s.r a + s.r b)) with pc := s.pc + 1 } }

inductive Steps3 (p : Array I3) : HSt → HSt → Prop
  | refl (x) : Steps3 p x x
  | step (x x2) (h : x.s.pc < p.size) : Steps3 p (step3 p[x.s.pc] x) x2 → Steps3 p x x2

theorem Steps3.go' {p : Array I3} {x x2 : HSt} (i : I3) (k : Nat) (hk : x.s.pc = k) (h : p[k]? = some i)
    (h2 : Steps3 p (step3 i x) x2) : Steps3 p x x2 := by
  have hlt : k < p.size := by
    cases Nat.lt_or_ge k p.size with
    | inl hl => exact hl
    | inr hl => simp [Array.getElem?_eq_none hl] at h
  refine Steps3.step x x2 (by omega) ?_
  have : p[x.s.pc] = i := by
    subst hk; simpa [Array.getElem?_eq_getElem hlt] using h
  rw [this]; exact h2

theorem Steps3.trans {p : Array I3} {a b c : HSt} (h1 : Steps3 p a b) (h2 : Steps3 p b c) : Steps3 p a c := by
  induction h1 with
  | refl s => exact h2
  | step s s2 h _ ih => exact Steps3.step s c h (ih h2)

/-! ### 器の写し(`pre_grow` の語ごとの写しのループ)

`x0` = 元の先頭、`x1` = 個数、`x12` = 作業領域の先頭、`x14` = 数えた個数。
```
l1: cmp x14, x1 ; b.hs l2 ; ldr x3,[x0,x14,lsl #3] ; str x3,[x12,x14,lsl #3] ; add x14,x14,#1 ; b l1
l2:
``` -/

def copyLoop : Array I3 :=
  #[I3.cmpU 14 1, I3.bhs 5, I3.ldrX 3 0 14, I3.strX 3 12 14, I3.addI 14 14 1, I3.base (I2.bk 5)]


theorem copyLoop_size : copyLoop.size = 6 := rfl

theorem widx_eq (a i : W) (n : Nat) (ha : a.toNat % 8 = 0) (hi : i.toNat = n) (hb : a.toNat + 8 * n < 2 ^ 64) :
    widx a i = a.toNat / 8 + n := by
  unfold widx
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hi, Nat.shiftLeft_eq]
  have h1 : n * 2 ^ 3 % 2 ^ 64 = n * 8 := Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- 語の写しのループ: 元の `src`(個数 `len`)の `i` 番目から後ろを、`dst` の同じ位置へ写す。
番地は 8 の倍数・桁あふれなし・元と先は重ならない、の仮定の下で、終わると `x14 = len`、`dst` の `[i, len)` が元と同じ、他のメモリは変わらない。 -/
theorem copyLoop_ok (P : Array I3) (b : Nat) (hP : ∀ k x, copyLoop[k]? = some x → P[b + k]? = some x)
    (src dst : W) (len : Nat) (hsa : src.toNat % 8 = 0) (hda : dst.toNat % 8 = 0)
    (hs : src.toNat + 8 * len < 2 ^ 64) (hd : dst.toNat + 8 * len < 2 ^ 64)
    (hdis : dst.toNat / 8 + len ≤ src.toNat / 8 ∨ src.toNat / 8 + len ≤ dst.toNat / 8) :
    ∀ (m : Nat) (x : HSt), len - (x.s.r 14).toNat = m → x.s.pc = b → (x.s.r 14).toNat ≤ len →
      x.s.r 0 = src → x.s.r 1 = BitVec.ofNat 64 len → x.s.r 12 = dst →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + 6 ∧ (y.s.r 14).toNat = len ∧
        (∀ j, (x.s.r 14).toNat ≤ j → j < len → y.h (dst.toNat / 8 + j) = x.h (src.toNat / 8 + j)) ∧
        (∀ k, (∀ j, (x.s.r 14).toNat ≤ j → j < len → k ≠ dst.toNat / 8 + j) → y.h k = x.h k) ∧
        y.sp = x.sp ∧ y.s.m = x.s.m ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk ∧ y.s.r 0 = src ∧ y.s.r 1 = BitVec.ofNat 64 len ∧
        y.s.r 12 = dst := by
  intro m
  induction m with
  | zero =>
      intro x hm hpc hle h0 h1 h12
      have hi : (x.s.r 14).toNat = len := by omega
      have hl64 : len < 2 ^ 64 := by omega
      have hlt1 : (x.s.r 1).toNat = len := by rw [h1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
      have g1 : Steps3 P x (step3 (I3.cmpU 14 1) x) :=
        Steps3.go' (I3.cmpU 14 1) b hpc (by simpa using hP 0 _ (by simp [copyLoop])) (Steps3.refl _)
      obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.cmpU 14 1) x := ⟨_, rfl⟩
      have c1 : x1.c = true := by simp [hx1, step3, hlt1, hi]
      have p1 : x1.s.pc = b + 1 := by simp [hx1, step3, hpc]
      have s1 : x1.s.r = x.s.r := by simp [hx1, step3]
      rw [← hx1] at g1
      obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.bhs 5) x1 := ⟨_, rfl⟩
      have g2 : Steps3 P x1 x2 := by
        rw [hx2]; exact Steps3.go' (I3.bhs 5) (b + 1) p1 (by simpa using hP 1 _ (by simp [copyLoop])) (Steps3.refl _)
      have hx1h : x1.h = x.h := by simp [hx1, step3]
      have hx2e : x2 = { x1 with s := { x1.s with pc := x1.s.pc + 5 } } := by rw [hx2]; simp [step3, c1]
      have e1m : x1.s.m = x.s.m := by simp [hx1, step3]
      have e1l : x1.s.lr = x.s.lr := by simp [hx1, step3]
      have e1k : x1.s.stk = x.s.stk := by simp [hx1, step3]
      have e1s : x1.sp = x.sp := by simp [hx1, step3]
      refine ⟨x2, g1.trans g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hx2e, p1]
      · simp [hx2e, s1, hi]
      · intro j hj1 hj2; omega
      · intro k _; simp [hx2e, hx1h]
      · simp [hx2e, e1s]
      · simp [hx2e, e1m]
      · simp [hx2e, e1l]
      · simp [hx2e, e1k]
      · simp [hx2e, s1, h0]
      · simp [hx2e, s1, h1]
      · simp [hx2e, s1, h12]
  | succ m ih =>
      intro x hm hpc hle h0 h1 h12
      have hl64 : len < 2 ^ 64 := by omega
      have hlt1 : (x.s.r 1).toNat = len := by rw [h1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
      have hilt : (x.s.r 14).toNat < len := by omega
      have g1 : Steps3 P x (step3 (I3.cmpU 14 1) x) :=
        Steps3.go' (I3.cmpU 14 1) b hpc (by simpa using hP 0 _ (by simp [copyLoop])) (Steps3.refl _)
      obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.cmpU 14 1) x := ⟨_, rfl⟩
      have c1 : x1.c = false := by simp [hx1, step3, hlt1]; omega
      have p1 : x1.s.pc = b + 1 := by simp [hx1, step3, hpc]
      have f1r : x1.s.r = x.s.r := by simp [hx1, step3]
      have f1h : x1.h = x.h := by simp [hx1, step3]
      have f1sp : x1.sp = x.sp := by simp [hx1, step3]
      have f1m : x1.s.m = x.s.m := by simp [hx1, step3]
      have f1l : x1.s.lr = x.s.lr := by simp [hx1, step3]
      have f1k : x1.s.stk = x.s.stk := by simp [hx1, step3]
      rw [← hx1] at g1
      obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.bhs 5) x1 := ⟨_, rfl⟩
      have g2 : Steps3 P x1 x2 := by
        rw [hx2]; exact Steps3.go' (I3.bhs 5) (b + 1) p1 (by simpa using hP 1 _ (by simp [copyLoop])) (Steps3.refl _)
      have hx2e : x2 = { x1 with s := { x1.s with pc := x1.s.pc + 1 } } := by rw [hx2]; simp [step3, c1]
      have p2 : x2.s.pc = b + 2 := by simp [hx2e, p1]
      have f2r : x2.s.r = x.s.r := by simp [hx2e, f1r]
      have f2h : x2.h = x.h := by simp [hx2e, f1h]
      have f2sp : x2.sp = x.sp := by simp [hx2e, f1sp]
      have f2m : x2.s.m = x.s.m := by simp [hx2e, f1m]
      have f2l : x2.s.lr = x.s.lr := by simp [hx2e, f1l]
      have f2k : x2.s.stk = x.s.stk := by simp [hx2e, f1k]
      obtain ⟨x3, hx3⟩ : ∃ x3, x3 = step3 (I3.ldrX 3 0 14) x2 := ⟨_, rfl⟩
      have g3 : Steps3 P x2 x3 := by
        rw [hx3]; exact Steps3.go' (I3.ldrX 3 0 14) (b + 2) p2 (by simpa using hP 2 _ (by simp [copyLoop])) (Steps3.refl _)
      have hw : widx (x.s.r 0) (x.s.r 14) = (x.s.r 0).toNat / 8 + (x.s.r 14).toNat :=
        widx_eq (x.s.r 0) (x.s.r 14) (x.s.r 14).toNat (by rw [h0]; exact hsa) rfl (by rw [h0]; omega)
      have hw' : widx (x.s.r 0) (x.s.r 14) = src.toNat / 8 + (x.s.r 14).toNat := by rw [hw, h0]
      have p3 : x3.s.pc = b + 3 := by simp [hx3, step3, p2]
      have f3h : x3.h = x.h := by simp [hx3, step3, f2h]
      have f3sp : x3.sp = x.sp := by simp [hx3, step3, f2sp]
      have f3m : x3.s.m = x.s.m := by simp [hx3, step3, f2m]
      have f3l : x3.s.lr = x.s.lr := by simp [hx3, step3, f2l]
      have f3k : x3.s.stk = x.s.stk := by simp [hx3, step3, f2k]
      have r3 : x3.s.r 3 = x.h (src.toNat / 8 + (x.s.r 14).toNat) := by
        simp [hx3, step3, St.set, f2r, hw', f2h]
      have s3 : ∀ i, i ≠ 3 → x3.s.r i = x.s.r i := by
        intro i hi; simp [hx3, step3, St.set, f2r, hi]
      obtain ⟨x4, hx4⟩ : ∃ x4, x4 = step3 (I3.strX 3 12 14) x3 := ⟨_, rfl⟩
      have g4 : Steps3 P x3 x4 := by
        rw [hx4]; exact Steps3.go' (I3.strX 3 12 14) (b + 3) p3 (by simpa using hP 3 _ (by simp [copyLoop])) (Steps3.refl _)
      have hw2 : widx (x3.s.r 12) (x3.s.r 14) = dst.toNat / 8 + (x.s.r 14).toNat := by
        rw [s3 12 (by omega), s3 14 (by omega), h12]
        have := widx_eq dst (x.s.r 14) (x.s.r 14).toNat hda rfl (by omega)
        exact this
      have f4h : ∀ k, x4.h k = if k = dst.toNat / 8 + (x.s.r 14).toNat then x.h (src.toNat / 8 + (x.s.r 14).toNat) else x.h k := by
        intro k; simp [hx4, step3, hw2, r3, f3h]
      have p4 : x4.s.pc = b + 4 := by simp [hx4, step3, p3]
      have f4r : x4.s.r = x3.s.r := by simp [hx4, step3]
      have f4sp : x4.sp = x.sp := by simp [hx4, step3, f3sp]
      have f4m : x4.s.m = x.s.m := by simp [hx4, step3, f3m]
      have f4l : x4.s.lr = x.s.lr := by simp [hx4, step3, f3l]
      have f4k : x4.s.stk = x.s.stk := by simp [hx4, step3, f3k]
      obtain ⟨x5, hx5⟩ : ∃ x5, x5 = step3 (I3.addI 14 14 1) x4 := ⟨_, rfl⟩
      have g5 : Steps3 P x4 x5 := by
        rw [hx5]; exact Steps3.go' (I3.addI 14 14 1) (b + 4) p4 (by simpa using hP 4 _ (by simp [copyLoop])) (Steps3.refl _)
      have p5 : x5.s.pc = b + 5 := by simp [hx5, step3, p4]
      have f5h : x5.h = x4.h := by simp [hx5, step3]
      have f5sp : x5.sp = x.sp := by simp [hx5, step3, f4sp]
      have f5m : x5.s.m = x.s.m := by simp [hx5, step3, f4m]
      have f5l : x5.s.lr = x.s.lr := by simp [hx5, step3, f4l]
      have f5k : x5.s.stk = x.s.stk := by simp [hx5, step3, f4k]
      have r5 : ∀ i, i ≠ 3 → i ≠ 14 → x5.s.r i = x.s.r i := by
        intro i hi3 hi
        simp [hx5, step3, St.set, f4r, hi]
        exact s3 i hi3
      have r14 : (x5.s.r 14).toNat = (x.s.r 14).toNat + 1 := by
        have e14 : x5.s.r 14 = x.s.r 14 + BitVec.ofNat 64 1 := by
          simp [hx5, step3, St.set, f4r, s3 14 (by omega)]
        rw [e14, BitVec.toNat_add]; simp
        omega
      obtain ⟨x6, hx6⟩ : ∃ x6, x6 = step3 (I3.base (I2.bk 5)) x5 := ⟨_, rfl⟩
      have g6 : Steps3 P x5 x6 := by
        rw [hx6]; exact Steps3.go' (I3.base (I2.bk 5)) (b + 5) p5 (by simpa using hP 5 _ (by simp [copyLoop])) (Steps3.refl _)
      have p6 : x6.s.pc = b := by simp [hx6, step3, step2, p5]
      have f6r : x6.s.r = x5.s.r := by simp [hx6, step3, step2]
      have f6h : x6.h = x5.h := by simp [hx6, step3]
      have f6sp : x6.sp = x.sp := by simp [hx6, step3, f5sp]
      have f6m : x6.s.m = x.s.m := by simp [hx6, step3, step2, f5m]
      have f6l : x6.s.lr = x.s.lr := by simp [hx6, step3, step2, f5l]
      have f6k : x6.s.stk = x.s.stk := by simp [hx6, step3, step2, f5k]
      have hm' : len - (x6.s.r 14).toNat = m := by rw [f6r, r14]; omega
      have hr0 : x6.s.r 0 = src := by rw [f6r, r5 0 (by omega) (by omega), h0]
      have hr1 : x6.s.r 1 = BitVec.ofNat 64 len := by rw [f6r, r5 1 (by omega) (by omega), h1]
      have hr12 : x6.s.r 12 = dst := by rw [f6r, r5 12 (by omega) (by omega), h12]
      obtain ⟨y, hy, ypc, y14, yh1, yh2, ysp, ym, ylr, ystk, y0, y1, y12⟩ :=
        ih x6 hm' p6 (by rw [f6r, r14]; omega) hr0 hr1 hr12
      have hx6h : ∀ k, x6.h k = if k = dst.toNat / 8 + (x.s.r 14).toNat then x.h (src.toNat / 8 + (x.s.r 14).toNat) else x.h k := by
        intro k; rw [f6h, f5h]; exact f4h k
      refine ⟨y, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans hy))))), ypc, y14, ?_, ?_, by rw [ysp, f6sp], by rw [ym, f6m],
        by rw [ylr, f6l], by rw [ystk, f6k], y0, y1, y12⟩
      · intro j hj1 hj2
        by_cases hji : j = (x.s.r 14).toNat
        · subst hji
          rw [yh2 (dst.toNat / 8 + (x.s.r 14).toNat) (by intro j' hj' _; rw [f6r, r14] at hj'; omega), hx6h]
          simp
        · rw [yh1 j (by rw [f6r, r14]; omega) hj2, hx6h]
          have : src.toNat / 8 + j ≠ dst.toNat / 8 + (x.s.r 14).toNat := by omega
          simp [this]
      · intro k hk
        rw [yh2 k (by intro j hj1 hj2; exact hk j (by rw [f6r, r14] at hj1; omega) hj2), hx6h]
        have : k ≠ dst.toNat / 8 + (x.s.r 14).toNat := hk _ (Nat.le_refl _) hilt
        simp [this]


/-- 分岐のない命令の並びを順に走る -/
def runL (l : List I3) (x : HSt) : HSt := l.foldl (fun y i => step3 i y) x

def nobr : I3 → Prop
  | .bhs _ => False
  | .bhi _ => False
  | .cbnzF _ _ => False
  | .cbzI _ _ => False
  | .tbzI _ _ _ => False
  | .cbnzB _ _ => False
  | .base (I2.base (I.b _)) => False
  | .base (I2.base (I.bc _ _)) => False
  | .base (I2.base I.bvsC) => False
  | .base .enter => False
  | .base .leave => False
  | .base (.bl _) => False
  | .base .ret => False
  | .base (.bk _) => False
  | .base (.jmp _) => False
  | _ => True

theorem step3_pc (i : I3) (hi : nobr i) (x : HSt) : (step3 i x).s.pc = x.s.pc + 1 := by
  cases i with
  | base j =>
      cases j with
      | base i0 => cases i0 <;> simp [nobr] at hi <;> simp [step3, step2, step, St.set, St.flagsSub] <;> split <;> simp
      | alloca => simp [step3, step2]
      | sto _ _ => simp [step3, step2]
      | ldo _ _ => simp [step3, step2]
      | _ => simp [nobr] at hi
  | bhs t => simp [nobr] at hi
  | bhi t => simp [nobr] at hi
  | cbzI a t => simp [nobr] at hi
  | tbzI a k t => simp [nobr] at hi
  | cbnzB a t => simp [nobr] at hi
  | cbnzF a t => simp [nobr] at hi
  | _ => simp [step3, St.set]

theorem runL_ok (P : Array I3) (b : Nat) :
    ∀ (l : List I3) (x : HSt) (j : Nat), x.s.pc = b + j → (∀ i ∈ l, nobr i) →
      (∀ k (hk : k < l.length), P[b + j + k]? = some l[k]) →
      Steps3 P x (runL l x) ∧ (runL l x).s.pc = b + j + l.length := by
  intro l
  induction l with
  | nil => intro x j hx _ _; exact ⟨Steps3.refl _, by simpa [runL] using hx⟩
  | cons i l ih =>
      intro x j hx hnb hP
      have hi : nobr i := hnb i (by simp)
      have hp : (step3 i x).s.pc = b + (j + 1) := by rw [step3_pc i hi, hx]; omega
      have g1 : Steps3 P x (step3 i x) :=
        Steps3.go' i (b + j) hx (by have := hP 0 (by simp); exact this) (Steps3.refl _)
      obtain ⟨g2, p2⟩ := ih (step3 i x) (j + 1) hp (fun i' hi' => hnb i' (by simp [hi']))
        (fun k hk => by
          have := hP (k + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
      refine ⟨?_, ?_⟩
      · simp only [runL, List.foldl_cons] at g2 ⊢; exact g1.trans g2
      · simp only [runL, List.foldl_cons] at p2 ⊢; rw [p2]; simp; omega


theorem bytes_w (nW : W) (nN : Nat) (h : nW.toNat = nN) (hlt : nN < 2 ^ 50) :
    (((((nW <<< 3) + BitVec.ofNat 64 15) >>> 4) <<< 4) + BitVec.ofNat 64 16).toNat = ((8 * nN + 15) / 16) * 16 + 16 := by
  have e1 : (nW <<< 3).toNat = 8 * nN := by
    rw [BitVec.toNat_shiftLeft, h, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have e2 : ((nW <<< 3) + BitVec.ofNat 64 15).toNat = 8 * nN + 15 := by
    rw [BitVec.toNat_add, e1]; simp; omega
  have e3 : (((nW <<< 3) + BitVec.ofNat 64 15) >>> 4).toNat = (8 * nN + 15) / 16 := by
    rw [BitVec.toNat_ushiftRight, e2, Nat.shiftRight_eq_div_pow]
  have e4 : ((((nW <<< 3) + BitVec.ofNat 64 15) >>> 4) <<< 4).toNat = ((8 * nN + 15) / 16) * 16 := by
    rw [BitVec.toNat_shiftLeft, e3, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, e4]; simp; omega


/-- `pre_grow`(リストの累積。食う器は 1 つ)の入口: 作業領域を取り、累積を写して、仮引数をそこへ向ける。
`cp`/`cl` = 累積の先頭・長さの枠、`el` = 食う器の長さの枠、`d` = 1 回で伸びる個数 -/
def growPre (cp cl el d : Nat) : List I3 :=
  [I3.base (I2.base (I.ldr 9 cl)), I3.base (I2.base (I.ldr 10 el)), I3.base (I2.base (I.movi 11 d)),
   I3.base (I2.base (I.mul 10 10 11)), I3.base (I2.base (I.adds 9 9 10)), I3.base (I2.base (I.mov 10 9)),
   I3.lslI 9 9 3, I3.addI 9 9 15, I3.lsrI 9 9 4, I3.lslI 9 9 4, I3.addI 9 9 16, I3.subSp 9, I3.spAdd 12 16,
   I3.strN 10 12 8, I3.base (I2.base (I.ldr 0 cp)), I3.base (I2.base (I.ldr 1 cl)), I3.base (I2.base (I.movi 14 0))]

def growCode (cp cl el d : Nat) : Array I3 :=
  (growPre cp cl el d).toArray ++ copyLoop ++ #[I3.base (I2.base (I.str 12 cp))]

theorem growPre_len (cp cl el d : Nat) : (growPre cp cl el d).length = 17 := rfl

theorem growPre_nobr (cp cl el d : Nat) : ∀ i ∈ growPre cp cl el d, nobr i := by
  intro i hi
  simp [growPre] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [nobr]

theorem growA_size (cp cl el d : Nat) : (growPre cp cl el d).toArray.size = 17 := by
  simp [growPre_len]

theorem growCode_pre (cp cl el d : Nat) (k : Nat) (hk : k < 17) :
    (growCode cp cl el d)[k]? = (growPre cp cl el d)[k]? := by
  have hA := growA_size cp cl el d
  unfold growCode
  rw [Array.getElem?_append_left (by simp [hA, copyLoop_size]; omega), Array.getElem?_append_left (by omega)]
  simp

theorem growCode_loop (cp cl el d : Nat) (k : Nat) (x : I3) (h : copyLoop[k]? = some x) :
    (growCode cp cl el d)[17 + k]? = some x := by
  have hA := growA_size cp cl el d
  have hk : k < 6 := by
    cases Nat.lt_or_ge k 6 with
    | inl h' => exact h'
    | inr h' => rw [Array.getElem?_eq_none (by rw [copyLoop_size]; exact h')] at h; cases h
  unfold growCode
  rw [Array.getElem?_append_left (by simp [hA, copyLoop_size]; omega), Array.getElem?_append_right (by omega)]
  rw [hA, show 17 + k - 17 = k by omega]; exact h

theorem growCode_last (cp cl el d : Nat) : (growCode cp cl el d)[23]? = some (I3.base (I2.base (I.str 12 cp))) := by
  have hA := growA_size cp cl el d
  unfold growCode
  rw [Array.getElem?_append_right (by simp [hA, copyLoop_size])]
  simp [hA, copyLoop_size]


theorem growEntry_ok (P : Array I3) (b : Nat) (cp cl el d : Nat)
    (hP : ∀ k x, (growCode cp cl el d)[k]? = some x → P[b + k]? = some x)
    (x : HSt) (hpc : x.s.pc = b)
    (hn : (x.s.m cl).toNat + d * (x.s.m el).toNat < 2 ^ 50) (hd : d < 2 ^ 50)
    (hsa : (x.s.m cp).toNat % 8 = 0) (hsrc : x.sp.toNat ≤ (x.s.m cp).toNat)
    (hs : (x.s.m cp).toNat + 8 * (x.s.m cl).toNat < 2 ^ 64)
    (hsp : x.sp.toNat % 16 = 0) (hroom : 8 * ((x.s.m cl).toNat + d * (x.s.m el).toNat) + 32 ≤ x.sp.toNat) :
    ∃ y, Steps3 P x y ∧ y.s.pc = b + 24 ∧
      y.sp.toNat = x.sp.toNat - (((8 * ((x.s.m cl).toNat + d * (x.s.m el).toNat) + 15) / 16) * 16 + 16) ∧
      (y.s.m cp).toNat = y.sp.toNat + 16 ∧ (∀ i, i ≠ cp → y.s.m i = x.s.m i) ∧
      y.h ((y.sp.toNat + 16) / 8 - 1) = BitVec.ofNat 64 ((x.s.m cl).toNat + d * (x.s.m el).toNat) ∧
      (∀ j, j < (x.s.m cl).toNat → y.h ((y.sp.toNat + 16) / 8 + j) = x.h ((x.s.m cp).toNat / 8 + j)) ∧
      (∀ k, x.sp.toNat / 8 ≤ k → y.h k = x.h k) ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  obtain ⟨nN, hnN⟩ : ∃ nN, nN = (x.s.m cl).toNat + d * (x.s.m el).toNat := ⟨_, rfl⟩
  rw [← hnN] at hn hroom ⊢
  obtain ⟨x17, hx17⟩ : ∃ x17, x17 = runL (growPre cp cl el d) x := ⟨_, rfl⟩
  obtain ⟨g1, p1⟩ := runL_ok P b (growPre cp cl el d) x 0 (by simpa using hpc) (growPre_nobr cp cl el d)
    (fun k hk => by
      have hk' : k < 17 := by simpa [growPre_len] using hk
      have := hP k ((growPre cp cl el d)[k]) (by rw [growCode_pre cp cl el d k hk']; exact List.getElem?_eq_getElem hk)
      exact this)
  rw [← hx17] at g1 p1
  simp [growPre_len] at p1
  have fr12 : x17.s.r 12 = x.sp - (((((x.s.m cl + x.s.m el * BitVec.ofInt 64 d) <<< 3) + BitVec.ofNat 64 15) >>> 4 <<< 4) + BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := by
    rw [hx17]; rfl
  have fr0 : x17.s.r 0 = x.s.m cp := by rw [hx17]; rfl
  have fr1 : x17.s.r 1 = x.s.m cl := by rw [hx17]; rfl
  have fr14 : x17.s.r 14 = 0 := by rw [hx17]; rfl
  have fsp : x17.sp = x.sp - (((((x.s.m cl + x.s.m el * BitVec.ofInt 64 d) <<< 3) + BitVec.ofNat 64 15) >>> 4 <<< 4) + BitVec.ofNat 64 16) := by
    rw [hx17]; rfl
  have fm : x17.s.m = x.s.m := by rw [hx17]; rfl
  have fl : x17.s.lr = x.s.lr := by rw [hx17]; rfl
  have fk : x17.s.stk = x.s.stk := by rw [hx17]; rfl
  have fh : x17.h = fun k => if k = (x17.s.r 12 - BitVec.ofNat 64 8).toNat / 8 then (x.s.m cl + x.s.m el * BitVec.ofInt 64 d) else x.h k := by
    rw [hx17]; rfl
  have hEl : (x.s.m el * BitVec.ofInt 64 d).toNat = d * (x.s.m el).toNat := by
    have : BitVec.ofInt 64 (d : Int) = BitVec.ofNat 64 d := BitVec.ofInt_natCast ..
    have hd64 : d % 2 ^ 64 = d := Nat.mod_eq_of_lt (by omega)
    have hlt : d * (x.s.m el).toNat < 2 ^ 64 := by omega
    rw [this, BitVec.toNat_mul, BitVec.toNat_ofNat, hd64, Nat.mul_comm]
    exact Nat.mod_eq_of_lt hlt
  have hnW : (x.s.m cl + x.s.m el * BitVec.ofInt 64 d).toNat = nN := by
    rw [BitVec.toNat_add, hEl, hnN]; exact Nat.mod_eq_of_lt (by omega)
  have hB := bytes_w (x.s.m cl + x.s.m el * BitVec.ofInt 64 d) nN hnW hn
  obtain ⟨Bw, hBw⟩ : ∃ Bw : W, Bw = ((((x.s.m cl + x.s.m el * BitVec.ofInt 64 d) <<< 3) + BitVec.ofNat 64 15) >>> 4 <<< 4) + BitVec.ofNat 64 16 := ⟨_, rfl⟩
  rw [← hBw] at fsp fr12 hB
  have hBn : Bw.toNat = (8 * nN + 15) / 16 * 16 + 16 := hB
  have hspN : x17.sp.toNat = x.sp.toNat - Bw.toNat := by
    rw [fsp, BitVec.toNat_sub]; omega
  have hdst : (x17.s.r 12).toNat = x.sp.toNat - Bw.toNat + 16 := by
    rw [fr12, BitVec.toNat_add, BitVec.toNat_sub]
    simp
    omega
  have hlen : (x.s.m cl).toNat ≤ nN := by omega
  have hsrcW : x.s.m cp = x.s.m cp := rfl
  obtain ⟨y, gy, ypc, y14, yh1, yh2, ysp, ym, ylr, ystk, y0, y1, y12⟩ :=
    copyLoop_ok P (b + 17) (fun k x' hk => by
        have := hP (17 + k) x' (growCode_loop cp cl el d k x' hk)
        rw [← Nat.add_assoc] at this; exact this)
      (x.s.m cp) (x17.s.r 12) (x.s.m cl).toNat hsa (by rw [hdst]; omega) hs (by rw [hdst]; omega)
      (Or.inl (by rw [hdst]; omega)) _ x17 rfl (by rw [p1]) (by rw [fr14]; simp) fr0
      (by rw [fr1]; simp) rfl
  have g2 : Steps3 P y (step3 (I3.base (I2.base (I.str 12 cp))) y) :=
    Steps3.go' _ (b + 23) (by rw [ypc]) (by have := hP 23 _ (growCode_last cp cl el d); exact this) (Steps3.refl _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = step3 (I3.base (I2.base (I.str 12 cp))) y := ⟨_, rfl⟩
  rw [← hY] at g2
  have Yh : Y.h = y.h := by rw [hY]; rfl
  have Ysp : Y.sp = y.sp := by rw [hY]; rfl
  have Ym : ∀ i, Y.s.m i = if i = cp then y.s.r 12 else y.s.m i := by intro i; rw [hY]; rfl
  have Ylr : Y.s.lr = y.s.lr := by rw [hY]; rfl
  have Ystk : Y.s.stk = y.s.stk := by rw [hY]; rfl
  have Ypc : Y.s.pc = b + 24 := by rw [hY]; simp [step3, step2, step, ypc]
  have hd12 : (y.s.r 12).toNat = x.sp.toNat - Bw.toNat + 16 := by rw [y12, hdst]
  have hysp : y.sp.toNat = x.sp.toNat - Bw.toNat := by rw [ysp, hspN]
  have hnWw : x.s.m cl + x.s.m el * BitVec.ofInt 64 d = BitVec.ofNat 64 nN := by
    apply BitVec.eq_of_toNat_eq; rw [hnW]; simp; omega
  have hd8 : (x17.s.r 12 - BitVec.ofNat 64 8).toNat = x.sp.toNat - Bw.toNat + 8 := by
    rw [BitVec.toNat_sub, hdst]; simp; omega
  have hx17h : ∀ k, x17.h k = if k = (x.sp.toNat - Bw.toNat + 8) / 8 then BitVec.ofNat 64 nN else x.h k := by
    intro k; rw [fh]; simp only [hd8, hnWw]
  refine ⟨Y, g1.trans (gy.trans g2), Ypc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Ysp, hysp, hBn]
  · rw [Ym, if_pos rfl, Ysp, hd12, hysp]
  · intro i hi; rw [Ym, if_neg hi, ym, fm]
  · rw [Yh, Ysp, hysp]
    have hk : (x.sp.toNat - Bw.toNat + 16) / 8 - 1 = (x.sp.toNat - Bw.toNat + 8) / 8 := by omega
    rw [hk, yh2 _ (by intro j hj1 hj2; omega), hx17h]; simp
  · intro j hj
    rw [Yh, Ysp, hysp]
    have := yh1 j (by rw [fr14]; simp) hj
    rw [hdst] at this
    rw [this, hx17h]
    have hne : (x.s.m cp).toNat / 8 + j ≠ (x.sp.toNat - Bw.toNat + 8) / 8 := by omega
    rw [if_neg hne]
  · intro k hk
    rw [Yh, yh2 k (by intro j hj1 hj2; rw [hdst]; omega), hx17h]
    have hne : k ≠ (x.sp.toNat - Bw.toNat + 8) / 8 := by omega
    rw [if_neg hne]
  · rw [Ylr, ylr, fl]
  · rw [Ystk, ystk, fk]


/-! ### `fcodeA` との接続: 作業領域を取る関数の全体(I3)

`fcodeA` では `alloca` が見える状態を変えなかった。ここでは、入口の `alloca` を `growCode`(24 命令)に置き換えた
関数 `fcodeH` を I3 の列として組み、`growEntry_ok` と、本体 `B`(`I2` の列。`SirZT` の証明がそのまま使える)をつなぐ。
本体は `I2` の機械で動くので、I3 の列 `P` の `I2.base` でない位置(`growCode` の領域)には `jmp 自分` を置いた `I2` の写し `Q` を使い、
`lift2` で `Steps2 Q` の実行を `Steps3 P` の実行へ持ち上げる(`jmp 自分` は動けないので、領域の外で終わる実行はそこを通らない)。 -/

/-- 領域 `[g0, g1)` は I3 の命令(`jmp 自分` で埋めた写し)、それ以外は `I2.base` -/
theorem stuck2 (Q : Array I2) (g0 g1 : Nat) (hfill : ∀ k, g0 ≤ k → k < g1 → Q[k]? = some (I2.jmp k)) :
    ∀ (s s' : St), Steps2 Q s s' → g0 ≤ s.pc → s.pc < g1 → g0 ≤ s'.pc ∧ s'.pc < g1 := by
  intro s s' h
  induction h with
  | refl s => intro h1 h2; exact ⟨h1, h2⟩
  | step s s2 hlt hrest ih =>
      intro h1 h2
      have hk := hfill s.pc h1 h2
      have hq : Q[s.pc] = I2.jmp s.pc := by
        simpa [Array.getElem?_eq_getElem hlt] using hk
      rw [hq] at ih
      exact ih (by simp [step2]; omega) (by simp [step2]; omega)

theorem lift2 (P : Array I3) (Q : Array I2) (g0 g1 : Nat)
    (hfill : ∀ k, g0 ≤ k → k < g1 → Q[k]? = some (I2.jmp k))
    (hQ : ∀ k x, Q[k]? = some x → (g0 ≤ k ∧ k < g1) ∨ P[k]? = some (I3.base x)) :
    ∀ (s s' : St), Steps2 Q s s' → (s'.pc < g0 ∨ g1 ≤ s'.pc) → ∀ (h : Nat → W) (sp : W) (c : Bool) (hb : Nat → BitVec 8),
      Steps3 P ⟨s, h, sp, c, hb⟩ ⟨s', h, sp, c, hb⟩ := by
  intro s s' hs
  induction hs with
  | refl s => intro _ h sp c hb; exact Steps3.refl _
  | step s s2 hlt hrest ih =>
      intro hend h sp c hb
      have hout : s.pc < g0 ∨ g1 ≤ s.pc := by
        by_cases hin : g0 ≤ s.pc ∧ s.pc < g1
        · exfalso
          have hq : Q[s.pc] = I2.jmp s.pc := by
            simpa [Array.getElem?_eq_getElem hlt] using hfill s.pc hin.1 hin.2
          rw [hq] at hrest
          have := stuck2 Q g0 g1 hfill _ _ hrest (by simp [step2]; omega) (by simp [step2]; omega)
          omega
        · omega
      have hP := hQ s.pc Q[s.pc] (by simp [Array.getElem?_eq_getElem hlt])
      have hP' : P[s.pc]? = some (I3.base Q[s.pc]) := by
        rcases hP with hP | hP
        · omega
        · exact hP
      refine Steps3.go' (I3.base Q[s.pc]) s.pc rfl hP' ?_
      exact ih hend h sp c hb

/-- `pstore`: 仮引数をレジスタから枠へ(I3 の列の `I2.base (I.str k k)` の並び) -/
theorem pstore3_ok (P : Array I3) (b : Nat) :
    ∀ (n : Nat), (∀ i, i < n → P[b + i]? = some (I3.base (I2.base (I.str i i)))) →
    ∀ (x : HSt), x.s.pc = b →
      ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + n ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.r = x.s.r ∧
        (∀ k, k < n → y.s.m k = x.s.r k) ∧ (∀ j, n ≤ j → y.s.m j = x.s.m j) ∧
        y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  intro n
  induction n with
  | zero => intro _ x hx; exact ⟨x, Steps3.refl _, by simp [hx], rfl, rfl, rfl, by simp, by simp, rfl, rfl⟩
  | succ n ih =>
      intro hP x hx
      obtain ⟨y, hy, p1, h1, sp1, r1, m1, o1, l1, k1⟩ := ih (fun i hi => hP i (by omega)) x hx
      have g : Steps3 P y (step3 (I3.base (I2.base (I.str n n))) y) :=
        Steps3.go' _ (b + n) (by rw [p1]) (hP n (by omega)) (Steps3.refl _)
      refine ⟨_, hy.trans g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [step3, step2, step, p1]; omega
      · simp [step3, step2, step, h1]
      · simp [step3, step2, step, sp1]
      · simp [step3, step2, step, r1]
      · intro k hk
        by_cases hkn : k = n
        · subst hkn; simp [step3, step2, step, r1]
        · simp [step3, step2, step, hkn]; rw [m1 k (by omega)]
      · intro j hj
        have : j ≠ n := by omega
        simp [step3, step2, step, this]; exact o1 j (by omega)
      · simp [step3, step2, step, l1]
      · simp [step3, step2, step, k1]

theorem arr_left {α : Type} (A B : Array α) (k : Nat) (h : k < A.size) : (A ++ B)[k]? = A[k]? :=
  Array.getElem?_append_left h

theorem arr_right {α : Type} (A B : Array α) (k : Nat) : (A ++ B)[A.size + k]? = B[k]? := by
  rw [Array.getElem?_append_right (by omega)]; simp

def fcodeHE (n : Nat) : Array I3 := (#[I2.enter] ++ (pstore n).map I2.base).map I3.base

def fcodeHT (n : Nat) (B : Array I2) : Array I3 := (recEntry n ++ B ++ #[I2.leave, I2.ret]).map I3.base

theorem fcodeHE_size (n : Nat) : (fcodeHE n).size = 1 + n := by
  simp [fcodeHE, pstore_size] <;> omega

theorem fcodeHT_size (n : Nat) (B : Array I2) : (fcodeHT n B).size = (1 + n) + B.size + 2 := by
  simp [fcodeHT, recEntry_size] <;> omega

/-- 作業領域を取る関数(`pre_alloca`、I3): `enter`・仮引数の `str`・`growCode`・`b 本体`・`.rec` の入口・本体 `B`・`leave`・`ret`。
`a` は先頭の絶対位置。本体は位置 `a + 2n + 27`。 -/
def fcodeH (a n cp cl el d : Nat) (B : Array I2) : Array I3 :=
  fcodeHE n ++ growCode cp cl el d ++ #[I3.base (I2.jmp (a + 2 * n + 27))] ++ fcodeHT n B

theorem growCode_size24 (cp cl el d : Nat) : (growCode cp cl el d).size = 24 := by
  simp [growCode, copyLoop_size, growPre_len]

theorem fcodeH_E (a n cp cl el d : Nat) (B : Array I2) (k : Nat) (h : k < 1 + n) :
    (fcodeH a n cp cl el d B)[k]? = (fcodeHE n)[k]? := by
  have hs := growCode_size24 cp cl el d
  unfold fcodeH
  rw [arr_left _ _ _ (by simp [hs, fcodeHE_size]; omega), arr_left _ _ _ (by simp [hs, fcodeHE_size]; omega),
    arr_left _ _ _ (by simp [fcodeHE_size]; omega)]

theorem fcodeH_enter (a n cp cl el d : Nat) (B : Array I2) :
    (fcodeH a n cp cl el d B)[0]? = some (I3.base I2.enter) := by
  rw [fcodeH_E a n cp cl el d B 0 (by omega)]
  simp [fcodeHE, Array.getElem?_append]

theorem fcodeH_pstore (a n cp cl el d : Nat) (B : Array I2) (i : Nat) (hi : i < n) :
    (fcodeH a n cp cl el d B)[1 + i]? = some (I3.base (I2.base (I.str i i))) := by
  have hp : ∀ n, ∀ i (hi : i < n), (pstore n)[i]? = some (I.str i i) := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
        intro i hi
        simp only [pstore, Array.getElem?_append, pstore_size]
        by_cases h : i < n
        · simp [h, ih i h]
        · have : i = n := by omega
          subst this; simp
  rw [fcodeH_E a n cp cl el d B (1 + i) (by omega)]
  have h1 : (fcodeHE n)[1 + i]? = ((pstore n).map I2.base)[i]?.map I3.base := by
    simp [fcodeHE, Array.getElem?_append, Array.getElem?_map]
  rw [h1]
  simp [Array.getElem?_map, hp n i hi]

theorem fcodeH_grow (a n cp cl el d : Nat) (B : Array I2) (k : Nat) (x : I3) (h : (growCode cp cl el d)[k]? = some x) :
    (fcodeH a n cp cl el d B)[1 + n + k]? = some x := by
  have hs := growCode_size24 cp cl el d
  have hk : k < 24 := by
    cases Nat.lt_or_ge k 24 with
    | inl h' => exact h'
    | inr h' => rw [Array.getElem?_eq_none (by rw [hs]; exact h')] at h; cases h
  unfold fcodeH
  rw [arr_left _ _ _ (by simp [hs, fcodeHE_size]; omega), arr_left _ _ _ (by simp [hs, fcodeHE_size]; omega)]
  have := arr_right (fcodeHE n) (growCode cp cl el d) k
  rw [fcodeHE_size] at this
  rw [this]; exact h

theorem fcodeH_jmp (a n cp cl el d : Nat) (B : Array I2) :
    (fcodeH a n cp cl el d B)[1 + n + 24]? = some (I3.base (I2.jmp (a + 2 * n + 27))) := by
  have hs := growCode_size24 cp cl el d
  unfold fcodeH
  rw [arr_left _ _ _ (by simp [hs, fcodeHE_size] <;> omega)]
  have := arr_right (fcodeHE n ++ growCode cp cl el d) #[I3.base (I2.jmp (a + 2 * n + 27))] 0
  rw [Array.size_append, hs, fcodeHE_size, Nat.add_zero] at this
  rw [this]; simp

theorem fcodeH_T (a n cp cl el d : Nat) (B : Array I2) (k : Nat) :
    (fcodeH a n cp cl el d B)[1 + n + 24 + 1 + k]? = (fcodeHT n B)[k]? := by
  have hs := growCode_size24 cp cl el d
  unfold fcodeH
  have := arr_right (fcodeHE n ++ growCode cp cl el d ++ #[I3.base (I2.jmp (a + 2 * n + 27))]) (fcodeHT n B) k
  rw [Array.size_append, Array.size_append, hs, fcodeHE_size] at this
  simp only [Array.size_singleton] at this
  exact this

theorem fcodeHT_body (n : Nat) (B : Array I2) (k : Nat) (hk : k < B.size) :
    (fcodeHT n B)[(1 + n) + k]? = some (I3.base B[k]) := by
  have hr := recEntry_size n
  simp only [fcodeHT, Array.getElem?_map]
  have : (recEntry n ++ B ++ #[I2.leave, I2.ret])[(1 + n) + k]? = some B[k] := by
    rw [arr_left _ _ _ (by simp [hr]; omega)]
    have := arr_right (recEntry n) B k
    rw [hr] at this; rw [this]; simp [hk]
  rw [this]; rfl

theorem fcodeHT_leave (n : Nat) (B : Array I2) : (fcodeHT n B)[(1 + n) + B.size]? = some (I3.base I2.leave) := by
  have hr := recEntry_size n
  simp only [fcodeHT, Array.getElem?_map]
  have := arr_right (recEntry n ++ B) #[I2.leave, I2.ret] 0
  rw [Array.size_append, hr, Nat.add_zero] at this
  rw [this]; rfl

theorem fcodeHT_ret (n : Nat) (B : Array I2) : (fcodeHT n B)[(1 + n) + B.size + 1]? = some (I3.base I2.ret) := by
  have hr := recEntry_size n
  simp only [fcodeHT, Array.getElem?_map]
  have := arr_right (recEntry n ++ B) #[I2.leave, I2.ret] 1
  rw [Array.size_append, hr] at this
  rw [this]; rfl

/-- 作業領域を取る関数(`fcodeH`)の入口の契約。`fcodeA_ok_at` と同じ形(結果・枠・`lr`・フレームが元のまま)に、器の確保
(`sp` が `((8n+15)/16)×16+16` 下がる)を足したもの。本体 `B` は `I2` の機械で動く(`Q` はその写し。`growCode` の領域は `jmp 自分`)。
枠の `cp` の番は、作業領域を指すので、本体の前提から除く。`leave` のあとの `mov sp, x29`(`sp` を戻す)はこの模型の外で、
`Z.sp` は確保したままの値。 -/
theorem fcodeH_ok_at (a n cp cl el d : Nat) (B : Array I2) (P : Array I3) (Q : Array I2)
    (hG : ∀ (k : Nat) (x : I3), (fcodeH a n cp cl el d B)[k]? = some x → P[a + k]? = some x)
    (hfill : ∀ k, a + 1 + n ≤ k → k < a + 1 + n + 24 → Q[k]? = some (I2.jmp k))
    (hQP : ∀ (k : Nat) (x : I2), Q[k]? = some x → (a + 1 + n ≤ k ∧ k < a + 1 + n + 24) ∨ P[k]? = some (I3.base x))
    (hPQ : ∀ (k : Nat) (x : I2), P[k]? = some (I3.base x) → (k < a + 1 + n ∨ a + 1 + n + 24 ≤ k) → Q[k]? = some x)
    (hcl : cl < n) (hel : el < n) (hcp : cp < n)
    (R : Nat → Option Int) (res : Option Int)
    (hbody : ∀ s : St, s.pc = a + 2 * n + 27 → (∀ k < n, k ≠ cp → s.m k = encode (R k)) →
      (∃ p : Nat, p < 2 ^ 62 ∧ s.m cp = encode (some (p : Int))) →
      (∀ (k : Nat) (x : I2), B[k]? = some x → Q[a + 2 * n + 27 + k]? = some x) →
      ∃ s', Steps2 Q s s' ∧ s'.pc = a + 2 * n + 27 + B.size ∧ s'.r 0 = encode res ∧ s'.stk = s.stk)
    (x : HSt) (hs : x.s.pc = a) (hr : ∀ k < n, k ≠ cp → x.s.r k = encode (R k))
    (hn : (x.s.r cl).toNat + d * (x.s.r el).toNat < 2 ^ 50) (hd : d < 2 ^ 50)
    (hsa : (x.s.r cp).toNat % 8 = 0) (hsrc : x.sp.toNat ≤ (x.s.r cp).toNat)
    (hs64 : (x.s.r cp).toNat + 8 * (x.s.r cl).toNat < 2 ^ 64)
    (hsp : x.sp.toNat % 16 = 0) (hroom : 8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) + 32 ≤ x.sp.toNat)
    (hsp62 : x.sp.toNat + 16 < 2 ^ 62) :
    ∃ Z : HSt, Steps3 P x Z ∧ Z.s.pc = x.s.lr ∧ Z.s.r 0 = encode res ∧ Z.s.m = x.s.m ∧ Z.s.lr = x.s.lr ∧
      Z.s.stk = x.s.stk ∧
      Z.sp.toNat = x.sp.toNat - (((8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) + 15) / 16) * 16 + 16) := by
  -- enter
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.base I2.enter) x := ⟨_, rfl⟩
  have g1 : Steps3 P x x1 := by
    rw [hx1]; exact Steps3.go' _ a hs (by simpa using hG 0 _ (fcodeH_enter a n cp cl el d B)) (Steps3.refl _)
  have x1pc : x1.s.pc = a + 1 := by simp [hx1, step3, step2, hs]
  have x1r : x1.s.r = x.s.r := by simp [hx1, step3, step2]
  have x1h : x1.h = x.h := by simp [hx1, step3]
  have x1sp : x1.sp = x.sp := by simp [hx1, step3]
  have x1k : x1.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by simp [hx1, step3, step2]
  have x1l : x1.s.lr = x.s.lr := by simp [hx1, step3, step2]
  -- 仮引数の str
  obtain ⟨y1, g2, y1pc, y1h, y1sp, y1r, y1m, _, y1l, y1k⟩ := pstore3_ok P (a + 1) n (fun i hi => by
      have := hG (1 + i) _ (fcodeH_pstore a n cp cl el d B i hi)
      simpa [Nat.add_assoc] using this) x1 x1pc
  have mcl : y1.s.m cl = x.s.r cl := by rw [y1m cl hcl, x1r]
  have mel : y1.s.m el = x.s.r el := by rw [y1m el hel, x1r]
  have mcp : y1.s.m cp = x.s.r cp := by rw [y1m cp hcp, x1r]
  -- growCode
  obtain ⟨y, g3, ypc, ysp, ymcp, ymo, _, _, _, yl, yk⟩ := growEntry_ok P (a + 1 + n) cp cl el d
    (fun k x' hk => by
      have := hG (1 + n + k) x' (fcodeH_grow a n cp cl el d B k x' hk)
      simpa [Nat.add_assoc] using this)
    y1 (by rw [y1pc]) (by rw [mcl, mel]; exact hn) hd (by rw [mcp]; exact hsa) (by rw [mcp, y1sp, x1sp]; exact hsrc)
    (by rw [mcp, mcl]; exact hs64) (by rw [y1sp, x1sp]; exact hsp) (by rw [mcl, mel, y1sp, x1sp]; exact hroom)
  rw [mcl, mel, y1sp, x1sp] at ysp
  -- jmp 本体へ
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = step3 (I3.base (I2.jmp (a + 2 * n + 27))) y := ⟨_, rfl⟩
  have g4 : Steps3 P y y2 := by
    rw [hy2]
    exact Steps3.go' _ (a + (1 + n + 24)) (by rw [ypc]; omega) (hG (1 + n + 24) _ (fcodeH_jmp a n cp cl el d B)) (Steps3.refl _)
  have y2pc : y2.s.pc = a + 2 * n + 27 := by simp [hy2, step3, step2]
  have y2m : y2.s.m = y.s.m := by simp [hy2, step3, step2]
  have y2k : y2.s.stk = y.s.stk := by simp [hy2, step3, step2]
  have y2sp : y2.sp = y.sp := by simp [hy2, step3]
  have y2l : y2.s.lr = y.s.lr := by simp [hy2, step3, step2]
  -- 本体
  obtain ⟨s', hbs, bpc, br0, bk⟩ := hbody y2.s y2pc (by
      intro k hk hkc
      rw [y2m, ymo k hkc, y1m k hk, x1r]; exact hr k hk hkc)
    ⟨(y.s.m cp).toNat, by rw [ymcp]; omega, by
      rw [y2m]
      show y.s.m cp = BitVec.ofInt 64 (((y.s.m cp).toNat : Nat) : Int)
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
    (fun k x' hk => by
      have hlt : k < B.size := by
        cases Nat.lt_or_ge k B.size with
        | inl h => exact h
        | inr h => simp [Array.getElem?_eq_none h] at hk
      have h1 := hG (1 + n + 24 + 1 + ((1 + n) + k)) _ (by
        rw [fcodeH_T a n cp cl el d B]
        exact fcodeHT_body n B k hlt)
      have h2 : B[k] = x' := by simpa [Array.getElem?_eq_getElem hlt] using hk
      subst h2
      have e : a + (1 + n + 24 + 1 + ((1 + n) + k)) = a + 2 * n + 27 + k := by omega
      rw [e] at h1
      exact hPQ _ _ h1 (by omega))
  have g5 := lift2 P Q (a + 1 + n) (a + 1 + n + 24) hfill hQP y2.s s' hbs (by omega) y2.h y2.sp y2.c y2.hb
  -- leave
  have spk : s'.stk = (x.s.m, x.s.lr) :: x.s.stk := by rw [bk, y2k, yk, y1k, x1k]
  obtain ⟨u, hu⟩ : ∃ u : HSt, u = ⟨s', y2.h, y2.sp, y2.c, y2.hb⟩ := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = step3 (I3.base I2.leave) u := ⟨_, rfl⟩
  have g6 : Steps3 P u u2 := by
    rw [hu2]
    exact Steps3.go' _ (a + (1 + n + 24 + 1 + ((1 + n) + B.size))) (by rw [hu]; simp [bpc]; omega) (hG (1 + n + 24 + 1 + ((1 + n) + B.size)) _ (by
      rw [fcodeH_T a n cp cl el d B]; exact fcodeHT_leave n B)) (Steps3.refl _)
  have u2s : u2.s = { s' with pc := s'.pc + 1, m := x.s.m, lr := x.s.lr, stk := x.s.stk } := by
    simp [hu2, hu, step3, step2, spk]
  have u2pc : u2.s.pc = a + (1 + n + 24 + 1 + ((1 + n) + B.size + 1)) := by
    rw [u2s]; simp [bpc]; omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = step3 (I3.base I2.ret) u2 := ⟨_, rfl⟩
  have g7 : Steps3 P u2 Z := by
    rw [hZ]
    exact Steps3.go' _ _ u2pc (hG (1 + n + 24 + 1 + ((1 + n) + B.size + 1)) _ (by
      rw [fcodeH_T a n cp cl el d B]; exact fcodeHT_ret n B)) (Steps3.refl _)
  refine ⟨Z, g1.trans (g2.trans (g3.trans (g4.trans ((by rw [← hu] at g5; exact g5 : Steps3 P y2 u).trans (g6.trans g7))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hZ, step3, step2, u2s]
  · simp [hZ, step3, step2, u2s, br0]
  · simp [hZ, step3, step2, u2s]
  · simp [hZ, step3, step2, u2s]
  · simp [hZ, step3, step2, u2s]
  · simp [hZ, step3, hu2, hu, y2sp]; omega

/-- 累積の枠 `cp` を作業領域の位置(Int として見える値 `p`)に差し替えた環境 -/
def updCp (ρ : Nat → Option Int) (cp p : Nat) : Nat → Option Int := fun j => if j = cp then some (p : Int) else ρ j

/-- **`fcodeH` の本体として自分への末尾呼びのループ(`loopCode`)を載せる**(`selftailA_fn_ok` の作業領域版)。
累積の枠 `cp` は作業領域の位置が入っていて、ループの Int の式は読まない(読んでも結果は変わらない)ので、
`updCp` で枠 `cp` に `p`(`< 2^62`)を置いた環境で、止まる条件 `LDom` と結果 `LΦ` が `p` によらない(`hD`・`hres`)ことを仮定する。
`loop_ok` を `Q`(`growCode` の領域を `jmp 自分` で埋めた `I2` の写し)の上で使い、`fcodeH_ok_at` へ渡す。 -/
theorem selftailH_fn_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (Q : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 Q s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (v : E) (as : List E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2 ∧ v.arOk ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (a cp cl el d : Nat) (P : Array I3)
    (hG : ∀ (k : Nat) (x : I3), (fcodeH a as.length cp cl el d (loopCode nov tgt c v as (a + 2 * as.length + 27)))[k]? = some x → P[a + k]? = some x)
    (hfill : ∀ k, a + 1 + as.length ≤ k → k < a + 1 + as.length + 24 → Q[k]? = some (I2.jmp k))
    (hQP : ∀ (k : Nat) (x : I2), Q[k]? = some x → (a + 1 + as.length ≤ k ∧ k < a + 1 + as.length + 24) ∨ P[k]? = some (I3.base x))
    (hPQ : ∀ (k : Nat) (x : I2), P[k]? = some (I3.base x) → (k < a + 1 + as.length ∨ a + 1 + as.length + 24 ≤ k) → Q[k]? = some x)
    (hcl : cl < as.length) (hel : el < as.length) (hcp : cp < as.length)
    (k : Nat) (vs : List (Option Int)) (hlen : vs.length = as.length) (hall : ∀ w ∈ vs, ∃ z, w = some z) (hin : ∀ w ∈ vs, InR w)
    (res0 : Option Int)
    (hD : ∀ p : Nat, p < 2 ^ 62 → LDom Φ Dom c v as k (updCp (envOf vs) cp p))
    (hres : ∀ p : Nat, p < 2 ^ 62 → LΦ Φ c v as k (updCp (envOf vs) cp p) = res0)
    (x : HSt) (hs : x.s.pc = a) (hr : ∀ j (h : j < vs.length), j ≠ cp → x.s.r j = encode vs[j])
    (hn : (x.s.r cl).toNat + d * (x.s.r el).toNat < 2 ^ 50) (hd : d < 2 ^ 50)
    (hsa : (x.s.r cp).toNat % 8 = 0) (hsrc : x.sp.toNat ≤ (x.s.r cp).toNat)
    (hs64 : (x.s.r cp).toNat + 8 * (x.s.r cl).toNat < 2 ^ 64)
    (hsp : x.sp.toNat % 16 = 0) (hroom : 8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) + 32 ≤ x.sp.toNat)
    (hsp62 : x.sp.toNat + 16 < 2 ^ 62) :
    ∃ Z : HSt, Steps3 P x Z ∧ Z.s.pc = x.s.lr ∧ Z.s.r 0 = encode res0 ∧ Z.s.m = x.s.m ∧ Z.s.lr = x.s.lr ∧
      Z.s.stk = x.s.stk ∧
      Z.sp.toNat = x.sp.toNat - (((8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) + 15) / 16) * 16 + 16) := by
  refine fcodeH_ok_at a as.length cp cl el d _ P Q hG hfill hQP hPQ hcl hel hcp (envOf vs) res0 ?_ x hs ?_ hn hd hsa hsrc hs64 hsp hroom hsp62
  · intro s' hs' hm ⟨p, hp, hcp'⟩ hGB
    have hM : (p : Int) ≤ M := by unfold M; have : (2 : Int) ^ 62 ≤ 2 ^ 63 - 1 := by decide
                                  have h2 : (p : Int) < 2 ^ 62 := by exact_mod_cast hp
                                  omega
    obtain ⟨u, hu, pu, ru, ku⟩ := loop_ok nov Φ Dom hΦ hnov1 hnov tgt ar Q hcall c v as hc hcv hv has (a + 2 * as.length + 27) hGB
      k (updCp (envOf vs) cp p)
      (fun j => by
        unfold updCp; by_cases hj : j = cp
        · simp [hj]; intro z hz; cases hz; unfold InR at *; constructor <;> omega
        · simp [hj]; exact envOf_inR_gen vs hin j)
      (fun j => by
        unfold updCp; by_cases hj : j = cp
        · exact ⟨p, by simp [hj]⟩
        · simp [hj]; exact envOf_some vs j)
      s' (hD p hp) hs'
      (fun j hj => by
        unfold updCp; by_cases hjc : j = cp
        · subst hjc; simpa using hcp'
        · simp [hjc]; exact hm j hj hjc)
    exact ⟨u, hu, pu, by rw [ru, hres p hp], ku⟩
  · intro j hj hjc
    have hj' : j < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
    have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
    rw [this]; exact hr j hj' hjc

/-- `P` の `I2` の写し: 領域 `[g0, g1)` は `jmp 自分`、ほかは `I2.base` を外した命令(`I3` の命令が領域の外にあれば `jmp 自分`) -/
def shadowQ (P : Array I3) (g0 g1 : Nat) : Array I2 :=
  P.mapIdx (fun k i => if g0 ≤ k ∧ k < g1 then I2.jmp k else match i with | .base j => j | _ => I2.jmp k)

theorem shadowQ_get (P : Array I3) (g0 g1 k : Nat) :
    (shadowQ P g0 g1)[k]? = (P[k]?).map (fun i => if g0 ≤ k ∧ k < g1 then I2.jmp k else match i with | .base j => j | _ => I2.jmp k) := by
  simp [shadowQ, Array.getElem?_mapIdx]

/-- 領域の外が `I2.base` だけの `I3` の列 `P` の写しは、`fcodeH_ok_at` の `Q` の条件を満たす -/
theorem shadowQ_spec (P : Array I3) (g0 g1 : Nat) (hlen : g1 ≤ P.size)
    (hnb : ∀ (k : Nat) (i : I3), P[k]? = some i → ¬ (g0 ≤ k ∧ k < g1) → ∃ j, i = I3.base j) :
    (∀ k, g0 ≤ k → k < g1 → (shadowQ P g0 g1)[k]? = some (I2.jmp k)) ∧
    (∀ (k : Nat) (x : I2), (shadowQ P g0 g1)[k]? = some x → (g0 ≤ k ∧ k < g1) ∨ P[k]? = some (I3.base x)) ∧
    (∀ (k : Nat) (x : I2), P[k]? = some (I3.base x) → (k < g0 ∨ g1 ≤ k) → (shadowQ P g0 g1)[k]? = some x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k h1 h2
    rw [shadowQ_get, Array.getElem?_eq_getElem (by omega)]
    simp [h1, h2]
  · intro k x hx
    rw [shadowQ_get] at hx
    by_cases hin : g0 ≤ k ∧ k < g1
    · exact Or.inl hin
    · right
      cases hP : P[k]? with
      | none => simp [hP] at hx
      | some i =>
          obtain ⟨j, rfl⟩ := hnb k i hP hin
          simp [hP, hin] at hx
          rw [← hx]
  · intro k x hx hout
    rw [shadowQ_get, hx]
    have : ¬ (g0 ≤ k ∧ k < g1) := by omega
    simp [this]

/-! ### ループの中の append(`commit_grow`)

`sign_asm.py` の自分への末尾呼びで、累積(リスト。語の並び)の末尾へ `k` 個の要素を足す部分: 実引数の評価(要素を枠の `te+i` へ)のあと、
`t1 = ptr`・`t2 = len + k`(setup)、入る個数の検査(`ldr x10,[x9,#-8]; cmp x11,x10; b.hi 溢れ`)、末尾へ書く(`commit`)、
仮引数 `ps`(ptr)・`ps+1`(len)の更新(moves)。枠の番号は `ps`・`pl`・`t1`・`t2`・`te+i`。 -/

def bb (i : I) : I3 := I3.base (I2.base i)

def appSetup (ps pl k t1 t2 : Nat) : List I3 :=
  [bb (I.ldr 0 ps), bb (I.ldr 1 pl), I3.addI 1 1 k, bb (I.str 0 t1), bb (I.str 1 t2)]

def appGuard (ps pl k : Nat) : List I3 :=
  [bb (I.ldr 9 ps), I3.ldrN 10 9 8, bb (I.ldr 11 pl), I3.addI 11 11 k, I3.cmpH 11 10]

def appPre (ps pl : Nat) : List I3 :=
  [bb (I.ldr 10 ps), bb (I.ldr 11 pl), I3.lslI 11 11 3, I3.addR 10 10 11]

def commitL (te : Nat) : Nat → List I3
  | 0 => []
  | k + 1 => commitL te k ++ [bb (I.ldr 9 (te + k)), I3.strP 9 10 (8 * k)]

def appMoves (ps pl t1 t2 : Nat) : List I3 :=
  [bb (I.ldr 9 t1), bb (I.str 9 ps), bb (I.ldr 9 t2), bb (I.str 9 pl)]

theorem commitL_length (te k : Nat) : (commitL te k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [commitL, ih]; omega

theorem commitL_nobr (te k : Nat) : ∀ i ∈ commitL te k, nobr i := by
  induction k with
  | zero => simp [commitL]
  | succ k ih =>
      intro i hi
      simp [commitL] at hi
      rcases hi with hi | rfl | rfl
      · exact ih i hi
      · simp [bb, nobr]
      · simp [nobr]

theorem runL_append (l1 l2 : List I3) (x : HSt) : runL (l1 ++ l2) x = runL l2 (runL l1 x) := by
  simp [runL, List.foldl_append]

/-- 書く部分: 末尾 `E`(語の番地。8 の倍数)から `k` 語へ、枠の `te+i` を書く -/
theorem commitL_facts (te : Nat) :
    ∀ (k : Nat) (x : HSt) (E : W), x.s.r 10 = E → E.toNat % 8 = 0 → E.toNat + 8 * k < 2 ^ 64 →
      (runL (commitL te k) x).s.pc = x.s.pc + 2 * k ∧ (runL (commitL te k) x).s.r 10 = E ∧
      (runL (commitL te k) x).s.m = x.s.m ∧ (runL (commitL te k) x).s.lr = x.s.lr ∧
      (runL (commitL te k) x).s.stk = x.s.stk ∧ (runL (commitL te k) x).sp = x.sp ∧ (runL (commitL te k) x).c = x.c ∧
      (∀ w, (runL (commitL te k) x).h w =
        if E.toNat / 8 ≤ w ∧ w < E.toNat / 8 + k then x.s.m (te + (w - E.toNat / 8)) else x.h w) := by
  intro k
  induction k with
  | zero =>
      intro x E h10 _ _
      simp [commitL, runL]
      exact ⟨h10, fun w a b => by omega⟩
  | succ k ih =>
      intro x E h10 hE hlt
      obtain ⟨p1, r1, m1, l1, k1, sp1, c1, hh1⟩ := ih x E h10 hE (by omega)
      obtain ⟨y, hy⟩ : ∃ y, y = runL (commitL te k) x := ⟨_, rfl⟩
      rw [← hy] at p1 r1 m1 l1 k1 sp1 c1 hh1
      have hrun : runL (commitL te (k + 1)) x = step3 (I3.strP 9 10 (8 * k)) (step3 (bb (I.ldr 9 (te + k))) y) := by
        rw [commitL, runL_append, ← hy]; simp [runL]
      rw [hrun]
      have e1 : (E + BitVec.ofNat 64 (8 * k)).toNat = E.toNat + 8 * k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by simp [step3, bb, step2, step, St.set, p1]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [step3, bb, step2, step, St.set, r1]
      · simp [step3, bb, step2, step, St.set, m1]
      · simp [step3, bb, step2, step, St.set, l1]
      · simp [step3, bb, step2, step, St.set, k1]
      · simp [step3, bb, step2, step, St.set, sp1]
      · simp [step3, bb, step2, step, St.set, c1]
      · intro w
        obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step3 (bb (I.ldr 9 (te + k))) y := ⟨_, rfl⟩
        rw [← hu1] at hrun ⊢
        have hr : u1.s.r 10 = E := by rw [hu1]; simp [step3, bb, step2, step, St.set, r1]
        have hr9 : u1.s.r 9 = x.s.m (te + k) := by rw [hu1]; simp [step3, bb, step2, step, St.set, m1]
        have hh : u1.h = y.h := by rw [hu1]; rfl
        have hfin : (step3 (I3.strP 9 10 (8 * k)) u1).h w =
            if w = (u1.s.r 10 + BitVec.ofNat 64 (8 * k)).toNat / 8 then u1.s.r 9 else u1.h w := rfl
        rw [hfin, hr, hr9, e1, hh, hh1 w]
        by_cases hw : w = (E.toNat + 8 * k) / 8
        · have hk8 : (E.toNat + 8 * k) / 8 = E.toNat / 8 + k := by omega
          have h1 : E.toNat / 8 ≤ w := by omega
          have h2 : w < E.toNat / 8 + (k + 1) := by omega
          rw [if_pos hw, if_pos ⟨h1, h2⟩]
          have : w - E.toNat / 8 = k := by omega
          rw [this]
        · rw [if_neg hw]
          by_cases hin : E.toNat / 8 ≤ w ∧ w < E.toNat / 8 + k
          · rw [if_pos hin, if_pos (by omega)]
          · rw [if_neg hin, if_neg (by omega)]

theorem appSetup_facts (ps pl k t1 t2 : Nat) (x : HSt) :
    (runL (appSetup ps pl k t1 t2) x).s.pc = x.s.pc + 5 ∧
    (runL (appSetup ps pl k t1 t2) x).s.m = (fun j => if j = t2 then x.s.m pl + BitVec.ofNat 64 k
        else if j = t1 then x.s.m ps else x.s.m j) ∧
    (runL (appSetup ps pl k t1 t2) x).h = x.h ∧ (runL (appSetup ps pl k t1 t2) x).sp = x.sp ∧
    (runL (appSetup ps pl k t1 t2) x).c = x.c ∧ (runL (appSetup ps pl k t1 t2) x).s.lr = x.s.lr ∧
    (runL (appSetup ps pl k t1 t2) x).s.stk = x.s.stk := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [appSetup, runL, step3, bb, step2, step, St.set]

theorem appGuard_facts (ps pl k : Nat) (x : HSt) (h8 : 8 ≤ (x.s.m ps).toNat) (h64 : (x.s.m ps).toNat < 2 ^ 64) :
    (runL (appGuard ps pl k) x).s.pc = x.s.pc + 5 ∧
    (runL (appGuard ps pl k) x).s.r 10 = x.h (((x.s.m ps).toNat - 8) / 8) ∧
    (runL (appGuard ps pl k) x).s.r 11 = x.s.m pl + BitVec.ofNat 64 k ∧
    (runL (appGuard ps pl k) x).c = decide ((x.h (((x.s.m ps).toNat - 8) / 8)).toNat < (x.s.m pl + BitVec.ofNat 64 k).toNat) ∧
    (runL (appGuard ps pl k) x).s.m = x.s.m ∧ (runL (appGuard ps pl k) x).h = x.h ∧ (runL (appGuard ps pl k) x).sp = x.sp ∧
    (runL (appGuard ps pl k) x).s.lr = x.s.lr ∧ (runL (appGuard ps pl k) x).s.stk = x.s.stk := by
  have hsub : (x.s.m ps - BitVec.ofNat 64 8).toNat = (x.s.m ps).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hmod : (18446744073709551608 + (x.s.m ps).toNat) % 18446744073709551616 = (x.s.m ps).toNat - 8 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [appGuard, runL, step3, bb, step2, step, St.set, hmod]

theorem appPre_facts (ps pl : Nat) (x : HSt) :
    (runL (appPre ps pl) x).s.pc = x.s.pc + 4 ∧
    (runL (appPre ps pl) x).s.r 10 = x.s.m ps + (x.s.m pl <<< 3) ∧
    (runL (appPre ps pl) x).s.m = x.s.m ∧ (runL (appPre ps pl) x).h = x.h ∧ (runL (appPre ps pl) x).sp = x.sp ∧
    (runL (appPre ps pl) x).c = x.c ∧ (runL (appPre ps pl) x).s.lr = x.s.lr ∧ (runL (appPre ps pl) x).s.stk = x.s.stk := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [appPre, runL, step3, bb, step2, step, St.set]

theorem appMoves_facts (ps pl t1 t2 : Nat) (x : HSt) (h1 : t1 ≠ ps) (h2 : t2 ≠ pl) (h3 : ps ≠ pl) (h4 : t1 ≠ pl) (h5 : t2 ≠ ps) :
    (runL (appMoves ps pl t1 t2) x).s.pc = x.s.pc + 4 ∧
    (runL (appMoves ps pl t1 t2) x).s.m = (fun j => if j = pl then x.s.m t2 else if j = ps then x.s.m t1 else x.s.m j) ∧
    (runL (appMoves ps pl t1 t2) x).h = x.h ∧ (runL (appMoves ps pl t1 t2) x).sp = x.sp ∧
    (runL (appMoves ps pl t1 t2) x).s.lr = x.s.lr ∧ (runL (appMoves ps pl t1 t2) x).s.stk = x.s.stk := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [appMoves, runL, step3, bb, step2, step, St.set]
  funext j
  by_cases hp : j = pl <;> by_cases hq : j = ps <;> simp [hp, hq, h1, h2, h3, h4, h5]

/-- ループの 1 回の累積の append 全体: setup・検査・`b.hi 溢れ`・末尾の計算・書き・仮引数の更新 -/
def appendCode (ps pl k t1 t2 te o : Nat) : List I3 :=
  appSetup ps pl k t1 t2 ++ (appGuard ps pl k ++ ([I3.bhi o] ++ (appPre ps pl ++ (commitL te k ++ appMoves ps pl t1 t2))))

theorem appendCode_length (ps pl k t1 t2 te o : Nat) : (appendCode ps pl k t1 t2 te o).length = 19 + 2 * k := by
  simp [appendCode, appSetup, appGuard, appPre, appMoves, commitL_length]; omega

theorem seg_of {L : List I3} {P : Array I3} {b : Nat} (hP : ∀ i (hi : i < L.length), P[b + i]? = some L[i])
    (A S Z : List I3) (hL : L = A ++ (S ++ Z)) : ∀ i (hi : i < S.length), P[b + A.length + i]? = some S[i] := by
  intro i hi
  subst hL
  have := hP (A.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this]
  simp [List.getElem_append_right, hi]

theorem append_nobr : (∀ i ∈ appSetup ps pl k t1 t2, nobr i) ∧ (∀ i ∈ appGuard ps pl k, nobr i) ∧
    (∀ i ∈ appPre ps pl, nobr i) ∧ (∀ i ∈ appMoves ps pl t1 t2, nobr i) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i hi
  · simp [appSetup] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [bb, nobr]
  · simp [appGuard] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [bb, nobr]
  · simp [appPre] at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [bb, nobr]
  · simp [appMoves] at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [bb, nobr]

/-- ループの中の append(`commit_grow`)の契約。累積の器 `ptr`(枠 `ps`)・長さ `len`(枠 `pl`)・入る個数 `x.h (ptr/8 - 1)`、足す `k` 個の要素は
枠の `te+i`。入らなければ(`cap < len + k`)`bhi` で溢れの行き先(`b + 10 + o`)へ、`h`・`sp`・`lr`・フレームは元のまま。入れば、語 `ptr/8 + len + i`
に要素が書かれ(ほかの語は元のまま)、仮引数の `ps`(ptr)は元のまま、`pl`(len)は `len + k` になる。 -/
theorem append_ok (P : Array I3) (b ps pl k t1 t2 te o : Nat)
    (hP : ∀ i (hi : i < (appendCode ps pl k t1 t2 te o).length), P[b + i]? = some (appendCode ps pl k t1 t2 te o)[i])
    (x : HSt) (hpc : x.s.pc = b)
    (h1 : t1 ≠ ps) (h2 : t2 ≠ pl) (h3 : ps ≠ pl) (h4 : t1 ≠ pl) (h5 : t2 ≠ ps) (h12 : t1 ≠ t2)
    (hte : ∀ i, i < k → te + i ≠ t1 ∧ te + i ≠ t2)
    (hal : (x.s.m ps).toNat % 8 = 0) (h8 : 8 ≤ (x.s.m ps).toNat)
    (hlen : (x.s.m pl).toNat + k < 2 ^ 50) (hptr : (x.s.m ps).toNat + 8 * ((x.s.m pl).toNat + k) < 2 ^ 64) :
    ∃ y : HSt, Steps3 P x y ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk ∧
      (∀ j, j ≠ t1 → j ≠ t2 → j ≠ ps → j ≠ pl → y.s.m j = x.s.m j) ∧
      (((x.h (((x.s.m ps).toNat - 8) / 8)).toNat < (x.s.m pl).toNat + k ∧ y.s.pc = b + 10 + o ∧ y.h = x.h) ∨
       ((x.s.m pl).toNat + k ≤ (x.h (((x.s.m ps).toNat - 8) / 8)).toNat ∧ y.s.pc = b + 19 + 2 * k ∧
        (∀ w, y.h w = if (x.s.m ps).toNat / 8 + (x.s.m pl).toNat ≤ w ∧ w < (x.s.m ps).toNat / 8 + (x.s.m pl).toNat + k
          then x.s.m (te + (w - ((x.s.m ps).toNat / 8 + (x.s.m pl).toNat))) else x.h w) ∧
        y.s.m ps = x.s.m ps ∧ y.s.m pl = x.s.m pl + BitVec.ofNat 64 k)) := by
  have hC := appendCode_length ps pl k t1 t2 te o
  obtain ⟨hnS, hnG, hnP, hnM⟩ := (append_nobr (ps := ps) (pl := pl) (k := k) (t1 := t1) (t2 := t2))
  have hSegS := seg_of hP [] (appSetup ps pl k t1 t2)
    (appGuard ps pl k ++ ([I3.bhi o] ++ (appPre ps pl ++ (commitL te k ++ appMoves ps pl t1 t2)))) (by simp [appendCode])
  have hSegG := seg_of hP (appSetup ps pl k t1 t2) (appGuard ps pl k)
    ([I3.bhi o] ++ (appPre ps pl ++ (commitL te k ++ appMoves ps pl t1 t2))) (by simp [appendCode])
  have hSegB := seg_of hP (appSetup ps pl k t1 t2 ++ appGuard ps pl k) [I3.bhi o]
    (appPre ps pl ++ (commitL te k ++ appMoves ps pl t1 t2)) (by simp [appendCode])
  have hSegP := seg_of hP (appSetup ps pl k t1 t2 ++ appGuard ps pl k ++ [I3.bhi o]) (appPre ps pl)
    (commitL te k ++ appMoves ps pl t1 t2) (by simp [appendCode])
  have hSegC := seg_of hP (appSetup ps pl k t1 t2 ++ appGuard ps pl k ++ [I3.bhi o] ++ appPre ps pl) (commitL te k)
    (appMoves ps pl t1 t2) (by simp [appendCode])
  have hSegM := seg_of hP (appSetup ps pl k t1 t2 ++ appGuard ps pl k ++ [I3.bhi o] ++ appPre ps pl ++ commitL te k)
    (appMoves ps pl t1 t2) [] (by simp [appendCode])
  have lS : (appSetup ps pl k t1 t2).length = 5 := rfl
  have lG : (appGuard ps pl k).length = 5 := rfl
  have lP : (appPre ps pl).length = 4 := rfl
  have lM : (appMoves ps pl t1 t2).length = 4 := rfl
  have lC := commitL_length te k
  -- setup
  obtain ⟨gS, pS⟩ := runL_ok P b (appSetup ps pl k t1 t2) x 0 (by simpa using hpc) hnS (fun i hi => by
    have := hSegS i hi; simpa using this)
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = runL (appSetup ps pl k t1 t2) x := ⟨_, rfl⟩
  rw [← hy1] at gS pS
  simp only [lS, Nat.add_zero, Nat.zero_add] at pS
  obtain ⟨s1p, s1m, s1h, s1sp, s1c, s1l, s1k⟩ := appSetup_facts ps pl k t1 t2 x
  rw [← hy1] at s1p s1m s1h s1sp s1c s1l s1k
  have m1ps : y1.s.m ps = x.s.m ps := by rw [s1m]; simp [h5.symm, h1.symm]
  have m1pl : y1.s.m pl = x.s.m pl := by rw [s1m]; simp [h2.symm, h4.symm]
  have h64 : (x.s.m ps).toNat < 2 ^ 64 := (x.s.m ps).isLt
  -- 検査
  obtain ⟨gG, pG⟩ := runL_ok P b (appGuard ps pl k) y1 5 (by rw [s1p]; omega) hnG (fun i hi => by
    have := hSegG i hi; simp only [lS] at this
    rw [show b + 5 + i = b + 5 + i from rfl]; exact this)
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = runL (appGuard ps pl k) y1 := ⟨_, rfl⟩
  rw [← hy2] at gG pG
  rw [lG] at pG
  obtain ⟨s2p, s2r10, s2r11, s2c, s2m, s2h, s2sp, s2l, s2k⟩ := appGuard_facts ps pl k y1 (by rw [m1ps]; exact h8) (by rw [m1ps]; exact h64)
  rw [← hy2] at s2p s2r10 s2r11 s2c s2m s2h s2sp s2l s2k
  rw [m1ps, s1h] at s2r10 s2c
  rw [m1pl] at s2r11 s2c
  have hkW : (x.s.m pl + BitVec.ofNat 64 k).toNat = (x.s.m pl).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hkW] at s2c
  -- b.hi
  obtain ⟨y3, hy3⟩ : ∃ y3, y3 = step3 (I3.bhi o) y2 := ⟨_, rfl⟩
  have g3 : Steps3 P y2 y3 := by
    rw [hy3]
    exact Steps3.go' _ (b + 10) (by rw [pG]) (by
      have := hSegB 0 (by simp)
      simp only [List.length_append, lS, lG] at this
      simpa [Nat.add_assoc] using this) (Steps3.refl _)
  have y3sp : y3.sp = x.sp := by rw [hy3]; cases hcc : y2.c <;> simp [step3, hcc, s2sp, s1sp]
  have y3l : y3.s.lr = x.s.lr := by rw [hy3]; cases hcc : y2.c <;> simp [step3, hcc, s2l, s1l]
  have y3k : y3.s.stk = x.s.stk := by rw [hy3]; cases hcc : y2.c <;> simp [step3, hcc, s2k, s1k]
  have y3m' : y3.s.m = y1.s.m := by rw [hy3]; cases hcc : y2.c <;> simp [step3, hcc, s2m]
  by_cases hov : (x.h (((x.s.m ps).toNat - 8) / 8)).toNat < (x.s.m pl).toNat + k
  · have hc : y2.c = true := by rw [s2c]; simp [hov]
    refine ⟨y3, gS.trans (gG.trans g3), y3sp, y3l, y3k, ?_, Or.inl ⟨hov, ?_, ?_⟩⟩
    · intro j a b c d; rw [y3m', s1m]; simp [a, b]
    · rw [hy3]; simp [step3, hc, pG]
    · rw [hy3]; simp [step3, hc, s2h, s1h]
  · have hc : y2.c = false := by rw [s2c]; simp; omega
    have y3pc : y3.s.pc = b + 11 := by rw [hy3]; simp [step3, hc, pG]
    have y3m : y3.s.m = y1.s.m := by rw [hy3]; simp [step3, hc, s2m]
    have y3h : y3.h = x.h := by rw [hy3]; simp [step3, hc, s2h, s1h]
    -- 末尾の計算
    obtain ⟨gP, pP⟩ := runL_ok P b (appPre ps pl) y3 11 (by rw [y3pc]) hnP (fun i hi => by
      have := hSegP i hi; simp only [List.length_append, List.length_singleton, lS, lG] at this
      rw [show b + 11 + i = b + (5 + 5 + 1) + i by omega]; exact this)
    obtain ⟨y4, hy4⟩ : ∃ y4, y4 = runL (appPre ps pl) y3 := ⟨_, rfl⟩
    rw [← hy4] at gP pP
    rw [lP] at pP
    obtain ⟨s4p, s4r10, s4m, s4h, s4sp, s4c, s4l, s4k⟩ := appPre_facts ps pl y3
    rw [← hy4] at s4p s4r10 s4m s4h s4sp s4c s4l s4k
    rw [y3m, m1ps, m1pl] at s4r10
    have hshl : (x.s.m pl <<< 3).toNat = (x.s.m pl).toNat * 8 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hE : (y4.s.r 10).toNat = (x.s.m ps).toNat + 8 * (x.s.m pl).toNat := by
      rw [s4r10, BitVec.toNat_add, hshl]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    -- 書く
    obtain ⟨gC, pC⟩ := runL_ok P b (commitL te k) y4 15 (by rw [s4p, y3pc]) (commitL_nobr te k) (fun i hi => by
      have := hSegC i hi; simp only [List.length_append, List.length_singleton, lS, lG, lP] at this
      rw [show b + 15 + i = b + (5 + 5 + 1 + 4) + i by omega]; exact this)
    obtain ⟨cp, cr, cm, cl, ck, csp, cc, chh⟩ := commitL_facts te k y4 (y4.s.r 10) rfl (by omega) (by omega)
    obtain ⟨y5, hy5⟩ : ∃ y5, y5 = runL (commitL te k) y4 := ⟨_, rfl⟩
    rw [← hy5] at gC pC cp cr cm cl ck csp cc chh
    rw [lC] at pC
    -- 仮引数の更新
    obtain ⟨gM, pM⟩ := runL_ok P b (appMoves ps pl t1 t2) y5 (15 + 2 * k) (by rw [cp, s4p, y3pc]; omega) hnM (fun i hi => by
      have := hSegM i hi; simp only [List.length_append, List.length_singleton, lS, lG, lP, lC] at this
      rw [show b + (15 + 2 * k) + i = b + (5 + 5 + 1 + 4 + 2 * k) + i by omega]; exact this)
    obtain ⟨y6, hy6⟩ : ∃ y6, y6 = runL (appMoves ps pl t1 t2) y5 := ⟨_, rfl⟩
    rw [← hy6] at gM pM
    rw [lM] at pM
    obtain ⟨s6p, s6m, s6h, s6sp, s6l, s6k⟩ := appMoves_facts ps pl t1 t2 y5 h1 h2 h3 h4 h5
    rw [← hy6] at s6p s6m s6h s6sp s6l s6k
    have y5m : y5.s.m = y1.s.m := by rw [cm, s4m, y3m]
    refine ⟨y6, gS.trans (gG.trans (g3.trans (gP.trans (gC.trans gM)))), ?_, ?_, ?_, ?_, Or.inr ⟨by omega, ?_, ?_, ?_, ?_⟩⟩
    · rw [s6sp, csp, s4sp, y3sp]
    · rw [s6l, cl, s4l, y3l]
    · rw [s6k, ck, s4k, y3k]
    · intro j a b c d; rw [s6m, y5m, s1m]; simp [a, b, c, d]
    · rw [s6p, cp, s4p, y3pc]; omega
    · intro w
      rw [s6h, chh w, hE, s4h, y3h]
      have e8 : ((x.s.m ps).toNat + 8 * (x.s.m pl).toNat) / 8 = (x.s.m ps).toNat / 8 + (x.s.m pl).toNat := by omega
      rw [e8]
      by_cases hw : (x.s.m ps).toNat / 8 + (x.s.m pl).toNat ≤ w ∧ w < (x.s.m ps).toNat / 8 + (x.s.m pl).toNat + k
      · rw [if_pos hw, if_pos hw]
        have hi : w - ((x.s.m ps).toNat / 8 + (x.s.m pl).toNat) < k := by omega
        obtain ⟨ha, hb⟩ := hte _ hi
        rw [s4m, y3m, s1m]; simp [ha, hb]
      · rw [if_neg hw, if_neg hw]
    · rw [s6m, y5m, s1m]
      simp [h3, h12]
    · rw [s6m, y5m, s1m]
      simp

/-- 累積(語の並び `L`)の不変条件: 器の先頭 `ptr`(枠 `ps`、8 の倍数)の語 `ptr/8 + i` が `L[i]`、長さの枠 `pl` が `L.length` -/
def AccInv (x : HSt) (ps pl : Nat) (L : List W) : Prop :=
  (x.s.m ps).toNat % 8 = 0 ∧ 8 ≤ (x.s.m ps).toNat ∧ (x.s.m pl).toNat = L.length ∧
    ∀ i (hi : i < L.length), x.h ((x.s.m ps).toNat / 8 + i) = L[i]

/-- 1 回の append が不変条件を保つ: 入る(`len + k ≤ cap`)なら、器の内容は `L ++ vs`、入る個数の語・`ptr` はそのまま -/
theorem append_inv (P : Array I3) (b ps pl k t1 t2 te o : Nat)
    (hP : ∀ i (hi : i < (appendCode ps pl k t1 t2 te o).length), P[b + i]? = some (appendCode ps pl k t1 t2 te o)[i])
    (x : HSt) (hpc : x.s.pc = b)
    (h1 : t1 ≠ ps) (h2 : t2 ≠ pl) (h3 : ps ≠ pl) (h4 : t1 ≠ pl) (h5 : t2 ≠ ps) (h12 : t1 ≠ t2)
    (hte : ∀ i, i < k → te + i ≠ t1 ∧ te + i ≠ t2)
    (L vs : List W) (hvs : vs.length = k) (hel : ∀ i (hi : i < vs.length), x.s.m (te + i) = vs[i])
    (hacc : AccInv x ps pl L)
    (hlen : L.length + k < 2 ^ 50) (hptr : (x.s.m ps).toNat + 8 * (L.length + k) < 2 ^ 64)
    (hcap : L.length + k ≤ (x.h ((x.s.m ps).toNat / 8 - 1)).toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 19 + 2 * k ∧ AccInv y ps pl (L ++ vs) ∧
      y.s.m ps = x.s.m ps ∧ y.h ((x.s.m ps).toNat / 8 - 1) = x.h ((x.s.m ps).toNat / 8 - 1) ∧
      y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk ∧
      (∀ j, j ≠ t1 → j ≠ t2 → j ≠ ps → j ≠ pl → y.s.m j = x.s.m j) := by
  obtain ⟨hal, h8, hlenL, hcont⟩ := hacc
  have hc8 : ((x.s.m ps).toNat - 8) / 8 = (x.s.m ps).toNat / 8 - 1 := by omega
  obtain ⟨y, g, ysp, yl, yk, yfr, hcase⟩ := append_ok P b ps pl k t1 t2 te o hP x hpc h1 h2 h3 h4 h5 h12 hte hal h8
    (by omega) (by omega)
  rcases hcase with ⟨hov, _, _⟩ | ⟨_, ypc, yh, ymps, ympl⟩
  · exfalso; rw [hc8] at hov; omega
  · have hkW : (x.s.m pl + BitVec.ofNat 64 k).toNat = (x.s.m pl).toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨y, g, ypc, ⟨?_, ?_, ?_, ?_⟩, ymps, ?_, ysp, yl, yk, yfr⟩
    · rw [ymps]; exact hal
    · rw [ymps]; exact h8
    · rw [ympl, hkW]; simp [hlenL, hvs]
    · intro i hi
      rw [ymps, yh]
      by_cases hiL : i < L.length
      · have hw : ¬ ((x.s.m ps).toNat / 8 + (x.s.m pl).toNat ≤ (x.s.m ps).toNat / 8 + i ∧
            (x.s.m ps).toNat / 8 + i < (x.s.m ps).toNat / 8 + (x.s.m pl).toNat + k) := by omega
        rw [if_neg hw, hcont i hiL]
        simp [List.getElem_append_left, hiL]
      · have hv : i - L.length < vs.length := by simp at hi; omega
        have hw : ((x.s.m ps).toNat / 8 + (x.s.m pl).toNat ≤ (x.s.m ps).toNat / 8 + i ∧
            (x.s.m ps).toNat / 8 + i < (x.s.m ps).toNat / 8 + (x.s.m pl).toNat + k) := by simp at hi; omega
        rw [if_pos hw]
        have e : (x.s.m ps).toNat / 8 + i - ((x.s.m ps).toNat / 8 + (x.s.m pl).toNat) = i - L.length := by omega
        rw [e, hel _ hv]
        rw [List.getElem_append_right (Nat.not_lt.mp hiL)]
    · rw [yh]
      have : ¬ ((x.s.m ps).toNat / 8 + (x.s.m pl).toNat ≤ (x.s.m ps).toNat / 8 - 1 ∧
          (x.s.m ps).toNat / 8 - 1 < (x.s.m ps).toNat / 8 + (x.s.m pl).toNat + k) := by omega
      rw [if_neg this]

/-- 追加される要素の並び(第 `j0` 回から `r` 回ぶん) -/
def accs (vs : Nat → List W) : Nat → Nat → List W
  | _, 0 => []
  | j0, r + 1 => vs j0 ++ accs vs (j0 + 1) r

/-- `r` 回のループ: 各回で append のコードを走り(`Steps3 P`)、次の回の要素の評価(`refill`。要素の枠 `te+i` を書き換えるだけ。
実引数の評価・条件・`b entry` は `SirZT` の `loop_ok` の側で示してあり、ここでは仮定)を挟む -/
def iterR (P : Array I3) (refill : Nat → HSt → HSt) : Nat → Nat → HSt → HSt → Prop
  | 0, _, x, w => w = x
  | r + 1, j, x, w => ∃ z, Steps3 P x z ∧ iterR P refill r (j + 1) (refill (j + 1) z) w

/-- ループの中の append: `r` 回のあと、器の内容は `L ++ (各回の要素)`。入る個数・桁あふれの余地があれば、どの回も入る -/
theorem append_rounds (P : Array I3) (b ps pl k t1 t2 te o : Nat)
    (hP : ∀ i (hi : i < (appendCode ps pl k t1 t2 te o).length), P[b + i]? = some (appendCode ps pl k t1 t2 te o)[i])
    (h1 : t1 ≠ ps) (h2 : t2 ≠ pl) (h3 : ps ≠ pl) (h4 : t1 ≠ pl) (h5 : t2 ≠ ps) (h12 : t1 ≠ t2)
    (hte : ∀ i, i < k → te + i ≠ t1 ∧ te + i ≠ t2)
    (vs : Nat → List W) (hvs : ∀ j, (vs j).length = k) (refill : Nat → HSt → HSt)
    (hrefill : ∀ j (z : HSt), z.s.pc = b + 19 + 2 * k →
      (refill j z).s.pc = b ∧ (refill j z).h = z.h ∧ (refill j z).sp = z.sp ∧ (refill j z).s.lr = z.s.lr ∧
      (refill j z).s.stk = z.s.stk ∧ (refill j z).s.m ps = z.s.m ps ∧ (refill j z).s.m pl = z.s.m pl ∧
      ∀ i (hi : i < (vs j).length), (refill j z).s.m (te + i) = (vs j)[i]) :
    ∀ (r j0 : Nat) (x : HSt) (L : List W), x.s.pc = b → AccInv x ps pl L →
      (∀ i (hi : i < (vs j0).length), x.s.m (te + i) = (vs j0)[i]) →
      L.length + r * k < 2 ^ 50 → (x.s.m ps).toNat + 8 * (L.length + r * k) < 2 ^ 64 →
      L.length + r * k ≤ (x.h ((x.s.m ps).toNat / 8 - 1)).toNat →
      ∃ w, iterR P refill r j0 x w ∧ w.s.pc = b ∧ AccInv w ps pl (L ++ accs vs j0 r) := by
  intro r
  induction r with
  | zero =>
      intro j0 x L hpc hacc _ _ _ _
      exact ⟨x, rfl, hpc, by simpa [accs] using hacc⟩
  | succ r ih =>
      intro j0 x L hpc hacc hel hl hp hc
      have hkk : (r + 1) * k = r * k + k := by rw [Nat.succ_mul]
      obtain ⟨y, g, ypc, yacc, ymps, ycap, ysp, yl, yk, _⟩ := append_inv P b ps pl k t1 t2 te o hP x hpc h1 h2 h3 h4 h5 h12 hte
        L (vs j0) (hvs j0) hel hacc (by rw [hkk] at hl; omega) (by rw [hkk] at hp; omega) (by rw [hkk] at hc; omega)
      obtain ⟨rpc, rh, rsp, rl, rk, rps, rpl, rel⟩ := hrefill (j0 + 1) y (by rw [ypc])
      obtain ⟨hal', h8', hlen', hcont'⟩ := yacc
      have hacc' : AccInv (refill (j0 + 1) y) ps pl (L ++ vs j0) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [rps, ymps]; exact hacc.1
        · rw [rps, ymps]; exact hacc.2.1
        · rw [rpl]; exact hlen'
        · intro i hi; rw [rps, rh]; exact hcont' i hi
      have hlen2 : (L ++ vs j0).length = L.length + k := by simp [hvs]
      obtain ⟨w, hw, wpc, wacc⟩ := ih (j0 + 1) (refill (j0 + 1) y) (L ++ vs j0) rpc hacc' rel
        (by rw [hlen2]; rw [hkk] at hl; omega) (by rw [hlen2, rps, ymps]; rw [hkk] at hp; omega)
        (by
          rw [hlen2, rps, rh, ymps, ycap]
          rw [hkk] at hc; omega)
      refine ⟨w, ⟨y, g, hw⟩, wpc, ?_⟩
      simpa [accs, List.append_assoc] using wacc

/-! ### 文字列と輪

文字列の領域はバイト単位の `hb`(`ldrS`/`strS`。ascii は `ldrb/strb`、utf32 は `ldr w/str w, lsl #2`。リトルエンディアン)、リストの語は `h`。
別の領域として扱う。 -/

theorem rdb_lt (hb : Nat → BitVec 8) : ∀ (w p : Nat), rdb hb p w < 256 ^ w := by
  intro w
  induction w with
  | zero => intro p; simp [rdb]
  | succ w ih =>
      intro p
      have h1 := ih (p + 1)
      have h2 := (hb p).isLt
      have h3 : 256 ^ (w + 1) = 256 ^ w * 256 := Nat.pow_succ ..
      simp only [rdb]
      omega

theorem rdb_byte (hb : Nat → BitVec 8) : ∀ (w p j : Nat), j < w → rdb hb p w / 256 ^ j % 256 = (hb (p + j)).toNat := by
  intro w
  induction w with
  | zero => intro p j hj; omega
  | succ w ih =>
      intro p j hj
      have h2 := (hb p).isLt
      cases j with
      | zero => simp only [rdb]; simp; omega
      | succ j =>
          have e : 256 ^ (j + 1) = 256 * 256 ^ j := by rw [Nat.pow_succ]; omega
          have e2 : (hb p).toNat + 256 * rdb hb (p + 1) w = (hb p).toNat + 256 * rdb hb (p + 1) w := rfl
          have e3 : ((hb p).toNat + 256 * rdb hb (p + 1) w) / 256 = rdb hb (p + 1) w := by omega
          simp only [rdb]
          rw [e, ← Nat.div_div_eq_div_mul, e3]
          have := ih (p + 1) j (by omega)
          rw [this]
          congr 2; omega

/-- 読んだ数をそのまま書き戻すと、元と同じバイトが並ぶ -/
theorem wrb_rdb (hb : Nat → BitVec 8) (s d w : Nat) (j : Nat) (hj : j < w) :
    wrb hb d w (rdb hb s w) (d + j) = hb (s + j) := by
  unfold wrb
  rw [if_pos (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have : d + j - d = j := by omega
  rw [this]
  have := rdb_byte hb w s j hj
  simpa using this

theorem addr_nat (a i : W) (sh n : Nat) (hi : i.toNat = n) (hb : a.toNat + n * 2 ^ sh < 2 ^ 64) :
    (a + (i <<< sh)).toNat = a.toNat + n * 2 ^ sh := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hi, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]


/-! ### 文字列の写し(`pre_grow` の文字列のループ): ascii は `ldrb/strb`(sh = 0)、utf32 は `ldr w/str w, lsl #2`(sh = 2) -/

def copyLoopS (sh : Nat) : Array I3 :=
  #[I3.cmpU 14 1, I3.bhs 5, I3.ldrS sh 3 0 14, I3.strS sh 3 12 14, I3.addI 14 14 1, I3.base (I2.bk 5)]

theorem copyLoopS_size (sh : Nat) : (copyLoopS sh).size = 6 := rfl

theorem copyLoopS_ok (P : Array I3) (b : Nat) (sh w : Nat) (hw : 2 ^ sh = w) (hw0 : 0 < w)
    (hP : ∀ k x, (copyLoopS sh)[k]? = some x → P[b + k]? = some x)
    (src dst : W) (len : Nat)
    (hs : src.toNat + len * w < 2 ^ 64) (hd : dst.toNat + len * w < 2 ^ 64)
    (hdis : dst.toNat + len * w ≤ src.toNat ∨ src.toNat + len * w ≤ dst.toNat) (hrd : w ≤ 8) :
    ∀ (m : Nat) (x : HSt), len - (x.s.r 14).toNat = m → x.s.pc = b → (x.s.r 14).toNat ≤ len →
      x.s.r 0 = src → x.s.r 1 = BitVec.ofNat 64 len → x.s.r 12 = dst →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + 6 ∧ (y.s.r 14).toNat = len ∧
        (∀ j, (x.s.r 14).toNat * w ≤ j → j < len * w → y.hb (dst.toNat + j) = x.hb (src.toNat + j)) ∧
        (∀ k, (∀ j, (x.s.r 14).toNat * w ≤ j → j < len * w → k ≠ dst.toNat + j) → y.hb k = x.hb k) ∧
        y.h = x.h ∧ y.sp = x.sp ∧ y.s.m = x.s.m ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk ∧ y.s.r 0 = src ∧ y.s.r 1 = BitVec.ofNat 64 len ∧
        y.s.r 12 = dst := by
  intro m
  induction m with
  | zero =>
      intro x hm hpc hle h0 h1 h12
      have hi : (x.s.r 14).toNat = len := by omega
      have hl64 : len < 2 ^ 64 := by
        have : len ≤ len * w := Nat.le_mul_of_pos_right len hw0
        omega
      have hlt1 : (x.s.r 1).toNat = len := by rw [h1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
      have g1 : Steps3 P x (step3 (I3.cmpU 14 1) x) :=
        Steps3.go' (I3.cmpU 14 1) b hpc (by simpa using hP 0 _ (by simp [copyLoopS])) (Steps3.refl _)
      obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.cmpU 14 1) x := ⟨_, rfl⟩
      have c1 : x1.c = true := by simp [hx1, step3, hlt1, hi]
      have p1 : x1.s.pc = b + 1 := by simp [hx1, step3, hpc]
      have s1 : x1.s.r = x.s.r := by simp [hx1, step3]
      rw [← hx1] at g1
      obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.bhs 5) x1 := ⟨_, rfl⟩
      have g2 : Steps3 P x1 x2 := by
        rw [hx2]; exact Steps3.go' (I3.bhs 5) (b + 1) p1 (by simpa using hP 1 _ (by simp [copyLoopS])) (Steps3.refl _)
      have hx1h : x1.h = x.h := by simp [hx1, step3]
      have hx1b : x1.hb = x.hb := by simp [hx1, step3]
      have hx2e : x2 = { x1 with s := { x1.s with pc := x1.s.pc + 5 } } := by rw [hx2]; simp [step3, c1]
      have e1m : x1.s.m = x.s.m := by simp [hx1, step3]
      have e1l : x1.s.lr = x.s.lr := by simp [hx1, step3]
      have e1k : x1.s.stk = x.s.stk := by simp [hx1, step3]
      have e1s : x1.sp = x.sp := by simp [hx1, step3]
      refine ⟨x2, g1.trans g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hx2e, p1]
      · simp [hx2e, s1, hi]
      · intro j hj1 hj2; rw [hi] at hj1; omega
      · intro k _; simp [hx2e, hx1b]
      · simp [hx2e, hx1h]
      · simp [hx2e, e1s]
      · simp [hx2e, e1m]
      · simp [hx2e, e1l]
      · simp [hx2e, e1k]
      · simp [hx2e, s1, h0]
      · simp [hx2e, s1, h1]
      · simp [hx2e, s1, h12]
  | succ m ih =>
      intro x hm hpc hle h0 h1 h12
      have hl64 : len < 2 ^ 64 := by
        have : len ≤ len * w := Nat.le_mul_of_pos_right len hw0
        omega
      have hlt1 : (x.s.r 1).toNat = len := by rw [h1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
      have hilt : (x.s.r 14).toNat < len := by omega
      obtain ⟨i, hi⟩ : ∃ i, i = (x.s.r 14).toNat := ⟨_, rfl⟩
      have hiw : (i + 1) * w = i * w + w := by rw [Nat.add_mul]; simp
      have hlw : (i + 1) * w ≤ len * w := Nat.mul_le_mul_right w (by omega : i + 1 ≤ len)
      have g1 : Steps3 P x (step3 (I3.cmpU 14 1) x) :=
        Steps3.go' (I3.cmpU 14 1) b hpc (by simpa using hP 0 _ (by simp [copyLoopS])) (Steps3.refl _)
      obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.cmpU 14 1) x := ⟨_, rfl⟩
      have c1 : x1.c = false := by simp [hx1, step3, hlt1]; omega
      have p1 : x1.s.pc = b + 1 := by simp [hx1, step3, hpc]
      have f1r : x1.s.r = x.s.r := by simp [hx1, step3]
      have f1h : x1.h = x.h := by simp [hx1, step3]
      have f1b : x1.hb = x.hb := by simp [hx1, step3]
      have f1sp : x1.sp = x.sp := by simp [hx1, step3]
      have f1m : x1.s.m = x.s.m := by simp [hx1, step3]
      have f1l : x1.s.lr = x.s.lr := by simp [hx1, step3]
      have f1k : x1.s.stk = x.s.stk := by simp [hx1, step3]
      rw [← hx1] at g1
      obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.bhs 5) x1 := ⟨_, rfl⟩
      have g2 : Steps3 P x1 x2 := by
        rw [hx2]; exact Steps3.go' (I3.bhs 5) (b + 1) p1 (by simpa using hP 1 _ (by simp [copyLoopS])) (Steps3.refl _)
      have hx2e : x2 = { x1 with s := { x1.s with pc := x1.s.pc + 1 } } := by rw [hx2]; simp [step3, c1]
      have p2 : x2.s.pc = b + 2 := by simp [hx2e, p1]
      have f2r : x2.s.r = x.s.r := by simp [hx2e, f1r]
      have f2h : x2.h = x.h := by simp [hx2e, f1h]
      have f2b : x2.hb = x.hb := by simp [hx2e, f1b]
      have f2sp : x2.sp = x.sp := by simp [hx2e, f1sp]
      have f2m : x2.s.m = x.s.m := by simp [hx2e, f1m]
      have f2l : x2.s.lr = x.s.lr := by simp [hx2e, f1l]
      have f2k : x2.s.stk = x.s.stk := by simp [hx2e, f1k]
      obtain ⟨x3, hx3⟩ : ∃ x3, x3 = step3 (I3.ldrS sh 3 0 14) x2 := ⟨_, rfl⟩
      have g3 : Steps3 P x2 x3 := by
        rw [hx3]; exact Steps3.go' (I3.ldrS sh 3 0 14) (b + 2) p2 (by simpa using hP 2 _ (by simp [copyLoopS])) (Steps3.refl _)
      have hiw' : i * w ≤ len * w := Nat.mul_le_mul_right w (by omega)
      have hadr : (x.s.r 0 + (x.s.r 14 <<< sh)).toNat = src.toNat + i * w := by
        have := addr_nat (x.s.r 0) (x.s.r 14) sh i hi.symm (by rw [h0, hw]; omega)
        rw [this, h0, hw]
      have p3 : x3.s.pc = b + 3 := by simp [hx3, step3, p2]
      have f3h : x3.h = x.h := by simp [hx3, step3, f2h]
      have f3b : x3.hb = x.hb := by simp [hx3, step3, f2b]
      have f3sp : x3.sp = x.sp := by simp [hx3, step3, f2sp]
      have f3m : x3.s.m = x.s.m := by simp [hx3, step3, f2m]
      have f3l : x3.s.lr = x.s.lr := by simp [hx3, step3, f2l]
      have f3k : x3.s.stk = x.s.stk := by simp [hx3, step3, f2k]
      have r3 : x3.s.r 3 = BitVec.ofNat 64 (rdb x.hb (src.toNat + i * w) w) := by
        have e : x3.s.r 3 = BitVec.ofNat 64 (rdb x2.hb (x2.s.r 0 + (x2.s.r 14 <<< sh)).toNat (2 ^ sh)) := by
          rw [hx3]; rfl
        rw [e, f2r, f2b, hadr, hw]
      have s3 : ∀ j, j ≠ 3 → x3.s.r j = x.s.r j := by
        intro j hj; simp [hx3, step3, St.set, f2r, hj]
      have hr3n : (x3.s.r 3).toNat = rdb x.hb (src.toNat + i * w) w := by
        rw [r3, BitVec.toNat_ofNat]
        apply Nat.mod_eq_of_lt
        have := rdb_lt x.hb w (src.toNat + i * w)
        have h256 : 256 ^ w ≤ 256 ^ 8 := Nat.pow_le_pow_right (by omega) hrd
        have : (256 : Nat) ^ 8 ≤ 2 ^ 64 := by decide
        omega
      obtain ⟨x4, hx4⟩ : ∃ x4, x4 = step3 (I3.strS sh 3 12 14) x3 := ⟨_, rfl⟩
      have g4 : Steps3 P x3 x4 := by
        rw [hx4]; exact Steps3.go' (I3.strS sh 3 12 14) (b + 3) p3 (by simpa using hP 3 _ (by simp [copyLoopS])) (Steps3.refl _)
      have hadr2 : (x3.s.r 12 + (x3.s.r 14 <<< sh)).toNat = dst.toNat + i * w := by
        rw [s3 12 (by omega), s3 14 (by omega), h12]
        have := addr_nat dst (x.s.r 14) sh i hi.symm (by rw [hw]; omega)
        rw [this, hw]
      have f4b : ∀ k, x4.hb k = wrb x.hb (dst.toNat + i * w) w (rdb x.hb (src.toNat + i * w) w) k := by
        intro k; simp only [hx4, step3, hadr2, hw, f3b, hr3n]
      have p4 : x4.s.pc = b + 4 := by simp [hx4, step3, p3]
      have f4r : x4.s.r = x3.s.r := by simp [hx4, step3]
      have f4h : x4.h = x.h := by simp [hx4, step3, f3h]
      have f4sp : x4.sp = x.sp := by simp [hx4, step3, f3sp]
      have f4m : x4.s.m = x.s.m := by simp [hx4, step3, f3m]
      have f4l : x4.s.lr = x.s.lr := by simp [hx4, step3, f3l]
      have f4k : x4.s.stk = x.s.stk := by simp [hx4, step3, f3k]
      obtain ⟨x5, hx5⟩ : ∃ x5, x5 = step3 (I3.addI 14 14 1) x4 := ⟨_, rfl⟩
      have g5 : Steps3 P x4 x5 := by
        rw [hx5]; exact Steps3.go' (I3.addI 14 14 1) (b + 4) p4 (by simpa using hP 4 _ (by simp [copyLoopS])) (Steps3.refl _)
      have p5 : x5.s.pc = b + 5 := by simp [hx5, step3, p4]
      have f5h : x5.h = x.h := by simp [hx5, step3, f4h]
      have f5b : x5.hb = x4.hb := by simp [hx5, step3]
      have f5sp : x5.sp = x.sp := by simp [hx5, step3, f4sp]
      have f5m : x5.s.m = x.s.m := by simp [hx5, step3, f4m]
      have f5l : x5.s.lr = x.s.lr := by simp [hx5, step3, f4l]
      have f5k : x5.s.stk = x.s.stk := by simp [hx5, step3, f4k]
      have r5 : ∀ j, j ≠ 3 → j ≠ 14 → x5.s.r j = x.s.r j := by
        intro j hi3 hj
        simp [hx5, step3, St.set, f4r, hj]
        exact s3 j hi3
      have r14 : (x5.s.r 14).toNat = i + 1 := by
        have e14 : x5.s.r 14 = x.s.r 14 + BitVec.ofNat 64 1 := by
          simp [hx5, step3, St.set, f4r, s3 14 (by omega)]
        rw [e14, BitVec.toNat_add]; simp
        omega
      obtain ⟨x6, hx6⟩ : ∃ x6, x6 = step3 (I3.base (I2.bk 5)) x5 := ⟨_, rfl⟩
      have g6 : Steps3 P x5 x6 := by
        rw [hx6]; exact Steps3.go' (I3.base (I2.bk 5)) (b + 5) p5 (by simpa using hP 5 _ (by simp [copyLoopS])) (Steps3.refl _)
      have p6 : x6.s.pc = b := by simp [hx6, step3, step2, p5]
      have f6r : x6.s.r = x5.s.r := by simp [hx6, step3, step2]
      have f6h : x6.h = x.h := by simp [hx6, step3, f5h]
      have f6b : x6.hb = x5.hb := by simp [hx6, step3]
      have f6sp : x6.sp = x.sp := by simp [hx6, step3, f5sp]
      have f6m : x6.s.m = x.s.m := by simp [hx6, step3, step2, f5m]
      have f6l : x6.s.lr = x.s.lr := by simp [hx6, step3, step2, f5l]
      have f6k : x6.s.stk = x.s.stk := by simp [hx6, step3, step2, f5k]
      have hm' : len - (x6.s.r 14).toNat = m := by rw [f6r, r14]; omega
      have hr0 : x6.s.r 0 = src := by rw [f6r, r5 0 (by omega) (by omega), h0]
      have hr1 : x6.s.r 1 = BitVec.ofNat 64 len := by rw [f6r, r5 1 (by omega) (by omega), h1]
      have hr12 : x6.s.r 12 = dst := by rw [f6r, r5 12 (by omega) (by omega), h12]
      obtain ⟨y, hy, ypc, y14, yh1, yh2, yhh, ysp, ym, ylr, ystk, y0, y1, y12⟩ :=
        ih x6 hm' p6 (by rw [f6r, r14]; omega) hr0 hr1 hr12
      have hx6b : ∀ k, x6.hb k = wrb x.hb (dst.toNat + i * w) w (rdb x.hb (src.toNat + i * w) w) k := by
        intro k; rw [f6b, f5b]; exact f4b k
      have r14x : (x6.s.r 14).toNat = i + 1 := by rw [f6r, r14]
      rw [r14x] at yh1 yh2
      refine ⟨y, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans hy))))), ypc, y14, ?_, ?_, by rw [yhh, f6h], by rw [ysp, f6sp], by rw [ym, f6m],
        by rw [ylr, f6l], by rw [ystk, f6k], y0, y1, y12⟩
      · intro j hj1 hj2
        rw [← hi] at hj1
        by_cases hji : j < i * w + w
        · rw [yh2 (dst.toNat + j) (by intro j' hj' _; omega), hx6b]
          have hj' : j - i * w < w := by omega
          have := wrb_rdb x.hb (src.toNat + i * w) (dst.toNat + i * w) w (j - i * w) hj'
          have e1 : dst.toNat + i * w + (j - i * w) = dst.toNat + j := by omega
          have e2 : src.toNat + i * w + (j - i * w) = src.toNat + j := by omega
          rw [e1, e2] at this; exact this
        · rw [yh1 j (by omega) hj2, hx6b]
          unfold wrb
          rw [if_neg]
          intro hc
          omega
      · intro k hk
        rw [yh2 k (by intro j hj1 hj2; exact hk j (by rw [← hi]; omega) hj2), hx6b]
        unfold wrb
        rw [if_neg]
        intro hc
        have := hk (k - dst.toNat) (by rw [← hi]; omega) (by omega)
        omega


def copyLoopSR (sh rs rl rd rt : Nat) : Array I3 :=
  #[I3.cmpU 14 rl, I3.bhs 5, I3.ldrS sh rt rs 14, I3.strS sh rt rd 14, I3.addI 14 14 1, I3.base (I2.bk 5)]

theorem copyLoopSR_size (sh rs rl rd rt : Nat) : (copyLoopSR sh rs rl rd rt).size = 6 := rfl

/-- `copyLoopS_ok` の、レジスタを引数にした一般形(`copy_bytes` は元 `x11`・長さ `x12`・先 `x9`・一時 `x13`)。 -/
theorem copyLoopSR_ok (P : Array I3) (b : Nat) (sh w rs rl rd rt : Nat) (hreg : rt ≠ 14 ∧ rt ≠ rs ∧ rt ≠ rd ∧ rt ≠ rl ∧ rs ≠ 14 ∧ rl ≠ 14 ∧ rd ≠ 14) (hw : 2 ^ sh = w) (hw0 : 0 < w)
    (hP : ∀ k x, (copyLoopSR sh rs rl rd rt)[k]? = some x → P[b + k]? = some x)
    (src dst : W) (len : Nat)
    (hs : src.toNat + len * w < 2 ^ 64) (hd : dst.toNat + len * w < 2 ^ 64)
    (hdis : dst.toNat + len * w ≤ src.toNat ∨ src.toNat + len * w ≤ dst.toNat) (hrd : w ≤ 8) :
    ∀ (m : Nat) (x : HSt), len - (x.s.r 14).toNat = m → x.s.pc = b → (x.s.r 14).toNat ≤ len →
      x.s.r rs = src → x.s.r rl = BitVec.ofNat 64 len → x.s.r rd = dst →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + 6 ∧ (y.s.r 14).toNat = len ∧
        (∀ j, (x.s.r 14).toNat * w ≤ j → j < len * w → y.hb (dst.toNat + j) = x.hb (src.toNat + j)) ∧
        (∀ k, (∀ j, (x.s.r 14).toNat * w ≤ j → j < len * w → k ≠ dst.toNat + j) → y.hb k = x.hb k) ∧
        y.h = x.h ∧ y.sp = x.sp ∧ y.s.m = x.s.m ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk ∧ y.s.r rs = src ∧ y.s.r rl = BitVec.ofNat 64 len ∧
        y.s.r rd = dst := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7⟩ := hreg
  intro m
  induction m with
  | zero =>
      intro x hm hpc hle h0 h1 h12
      have hi : (x.s.r 14).toNat = len := by omega
      have hl64 : len < 2 ^ 64 := by
        have : len ≤ len * w := Nat.le_mul_of_pos_right len hw0
        omega
      have hlt1 : (x.s.r rl).toNat = len := by rw [h1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
      have g1 : Steps3 P x (step3 (I3.cmpU 14 rl) x) :=
        Steps3.go' (I3.cmpU 14 rl) b hpc (by simpa using hP 0 _ (by simp [copyLoopSR])) (Steps3.refl _)
      obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.cmpU 14 rl) x := ⟨_, rfl⟩
      have c1 : x1.c = true := by simp [hx1, step3, hlt1, hi]
      have p1 : x1.s.pc = b + 1 := by simp [hx1, step3, hpc]
      have s1 : x1.s.r = x.s.r := by simp [hx1, step3]
      rw [← hx1] at g1
      obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.bhs 5) x1 := ⟨_, rfl⟩
      have g2 : Steps3 P x1 x2 := by
        rw [hx2]; exact Steps3.go' (I3.bhs 5) (b + 1) p1 (by simpa using hP 1 _ (by simp [copyLoopSR])) (Steps3.refl _)
      have hx1h : x1.h = x.h := by simp [hx1, step3]
      have hx1b : x1.hb = x.hb := by simp [hx1, step3]
      have hx2e : x2 = { x1 with s := { x1.s with pc := x1.s.pc + 5 } } := by rw [hx2]; simp [step3, c1]
      have e1m : x1.s.m = x.s.m := by simp [hx1, step3]
      have e1l : x1.s.lr = x.s.lr := by simp [hx1, step3]
      have e1k : x1.s.stk = x.s.stk := by simp [hx1, step3]
      have e1s : x1.sp = x.sp := by simp [hx1, step3]
      refine ⟨x2, g1.trans g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hx2e, p1]
      · simp [hx2e, s1, hi]
      · intro j hj1 hj2; rw [hi] at hj1; omega
      · intro k _; simp [hx2e, hx1b]
      · simp [hx2e, hx1h]
      · simp [hx2e, e1s]
      · simp [hx2e, e1m]
      · simp [hx2e, e1l]
      · simp [hx2e, e1k]
      · simp [hx2e, s1, h0]
      · simp [hx2e, s1, h1]
      · simp [hx2e, s1, h12]
  | succ m ih =>
      intro x hm hpc hle h0 h1 h12
      have hl64 : len < 2 ^ 64 := by
        have : len ≤ len * w := Nat.le_mul_of_pos_right len hw0
        omega
      have hlt1 : (x.s.r rl).toNat = len := by rw [h1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
      have hilt : (x.s.r 14).toNat < len := by omega
      obtain ⟨i, hi⟩ : ∃ i, i = (x.s.r 14).toNat := ⟨_, rfl⟩
      have hiw : (i + 1) * w = i * w + w := by rw [Nat.add_mul]; simp
      have hlw : (i + 1) * w ≤ len * w := Nat.mul_le_mul_right w (by omega : i + 1 ≤ len)
      have g1 : Steps3 P x (step3 (I3.cmpU 14 rl) x) :=
        Steps3.go' (I3.cmpU 14 rl) b hpc (by simpa using hP 0 _ (by simp [copyLoopSR])) (Steps3.refl _)
      obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.cmpU 14 rl) x := ⟨_, rfl⟩
      have c1 : x1.c = false := by simp [hx1, step3, hlt1]; omega
      have p1 : x1.s.pc = b + 1 := by simp [hx1, step3, hpc]
      have f1r : x1.s.r = x.s.r := by simp [hx1, step3]
      have f1h : x1.h = x.h := by simp [hx1, step3]
      have f1b : x1.hb = x.hb := by simp [hx1, step3]
      have f1sp : x1.sp = x.sp := by simp [hx1, step3]
      have f1m : x1.s.m = x.s.m := by simp [hx1, step3]
      have f1l : x1.s.lr = x.s.lr := by simp [hx1, step3]
      have f1k : x1.s.stk = x.s.stk := by simp [hx1, step3]
      rw [← hx1] at g1
      obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.bhs 5) x1 := ⟨_, rfl⟩
      have g2 : Steps3 P x1 x2 := by
        rw [hx2]; exact Steps3.go' (I3.bhs 5) (b + 1) p1 (by simpa using hP 1 _ (by simp [copyLoopSR])) (Steps3.refl _)
      have hx2e : x2 = { x1 with s := { x1.s with pc := x1.s.pc + 1 } } := by rw [hx2]; simp [step3, c1]
      have p2 : x2.s.pc = b + 2 := by simp [hx2e, p1]
      have f2r : x2.s.r = x.s.r := by simp [hx2e, f1r]
      have f2h : x2.h = x.h := by simp [hx2e, f1h]
      have f2b : x2.hb = x.hb := by simp [hx2e, f1b]
      have f2sp : x2.sp = x.sp := by simp [hx2e, f1sp]
      have f2m : x2.s.m = x.s.m := by simp [hx2e, f1m]
      have f2l : x2.s.lr = x.s.lr := by simp [hx2e, f1l]
      have f2k : x2.s.stk = x.s.stk := by simp [hx2e, f1k]
      obtain ⟨x3, hx3⟩ : ∃ x3, x3 = step3 (I3.ldrS sh rt rs 14) x2 := ⟨_, rfl⟩
      have g3 : Steps3 P x2 x3 := by
        rw [hx3]; exact Steps3.go' (I3.ldrS sh rt rs 14) (b + 2) p2 (by simpa using hP 2 _ (by simp [copyLoopSR])) (Steps3.refl _)
      have hiw' : i * w ≤ len * w := Nat.mul_le_mul_right w (by omega)
      have hadr : (x.s.r rs + (x.s.r 14 <<< sh)).toNat = src.toNat + i * w := by
        have := addr_nat (x.s.r rs) (x.s.r 14) sh i hi.symm (by rw [h0, hw]; omega)
        rw [this, h0, hw]
      have p3 : x3.s.pc = b + 3 := by simp [hx3, step3, p2]
      have f3h : x3.h = x.h := by simp [hx3, step3, f2h]
      have f3b : x3.hb = x.hb := by simp [hx3, step3, f2b]
      have f3sp : x3.sp = x.sp := by simp [hx3, step3, f2sp]
      have f3m : x3.s.m = x.s.m := by simp [hx3, step3, f2m]
      have f3l : x3.s.lr = x.s.lr := by simp [hx3, step3, f2l]
      have f3k : x3.s.stk = x.s.stk := by simp [hx3, step3, f2k]
      have r3 : x3.s.r rt = BitVec.ofNat 64 (rdb x.hb (src.toNat + i * w) w) := by
        have e : x3.s.r rt = BitVec.ofNat 64 (rdb x2.hb (x2.s.r rs + (x2.s.r 14 <<< sh)).toNat (2 ^ sh)) := by
          rw [hx3]; simp [step3, St.set]
        rw [e, f2r, f2b, hadr, hw]
      have s3 : ∀ j, j ≠ rt → x3.s.r j = x.s.r j := by
        intro j hj; simp [hx3, step3, St.set, f2r, hj]
      have hr3n : (x3.s.r rt).toNat = rdb x.hb (src.toNat + i * w) w := by
        rw [r3, BitVec.toNat_ofNat]
        apply Nat.mod_eq_of_lt
        have := rdb_lt x.hb w (src.toNat + i * w)
        have h256 : 256 ^ w ≤ 256 ^ 8 := Nat.pow_le_pow_right (by omega) hrd
        have : (256 : Nat) ^ 8 ≤ 2 ^ 64 := by decide
        omega
      obtain ⟨x4, hx4⟩ : ∃ x4, x4 = step3 (I3.strS sh rt rd 14) x3 := ⟨_, rfl⟩
      have g4 : Steps3 P x3 x4 := by
        rw [hx4]; exact Steps3.go' (I3.strS sh rt rd 14) (b + 3) p3 (by simpa using hP 3 _ (by simp [copyLoopSR])) (Steps3.refl _)
      have hadr2 : (x3.s.r rd + (x3.s.r 14 <<< sh)).toNat = dst.toNat + i * w := by
        rw [s3 rd (by omega), s3 14 (by omega), h12]
        have := addr_nat dst (x.s.r 14) sh i hi.symm (by rw [hw]; omega)
        rw [this, hw]
      have f4b : ∀ k, x4.hb k = wrb x.hb (dst.toNat + i * w) w (rdb x.hb (src.toNat + i * w) w) k := by
        intro k; simp only [hx4, step3, hadr2, hw, f3b, hr3n]
      have p4 : x4.s.pc = b + 4 := by simp [hx4, step3, p3]
      have f4r : x4.s.r = x3.s.r := by simp [hx4, step3]
      have f4h : x4.h = x.h := by simp [hx4, step3, f3h]
      have f4sp : x4.sp = x.sp := by simp [hx4, step3, f3sp]
      have f4m : x4.s.m = x.s.m := by simp [hx4, step3, f3m]
      have f4l : x4.s.lr = x.s.lr := by simp [hx4, step3, f3l]
      have f4k : x4.s.stk = x.s.stk := by simp [hx4, step3, f3k]
      obtain ⟨x5, hx5⟩ : ∃ x5, x5 = step3 (I3.addI 14 14 1) x4 := ⟨_, rfl⟩
      have g5 : Steps3 P x4 x5 := by
        rw [hx5]; exact Steps3.go' (I3.addI 14 14 1) (b + 4) p4 (by simpa using hP 4 _ (by simp [copyLoopSR])) (Steps3.refl _)
      have p5 : x5.s.pc = b + 5 := by simp [hx5, step3, p4]
      have f5h : x5.h = x.h := by simp [hx5, step3, f4h]
      have f5b : x5.hb = x4.hb := by simp [hx5, step3]
      have f5sp : x5.sp = x.sp := by simp [hx5, step3, f4sp]
      have f5m : x5.s.m = x.s.m := by simp [hx5, step3, f4m]
      have f5l : x5.s.lr = x.s.lr := by simp [hx5, step3, f4l]
      have f5k : x5.s.stk = x.s.stk := by simp [hx5, step3, f4k]
      have r5 : ∀ j, j ≠ rt → j ≠ 14 → x5.s.r j = x.s.r j := by
        intro j hi3 hj
        simp [hx5, step3, St.set, f4r, hj]
        exact s3 j hi3
      have r14 : (x5.s.r 14).toNat = i + 1 := by
        have e14 : x5.s.r 14 = x.s.r 14 + BitVec.ofNat 64 1 := by
          simp [hx5, step3, St.set, f4r, s3 14 (by omega)]
        rw [e14, BitVec.toNat_add]; simp
        omega
      obtain ⟨x6, hx6⟩ : ∃ x6, x6 = step3 (I3.base (I2.bk 5)) x5 := ⟨_, rfl⟩
      have g6 : Steps3 P x5 x6 := by
        rw [hx6]; exact Steps3.go' (I3.base (I2.bk 5)) (b + 5) p5 (by simpa using hP 5 _ (by simp [copyLoopSR])) (Steps3.refl _)
      have p6 : x6.s.pc = b := by simp [hx6, step3, step2, p5]
      have f6r : x6.s.r = x5.s.r := by simp [hx6, step3, step2]
      have f6h : x6.h = x.h := by simp [hx6, step3, f5h]
      have f6b : x6.hb = x5.hb := by simp [hx6, step3]
      have f6sp : x6.sp = x.sp := by simp [hx6, step3, f5sp]
      have f6m : x6.s.m = x.s.m := by simp [hx6, step3, step2, f5m]
      have f6l : x6.s.lr = x.s.lr := by simp [hx6, step3, step2, f5l]
      have f6k : x6.s.stk = x.s.stk := by simp [hx6, step3, step2, f5k]
      have hm' : len - (x6.s.r 14).toNat = m := by rw [f6r, r14]; omega
      have hr0 : x6.s.r rs = src := by rw [f6r, r5 rs (by omega) (by omega), h0]
      have hr1 : x6.s.r rl = BitVec.ofNat 64 len := by rw [f6r, r5 rl (by omega) (by omega), h1]
      have hr12 : x6.s.r rd = dst := by rw [f6r, r5 rd (by omega) (by omega), h12]
      obtain ⟨y, hy, ypc, y14, yh1, yh2, yhh, ysp, ym, ylr, ystk, y0, y1, y12⟩ :=
        ih x6 hm' p6 (by rw [f6r, r14]; omega) hr0 hr1 hr12
      have hx6b : ∀ k, x6.hb k = wrb x.hb (dst.toNat + i * w) w (rdb x.hb (src.toNat + i * w) w) k := by
        intro k; rw [f6b, f5b]; exact f4b k
      have r14x : (x6.s.r 14).toNat = i + 1 := by rw [f6r, r14]
      rw [r14x] at yh1 yh2
      refine ⟨y, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans hy))))), ypc, y14, ?_, ?_, by rw [yhh, f6h], by rw [ysp, f6sp], by rw [ym, f6m],
        by rw [ylr, f6l], by rw [ystk, f6k], y0, y1, y12⟩
      · intro j hj1 hj2
        rw [← hi] at hj1
        by_cases hji : j < i * w + w
        · rw [yh2 (dst.toNat + j) (by intro j' hj' _; omega), hx6b]
          have hj' : j - i * w < w := by omega
          have := wrb_rdb x.hb (src.toNat + i * w) (dst.toNat + i * w) w (j - i * w) hj'
          have e1 : dst.toNat + i * w + (j - i * w) = dst.toNat + j := by omega
          have e2 : src.toNat + i * w + (j - i * w) = src.toNat + j := by omega
          rw [e1, e2] at this; exact this
        · rw [yh1 j (by omega) hj2, hx6b]
          unfold wrb
          rw [if_neg]
          intro hc
          omega
      · intro k hk
        rw [yh2 k (by intro j hj1 hj2; exact hk j (by rw [← hi]; omega) hj2), hx6b]
        unfold wrb
        rw [if_neg]
        intro hc
        have := hk (k - dst.toNat) (by rw [← hi]; omega) (by omega)
        omega




theorem wrb_nar (hb : Nat → BitVec 8) (s d k : Nat) (hk : k < 4) :
    wrb hb d 4 (rdb hb s 1) (d + k) = if k = 0 then hb s else 0 := by
  unfold wrb
  rw [if_pos (by omega)]
  have e : rdb hb s 1 = (hb s).toNat := by simp [rdb]
  rw [e]
  by_cases h0 : k = 0
  · subst h0; simp [BitVec.ofNat_toNat]
  · have h256 : 256 ≤ 256 ^ k := by
      have := Nat.pow_le_pow_right (show 0 < 256 by omega) (show 1 ≤ k by omega)
      simpa using this
    have hlt : (hb s).toNat < 256 ^ k := Nat.lt_of_lt_of_le (hb s).isLt h256
    have : (hb s).toNat / 256 ^ k = 0 := Nat.div_eq_of_lt hlt
    simp [h0, this, Nat.add_sub_cancel_left]

theorem wrb_nar8 (hb : Nat → BitVec 8) (s d k : Nat) (hk : k < 8) :
    wrb hb d 8 (rdb hb s 1) (d + k) = if k = 0 then hb s else 0 := by
  unfold wrb
  rw [if_pos (by omega)]
  have e : rdb hb s 1 = (hb s).toNat := by simp [rdb]
  rw [e]
  by_cases h0 : k = 0
  · subst h0; simp [BitVec.ofNat_toNat]
  · have h256 : 256 ≤ 256 ^ k := by
      have := Nat.pow_le_pow_right (show 0 < 256 by omega) (show 1 ≤ k by omega)
      simpa using this
    have hlt : (hb s).toNat < 256 ^ k := Nat.lt_of_lt_of_le (hb s).isLt h256
    have : (hb s).toNat / 256 ^ k = 0 := Nat.div_eq_of_lt hlt
    simp [h0, this, Nat.add_sub_cancel_left]

def copyLoopSN (rs rl rd rt : Nat) : Array I3 :=
  #[I3.cmpU 14 rl, I3.bhs 5, I3.ldrS 0 rt rs 14, I3.strS 2 rt rd 14, I3.addI 14 14 1, I3.base (I2.bk 5)]

theorem copyLoopSN_size (rs rl rd rt : Nat) : (copyLoopSN rs rl rd rt).size = 6 := rfl

set_option maxHeartbeats 4000000 in
/-- 幅変換の写しのループ(`ldrb w,[xs,xi]; str w,[xd,xi,lsl #2]`): ascii の元を utf32 の先へ。先の `i` 文字目の 4 バイトは「元の 1 バイト,0,0,0」。 -/
theorem copyLoopSN_ok (P : Array I3) (b : Nat) (rs rl rd rt : Nat) (hreg : rt ≠ 14 ∧ rt ≠ rs ∧ rt ≠ rd ∧ rt ≠ rl ∧ rs ≠ 14 ∧ rl ≠ 14 ∧ rd ≠ 14)
    (hP : ∀ k x, (copyLoopSN rs rl rd rt)[k]? = some x → P[b + k]? = some x)
    (src dst : W) (len : Nat)
    (hs : src.toNat + len < 2 ^ 64) (hd : dst.toNat + len * 4 < 2 ^ 64)
    (hdis : dst.toNat + len * 4 ≤ src.toNat ∨ src.toNat + len ≤ dst.toNat) :
    ∀ (m : Nat) (x : HSt), len - (x.s.r 14).toNat = m → x.s.pc = b → (x.s.r 14).toNat ≤ len →
      x.s.r rs = src → x.s.r rl = BitVec.ofNat 64 len → x.s.r rd = dst →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + 6 ∧ (y.s.r 14).toNat = len ∧
        (∀ j, (x.s.r 14).toNat * 4 ≤ j → j < len * 4 → y.hb (dst.toNat + j) = if j % 4 = 0 then x.hb (src.toNat + j / 4) else 0) ∧
        (∀ k, (∀ j, (x.s.r 14).toNat * 4 ≤ j → j < len * 4 → k ≠ dst.toNat + j) → y.hb k = x.hb k) ∧
        y.h = x.h ∧ y.sp = x.sp ∧ y.s.m = x.s.m ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk ∧ y.s.r rs = src ∧ y.s.r rl = BitVec.ofNat 64 len ∧
        y.s.r rd = dst := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7⟩ := hreg
  intro m
  induction m with
  | zero =>
      intro x hm hpc hle h0 h1 h12
      have hi : (x.s.r 14).toNat = len := by omega
      have hl64 : len < 2 ^ 64 := by
        have : len ≤ len * 4 := by omega
        omega
      have hlt1 : (x.s.r rl).toNat = len := by rw [h1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
      have g1 : Steps3 P x (step3 (I3.cmpU 14 rl) x) :=
        Steps3.go' (I3.cmpU 14 rl) b hpc (by simpa using hP 0 _ (by simp [copyLoopSN])) (Steps3.refl _)
      obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.cmpU 14 rl) x := ⟨_, rfl⟩
      have c1 : x1.c = true := by simp [hx1, step3, hlt1, hi]
      have p1 : x1.s.pc = b + 1 := by simp [hx1, step3, hpc]
      have s1 : x1.s.r = x.s.r := by simp [hx1, step3]
      rw [← hx1] at g1
      obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.bhs 5) x1 := ⟨_, rfl⟩
      have g2 : Steps3 P x1 x2 := by
        rw [hx2]; exact Steps3.go' (I3.bhs 5) (b + 1) p1 (by simpa using hP 1 _ (by simp [copyLoopSN])) (Steps3.refl _)
      have hx1h : x1.h = x.h := by simp [hx1, step3]
      have hx1b : x1.hb = x.hb := by simp [hx1, step3]
      have hx2e : x2 = { x1 with s := { x1.s with pc := x1.s.pc + 5 } } := by rw [hx2]; simp [step3, c1]
      have e1m : x1.s.m = x.s.m := by simp [hx1, step3]
      have e1l : x1.s.lr = x.s.lr := by simp [hx1, step3]
      have e1k : x1.s.stk = x.s.stk := by simp [hx1, step3]
      have e1s : x1.sp = x.sp := by simp [hx1, step3]
      refine ⟨x2, g1.trans g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hx2e, p1]
      · simp [hx2e, s1, hi]
      · intro j hj1 hj2; rw [hi] at hj1; omega
      · intro k _; simp [hx2e, hx1b]
      · simp [hx2e, hx1h]
      · simp [hx2e, e1s]
      · simp [hx2e, e1m]
      · simp [hx2e, e1l]
      · simp [hx2e, e1k]
      · simp [hx2e, s1, h0]
      · simp [hx2e, s1, h1]
      · simp [hx2e, s1, h12]
  | succ m ih =>
      intro x hm hpc hle h0 h1 h12
      have hl64 : len < 2 ^ 64 := by
        have : len ≤ len * 4 := by omega
        omega
      have hlt1 : (x.s.r rl).toNat = len := by rw [h1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
      have hilt : (x.s.r 14).toNat < len := by omega
      obtain ⟨i, hi⟩ : ∃ i, i = (x.s.r 14).toNat := ⟨_, rfl⟩
      have hiw : (i + 1) * 4 = i * 4 + 4 := by omega
      have hlw : (i + 1) * 4 ≤ len * 4 := by omega
      have g1 : Steps3 P x (step3 (I3.cmpU 14 rl) x) :=
        Steps3.go' (I3.cmpU 14 rl) b hpc (by simpa using hP 0 _ (by simp [copyLoopSN])) (Steps3.refl _)
      obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.cmpU 14 rl) x := ⟨_, rfl⟩
      have c1 : x1.c = false := by simp [hx1, step3, hlt1]; omega
      have p1 : x1.s.pc = b + 1 := by simp [hx1, step3, hpc]
      have f1r : x1.s.r = x.s.r := by simp [hx1, step3]
      have f1h : x1.h = x.h := by simp [hx1, step3]
      have f1b : x1.hb = x.hb := by simp [hx1, step3]
      have f1sp : x1.sp = x.sp := by simp [hx1, step3]
      have f1m : x1.s.m = x.s.m := by simp [hx1, step3]
      have f1l : x1.s.lr = x.s.lr := by simp [hx1, step3]
      have f1k : x1.s.stk = x.s.stk := by simp [hx1, step3]
      rw [← hx1] at g1
      obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.bhs 5) x1 := ⟨_, rfl⟩
      have g2 : Steps3 P x1 x2 := by
        rw [hx2]; exact Steps3.go' (I3.bhs 5) (b + 1) p1 (by simpa using hP 1 _ (by simp [copyLoopSN])) (Steps3.refl _)
      have hx2e : x2 = { x1 with s := { x1.s with pc := x1.s.pc + 1 } } := by rw [hx2]; simp [step3, c1]
      have p2 : x2.s.pc = b + 2 := by simp [hx2e, p1]
      have f2r : x2.s.r = x.s.r := by simp [hx2e, f1r]
      have f2h : x2.h = x.h := by simp [hx2e, f1h]
      have f2b : x2.hb = x.hb := by simp [hx2e, f1b]
      have f2sp : x2.sp = x.sp := by simp [hx2e, f1sp]
      have f2m : x2.s.m = x.s.m := by simp [hx2e, f1m]
      have f2l : x2.s.lr = x.s.lr := by simp [hx2e, f1l]
      have f2k : x2.s.stk = x.s.stk := by simp [hx2e, f1k]
      obtain ⟨x3, hx3⟩ : ∃ x3, x3 = step3 (I3.ldrS 0 rt rs 14) x2 := ⟨_, rfl⟩
      have g3 : Steps3 P x2 x3 := by
        rw [hx3]; exact Steps3.go' (I3.ldrS 0 rt rs 14) (b + 2) p2 (by simpa using hP 2 _ (by simp [copyLoopSN])) (Steps3.refl _)
      have hiw' : i * 4 ≤ len * 4 := by omega
      have hadr : (x.s.r rs + (x.s.r 14 <<< 0)).toNat = src.toNat + i := by
        have := addr_nat (x.s.r rs) (x.s.r 14) 0 i hi.symm (by rw [h0]; simp; omega)
        rw [this, h0]; simp
      have p3 : x3.s.pc = b + 3 := by simp [hx3, step3, p2]
      have f3h : x3.h = x.h := by simp [hx3, step3, f2h]
      have f3b : x3.hb = x.hb := by simp [hx3, step3, f2b]
      have f3sp : x3.sp = x.sp := by simp [hx3, step3, f2sp]
      have f3m : x3.s.m = x.s.m := by simp [hx3, step3, f2m]
      have f3l : x3.s.lr = x.s.lr := by simp [hx3, step3, f2l]
      have f3k : x3.s.stk = x.s.stk := by simp [hx3, step3, f2k]
      have r3 : x3.s.r rt = BitVec.ofNat 64 (rdb x.hb (src.toNat + i) 1) := by
        have e : x3.s.r rt = BitVec.ofNat 64 (rdb x2.hb (x2.s.r rs + (x2.s.r 14 <<< 0)).toNat (2 ^ 0)) := by
          rw [hx3]; simp [step3, St.set]
        rw [e, f2r, f2b, hadr]
      have s3 : ∀ j, j ≠ rt → x3.s.r j = x.s.r j := by
        intro j hj; simp [hx3, step3, St.set, f2r, hj]
      have hr3n : (x3.s.r rt).toNat = rdb x.hb (src.toNat + i) 1 := by
        rw [r3, BitVec.toNat_ofNat]
        apply Nat.mod_eq_of_lt
        have := rdb_lt x.hb 1 (src.toNat + i)
        have : (256 : Nat) ^ 1 < 2 ^ 64 := by decide
        omega
      obtain ⟨x4, hx4⟩ : ∃ x4, x4 = step3 (I3.strS 2 rt rd 14) x3 := ⟨_, rfl⟩
      have g4 : Steps3 P x3 x4 := by
        rw [hx4]; exact Steps3.go' (I3.strS 2 rt rd 14) (b + 3) p3 (by simpa using hP 3 _ (by simp [copyLoopSN])) (Steps3.refl _)
      have hadr2 : (x3.s.r rd + (x3.s.r 14 <<< 2)).toNat = dst.toNat + i * 4 := by
        rw [s3 rd (by omega), s3 14 (by omega), h12]
        have := addr_nat dst (x.s.r 14) 2 i hi.symm (by simp; omega)
        rw [this]
      have f4b : ∀ k, x4.hb k = wrb x.hb (dst.toNat + i * 4) 4 (rdb x.hb (src.toNat + i) 1) k := by
        intro k; simp [hx4, step3, hadr2, f3b, hr3n]
      have p4 : x4.s.pc = b + 4 := by simp [hx4, step3, p3]
      have f4r : x4.s.r = x3.s.r := by simp [hx4, step3]
      have f4h : x4.h = x.h := by simp [hx4, step3, f3h]
      have f4sp : x4.sp = x.sp := by simp [hx4, step3, f3sp]
      have f4m : x4.s.m = x.s.m := by simp [hx4, step3, f3m]
      have f4l : x4.s.lr = x.s.lr := by simp [hx4, step3, f3l]
      have f4k : x4.s.stk = x.s.stk := by simp [hx4, step3, f3k]
      obtain ⟨x5, hx5⟩ : ∃ x5, x5 = step3 (I3.addI 14 14 1) x4 := ⟨_, rfl⟩
      have g5 : Steps3 P x4 x5 := by
        rw [hx5]; exact Steps3.go' (I3.addI 14 14 1) (b + 4) p4 (by simpa using hP 4 _ (by simp [copyLoopSN])) (Steps3.refl _)
      have p5 : x5.s.pc = b + 5 := by simp [hx5, step3, p4]
      have f5h : x5.h = x.h := by simp [hx5, step3, f4h]
      have f5b : x5.hb = x4.hb := by simp [hx5, step3]
      have f5sp : x5.sp = x.sp := by simp [hx5, step3, f4sp]
      have f5m : x5.s.m = x.s.m := by simp [hx5, step3, f4m]
      have f5l : x5.s.lr = x.s.lr := by simp [hx5, step3, f4l]
      have f5k : x5.s.stk = x.s.stk := by simp [hx5, step3, f4k]
      have r5 : ∀ j, j ≠ rt → j ≠ 14 → x5.s.r j = x.s.r j := by
        intro j hi3 hj
        simp [hx5, step3, St.set, f4r, hj]
        exact s3 j hi3
      have r14 : (x5.s.r 14).toNat = i + 1 := by
        have e14 : x5.s.r 14 = x.s.r 14 + BitVec.ofNat 64 1 := by
          simp [hx5, step3, St.set, f4r, s3 14 (by omega)]
        rw [e14, BitVec.toNat_add]; simp
        omega
      obtain ⟨x6, hx6⟩ : ∃ x6, x6 = step3 (I3.base (I2.bk 5)) x5 := ⟨_, rfl⟩
      have g6 : Steps3 P x5 x6 := by
        rw [hx6]; exact Steps3.go' (I3.base (I2.bk 5)) (b + 5) p5 (by simpa using hP 5 _ (by simp [copyLoopSN])) (Steps3.refl _)
      have p6 : x6.s.pc = b := by simp [hx6, step3, step2, p5]
      have f6r : x6.s.r = x5.s.r := by simp [hx6, step3, step2]
      have f6h : x6.h = x.h := by simp [hx6, step3, f5h]
      have f6b : x6.hb = x5.hb := by simp [hx6, step3]
      have f6sp : x6.sp = x.sp := by simp [hx6, step3, f5sp]
      have f6m : x6.s.m = x.s.m := by simp [hx6, step3, step2, f5m]
      have f6l : x6.s.lr = x.s.lr := by simp [hx6, step3, step2, f5l]
      have f6k : x6.s.stk = x.s.stk := by simp [hx6, step3, step2, f5k]
      have hm' : len - (x6.s.r 14).toNat = m := by rw [f6r, r14]; omega
      have hr0 : x6.s.r rs = src := by rw [f6r, r5 rs (by omega) (by omega), h0]
      have hr1 : x6.s.r rl = BitVec.ofNat 64 len := by rw [f6r, r5 rl (by omega) (by omega), h1]
      have hr12 : x6.s.r rd = dst := by rw [f6r, r5 rd (by omega) (by omega), h12]
      obtain ⟨y, hy, ypc, y14, yh1, yh2, yhh, ysp, ym, ylr, ystk, y0, y1, y12⟩ :=
        ih x6 hm' p6 (by rw [f6r, r14]; omega) hr0 hr1 hr12
      have hx6b : ∀ k, x6.hb k = wrb x.hb (dst.toNat + i * 4) 4 (rdb x.hb (src.toNat + i) 1) k := by
        intro k; rw [f6b, f5b]; exact f4b k
      have r14x : (x6.s.r 14).toNat = i + 1 := by rw [f6r, r14]
      rw [r14x] at yh1 yh2
      refine ⟨y, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans hy))))), ypc, y14, ?_, ?_, by rw [yhh, f6h], by rw [ysp, f6sp], by rw [ym, f6m],
        by rw [ylr, f6l], by rw [ystk, f6k], y0, y1, y12⟩
      · intro j hj1 hj2
        rw [← hi] at hj1
        by_cases hji : j < i * 4 + 4
        · rw [yh2 (dst.toNat + j) (by intro j' hj' _; omega), hx6b]
          have hk : j - i * 4 < 4 := by omega
          have := wrb_nar x.hb (src.toNat + i) (dst.toNat + i * 4) (j - i * 4) hk
          have e1 : dst.toNat + i * 4 + (j - i * 4) = dst.toNat + j := by omega
          rw [e1] at this; rw [this]
          have e2 : j / 4 = i := by omega
          by_cases hz : j - i * 4 = 0
          · have h4 : j % 4 = 0 := by omega
            simp [hz, h4, e2]
          · have h4 : ¬ j % 4 = 0 := by omega
            simp [hz, h4]
        · rw [yh1 j (by omega) hj2]
          by_cases h4 : j % 4 = 0
          · simp only [h4, if_true]
            rw [hx6b]
            unfold wrb
            rw [if_neg]
            intro hc
            omega
          · simp [h4]
      · intro k hk
        rw [yh2 k (by intro j hj1 hj2; exact hk j (by rw [← hi]; omega) hj2), hx6b]
        unfold wrb
        rw [if_neg]
        intro hc
        have := hk (k - dst.toNat) (by rw [← hi]; omega) (by omega)
        omega

def copyLoopSW (rs rl rd rt : Nat) : Array I3 :=
  #[I3.cmpU 14 rl, I3.bhs 5, I3.ldrS 0 rt rs 14, I3.strS 3 rt rd 14, I3.addI 14 14 1, I3.base (I2.bk 5)]

theorem copyLoopSW_size (rs rl rd rt : Nat) : (copyLoopSW rs rl rd rt).size = 6 := rfl

set_option maxHeartbeats 4000000 in
/-- 幅変換の写しのループ(`ldrb w,[xs,xi]; str w,[xd,xi,lsl #3]`): ascii の元を 8バイト幅 の先へ。先の `i` 文字目の 8 バイトは「元の 1 バイト,0×7」。 -/
theorem copyLoopSW_ok (P : Array I3) (b : Nat) (rs rl rd rt : Nat) (hreg : rt ≠ 14 ∧ rt ≠ rs ∧ rt ≠ rd ∧ rt ≠ rl ∧ rs ≠ 14 ∧ rl ≠ 14 ∧ rd ≠ 14)
    (hP : ∀ k x, (copyLoopSW rs rl rd rt)[k]? = some x → P[b + k]? = some x)
    (src dst : W) (len : Nat)
    (hs : src.toNat + len < 2 ^ 64) (hd : dst.toNat + len * 8 < 2 ^ 64)
    (hdis : dst.toNat + len * 8 ≤ src.toNat ∨ src.toNat + len ≤ dst.toNat) :
    ∀ (m : Nat) (x : HSt), len - (x.s.r 14).toNat = m → x.s.pc = b → (x.s.r 14).toNat ≤ len →
      x.s.r rs = src → x.s.r rl = BitVec.ofNat 64 len → x.s.r rd = dst →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + 6 ∧ (y.s.r 14).toNat = len ∧
        (∀ j, (x.s.r 14).toNat * 8 ≤ j → j < len * 8 → y.hb (dst.toNat + j) = if j % 8 = 0 then x.hb (src.toNat + j / 8) else 0) ∧
        (∀ k, (∀ j, (x.s.r 14).toNat * 8 ≤ j → j < len * 8 → k ≠ dst.toNat + j) → y.hb k = x.hb k) ∧
        y.h = x.h ∧ y.sp = x.sp ∧ y.s.m = x.s.m ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk ∧ y.s.r rs = src ∧ y.s.r rl = BitVec.ofNat 64 len ∧
        y.s.r rd = dst := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7⟩ := hreg
  intro m
  induction m with
  | zero =>
      intro x hm hpc hle h0 h1 h12
      have hi : (x.s.r 14).toNat = len := by omega
      have hl64 : len < 2 ^ 64 := by
        have : len ≤ len * 8 := by omega
        omega
      have hlt1 : (x.s.r rl).toNat = len := by rw [h1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
      have g1 : Steps3 P x (step3 (I3.cmpU 14 rl) x) :=
        Steps3.go' (I3.cmpU 14 rl) b hpc (by simpa using hP 0 _ (by simp [copyLoopSW])) (Steps3.refl _)
      obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.cmpU 14 rl) x := ⟨_, rfl⟩
      have c1 : x1.c = true := by simp [hx1, step3, hlt1, hi]
      have p1 : x1.s.pc = b + 1 := by simp [hx1, step3, hpc]
      have s1 : x1.s.r = x.s.r := by simp [hx1, step3]
      rw [← hx1] at g1
      obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.bhs 5) x1 := ⟨_, rfl⟩
      have g2 : Steps3 P x1 x2 := by
        rw [hx2]; exact Steps3.go' (I3.bhs 5) (b + 1) p1 (by simpa using hP 1 _ (by simp [copyLoopSW])) (Steps3.refl _)
      have hx1h : x1.h = x.h := by simp [hx1, step3]
      have hx1b : x1.hb = x.hb := by simp [hx1, step3]
      have hx2e : x2 = { x1 with s := { x1.s with pc := x1.s.pc + 5 } } := by rw [hx2]; simp [step3, c1]
      have e1m : x1.s.m = x.s.m := by simp [hx1, step3]
      have e1l : x1.s.lr = x.s.lr := by simp [hx1, step3]
      have e1k : x1.s.stk = x.s.stk := by simp [hx1, step3]
      have e1s : x1.sp = x.sp := by simp [hx1, step3]
      refine ⟨x2, g1.trans g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hx2e, p1]
      · simp [hx2e, s1, hi]
      · intro j hj1 hj2; rw [hi] at hj1; omega
      · intro k _; simp [hx2e, hx1b]
      · simp [hx2e, hx1h]
      · simp [hx2e, e1s]
      · simp [hx2e, e1m]
      · simp [hx2e, e1l]
      · simp [hx2e, e1k]
      · simp [hx2e, s1, h0]
      · simp [hx2e, s1, h1]
      · simp [hx2e, s1, h12]
  | succ m ih =>
      intro x hm hpc hle h0 h1 h12
      have hl64 : len < 2 ^ 64 := by
        have : len ≤ len * 8 := by omega
        omega
      have hlt1 : (x.s.r rl).toNat = len := by rw [h1]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
      have hilt : (x.s.r 14).toNat < len := by omega
      obtain ⟨i, hi⟩ : ∃ i, i = (x.s.r 14).toNat := ⟨_, rfl⟩
      have hiw : (i + 1) * 8 = i * 8 + 8 := by omega
      have hlw : (i + 1) * 8 ≤ len * 8 := by omega
      have g1 : Steps3 P x (step3 (I3.cmpU 14 rl) x) :=
        Steps3.go' (I3.cmpU 14 rl) b hpc (by simpa using hP 0 _ (by simp [copyLoopSW])) (Steps3.refl _)
      obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.cmpU 14 rl) x := ⟨_, rfl⟩
      have c1 : x1.c = false := by simp [hx1, step3, hlt1]; omega
      have p1 : x1.s.pc = b + 1 := by simp [hx1, step3, hpc]
      have f1r : x1.s.r = x.s.r := by simp [hx1, step3]
      have f1h : x1.h = x.h := by simp [hx1, step3]
      have f1b : x1.hb = x.hb := by simp [hx1, step3]
      have f1sp : x1.sp = x.sp := by simp [hx1, step3]
      have f1m : x1.s.m = x.s.m := by simp [hx1, step3]
      have f1l : x1.s.lr = x.s.lr := by simp [hx1, step3]
      have f1k : x1.s.stk = x.s.stk := by simp [hx1, step3]
      rw [← hx1] at g1
      obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.bhs 5) x1 := ⟨_, rfl⟩
      have g2 : Steps3 P x1 x2 := by
        rw [hx2]; exact Steps3.go' (I3.bhs 5) (b + 1) p1 (by simpa using hP 1 _ (by simp [copyLoopSW])) (Steps3.refl _)
      have hx2e : x2 = { x1 with s := { x1.s with pc := x1.s.pc + 1 } } := by rw [hx2]; simp [step3, c1]
      have p2 : x2.s.pc = b + 2 := by simp [hx2e, p1]
      have f2r : x2.s.r = x.s.r := by simp [hx2e, f1r]
      have f2h : x2.h = x.h := by simp [hx2e, f1h]
      have f2b : x2.hb = x.hb := by simp [hx2e, f1b]
      have f2sp : x2.sp = x.sp := by simp [hx2e, f1sp]
      have f2m : x2.s.m = x.s.m := by simp [hx2e, f1m]
      have f2l : x2.s.lr = x.s.lr := by simp [hx2e, f1l]
      have f2k : x2.s.stk = x.s.stk := by simp [hx2e, f1k]
      obtain ⟨x3, hx3⟩ : ∃ x3, x3 = step3 (I3.ldrS 0 rt rs 14) x2 := ⟨_, rfl⟩
      have g3 : Steps3 P x2 x3 := by
        rw [hx3]; exact Steps3.go' (I3.ldrS 0 rt rs 14) (b + 2) p2 (by simpa using hP 2 _ (by simp [copyLoopSW])) (Steps3.refl _)
      have hiw' : i * 8 ≤ len * 8 := by omega
      have hadr : (x.s.r rs + (x.s.r 14 <<< 0)).toNat = src.toNat + i := by
        have := addr_nat (x.s.r rs) (x.s.r 14) 0 i hi.symm (by rw [h0]; simp; omega)
        rw [this, h0]; simp
      have p3 : x3.s.pc = b + 3 := by simp [hx3, step3, p2]
      have f3h : x3.h = x.h := by simp [hx3, step3, f2h]
      have f3b : x3.hb = x.hb := by simp [hx3, step3, f2b]
      have f3sp : x3.sp = x.sp := by simp [hx3, step3, f2sp]
      have f3m : x3.s.m = x.s.m := by simp [hx3, step3, f2m]
      have f3l : x3.s.lr = x.s.lr := by simp [hx3, step3, f2l]
      have f3k : x3.s.stk = x.s.stk := by simp [hx3, step3, f2k]
      have r3 : x3.s.r rt = BitVec.ofNat 64 (rdb x.hb (src.toNat + i) 1) := by
        have e : x3.s.r rt = BitVec.ofNat 64 (rdb x2.hb (x2.s.r rs + (x2.s.r 14 <<< 0)).toNat (2 ^ 0)) := by
          rw [hx3]; simp [step3, St.set]
        rw [e, f2r, f2b, hadr]
      have s3 : ∀ j, j ≠ rt → x3.s.r j = x.s.r j := by
        intro j hj; simp [hx3, step3, St.set, f2r, hj]
      have hr3n : (x3.s.r rt).toNat = rdb x.hb (src.toNat + i) 1 := by
        rw [r3, BitVec.toNat_ofNat]
        apply Nat.mod_eq_of_lt
        have := rdb_lt x.hb 1 (src.toNat + i)
        have : (256 : Nat) ^ 1 < 2 ^ 64 := by decide
        omega
      obtain ⟨x4, hx4⟩ : ∃ x4, x4 = step3 (I3.strS 3 rt rd 14) x3 := ⟨_, rfl⟩
      have g4 : Steps3 P x3 x4 := by
        rw [hx4]; exact Steps3.go' (I3.strS 3 rt rd 14) (b + 3) p3 (by simpa using hP 3 _ (by simp [copyLoopSW])) (Steps3.refl _)
      have hadr2 : (x3.s.r rd + (x3.s.r 14 <<< 3)).toNat = dst.toNat + i * 8 := by
        rw [s3 rd (by omega), s3 14 (by omega), h12]
        have := addr_nat dst (x.s.r 14) 3 i hi.symm (by simp; omega)
        rw [this]
      have f4b : ∀ k, x4.hb k = wrb x.hb (dst.toNat + i * 8) 8 (rdb x.hb (src.toNat + i) 1) k := by
        intro k; simp [hx4, step3, hadr2, f3b, hr3n]
      have p4 : x4.s.pc = b + 4 := by simp [hx4, step3, p3]
      have f4r : x4.s.r = x3.s.r := by simp [hx4, step3]
      have f4h : x4.h = x.h := by simp [hx4, step3, f3h]
      have f4sp : x4.sp = x.sp := by simp [hx4, step3, f3sp]
      have f4m : x4.s.m = x.s.m := by simp [hx4, step3, f3m]
      have f4l : x4.s.lr = x.s.lr := by simp [hx4, step3, f3l]
      have f4k : x4.s.stk = x.s.stk := by simp [hx4, step3, f3k]
      obtain ⟨x5, hx5⟩ : ∃ x5, x5 = step3 (I3.addI 14 14 1) x4 := ⟨_, rfl⟩
      have g5 : Steps3 P x4 x5 := by
        rw [hx5]; exact Steps3.go' (I3.addI 14 14 1) (b + 4) p4 (by simpa using hP 4 _ (by simp [copyLoopSW])) (Steps3.refl _)
      have p5 : x5.s.pc = b + 5 := by simp [hx5, step3, p4]
      have f5h : x5.h = x.h := by simp [hx5, step3, f4h]
      have f5b : x5.hb = x4.hb := by simp [hx5, step3]
      have f5sp : x5.sp = x.sp := by simp [hx5, step3, f4sp]
      have f5m : x5.s.m = x.s.m := by simp [hx5, step3, f4m]
      have f5l : x5.s.lr = x.s.lr := by simp [hx5, step3, f4l]
      have f5k : x5.s.stk = x.s.stk := by simp [hx5, step3, f4k]
      have r5 : ∀ j, j ≠ rt → j ≠ 14 → x5.s.r j = x.s.r j := by
        intro j hi3 hj
        simp [hx5, step3, St.set, f4r, hj]
        exact s3 j hi3
      have r14 : (x5.s.r 14).toNat = i + 1 := by
        have e14 : x5.s.r 14 = x.s.r 14 + BitVec.ofNat 64 1 := by
          simp [hx5, step3, St.set, f4r, s3 14 (by omega)]
        rw [e14, BitVec.toNat_add]; simp
        omega
      obtain ⟨x6, hx6⟩ : ∃ x6, x6 = step3 (I3.base (I2.bk 5)) x5 := ⟨_, rfl⟩
      have g6 : Steps3 P x5 x6 := by
        rw [hx6]; exact Steps3.go' (I3.base (I2.bk 5)) (b + 5) p5 (by simpa using hP 5 _ (by simp [copyLoopSW])) (Steps3.refl _)
      have p6 : x6.s.pc = b := by simp [hx6, step3, step2, p5]
      have f6r : x6.s.r = x5.s.r := by simp [hx6, step3, step2]
      have f6h : x6.h = x.h := by simp [hx6, step3, f5h]
      have f6b : x6.hb = x5.hb := by simp [hx6, step3]
      have f6sp : x6.sp = x.sp := by simp [hx6, step3, f5sp]
      have f6m : x6.s.m = x.s.m := by simp [hx6, step3, step2, f5m]
      have f6l : x6.s.lr = x.s.lr := by simp [hx6, step3, step2, f5l]
      have f6k : x6.s.stk = x.s.stk := by simp [hx6, step3, step2, f5k]
      have hm' : len - (x6.s.r 14).toNat = m := by rw [f6r, r14]; omega
      have hr0 : x6.s.r rs = src := by rw [f6r, r5 rs (by omega) (by omega), h0]
      have hr1 : x6.s.r rl = BitVec.ofNat 64 len := by rw [f6r, r5 rl (by omega) (by omega), h1]
      have hr12 : x6.s.r rd = dst := by rw [f6r, r5 rd (by omega) (by omega), h12]
      obtain ⟨y, hy, ypc, y14, yh1, yh2, yhh, ysp, ym, ylr, ystk, y0, y1, y12⟩ :=
        ih x6 hm' p6 (by rw [f6r, r14]; omega) hr0 hr1 hr12
      have hx6b : ∀ k, x6.hb k = wrb x.hb (dst.toNat + i * 8) 8 (rdb x.hb (src.toNat + i) 1) k := by
        intro k; rw [f6b, f5b]; exact f4b k
      have r14x : (x6.s.r 14).toNat = i + 1 := by rw [f6r, r14]
      rw [r14x] at yh1 yh2
      refine ⟨y, g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans hy))))), ypc, y14, ?_, ?_, by rw [yhh, f6h], by rw [ysp, f6sp], by rw [ym, f6m],
        by rw [ylr, f6l], by rw [ystk, f6k], y0, y1, y12⟩
      · intro j hj1 hj2
        rw [← hi] at hj1
        by_cases hji : j < i * 8 + 8
        · rw [yh2 (dst.toNat + j) (by intro j' hj' _; omega), hx6b]
          have hk : j - i * 8 < 8 := by omega
          have := wrb_nar8 x.hb (src.toNat + i) (dst.toNat + i * 8) (j - i * 8) hk
          have e1 : dst.toNat + i * 8 + (j - i * 8) = dst.toNat + j := by omega
          rw [e1] at this; rw [this]
          have e2 : j / 8 = i := by omega
          by_cases hz : j - i * 8 = 0
          · have h4 : j % 8 = 0 := by omega
            simp [hz, h4, e2]
          · have h4 : ¬ j % 8 = 0 := by omega
            simp [hz, h4]
        · rw [yh1 j (by omega) hj2]
          by_cases h4 : j % 8 = 0
          · simp only [h4, if_true]
            rw [hx6b]
            unfold wrb
            rw [if_neg]
            intro hc
            omega
          · simp [h4]
      · intro k hk
        rw [yh2 k (by intro j hj1 hj2; exact hk j (by rw [← hi]; omega) hj2), hx6b]
        unfold wrb
        rw [if_neg]
        intro hc
        have := hk (k - dst.toNat) (by rw [← hi]; omega) (by omega)
        omega

theorem bytes_gen (nW : W) (nN sh : Nat) (h : nW.toNat = nN) (hlt : nN * 2 ^ sh < 2 ^ 50) :
    (((((nW <<< sh) + BitVec.ofNat 64 15) >>> 4) <<< 4) + BitVec.ofNat 64 16).toNat = ((nN * 2 ^ sh + 15) / 16) * 16 + 16 := by
  have e1 : (nW <<< sh).toNat = nN * 2 ^ sh := by
    rw [BitVec.toNat_shiftLeft, h, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
  have e2 : ((nW <<< sh) + BitVec.ofNat 64 15).toNat = nN * 2 ^ sh + 15 := by
    rw [BitVec.toNat_add, e1]; simp; omega
  have e3 : (((nW <<< sh) + BitVec.ofNat 64 15) >>> 4).toNat = (nN * 2 ^ sh + 15) / 16 := by
    rw [BitVec.toNat_ushiftRight, e2, Nat.shiftRight_eq_div_pow]
  have e4 : ((((nW <<< sh) + BitVec.ofNat 64 15) >>> 4) <<< 4).toNat = ((nN * 2 ^ sh + 15) / 16) * 16 := by
    rw [BitVec.toNat_shiftLeft, e3, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, e4]; simp; omega

/-- 作業領域を取る入口の後ろ半分: 文字数 `n` が `x9` に入っているところから(`mov x10,x9` から)。
`n` 文字ぶんを `sh`(ascii 0・utf32 2)のバイト幅で数え、16 に切り上げ + 16 バイトを `sp` から取り、先頭の 8 バイト前に `n` を置く。 -/
def growTail (cp cl sh : Nat) : List I3 :=
  [I3.base (I2.base (I.mov 10 9)),
   I3.lslI 9 9 sh, I3.addI 9 9 15, I3.lsrI 9 9 4, I3.lslI 9 9 4, I3.addI 9 9 16, I3.subSp 9, I3.spAdd 12 16,
   I3.strN 10 12 8, I3.base (I2.base (I.ldr 0 cp)), I3.base (I2.base (I.ldr 1 cl)), I3.base (I2.base (I.movi 14 0))]

def growCodeS (cp cl sh : Nat) : Array I3 :=
  (growTail cp cl sh).toArray ++ copyLoopS sh ++ #[I3.base (I2.base (I.str 12 cp))]

theorem growTail_len (cp cl sh : Nat) : (growTail cp cl sh).length = 12 := rfl

theorem growTail_nobr (cp cl sh : Nat) : ∀ i ∈ growTail cp cl sh, nobr i := by
  intro i hi
  simp [growTail] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [nobr]

theorem growCodeS_pre (cp cl sh : Nat) (k : Nat) (hk : k < 12) :
    (growCodeS cp cl sh)[k]? = (growTail cp cl sh)[k]? := by
  have hA : (growTail cp cl sh).toArray.size = 12 := by simp [growTail_len]
  unfold growCodeS
  rw [Array.getElem?_append_left (by simp [hA, copyLoopS_size]; omega), Array.getElem?_append_left (by omega)]
  simp

theorem growCodeS_loop (cp cl sh : Nat) (k : Nat) (x : I3) (h : (copyLoopS sh)[k]? = some x) :
    (growCodeS cp cl sh)[12 + k]? = some x := by
  have hA : (growTail cp cl sh).toArray.size = 12 := by simp [growTail_len]
  have hk : k < 6 := by
    cases Nat.lt_or_ge k 6 with
    | inl h' => exact h'
    | inr h' => rw [Array.getElem?_eq_none (by rw [copyLoopS_size]; exact h')] at h; cases h
  unfold growCodeS
  rw [Array.getElem?_append_left (by simp [hA, copyLoopS_size]; omega), Array.getElem?_append_right (by omega)]
  rw [hA, show 12 + k - 12 = k by omega]; exact h

theorem growCodeS_last (cp cl sh : Nat) : (growCodeS cp cl sh)[18]? = some (I3.base (I2.base (I.str 12 cp))) := by
  have hA : (growTail cp cl sh).toArray.size = 12 := by simp [growTail_len]
  unfold growCodeS
  rw [Array.getElem?_append_right (by simp [hA, copyLoopS_size])]
  simp [hA, copyLoopS_size]


/-- 文字列の入口の後ろ半分(`pre_grow` の文字列の枝): `x9 = n`(文字数)から作業領域を取り、累積を文字ごとに写し、仮引数を作業領域へ向ける。
`w = 2^sh`(ascii 1・utf32 4)バイト幅。領域は `sp` から `((n·w+15)/16)×16 + 16` バイト下で、先頭の 8 バイト前(語のメモリ `h`)に `n` が入る。
元の文字列(`sp` 以上)・`sp` 以上のバイト・ほかの枠・`lr`・フレームは変わらない。 -/
theorem growTailS_ok (P : Array I3) (b : Nat) (cp cl sh w nN : Nat) (hw : 2 ^ sh = w) (hw0 : 0 < w) (hrd : w ≤ 8)
    (hP : ∀ k x, (growCodeS cp cl sh)[k]? = some x → P[b + k]? = some x)
    (x : HSt) (hpc : x.s.pc = b) (hR9 : x.s.r 9 = BitVec.ofNat 64 nN)
    (hn : nN * w < 2 ^ 50) (hlen : (x.s.m cl).toNat ≤ nN)
    (hsrc : x.sp.toNat ≤ (x.s.m cp).toNat)
    (hs : (x.s.m cp).toNat + (x.s.m cl).toNat * w < 2 ^ 64)
    (hsp : x.sp.toNat % 16 = 0) (hroom : nN * w + 32 ≤ x.sp.toNat) :
    ∃ y, Steps3 P x y ∧ y.s.pc = b + 18 + 1 ∧
      y.sp.toNat = x.sp.toNat - (((nN * w + 15) / 16) * 16 + 16) ∧
      (y.s.m cp).toNat = y.sp.toNat + 16 ∧ (∀ i, i ≠ cp → y.s.m i = x.s.m i) ∧
      y.h ((y.sp.toNat + 16) / 8 - 1) = BitVec.ofNat 64 nN ∧
      (∀ j, j < (x.s.m cl).toNat * w → y.hb (y.sp.toNat + 16 + j) = x.hb ((x.s.m cp).toNat + j)) ∧
      (∀ k, x.sp.toNat ≤ k → y.hb k = x.hb k) ∧
      (∀ k, x.sp.toNat / 8 ≤ k → y.h k = x.h k) ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  have hnlt : nN < 2 ^ 50 := by
    have : nN ≤ nN * w := Nat.le_mul_of_pos_right nN hw0
    omega
  have hclw : (x.s.m cl).toNat * w ≤ nN * w := Nat.mul_le_mul_right w hlen
  obtain ⟨x12, hx12⟩ : ∃ x12, x12 = runL (growTail cp cl sh) x := ⟨_, rfl⟩
  obtain ⟨g1, p1⟩ := runL_ok P b (growTail cp cl sh) x 0 (by simpa using hpc) (growTail_nobr cp cl sh)
    (fun k hk => by
      have hk' : k < 12 := by simpa [growTail_len] using hk
      have := hP k ((growTail cp cl sh)[k]) (by rw [growCodeS_pre cp cl sh k hk']; exact List.getElem?_eq_getElem hk)
      exact this)
  rw [← hx12] at g1 p1
  simp [growTail_len] at p1
  have fr12 : x12.s.r 12 = x.sp - ((((x.s.r 9 <<< sh) + BitVec.ofNat 64 15) >>> 4 <<< 4) + BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := by
    rw [hx12]; rfl
  have fr0 : x12.s.r 0 = x.s.m cp := by rw [hx12]; rfl
  have fr1 : x12.s.r 1 = x.s.m cl := by rw [hx12]; rfl
  have fr14 : x12.s.r 14 = 0 := by rw [hx12]; rfl
  have fsp : x12.sp = x.sp - ((((x.s.r 9 <<< sh) + BitVec.ofNat 64 15) >>> 4 <<< 4) + BitVec.ofNat 64 16) := by
    rw [hx12]; rfl
  have fm : x12.s.m = x.s.m := by rw [hx12]; rfl
  have fl : x12.s.lr = x.s.lr := by rw [hx12]; rfl
  have fk : x12.s.stk = x.s.stk := by rw [hx12]; rfl
  have fb : x12.hb = x.hb := by rw [hx12]; rfl
  have fh : x12.h = fun k => if k = (x12.s.r 12 - BitVec.ofNat 64 8).toNat / 8 then x.s.r 9 else x.h k := by
    rw [hx12]; rfl
  have hnW : (x.s.r 9).toNat = nN := by rw [hR9, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hB := bytes_gen (x.s.r 9) nN sh hnW (by rw [hw]; omega)
  obtain ⟨Bw, hBw⟩ : ∃ Bw : W, Bw = ((((x.s.r 9 <<< sh) + BitVec.ofNat 64 15) >>> 4 <<< 4) + BitVec.ofNat 64 16) := ⟨_, rfl⟩
  rw [← hBw] at fsp fr12 hB
  have hBn : Bw.toNat = (nN * w + 15) / 16 * 16 + 16 := by rw [hB, hw]
  have hspN : x12.sp.toNat = x.sp.toNat - Bw.toNat := by
    rw [fsp, BitVec.toNat_sub]; omega
  have hdst : (x12.s.r 12).toNat = x.sp.toNat - Bw.toNat + 16 := by
    rw [fr12, BitVec.toNat_add, BitVec.toNat_sub]
    simp
    omega
  obtain ⟨y, gy, ypc, y14, yb1, yb2, yhh, ysp, ym, ylr, ystk, y0, y1, y12⟩ :=
    copyLoopS_ok P (b + 12) sh w hw hw0
      (fun k x' hk => by
        have := hP (12 + k) x' (growCodeS_loop cp cl sh k x' hk)
        rw [← Nat.add_assoc] at this; exact this)
      (x.s.m cp) (x12.s.r 12) (x.s.m cl).toNat hs (by rw [hdst]; omega)
      (Or.inl (by rw [hdst]; omega)) hrd _ x12 rfl (by rw [p1]) (by rw [fr14]; simp) fr0
      (by rw [fr1]; simp) rfl
  have g2 : Steps3 P y (step3 (I3.base (I2.base (I.str 12 cp))) y) :=
    Steps3.go' _ (b + 18) (by rw [ypc]) (by have := hP 18 _ (growCodeS_last cp cl sh); exact this) (Steps3.refl _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = step3 (I3.base (I2.base (I.str 12 cp))) y := ⟨_, rfl⟩
  rw [← hY] at g2
  have Yh : Y.h = y.h := by rw [hY]; rfl
  have Yb : Y.hb = y.hb := by rw [hY]; rfl
  have Ysp : Y.sp = y.sp := by rw [hY]; rfl
  have Ym : ∀ i, Y.s.m i = if i = cp then y.s.r 12 else y.s.m i := by intro i; rw [hY]; rfl
  have Ylr : Y.s.lr = y.s.lr := by rw [hY]; rfl
  have Ystk : Y.s.stk = y.s.stk := by rw [hY]; rfl
  have Ypc : Y.s.pc = b + 18 + 1 := by rw [hY]; simp [step3, step2, step, ypc]
  have hd12 : (y.s.r 12).toNat = x.sp.toNat - Bw.toNat + 16 := by rw [y12, hdst]
  have hysp : y.sp.toNat = x.sp.toNat - Bw.toNat := by rw [ysp, hspN]
  have hd8 : (x12.s.r 12 - BitVec.ofNat 64 8).toNat = x.sp.toNat - Bw.toNat + 8 := by
    rw [BitVec.toNat_sub, hdst]; simp; omega
  have hx12h : ∀ k, x12.h k = if k = (x.sp.toNat - Bw.toNat + 8) / 8 then BitVec.ofNat 64 nN else x.h k := by
    intro k; rw [fh]; simp only [hd8, hR9]
  refine ⟨Y, g1.trans (gy.trans g2), Ypc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Ysp, hysp, hBn]
  · rw [Ym, if_pos rfl, Ysp, hd12, hysp]
  · intro i hi; rw [Ym, if_neg hi, ym, fm]
  · rw [Yh, Ysp, hysp, yhh]
    have hk : (x.sp.toNat - Bw.toNat + 16) / 8 - 1 = (x.sp.toNat - Bw.toNat + 8) / 8 := by omega
    rw [hk, hx12h]; simp
  · intro j hj
    rw [Yb, Ysp, hysp]
    have := yb1 j (by rw [fr14]; simp) hj
    rw [hdst] at this
    rw [this, fb]
  · intro k hk
    rw [Yb, yb2 k (by intro j hj1 hj2; rw [hdst]; omega), fb]
  · intro k hk
    rw [Yh, yhh, hx12h]
    have hne : k ≠ (x.sp.toNat - Bw.toNat + 8) / 8 := by omega
    rw [if_neg hne]
  · rw [Ylr, ylr, fl]
  · rw [Ystk, ystk, fk]


def growCodeL (cp cl : Nat) : Array I3 :=
  (growTail cp cl 3).toArray ++ copyLoop ++ #[I3.base (I2.base (I.str 12 cp))]

theorem growCodeL_pre (cp cl : Nat) (k : Nat) (hk : k < 12) :
    (growCodeL cp cl)[k]? = (growTail cp cl 3)[k]? := by
  have hA : (growTail cp cl 3).toArray.size = 12 := by simp [growTail_len]
  unfold growCodeL
  rw [Array.getElem?_append_left (by simp [hA, copyLoop_size]; omega), Array.getElem?_append_left (by omega)]
  simp

theorem growCodeL_loop (cp cl : Nat) (k : Nat) (x : I3) (h : copyLoop[k]? = some x) :
    (growCodeL cp cl)[12 + k]? = some x := by
  have hA : (growTail cp cl 3).toArray.size = 12 := by simp [growTail_len]
  have hk : k < 6 := by
    cases Nat.lt_or_ge k 6 with
    | inl h' => exact h'
    | inr h' => rw [Array.getElem?_eq_none (by rw [copyLoop_size]; exact h')] at h; cases h
  unfold growCodeL
  rw [Array.getElem?_append_left (by simp [hA, copyLoop_size]; omega), Array.getElem?_append_right (by omega)]
  rw [hA, show 12 + k - 12 = k by omega]; exact h

theorem growCodeL_last (cp cl : Nat) : (growCodeL cp cl)[18]? = some (I3.base (I2.base (I.str 12 cp))) := by
  have hA : (growTail cp cl 3).toArray.size = 12 := by simp [growTail_len]
  unfold growCodeL
  rw [Array.getElem?_append_right (by simp [hA, copyLoop_size])]
  simp [hA, copyLoop_size]

/-- リストの入口の後ろ半分(`x9 = n`(要素数)から)。`growEntry_ok` の後ろ半分と同じ結論 -/
theorem growTailL_ok (P : Array I3) (b : Nat) (cp cl nN : Nat)
    (hP : ∀ k x, (growCodeL cp cl)[k]? = some x → P[b + k]? = some x)
    (x : HSt) (hpc : x.s.pc = b) (hR9 : x.s.r 9 = BitVec.ofNat 64 nN)
    (hn : nN < 2 ^ 50) (hlen : (x.s.m cl).toNat ≤ nN)
    (hsa : (x.s.m cp).toNat % 8 = 0) (hsrc : x.sp.toNat ≤ (x.s.m cp).toNat)
    (hs : (x.s.m cp).toNat + 8 * (x.s.m cl).toNat < 2 ^ 64)
    (hsp : x.sp.toNat % 16 = 0) (hroom : 8 * nN + 32 ≤ x.sp.toNat) :
    ∃ y, Steps3 P x y ∧ y.s.pc = b + 19 ∧
      y.sp.toNat = x.sp.toNat - (((8 * nN + 15) / 16) * 16 + 16) ∧
      (y.s.m cp).toNat = y.sp.toNat + 16 ∧ (∀ i, i ≠ cp → y.s.m i = x.s.m i) ∧
      y.h ((y.sp.toNat + 16) / 8 - 1) = BitVec.ofNat 64 nN ∧
      (∀ j, j < (x.s.m cl).toNat → y.h ((y.sp.toNat + 16) / 8 + j) = x.h ((x.s.m cp).toNat / 8 + j)) ∧
      (∀ k, x.sp.toNat / 8 ≤ k → y.h k = x.h k) ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  obtain ⟨x12, hx12⟩ : ∃ x12, x12 = runL (growTail cp cl 3) x := ⟨_, rfl⟩
  obtain ⟨g1, p1⟩ := runL_ok P b (growTail cp cl 3) x 0 (by simpa using hpc) (growTail_nobr cp cl 3)
    (fun k hk => by
      have hk' : k < 12 := by simpa [growTail_len] using hk
      have := hP k ((growTail cp cl 3)[k]) (by rw [growCodeL_pre cp cl k hk']; exact List.getElem?_eq_getElem hk)
      exact this)
  rw [← hx12] at g1 p1
  simp [growTail_len] at p1
  have fr12 : x12.s.r 12 = x.sp - ((((x.s.r 9 <<< 3) + BitVec.ofNat 64 15) >>> 4 <<< 4) + BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := by
    rw [hx12]; rfl
  have fr0 : x12.s.r 0 = x.s.m cp := by rw [hx12]; rfl
  have fr1 : x12.s.r 1 = x.s.m cl := by rw [hx12]; rfl
  have fr14 : x12.s.r 14 = 0 := by rw [hx12]; rfl
  have fsp : x12.sp = x.sp - ((((x.s.r 9 <<< 3) + BitVec.ofNat 64 15) >>> 4 <<< 4) + BitVec.ofNat 64 16) := by
    rw [hx12]; rfl
  have fm : x12.s.m = x.s.m := by rw [hx12]; rfl
  have fl : x12.s.lr = x.s.lr := by rw [hx12]; rfl
  have fk : x12.s.stk = x.s.stk := by rw [hx12]; rfl
  have fh : x12.h = fun k => if k = (x12.s.r 12 - BitVec.ofNat 64 8).toNat / 8 then x.s.r 9 else x.h k := by
    rw [hx12]; rfl
  have hnW : (x.s.r 9).toNat = nN := by rw [hR9, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hB := bytes_w (x.s.r 9) nN hnW hn
  obtain ⟨Bw, hBw⟩ : ∃ Bw : W, Bw = ((((x.s.r 9 <<< 3) + BitVec.ofNat 64 15) >>> 4 <<< 4) + BitVec.ofNat 64 16) := ⟨_, rfl⟩
  rw [← hBw] at fsp fr12 hB
  have hBn : Bw.toNat = (8 * nN + 15) / 16 * 16 + 16 := hB
  have hspN : x12.sp.toNat = x.sp.toNat - Bw.toNat := by
    rw [fsp, BitVec.toNat_sub]; omega
  have hdst : (x12.s.r 12).toNat = x.sp.toNat - Bw.toNat + 16 := by
    rw [fr12, BitVec.toNat_add, BitVec.toNat_sub]
    simp
    omega
  obtain ⟨y, gy, ypc, y14, yh1, yh2, ysp, ym, ylr, ystk, y0, y1, y12⟩ :=
    copyLoop_ok P (b + 12) (fun k x' hk => by
        have := hP (12 + k) x' (growCodeL_loop cp cl k x' hk)
        rw [← Nat.add_assoc] at this; exact this)
      (x.s.m cp) (x12.s.r 12) (x.s.m cl).toNat hsa (by rw [hdst]; omega) hs (by rw [hdst]; omega)
      (Or.inl (by rw [hdst]; omega)) _ x12 rfl (by rw [p1]) (by rw [fr14]; simp) fr0
      (by rw [fr1]; simp) rfl
  have g2 : Steps3 P y (step3 (I3.base (I2.base (I.str 12 cp))) y) :=
    Steps3.go' _ (b + 18) (by rw [ypc]) (by have := hP 18 _ (growCodeL_last cp cl); exact this) (Steps3.refl _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = step3 (I3.base (I2.base (I.str 12 cp))) y := ⟨_, rfl⟩
  rw [← hY] at g2
  have Yh : Y.h = y.h := by rw [hY]; rfl
  have Ysp : Y.sp = y.sp := by rw [hY]; rfl
  have Ym : ∀ i, Y.s.m i = if i = cp then y.s.r 12 else y.s.m i := by intro i; rw [hY]; rfl
  have Ylr : Y.s.lr = y.s.lr := by rw [hY]; rfl
  have Ystk : Y.s.stk = y.s.stk := by rw [hY]; rfl
  have Ypc : Y.s.pc = b + 19 := by rw [hY]; simp [step3, step2, step, ypc]
  have hd12 : (y.s.r 12).toNat = x.sp.toNat - Bw.toNat + 16 := by rw [y12, hdst]
  have hysp : y.sp.toNat = x.sp.toNat - Bw.toNat := by rw [ysp, hspN]
  have hd8 : (x12.s.r 12 - BitVec.ofNat 64 8).toNat = x.sp.toNat - Bw.toNat + 8 := by
    rw [BitVec.toNat_sub, hdst]; simp; omega
  have hx12h : ∀ k, x12.h k = if k = (x.sp.toNat - Bw.toNat + 8) / 8 then BitVec.ofNat 64 nN else x.h k := by
    intro k; rw [fh]; simp only [hd8, hR9]
  refine ⟨Y, g1.trans (gy.trans g2), Ypc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Ysp, hysp, hBn]
  · rw [Ym, if_pos rfl, Ysp, hd12, hysp]
  · intro i hi; rw [Ym, if_neg hi, ym, fm]
  · rw [Yh, Ysp, hysp]
    have hk : (x.sp.toNat - Bw.toNat + 16) / 8 - 1 = (x.sp.toNat - Bw.toNat + 8) / 8 := by omega
    rw [hk, yh2 _ (by intro j hj1 hj2; omega), hx12h]; simp
  · intro j hj
    rw [Yh, Ysp, hysp]
    have := yh1 j (by rw [fr14]; simp) hj
    rw [hdst] at this
    rw [this, hx12h]
    have hne : (x.s.m cp).toNat / 8 + j ≠ (x.sp.toNat - Bw.toNat + 8) / 8 := by omega
    rw [if_neg hne]
  · intro k hk
    rw [Yh, yh2 k (by intro j hj1 hj2; rw [hdst]; omega), hx12h]
    have hne : k ≠ (x.sp.toNat - Bw.toNat + 8) / 8 := by omega
    rw [if_neg hne]
  · rw [Ylr, ylr, fl]
  · rw [Ystk, ystk, fk]


/-! ### 輪: 食う器が複数の入口(`pre_grow_one` の `isinstance(e, tuple)` の枝)

作業領域の要素数 `n = ||acc|| + d × (食う器の長さの和)`。`x9 = ||acc||` から食う器ごとに `x10 = 長さ; x11 = d; x10 *= x11; x9 += x10` と足していき、
そのあとは食う器 1 つのときと同じ後ろ半分(`growTail`)。食う器が 1 つなら `growPre` の前半 5 命令と同じ。 -/

def eatI (e d : Nat) : List I3 :=
  [bb (I.ldr 10 e), bb (I.movi 11 d), bb (I.mul 10 10 11), bb (I.adds 9 9 10)]

def sumPre (cl d : Nat) (els : List Nat) : List I3 :=
  bb (I.ldr 9 cl) :: els.flatMap (fun e => eatI e d)

def ringW (m : Nat → W) (d : Nat) : List Nat → W → W
  | [], a => a
  | e :: es, a => ringW m d es (a + m e * BitVec.ofInt 64 d)

theorem eatI_nobr (e d : Nat) : ∀ i ∈ eatI e d, nobr i := by
  intro i hi
  simp [eatI] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp [nobr, bb]

theorem sumPre_nobr (cl d : Nat) (els : List Nat) : ∀ i ∈ sumPre cl d els, nobr i := by
  intro i hi
  simp only [sumPre, List.mem_cons, List.mem_flatMap] at hi
  rcases hi with rfl | ⟨e, _, hi⟩
  · simp [nobr, bb]
  · exact eatI_nobr e d i hi

theorem sumPre_len (cl d : Nat) (els : List Nat) : (sumPre cl d els).length = 1 + 4 * els.length := by
  simp only [sumPre, List.length_cons, List.length_flatMap]
  have : ∀ (l : List Nat), (l.map (fun e => (eatI e d).length)).sum = 4 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp [eatI] at *; omega
  rw [this]; omega

theorem eat_run (e d : Nat) (y : HSt) :
    (runL (eatI e d) y).s.r 9 = y.s.r 9 + y.s.m e * BitVec.ofInt 64 d ∧ (runL (eatI e d) y).s.m = y.s.m ∧
    (runL (eatI e d) y).sp = y.sp ∧ (runL (eatI e d) y).h = y.h ∧ (runL (eatI e d) y).hb = y.hb ∧
    (runL (eatI e d) y).s.lr = y.s.lr ∧ (runL (eatI e d) y).s.stk = y.s.stk ∧
    (runL (eatI e d) y).s.pc = y.s.pc + 4 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ring_run (d : Nat) : ∀ (els : List Nat) (y : HSt),
    (runL (els.flatMap (fun e => eatI e d)) y).s.r 9 = ringW y.s.m d els (y.s.r 9) ∧
    (runL (els.flatMap (fun e => eatI e d)) y).s.m = y.s.m ∧ (runL (els.flatMap (fun e => eatI e d)) y).sp = y.sp ∧
    (runL (els.flatMap (fun e => eatI e d)) y).h = y.h ∧ (runL (els.flatMap (fun e => eatI e d)) y).hb = y.hb ∧
    (runL (els.flatMap (fun e => eatI e d)) y).s.lr = y.s.lr ∧ (runL (els.flatMap (fun e => eatI e d)) y).s.stk = y.s.stk := by
  intro els
  induction els with
  | nil => intro y; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons e es ih =>
      intro y
      have hrun : runL ((e :: es).flatMap (fun e => eatI e d)) y = runL (es.flatMap (fun e => eatI e d)) (runL (eatI e d) y) := by
        rw [List.flatMap_cons, runL_append]
      rw [hrun]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := eat_run e d y
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ih (runL (eatI e d) y)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [b1, a2, a1]; rfl
      · rw [b2, a2]
      · rw [b3, a3]
      · rw [b4, a4]
      · rw [b5, a5]
      · rw [b6, a6]
      · rw [b7, a7]

theorem ringW_nat (m : Nat → W) (d : Nat) (hd : d < 2 ^ 50) :
    ∀ (els : List Nat) (a : W), a.toNat + d * (els.map (fun e => (m e).toNat)).sum < 2 ^ 50 →
      (ringW m d els a).toNat = a.toNat + d * (els.map (fun e => (m e).toNat)).sum := by
  intro els
  induction els with
  | nil => intro a _; simp [ringW]
  | cons e es ih =>
      intro a h
      simp only [List.map_cons, List.sum_cons, Nat.mul_add] at h ⊢
      have hEl : (m e * BitVec.ofInt 64 d).toNat = d * (m e).toNat := by
        have : BitVec.ofInt 64 (d : Int) = BitVec.ofNat 64 d := BitVec.ofInt_natCast ..
        have hd64 : d % 2 ^ 64 = d := Nat.mod_eq_of_lt (by omega)
        have hlt : d * (m e).toNat < 2 ^ 64 := by omega
        rw [this, BitVec.toNat_mul, BitVec.toNat_ofNat, hd64, Nat.mul_comm]
        exact Nat.mod_eq_of_lt hlt
      have hs : (a + m e * BitVec.ofInt 64 d).toNat = a.toNat + d * (m e).toNat := by
        rw [BitVec.toNat_add, hEl]; exact Nat.mod_eq_of_lt (by omega)
      simp only [ringW]
      rw [ih _ (by rw [hs]; omega), hs]
      omega


def ringCodeL (cp cl d : Nat) (els : List Nat) : Array I3 := (sumPre cl d els).toArray ++ growCodeL cp cl
def ringCodeS (cp cl d : Nat) (els : List Nat) (sh : Nat) : Array I3 := (sumPre cl d els).toArray ++ growCodeS cp cl sh

theorem ring_pre {α : Type} (A B : Array α) (k : Nat) (hk : k < A.size) : (A ++ B)[k]? = A[k]? := arr_left A B k hk

/-- 前半(食う器の長さの和を `x9` へ): 終わると `x9 = ||acc|| + d × Σ(食う器の長さ)`、メモリ・`sp`・`lr`・フレームは変わらない -/
theorem sumPre_ok (P : Array I3) (b : Nat) (cl d : Nat) (els : List Nat)
    (hP : ∀ k (hk : k < (sumPre cl d els).length), P[b + k]? = some (sumPre cl d els)[k])
    (x : HSt) (hpc : x.s.pc = b) (hd : d < 2 ^ 50)
    (hT : (x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum < 2 ^ 50) :
    ∃ z, Steps3 P x z ∧ z.s.pc = b + (1 + 4 * els.length) ∧
      z.s.r 9 = BitVec.ofNat 64 ((x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum) ∧
      z.s.m = x.s.m ∧ z.sp = x.sp ∧ z.h = x.h ∧ z.hb = x.hb ∧ z.s.lr = x.s.lr ∧ z.s.stk = x.s.stk := by
  obtain ⟨g, p⟩ := runL_ok P b (sumPre cl d els) x 0 (by simpa using hpc) (sumPre_nobr cl d els) (by simpa using hP)
  rw [sumPre_len] at p
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = step3 (bb (I.ldr 9 cl)) x := ⟨_, rfl⟩
  have hrun : runL (sumPre cl d els) x = runL (els.flatMap (fun e => eatI e d)) x0 := by
    rw [hx0]; rfl
  have e9 : x0.s.r 9 = x.s.m cl := by rw [hx0]; rfl
  have em : x0.s.m = x.s.m := by rw [hx0]; rfl
  have esp : x0.sp = x.sp := by rw [hx0]; rfl
  have eh : x0.h = x.h := by rw [hx0]; rfl
  have eb : x0.hb = x.hb := by rw [hx0]; rfl
  have el : x0.s.lr = x.s.lr := by rw [hx0]; rfl
  have ek : x0.s.stk = x.s.stk := by rw [hx0]; rfl
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ring_run d els x0
  rw [← hrun] at r1 r2 r3 r4 r5 r6 r7
  refine ⟨runL (sumPre cl d els) x, g, by simpa using p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r1, e9, em]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ringW_nat x.s.m d hd els (x.s.m cl) hT
  · rw [r2, em]
  · rw [r3, esp]
  · rw [r4, eh]
  · rw [r5, eb]
  · rw [r6, el]
  · rw [r7, ek]


theorem ringCodeL_sum (cp cl d : Nat) (els : List Nat) (k : Nat) (hk : k < (sumPre cl d els).length) :
    (ringCodeL cp cl d els)[k]? = some (sumPre cl d els)[k] := by
  unfold ringCodeL
  rw [arr_left _ _ _ (by simpa using hk)]; simp [List.getElem?_eq_getElem hk]

theorem ringCodeL_grow (cp cl d : Nat) (els : List Nat) (k : Nat) :
    (ringCodeL cp cl d els)[(1 + 4 * els.length) + k]? = (growCodeL cp cl)[k]? := by
  unfold ringCodeL
  have : (sumPre cl d els).toArray.size = 1 + 4 * els.length := by simp [sumPre_len]
  rw [← this]; exact arr_right _ _ _

theorem ringCodeS_sum (cp cl d : Nat) (els : List Nat) (sh k : Nat) (hk : k < (sumPre cl d els).length) :
    (ringCodeS cp cl d els sh)[k]? = some (sumPre cl d els)[k] := by
  unfold ringCodeS
  rw [arr_left _ _ _ (by simpa using hk)]; simp [List.getElem?_eq_getElem hk]

theorem ringCodeS_grow (cp cl d : Nat) (els : List Nat) (sh k : Nat) :
    (ringCodeS cp cl d els sh)[(1 + 4 * els.length) + k]? = (growCodeS cp cl sh)[k]? := by
  unfold ringCodeS
  have : (sumPre cl d els).toArray.size = 1 + 4 * els.length := by simp [sumPre_len]
  rw [← this]; exact arr_right _ _ _

/-- 輪(リスト): 食う器が `els`(長さの枠の並び)の入口の全体。作業領域の要素数 `T = ||acc|| + d × Σ(食う器の長さ)` -/
theorem ringEntryL_ok (P : Array I3) (b : Nat) (cp cl d : Nat) (els : List Nat)
    (hP : ∀ k x, (ringCodeL cp cl d els)[k]? = some x → P[b + k]? = some x)
    (x : HSt) (hpc : x.s.pc = b) (hd : d < 2 ^ 50)
    (hn : (x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum < 2 ^ 50)
    (hsa : (x.s.m cp).toNat % 8 = 0) (hsrc : x.sp.toNat ≤ (x.s.m cp).toNat)
    (hs : (x.s.m cp).toNat + 8 * (x.s.m cl).toNat < 2 ^ 64)
    (hsp : x.sp.toNat % 16 = 0)
    (hroom : 8 * ((x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum) + 32 ≤ x.sp.toNat) :
    ∃ y, Steps3 P x y ∧ y.s.pc = b + (1 + 4 * els.length) + 19 ∧
      y.sp.toNat = x.sp.toNat - (((8 * ((x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum) + 15) / 16) * 16 + 16) ∧
      (y.s.m cp).toNat = y.sp.toNat + 16 ∧ (∀ i, i ≠ cp → y.s.m i = x.s.m i) ∧
      y.h ((y.sp.toNat + 16) / 8 - 1) = BitVec.ofNat 64 ((x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum) ∧
      (∀ j, j < (x.s.m cl).toNat → y.h ((y.sp.toNat + 16) / 8 + j) = x.h ((x.s.m cp).toNat / 8 + j)) ∧
      (∀ k, x.sp.toNat / 8 ≤ k → y.h k = x.h k) ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  obtain ⟨z, gz, zpc, z9, zm, zsp, zh, zhb, zl, zk⟩ := sumPre_ok P b cl d els
    (fun k hk => hP k _ (ringCodeL_sum cp cl d els k hk)) x hpc hd hn
  obtain ⟨y, gy, ypc, ysp, ym, yo, yhead, ycopy, yabove, ylr, ystk⟩ := growTailL_ok P (b + (1 + 4 * els.length)) cp cl
    ((x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum)
    (fun k x' hk => by
      have := hP ((1 + 4 * els.length) + k) x' (by rw [ringCodeL_grow]; exact hk)
      rw [← Nat.add_assoc] at this; exact this)
    z zpc z9 hn (by rw [zm]; omega) (by rw [zm]; exact hsa) (by rw [zsp, zm]; exact hsrc) (by rw [zm]; exact hs)
    (by rw [zsp]; exact hsp) (by rw [zsp]; exact hroom)
  refine ⟨y, gz.trans gy, ypc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ysp, zsp]
  · exact ym
  · intro i hi; rw [yo i hi, zm]
  · exact yhead
  · intro j hj
    rw [ycopy j (by rw [zm]; exact hj), zm, zh]
  · intro k hk
    rw [yabove k (by rw [zsp]; exact hk), zh]
  · rw [ylr, zl]
  · rw [ystk, zk]


/-- 輪(文字列): 食う器が `els` の入口の全体。`sh`(ascii 0・utf32 2)のバイト幅 `w = 2^sh`、文字数 `T = ||acc|| + d × Σ(食う器の長さ)` -/
theorem ringEntryS_ok (P : Array I3) (b : Nat) (cp cl d : Nat) (els : List Nat) (sh w : Nat) (hw : 2 ^ sh = w) (hw0 : 0 < w) (hrd : w ≤ 8)
    (hP : ∀ k x, (ringCodeS cp cl d els sh)[k]? = some x → P[b + k]? = some x)
    (x : HSt) (hpc : x.s.pc = b) (hd : d < 2 ^ 50)
    (hn : (x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum < 2 ^ 50)
    (hnw : ((x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum) * w < 2 ^ 50)
    (hsrc : x.sp.toNat ≤ (x.s.m cp).toNat)
    (hs : (x.s.m cp).toNat + (x.s.m cl).toNat * w < 2 ^ 64)
    (hsp : x.sp.toNat % 16 = 0)
    (hroom : ((x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum) * w + 32 ≤ x.sp.toNat)
    (hlen : (x.s.m cl).toNat ≤ (x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum) :
    ∃ y, Steps3 P x y ∧ y.s.pc = b + (1 + 4 * els.length) + 18 + 1 ∧
      y.sp.toNat = x.sp.toNat - (((((x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum) * w + 15) / 16) * 16 + 16) ∧
      (y.s.m cp).toNat = y.sp.toNat + 16 ∧ (∀ i, i ≠ cp → y.s.m i = x.s.m i) ∧
      y.h ((y.sp.toNat + 16) / 8 - 1) = BitVec.ofNat 64 ((x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum) ∧
      (∀ j, j < (x.s.m cl).toNat * w → y.hb (y.sp.toNat + 16 + j) = x.hb ((x.s.m cp).toNat + j)) ∧
      (∀ k, x.sp.toNat ≤ k → y.hb k = x.hb k) ∧
      (∀ k, x.sp.toNat / 8 ≤ k → y.h k = x.h k) ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  obtain ⟨z, gz, zpc, z9, zm, zsp, zh, zhb, zl, zk⟩ := sumPre_ok P b cl d els
    (fun k hk => hP k _ (ringCodeS_sum cp cl d els sh k hk)) x hpc hd hn
  obtain ⟨y, gy, ypc, ysp, ym, yo, yhead, ycopy, yabove, yh, ylr, ystk⟩ := growTailS_ok P (b + (1 + 4 * els.length)) cp cl sh w
    ((x.s.m cl).toNat + d * (els.map (fun e => (x.s.m e).toNat)).sum) hw hw0 hrd
    (fun k x' hk => by
      have := hP ((1 + 4 * els.length) + k) x' (by rw [ringCodeS_grow]; exact hk)
      rw [← Nat.add_assoc] at this; exact this)
    z zpc z9 hnw (by rw [zm]; exact hlen) (by rw [zsp, zm]; exact hsrc) (by rw [zm]; exact hs)
    (by rw [zsp]; exact hsp) (by rw [zsp]; exact hroom)
  refine ⟨y, gz.trans gy, ypc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ysp, zsp]
  · exact ym
  · intro i hi; rw [yo i hi, zm]
  · exact yhead
  · intro j hj
    rw [ycopy j (by rw [zm]; exact hj), zm, zhb]
  · intro k hk
    rw [yabove k (by rw [zsp]; exact hk), zhb]
  · intro k hk
    rw [yh k (by rw [zsp]; exact hk), zh]
  · rw [ylr, zl]
  · rw [ystk, zk]

/-! ### 文字列の `commit_grow`(U+0000 を飛ばして末尾へ書く)

`strC`(`strb/str w, [x9]`)・`addL`(`add xd, xa, xb, lsl #sh`)・`cbzI`(`cbz`)を足した I3 での写し。 -/

theorem rdb_congr (h1 h2 : Nat → BitVec 8) : ∀ (w p : Nat), (∀ j, j < w → h1 (p + j) = h2 (p + j)) → rdb h1 p w = rdb h2 p w := by
  intro w
  induction w with
  | zero => intro p _; rfl
  | succ w ih =>
      intro p h
      simp only [rdb]
      have a := h 0 (by omega)
      have b := ih (p + 1) (fun j hj => by have := h (j + 1) (by omega); rw [show p + 1 + j = p + (j + 1) by omega]; exact this)
      simp only [Nat.add_zero] at a
      rw [a, b]

theorem rdb_wrb (hb : Nat → BitVec 8) : ∀ (w q v : Nat), v < 256 ^ w → rdb (wrb hb q w v) q w = v := by
  intro w
  induction w generalizing hb with
  | zero => intro q v hv; simp at hv; simp [rdb]; omega
  | succ w ih =>
      intro q v hv
      have h3 : 256 ^ (w + 1) = 256 ^ w * 256 := Nat.pow_succ ..
      simp only [rdb]
      have e0 : (wrb hb q (w + 1) v q).toNat = v % 256 := by
        unfold wrb; rw [if_pos (by omega)]; simp [BitVec.toNat_ofNat]
      have e1 : rdb (wrb hb q (w + 1) v) (q + 1) w = rdb (wrb hb (q + 1) w (v / 256)) (q + 1) w := by
        apply rdb_congr
        intro j hj
        unfold wrb
        rw [if_pos (by omega), if_pos (by omega)]
        have e5 : q + 1 + j - q = j + 1 := by omega
        have e6 : q + 1 + j - (q + 1) = j := by omega
        have e7 : v / 256 ^ (j + 1) = v / 256 / 256 ^ j := by
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [e5, e6, e7]
      rw [e0, e1, ih hb (q + 1) (v / 256) (by omega)]
      omega


def blockS (sh cur d : Nat) : List I3 :=
  [bb (I.ldr 0 d), I3.cbzI 0 5, bb (I.ldr 9 cur), I3.strC sh 0 9, I3.addI 9 9 (2 ^ sh), bb (I.str 9 cur)]

def blockT (sh cur : Nat) : List I3 :=
  [bb (I.ldr 9 cur), I3.strC sh 0 9, I3.addI 9 9 (2 ^ sh), bb (I.str 9 cur)]

theorem blockT_nobr (sh cur : Nat) : ∀ i ∈ blockT sh cur, nobr i := by
  intro i hi
  simp [blockT] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp [nobr, bb]

/-- 文字 1 つの書き(`ldr x0,[d]; cbz x0,sk; ldr x9,[cur]; strb/str w0,[x9]; add x9,x9,#CW; str x9,[cur]; sk:`):
0 なら何もせず、0 でなければ `cur` の位置へ書いて `cur` を `w` 進める -/
theorem blk_ok (P : Array I3) (b sh w cur d : Nat) (hw : 2 ^ sh = w)
    (hP : ∀ k (hk : k < 6), P[b + k]? = some (blockS sh cur d)[k])
    (x : HSt) (hpc : x.s.pc = b) (hdc : d ≠ cur) (hq : (x.s.m cur).toNat + w < 2 ^ 64) :
    ∃ y, Steps3 P x y ∧ y.s.pc = b + 6 ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk ∧
      (∀ i, i ≠ cur → y.s.m i = x.s.m i) ∧
      ((x.s.m d).toNat = 0 → y.hb = x.hb ∧ y.s.m cur = x.s.m cur) ∧
      ((x.s.m d).toNat ≠ 0 → y.hb = wrb x.hb (x.s.m cur).toNat w (x.s.m d).toNat ∧ (y.s.m cur).toNat = (x.s.m cur).toNat + w) := by
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (bb (I.ldr 0 d)) x := ⟨_, rfl⟩
  have g1 : Steps3 P x x1 := by
    rw [hx1]; exact Steps3.go' _ b hpc (by have := hP 0 (by omega); simpa [blockS] using this) (Steps3.refl _)
  have p1 : x1.s.pc = b + 1 := by rw [hx1]; simp [step3, step2, step, bb, hpc]
  have r0 : x1.s.r 0 = x.s.m d := by rw [hx1]; rfl
  have f1m : x1.s.m = x.s.m := by rw [hx1]; rfl
  have f1h : x1.h = x.h := by rw [hx1]; rfl
  have f1b : x1.hb = x.hb := by rw [hx1]; rfl
  have f1s : x1.sp = x.sp := by rw [hx1]; rfl
  have f1l : x1.s.lr = x.s.lr := by rw [hx1]; rfl
  have f1k : x1.s.stk = x.s.stk := by rw [hx1]; rfl
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.cbzI 0 5) x1 := ⟨_, rfl⟩
  have g2 : Steps3 P x1 x2 := by
    rw [hx2]; exact Steps3.go' _ (b + 1) p1 (by have := hP 1 (by omega); simpa [blockS] using this) (Steps3.refl _)
  by_cases hz : (x.s.m d).toNat = 0
  · have hz' : x.s.m d = 0 := BitVec.eq_of_toNat_eq (by simpa using hz)
    have e2 : x2 = { x1 with s := { x1.s with pc := x1.s.pc + 5 } } := by rw [hx2]; simp [step3, r0, hz']
    refine ⟨x2, g1.trans g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e2]; simp [p1]
    · rw [e2]; simp [f1h]
    · rw [e2]; simp [f1s]
    · rw [e2]; simp [f1l]
    · rw [e2]; simp [f1k]
    · intro i _; rw [e2]; simp [f1m]
    · intro _; refine ⟨?_, ?_⟩
      · rw [e2]; simp [f1b]
      · rw [e2]; simp [f1m]
    · intro h; exact absurd hz h
  · have hnz : x.s.m d ≠ 0 := fun h => hz (by rw [h]; rfl)
    have e2 : x2 = { x1 with s := { x1.s with pc := x1.s.pc + 1 } } := by rw [hx2]; simp [step3, r0]; exact hnz
    have p2 : x2.s.pc = b + 2 := by rw [e2]; simp [p1]
    obtain ⟨g3, p3⟩ := runL_ok P b (blockT sh cur) x2 2 (by simpa using p2) (blockT_nobr sh cur)
      (fun k hk => by
        have hk' : k < 4 := by simpa [blockT] using hk
        have := hP (2 + k) (by omega)
        have e : b + 2 + k = b + (2 + k) := by omega
        rw [e, this]
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl)
    obtain ⟨y, hy⟩ : ∃ y, y = runL (blockT sh cur) x2 := ⟨_, rfl⟩
    rw [← hy] at g3 p3
    have ym : ∀ i, y.s.m i = if i = cur then x.s.m cur + BitVec.ofNat 64 w else x.s.m i := by
      intro i; rw [hy, e2]
      have : (runL (blockT sh cur) { x1 with s := { x1.s with pc := x1.s.pc + 1 } }).s.m i
          = if i = cur then x1.s.m cur + BitVec.ofNat 64 (2 ^ sh) else x1.s.m i := rfl
      rw [this, f1m, hw]
    have yb : y.hb = wrb x.hb (x.s.m cur).toNat w (x.s.m d).toNat := by
      rw [hy, e2]
      have : (runL (blockT sh cur) { x1 with s := { x1.s with pc := x1.s.pc + 1 } }).hb
          = wrb x1.hb (x1.s.m cur).toNat (2 ^ sh) (x1.s.r 0).toNat := rfl
      rw [this, f1b, f1m, hw, r0]
    refine ⟨y, g1.trans (g2.trans g3), by simp [blockT] at p3; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hy, e2]; exact f1h
    · rw [hy, e2]; exact f1s
    · rw [hy, e2]; exact f1l
    · rw [hy, e2]; exact f1k
    · intro i hi; rw [ym, if_neg hi]
    · intro h; exact absurd h hz
    · intro _
      refine ⟨yb, ?_⟩
      rw [ym, if_pos rfl, BitVec.toNat_add]
      simp
      omega


def charsS (sh cur : Nat) (ds : List Nat) : List I3 := ds.flatMap (blockS sh cur)

def csOf (m : Nat → W) (ds : List Nat) : List Nat := (ds.map fun d => (m d).toNat).filter (· ≠ 0)

theorem csOf_cons (m : Nat → W) (d : Nat) (ds : List Nat) :
    csOf m (d :: ds) = (if (m d).toNat = 0 then [] else [(m d).toNat]) ++ csOf m ds := by
  unfold csOf
  simp only [List.map_cons, List.filter_cons]
  by_cases h : (m d).toNat = 0 <;> simp [h]

theorem csOf_congr (m1 m2 : Nat → W) (ds : List Nat) (h : ∀ d ∈ ds, m1 d = m2 d) : csOf m1 ds = csOf m2 ds := by
  have : ds.map (fun d => (m1 d).toNat) = ds.map (fun d => (m2 d).toNat) :=
    List.map_congr_left (fun d hd => by rw [h d hd])
  unfold csOf
  rw [this]

theorem csOf_len (m : Nat → W) (ds : List Nat) : (csOf m ds).length ≤ ds.length := by
  unfold csOf
  have := List.length_filter_le (fun x => decide (x ≠ 0)) (ds.map fun d => (m d).toNat)
  simpa using this

theorem chars_ok (P : Array I3) (sh w cur : Nat) (hw : 2 ^ sh = w) :
    ∀ (ds : List Nat) (b : Nat) (x : HSt),
      (∀ k z, (charsS sh cur ds)[k]? = some z → P[b + k]? = some z) →
      x.s.pc = b → (∀ d ∈ ds, d ≠ cur) →
      (x.s.m cur).toNat + (ds.length + 1) * w < 2 ^ 64 →
      (∀ d ∈ ds, (x.s.m d).toNat < 256 ^ w) →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + 6 * ds.length ∧
        (y.s.m cur).toNat = (x.s.m cur).toNat + (csOf x.s.m ds).length * w ∧
        (∀ i (hi : i < (csOf x.s.m ds).length), rdb y.hb ((x.s.m cur).toNat + i * w) w = (csOf x.s.m ds)[i]) ∧
        (∀ pos, (pos < (x.s.m cur).toNat ∨ (x.s.m cur).toNat + (csOf x.s.m ds).length * w ≤ pos) → y.hb pos = x.hb pos) ∧
        (∀ i, i ≠ cur → y.s.m i = x.s.m i) ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  intro ds
  induction ds with
  | nil =>
      intro b x _ hpc _ _ _
      refine ⟨x, Steps3.refl _, by simp [hpc], by simp [csOf], ?_, ?_, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      · intro i hi; simp [csOf] at hi
      · intro _ _; rfl
  | cons d ds ih =>
      intro b x hP hpc hdc hq hv
      have hdc1 : d ≠ cur := hdc d (by simp)
      have hlen : (d :: ds).length = ds.length + 1 := rfl
      have hq0 : (x.s.m cur).toNat + w < 2 ^ 64 := by
        have : w ≤ (ds.length + 1 + 1) * w := by
          rw [Nat.succ_mul]; omega
        rw [hlen] at hq; omega
      obtain ⟨y, gy, ypc, yh, ysp, ylr, ystk, ym, hz, hnz⟩ := blk_ok P b sh w cur d hw
        (fun k hk => by
          apply hP k
          unfold charsS
          rw [List.flatMap_cons, List.getElem?_append_left (by simp [blockS]; omega)]
          exact List.getElem?_eq_getElem (by simp [blockS]; omega))
        x hpc hdc1 hq0
      have hrest : ∀ d' ∈ ds, y.s.m d' = x.s.m d' := fun d' hd' => ym d' (hdc d' (by simp [hd']))
      have hcs : csOf y.s.m ds = csOf x.s.m ds := csOf_congr _ _ _ hrest
      have hPs : ∀ k z, (charsS sh cur ds)[k]? = some z → P[(b + 6) + k]? = some z := by
        intro k z hk
        have := hP (6 + k) z (by
          unfold charsS at hk ⊢
          rw [List.flatMap_cons, List.getElem?_append_right (by simp [blockS])]
          simpa [blockS] using hk)
        rw [← Nat.add_assoc] at this; exact this
      have hq1 : (y.s.m cur).toNat + (ds.length + 1) * w < 2 ^ 64 := by
        have e : (ds.length + 1 + 1) * w = (ds.length + 1) * w + w := Nat.succ_mul _ _
        rw [hlen] at hq
        by_cases h0 : (x.s.m d).toNat = 0
        · rw [(hz h0).2]; omega
        · rw [(hnz h0).2]; omega
      obtain ⟨u, gu, upc, ucur, urd, uoth, uym, uh, usp, ulr, ustk⟩ := ih (b + 6) y hPs ypc (fun d' hd' => hdc d' (by simp [hd']))
        hq1 (fun d' hd' => by rw [hrest d' hd']; exact hv d' (by simp [hd']))
      rw [hcs] at ucur urd uoth
      refine ⟨u, gy.trans gu, by rw [upc, hlen]; omega, ?_, ?_, ?_, ?_, by rw [uh, yh], by rw [usp, ysp], by rw [ulr, ylr], by rw [ustk, ystk]⟩
      · by_cases h0 : (x.s.m d).toNat = 0
        · rw [ucur, (hz h0).2, csOf_cons, if_pos h0]; simp
        · rw [ucur, (hnz h0).2, csOf_cons, if_neg h0]; simp [Nat.succ_mul]; omega
      · intro i hi
        by_cases h0 : (x.s.m d).toNat = 0
        · have hc : csOf x.s.m (d :: ds) = csOf x.s.m ds := by rw [csOf_cons, if_pos h0]; simp
          simp only [hc] at hi ⊢
          have := urd i hi
          rw [(hz h0).2] at this; exact this
        · have hc : csOf x.s.m (d :: ds) = (x.s.m d).toNat :: csOf x.s.m ds := by rw [csOf_cons, if_neg h0]; simp
          simp only [hc]
          cases i with
          | zero =>
              simp
              have hb0 : ∀ j, j < w → u.hb ((x.s.m cur).toNat + j) = y.hb ((x.s.m cur).toNat + j) := by
                intro j hj
                have := uoth ((x.s.m cur).toNat + j) (Or.inl (by rw [(hnz h0).2]; omega))
                exact this
              have hv0 := hv d (by simp)
              rw [rdb_congr u.hb y.hb w _ hb0, (hnz h0).1]
              exact rdb_wrb x.hb w _ _ hv0
          | succ i =>
              simp only [List.getElem_cons_succ]
              have := urd i (by simp [hc] at hi; omega)
              rw [(hnz h0).2] at this
              rw [← this]; congr 1
              rw [Nat.succ_mul]; omega
      · intro pos hpos
        by_cases h0 : (x.s.m d).toNat = 0
        · have hc : csOf x.s.m (d :: ds) = csOf x.s.m ds := by rw [csOf_cons, if_pos h0]; simp
          rw [hc] at hpos
          have := uoth pos (by rw [(hz h0).2]; exact hpos)
          rw [this, (hz h0).1]
        · have hc : csOf x.s.m (d :: ds) = (x.s.m d).toNat :: csOf x.s.m ds := by rw [csOf_cons, if_neg h0]; simp
          rw [hc] at hpos
          simp only [List.length_cons, Nat.succ_mul] at hpos
          have := uoth pos (by rw [(hnz h0).2]; omega)
          rw [this, (hnz h0).1]
          unfold wrb
          rw [if_neg (by omega)]
      · intro i hi
        rw [uym i hi, ym i hi]


def commitPro (sh t1 t2 cur : Nat) : List I3 :=
  [bb (I.ldr 10 t1), bb (I.ldr 11 t2), I3.addL 10 10 11 sh, bb (I.str 10 cur)]

def commitEpi (sh t1 t2 cur : Nat) : List I3 :=
  [bb (I.ldr 9 cur), bb (I.ldr 10 t1), bb (I.subs 9 9 10), I3.lsrI 9 9 sh, bb (I.str 9 t2)]

/-- 文字列の `commit_grow`: 末尾の位置 `cur` を決め、文字(U+0000 は飛ばす)を順に書き、長さ `t2` を決める -/
def commitS (sh t1 t2 cur : Nat) (ds : List Nat) : List I3 :=
  commitPro sh t1 t2 cur ++ charsS sh cur ds ++ commitEpi sh t1 t2 cur

theorem commitPro_nobr (sh t1 t2 cur : Nat) : ∀ i ∈ commitPro sh t1 t2 cur, nobr i := by
  intro i hi
  simp [commitPro] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp [nobr, bb]

theorem commitEpi_nobr (sh t1 t2 cur : Nat) : ∀ i ∈ commitEpi sh t1 t2 cur, nobr i := by
  intro i hi
  simp [commitEpi] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [nobr, bb]

theorem charsS_len (sh cur : Nat) (ds : List Nat) : (charsS sh cur ds).length = 6 * ds.length := by
  unfold charsS
  induction ds with
  | nil => simp
  | cons d ds ih => simp [List.flatMap_cons, blockS] at *; omega

theorem commitS_ok (P : Array I3) (b sh w t1 t2 cur : Nat) (ds : List Nat) (hw : 2 ^ sh = w) (hw0 : 0 < w)
    (hP : ∀ k z, (commitS sh t1 t2 cur ds)[k]? = some z → P[b + k]? = some z)
    (x : HSt) (hpc : x.s.pc = b) (hc1 : cur ≠ t1) (hc2 : cur ≠ t2) (hdc : ∀ d ∈ ds, d ≠ cur)
    (hq : (x.s.m t1).toNat + ((x.s.m t2).toNat + ds.length + 1) * w < 2 ^ 64)
    (hv : ∀ d ∈ ds, (x.s.m d).toNat < 256 ^ w) :
    ∃ y, Steps3 P x y ∧ y.s.pc = b + 9 + 6 * ds.length ∧
      (y.s.m t2).toNat = (x.s.m t2).toNat + (csOf x.s.m ds).length ∧
      (∀ i (hi : i < (csOf x.s.m ds).length),
        rdb y.hb ((x.s.m t1).toNat + ((x.s.m t2).toNat + i) * w) w = (csOf x.s.m ds)[i]) ∧
      (∀ pos, (pos < (x.s.m t1).toNat + (x.s.m t2).toNat * w ∨
        (x.s.m t1).toNat + ((x.s.m t2).toNat + (csOf x.s.m ds).length) * w ≤ pos) → y.hb pos = x.hb pos) ∧
      (∀ i, i ≠ cur → i ≠ t2 → y.s.m i = x.s.m i) ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  have hcl := csOf_len x.s.m ds
  have hL : (x.s.m t2).toNat * w ≤ ((x.s.m t2).toNat + ds.length + 1) * w := Nat.mul_le_mul_right w (by omega)
  have hd : ((x.s.m t2).toNat + ds.length + 1) * w = (x.s.m t2).toNat * w + (ds.length + 1) * w := by
    rw [Nat.add_assoc, Nat.add_mul]
  have hlenc := charsS_len sh cur ds
  -- 前半
  obtain ⟨g1, p1⟩ := runL_ok P b (commitPro sh t1 t2 cur) x 0 (by simpa using hpc) (commitPro_nobr sh t1 t2 cur)
    (fun k hk => by
      have hk' : k < 4 := by simpa [commitPro] using hk
      have := hP k ((commitPro sh t1 t2 cur)[k]) (by
        unfold commitS
        rw [List.append_assoc, List.getElem?_append_left (by simp [commitPro]; omega)]
        exact List.getElem?_eq_getElem hk)
      rw [Nat.add_zero]; exact this)
  obtain ⟨z, hz⟩ : ∃ z, z = runL (commitPro sh t1 t2 cur) x := ⟨_, rfl⟩
  rw [← hz] at g1 p1
  simp [commitPro] at p1
  have hadr : (x.s.m t1 + (x.s.m t2 <<< sh)).toNat = (x.s.m t1).toNat + (x.s.m t2).toNat * w := by
    have := addr_nat (x.s.m t1) (x.s.m t2) sh (x.s.m t2).toNat rfl (by rw [hw]; omega)
    rw [this, hw]
  have zm : ∀ i, z.s.m i = if i = cur then x.s.m t1 + (x.s.m t2 <<< sh) else x.s.m i := by
    intro i; rw [hz]; rfl
  have zh : z.h = x.h := by rw [hz]; rfl
  have zb : z.hb = x.hb := by rw [hz]; rfl
  have zs : z.sp = x.sp := by rw [hz]; rfl
  have zl : z.s.lr = x.s.lr := by rw [hz]; rfl
  have zk : z.s.stk = x.s.stk := by rw [hz]; rfl
  have zcur : (z.s.m cur).toNat = (x.s.m t1).toNat + (x.s.m t2).toNat * w := by rw [zm, if_pos rfl, hadr]
  have zd : ∀ d ∈ ds, z.s.m d = x.s.m d := fun d hd => by rw [zm, if_neg (hdc d hd)]
  have hcs : csOf z.s.m ds = csOf x.s.m ds := csOf_congr _ _ _ zd
  -- 文字
  obtain ⟨u, gu, upc, ucur, urd, uoth, uym, uh, usp, ulr, ustk⟩ := chars_ok P sh w cur hw ds (b + 4) z
    (fun k y hk => by
      have hkl := (List.getElem?_eq_some_iff.mp hk).1
      have := hP (4 + k) y (by
        unfold commitS
        rw [List.getElem?_append_left (by simp [commitPro, hlenc] at hkl ⊢; omega),
          List.getElem?_append_right (by simp [commitPro])]
        simpa [commitPro] using hk)
      rw [← Nat.add_assoc] at this; exact this)
    (by simpa using p1) hdc (by rw [zcur]; omega) (fun d hd => by rw [zd d hd]; exact hv d hd)
  rw [hcs] at ucur urd uoth
  rw [zcur] at ucur urd uoth
  -- 後半
  obtain ⟨g3, p3⟩ := runL_ok P b (commitEpi sh t1 t2 cur) u (4 + 6 * ds.length) (by
      have : b + (4 + 6 * ds.length) = b + 4 + 6 * ds.length := by omega
      rw [this]; exact upc) (commitEpi_nobr sh t1 t2 cur)
    (fun k hk => by
      have hk' : k < 5 := by simpa [commitEpi] using hk
      have hL : (commitPro sh t1 t2 cur ++ charsS sh cur ds).length = 4 + 6 * ds.length := by
        simp [commitPro, hlenc]; omega
      have := hP (4 + 6 * ds.length + k) ((commitEpi sh t1 t2 cur)[k]) (by
        unfold commitS
        rw [List.getElem?_append_right (by omega), hL, show 4 + 6 * ds.length + k - (4 + 6 * ds.length) = k by omega]
        exact List.getElem?_eq_getElem hk)
      rw [Nat.add_assoc]; exact this)
  obtain ⟨y, hy⟩ : ∃ y, y = runL (commitEpi sh t1 t2 cur) u := ⟨_, rfl⟩
  rw [← hy] at g3 p3
  have ym : ∀ i, y.s.m i = if i = t2 then (u.s.m cur - u.s.m t1) >>> sh else u.s.m i := by
    intro i; rw [hy]; rfl
  have u1 : u.s.m t1 = x.s.m t1 := by rw [uym t1 (Ne.symm hc1), zm, if_neg (Ne.symm hc1)]
  have hge : (x.s.m t1).toNat ≤ (u.s.m cur).toNat := by rw [ucur]; omega
  have hsub : (u.s.m cur - u.s.m t1).toNat = (u.s.m cur).toNat - (x.s.m t1).toNat := by
    rw [BitVec.toNat_sub, u1]
    have := (x.s.m t1).isLt
    omega
  have hfin : (y.s.m t2).toNat = (x.s.m t2).toNat + (csOf x.s.m ds).length := by
    rw [ym, if_pos rfl, BitVec.toNat_ushiftRight, hsub, ucur, Nat.shiftRight_eq_div_pow, hw]
    have : (x.s.m t1).toNat + (x.s.m t2).toNat * w + (csOf x.s.m ds).length * w - (x.s.m t1).toNat
        = ((x.s.m t2).toNat + (csOf x.s.m ds).length) * w := by rw [Nat.add_mul]; omega
    rw [this]
    exact Nat.mul_div_cancel _ hw0
  refine ⟨y, g1.trans (gu.trans g3), by simp [commitEpi] at p3; omega, hfin, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := urd i hi
    have e : (x.s.m t1).toNat + ((x.s.m t2).toNat + i) * w = (x.s.m t1).toNat + (x.s.m t2).toNat * w + i * w := by
      rw [Nat.add_mul]; omega
    rw [e]
    have hyb : y.hb = u.hb := by rw [hy]; rfl
    rw [hyb]; exact this
  · intro pos hpos
    have hyb : y.hb = u.hb := by rw [hy]; rfl
    rw [hyb, uoth pos (by rw [Nat.add_mul] at hpos; omega), zb]
  · intro i hi1 hi2
    rw [ym, if_neg hi2, uym i hi1, zm, if_neg hi1]
  · rw [hy]; show u.h = x.h; rw [uh, zh]
  · rw [hy]; show u.sp = x.sp; rw [usp, zs]
  · rw [hy]; show u.s.lr = x.s.lr; rw [ulr, zl]
  · rw [hy]; show u.s.stk = x.s.stk; rw [ustk, zk]

/-! ### ループの中の append を、自分への末尾呼びの本体(`loop_ok` の形)につないだもの -/

theorem stuck_eq (Q : Array I2) : ∀ (s s' : St), Steps2 Q s s' → Q[s.pc]? = some (I2.jmp s.pc) → s' = s := by
  intro s s' h
  induction h with
  | refl s => intro _; rfl
  | step s s2 hlt hrest ih =>
      intro hq
      have hq' : Q[s.pc] = I2.jmp s.pc := by
        simpa [Array.getElem?_eq_getElem hlt] using hq
      have e : step2 Q[s.pc] s = s := by rw [hq']; simp [step2]
      rw [e] at hrest ih
      exact ih hq

theorem lift2' (P : Array I3) (Q : Array I2)
    (hQ : ∀ k x, Q[k]? = some x → x = I2.jmp k ∨ P[k]? = some (I3.base x)) :
    ∀ (s s' : St), Steps2 Q s s' → ∀ (h : Nat → W) (sp : W) (c : Bool) (hb : Nat → BitVec 8),
      Steps3 P ⟨s, h, sp, c, hb⟩ ⟨s', h, sp, c, hb⟩ := by
  intro s s' hs
  induction hs with
  | refl s => intro h sp c hb; exact Steps3.refl _
  | step s s2 hlt hrest ih =>
      intro h sp c hb
      have hP := hQ s.pc Q[s.pc] (by simp [Array.getElem?_eq_getElem hlt])
      rcases hP with hq | hP'
      · have e : step2 Q[s.pc] s = s := by rw [hq]; simp [step2]
        rw [e] at hrest
        have := stuck_eq Q s s2 hrest (by simpa [Array.getElem?_eq_getElem hlt] using hq)
        rw [this]; exact Steps3.refl _
      · refine Steps3.go' (I3.base Q[s.pc]) s.pc rfl hP' ?_
        exact ih h sp c hb

theorem lift2x (P : Array I3) (Q : Array I2)
    (hQ : ∀ k x, Q[k]? = some x → x = I2.jmp k ∨ P[k]? = some (I3.base x))
    (x : HSt) (s' : St) (h : Steps2 Q x.s s') : Steps3 P x ⟨s', x.h, x.sp, x.c, x.hb⟩ :=
  lift2' P Q hQ x.s s' h x.h x.sp x.c x.hb

/-! ### ループの中の append をつないだ自分への末尾呼び -/

def LOk (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (c : Cn) (as elems : List E) :
    Nat → (Nat → Option Int) → Prop
  | 0, _ => False
  | k + 1, ρ => ctruth ρ c = true ∨ (ctruth ρ c = false ∧ (∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z) ∧
      (∀ x ∈ elems, ∃ z, sem2 Φ ρ x = some z) ∧ (∀ x ∈ elems, Term Φ Dom ρ x) ∧
      LOk Φ Dom c as elems k (envOf (as.map (sem2 Φ ρ))))

/-- 各回に足される語(`ctruth` が偽の回の `elems` の値) -/
def appVals (Φ : Nat → List (Option Int) → Option Int) (c : Cn) (as elems : List E) : Nat → (Nat → Option Int) → List W
  | 0, _ => []
  | k + 1, ρ => if ctruth ρ c = true then [] else
      (elems.map (fun e => encode (sem2 Φ ρ e))) ++ appVals Φ c as elems k (envOf (as.map (sem2 Φ ρ)))

def AcH (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as : List E) (a0 : Nat) : Array I2 :=
  argsCodeL nov as.length tgt (a0 + lpFo nov tgt c v as.length a0) 0 as

def EcH (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as elems : List E) (a0 : Nat) : Array I2 :=
  argsCodeL nov as.length tgt (a0 + lpFo nov tgt c v as.length a0 + (AcH nov tgt c v as a0).size) as.length elems

def gposH (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as elems : List E) (a0 : Nat) : Nat :=
  a0 + lpFo nov tgt c v as.length a0 + (AcH nov tgt c v as a0).size + (EcH nov tgt c v as elems a0).size

def stH (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as elems : List E) (kk a0 : Nat) : Array I2 :=
  stTail nov as.length 0 as (gposH nov tgt c v as elems a0 + (19 + 2 * kk)) a0

def part1H (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as elems : List E) (kk a0 : Nat) : Array I2 :=
  (compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base ++ lpV nov tgt c v as.length a0 ++
    #[I2.base (I.b ((AcH nov tgt c v as a0).size + (EcH nov tgt c v as elems a0).size + (19 + 2 * kk) + (stH nov tgt c v as elems kk a0).size + 1))] ++
    AcH nov tgt c v as a0 ++ EcH nov tgt c v as elems a0


theorem accInv_congr {x y : HSt} {ps pl : Nat} {L : List W} (h : y.h = x.h) (hp : y.s.m ps = x.s.m ps)
    (hl : y.s.m pl = x.s.m pl) (hA : AccInv x ps pl L) : AccInv y ps pl L := by
  unfold AccInv at *; rw [h, hp, hl]; exact hA

theorem pl_next (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) (pl kk len : Nat)
    (hρ : ρ pl = some (len : Int)) (hl : len + kk < 2 ^ 50) :
    sem2 Φ ρ (E.op AOp.add (E.var pl) (E.lit kk)) = some ((len + kk : Nat) : Int) := by
  have hM : (2 : Int) ^ 50 < M := by unfold M; omega
  have h1 : ((len : Int) + kk) < 2 ^ 50 := by exact_mod_cast hl
  have e : clamp (kk : Int) = some (kk : Int) := by
    simp only [clamp]; rw [if_pos]; omega
  simp only [sem2]
  rw [hρ, e]
  simp only [arith, arithInt, clamp]
  rw [if_pos]
  · push_cast; rfl
  · omega

theorem enc_toNat (n : Nat) (h : n < 2 ^ 63) : (encode (some (n : Int))).toNat = n := by
  simp only [encode]
  have : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by simp
  rw [this, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)


theorem loopH_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (Q : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 Q s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (v : E) (as elems : List E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2 ∧ v.arOk ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (helems : ∀ e ∈ elems, e.lits2 ∧ e.arOk ar ∧ e.maxVar ≤ as.length ∧ lateN e = none)
    (ps pl kk t1 o a0 : Nat) (P3 : Array I3)
    (hkk : elems.length = kk) (hps : as[ps]? = some (E.var ps)) (hpl : as[pl]? = some (E.op AOp.add (E.var pl) (E.lit kk)))
    (hpsn : ps < as.length) (hpln : pl < as.length) (h3 : ps ≠ pl) (ht1 : 2 * as.length + kk ≤ t1)
    (hAP : ∀ i (hi : i < (appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o).length),
      P3[gposH nov tgt c v as elems a0 + i]? = some (appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o)[i])
    (hQ1 : ∀ k x, (part1H nov tgt c v as elems kk a0)[k]? = some x → Q[a0 + k]? = some x)
    (hQ3 : ∀ k x, (stH nov tgt c v as elems kk a0)[k]? = some x → Q[gposH nov tgt c v as elems a0 + (19 + 2 * kk) + k]? = some x)
    (hQP : ∀ k x, Q[k]? = some x → x = I2.jmp k ∨ P3[k]? = some (I3.base x)) :
    ∀ k (ρ : Nat → Option Int), (∀ j, InR (ρ j)) → (∀ j, ∃ z, ρ j = some z) → ∀ (x : HSt) (L : List W),
      LDom Φ Dom c v as k ρ → LOk Φ Dom c as elems k ρ → x.s.pc = a0 → (∀ j < as.length, x.s.m j = encode (ρ j)) →
      AccInv x ps pl L → ρ ps = some ((x.s.m ps).toNat : Int) → ρ pl = some (L.length : Int) →
      L.length + (appVals Φ c as elems k ρ).length ≤ (x.h ((x.s.m ps).toNat / 8 - 1)).toNat →
      (x.s.m ps).toNat + 8 * (L.length + (appVals Φ c as elems k ρ).length) < 2 ^ 64 →
      L.length + (appVals Φ c as elems k ρ).length < 2 ^ 50 →
      ∃ y : HSt, Steps3 P3 x y ∧
        y.s.pc = a0 + (part1H nov tgt c v as elems kk a0).size + (19 + 2 * kk) + (stH nov tgt c v as elems kk a0).size ∧
        y.s.r 0 = encode (LΦ Φ c v as k ρ) ∧ y.s.stk = x.s.stk ∧ y.sp = x.sp ∧
        AccInv y ps pl (L ++ appVals Φ c as elems k ρ) ∧ y.s.m ps = x.s.m ps ∧
        y.h ((x.s.m ps).toNat / 8 - 1) = x.h ((x.s.m ps).toNat / 8 - 1) := by
  intro k
  induction k with
  | zero => intro ρ _ _ x L hD; exact absurd hD (by simp [LDom])
  | succ k ih =>
      intro ρ hρ hvs x L hD hOk hs hm hacc hρps hρpl hcap hptr hlen
      have hCs : (compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).size = (compileC nov as.length 0 0 c).size :=
        compileC_size nov as.length c 0 _ 0
      have hFo : lpFo nov tgt c v as.length a0 = (compileC nov as.length 0 0 c).size + (lpV nov tgt c v as.length a0).size + 1 := rfl
      have hp1 : part1H nov tgt c v as elems kk a0 =
          (((((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base ++ lpV nov tgt c v as.length a0) ++
            #[I2.base (I.b ((AcH nov tgt c v as a0).size + (EcH nov tgt c v as elems a0).size + (19 + 2 * kk) +
              (stH nov tgt c v as elems kk a0).size + 1))]) ++ AcH nov tgt c v as a0) ++ EcH nov tgt c v as elems a0) := rfl
      have hQ1' := hQ1
      rw [hp1] at hQ1'
      have hGX := place_left hQ1'
      have hGE := place_right hQ1'
      have hGY := place_left hGX
      have hGAc := place_right hGX
      have hGZ := place_left hGY
      have hGJ := place_right hGY
      have hGC := place_left hGZ
      have hGV := place_right hGZ
      have hcCm : ((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base).size = (compileC nov as.length 0 0 c).size := by
        simp [hCs]
      -- 条件
      obtain ⟨s1, hC, hct, hcf, hcm⟩ := compileC_ok nov ρ (fun o l r h => hnov1 o l r h ρ) hρ hvs as.length c 0 (lpFo nov tgt c v as.length a0)
        { x.s with pc := 0 } hc hcv rfl (by intro j hj; exact hm j hj) (by rw [hCs, hFo]; omega)
      have hCe := embed_at hC Q a0 hs hGC
      have hCmm : ∀ j < as.length, s1.m j = x.s.m j := fun j hj => by simpa using hcm j (by omega)
      have hCstk := Steps.ls_eq hC
      have hg0 : gposH nov tgt c v as elems a0 = a0 + (part1H nov tgt c v as elems kk a0).size := by
        have hpsz : (part1H nov tgt c v as elems kk a0).size = (compileC nov as.length 0 0 c).size +
            (lpV nov tgt c v as.length a0).size + 1 + (AcH nov tgt c v as a0).size + (EcH nov tgt c v as elems a0).size := by
          rw [hp1]; simp [hCs]; omega
        unfold gposH; rw [hFo, hpsz]; omega
      by_cases hct' : ctruth ρ c = true
      · -- 条件が成り立つ: 値 `v`
        have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + (compileC nov as.length 0 0 c).size := by
          simp [hct hct', hCs]; omega
        have hcomp := compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs as.length tgt ar Q hcall v hv.1 hv.2.1 hv.2.2
          (a0 + (compileC nov as.length 0 0 c).size) 0
        obtain ⟨s2, h2, p2, r2, m2, k2⟩ := hcomp { s1 with pc := s1.pc + a0 } hpc1
          (by intro j hj; show s1.m j = _; rw [hCmm j hj]; exact hm j hj)
          (by
            intro k' x' hk
            have := hGV k' x' hk
            simpa [hCs, Nat.add_assoc] using this)
          ((hD.1 hct'))
        have hJpos : s2.pc = a0 + (((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base ++ lpV nov tgt c v as.length a0).size) := by
          have hpV : (lpV nov tgt c v as.length a0).size = (compileS2 nov as.length tgt (a0 + (compileC nov as.length 0 0 c).size) 0 v).size := rfl
          rw [p2]; simp only [Array.size_append, Array.size_map]; omega
        have g3 : Steps2 Q s2 (step (I.b ((AcH nov tgt c v as a0).size + (EcH nov tgt c v as elems a0).size + (19 + 2 * kk) +
              (stH nov tgt c v as elems kk a0).size + 1)) s2) :=
          Steps2.go' (I2.base (I.b ((AcH nov tgt c v as a0).size + (EcH nov tgt c v as elems a0).size + (19 + 2 * kk) +
              (stH nov tgt c v as elems kk a0).size + 1))) _ hJpos (by simpa using hGJ 0 _ (by simp)) (Steps2.refl _)
        have gall := lift2x P3 Q hQP x _ ((hCe.trans h2).trans g3)
        have hav : appVals Φ c as elems (k + 1) ρ = [] := by simp [appVals, hct']
        have hLΦ : LΦ Φ c v as (k + 1) ρ = sem2 Φ ρ v := by simp [LΦ, hct']
        refine ⟨_, gall, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
        · have hpsz : (part1H nov tgt c v as elems kk a0).size = (compileC nov as.length 0 0 c).size +
              (lpV nov tgt c v as.length a0).size + 1 + (AcH nov tgt c v as a0).size + (EcH nov tgt c v as elems a0).size := by
            rw [hp1]; simp [hCs]; omega
          show s2.pc + _ = _
          rw [hJpos, hpsz]; simp only [Array.size_append, Array.size_map]; omega
        · simp [step, r2, hLΦ]
        · simp [step]; rw [k2]; simp [hCstk.2]
        · have hym : ∀ j < as.length, s2.m j = x.s.m j := fun j hj => by
            rw [m2 j (by omega)]; exact hCmm j hj
          rw [hav]
          exact accInv_congr (x := x) rfl (by show s2.m ps = _; exact hym ps hpsn) (by show s2.m pl = _; exact hym pl hpln) (by simpa using hacc)
        · exact (by rw [m2 ps (by omega)]; exact hCmm ps hpsn : s2.m ps = x.s.m ps)
        · rfl
      · have hcf' : ctruth ρ c = false := by simpa using hct'
        obtain ⟨hall, hallE, hTE, hOk'⟩ : (∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z) ∧ (∀ x ∈ elems, ∃ z, sem2 Φ ρ x = some z) ∧
            (∀ x ∈ elems, Term Φ Dom ρ x) ∧ LOk Φ Dom c as elems k (envOf (as.map (sem2 Φ ρ))) := by
          rcases hOk with h | ⟨_, h1, h2, h3, h4⟩
          · exact absurd h hct'
          · exact ⟨h1, h2, h3, h4⟩
        have hDt := hD.2 hcf'
        have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + lpFo nov tgt c v as.length a0 := by
          simp [hcf hcf']; omega
        have hAcs : ((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base ++ lpV nov tgt c v as.length a0 ++
          #[I2.base (I.b ((AcH nov tgt c v as a0).size + (EcH nov tgt c v as elems a0).size + (19 + 2 * kk) + (stH nov tgt c v as elems kk a0).size + 1))]).size = lpFo nov tgt c v as.length a0 := by
          simp only [Array.size_append, Array.size_map, Array.size_singleton, hCs]; omega
        have hAc : ∀ k x, (AcH nov tgt c v as a0)[k]? = some x → Q[(a0 + lpFo nov tgt c v as.length a0) + k]? = some x := by
          intro k x hk; have := hGAc k x hk; rw [hAcs] at this; exact this
        have hEc : ∀ k x, (EcH nov tgt c v as elems a0)[k]? = some x →
            Q[(a0 + lpFo nov tgt c v as.length a0 + (AcH nov tgt c v as a0).size) + k]? = some x := by
          intro k x hk; have := hGE k x hk
          have e : a0 + (((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base ++ lpV nov tgt c v as.length a0 ++
          #[I2.base (I.b ((AcH nov tgt c v as a0).size + (EcH nov tgt c v as elems a0).size + (19 + 2 * kk) + (stH nov tgt c v as elems kk a0).size + 1))]) ++ AcH nov tgt c v as a0).size =
              a0 + lpFo nov tgt c v as.length a0 + (AcH nov tgt c v as a0).size := by
            rw [Array.size_append, hAcs]; omega
          rw [e] at this; exact this
        have hcompA : ∀ x ∈ as, ∀ a d, CompOk nov Φ Dom ρ as.length tgt Q x a d := fun x hx =>
          compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs as.length tgt ar Q hcall x (has x hx).1 (has x hx).2.1 (has x hx).2.2
        have hcompE : ∀ x ∈ elems, ∀ a d, CompOk nov Φ Dom ρ as.length tgt Q x a d := fun x hx =>
          compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs as.length tgt ar Q hcall x (helems x hx).1 (helems x hx).2.1 (helems x hx).2.2.1
        obtain ⟨s3, hA3, p3, m3, n3, k3⟩ := args2L_ok nov Φ Dom ρ as.length tgt Q as hcompA hDt.1
          (a0 + lpFo nov tgt c v as.length a0) 0 { s1 with pc := s1.pc + a0 } hpc1
          (by intro j hj; show s1.m j = _; rw [hCmm j hj]; exact hm j hj) hAc
        obtain ⟨s3e, hE3, p3e, m3e, n3e, k3e⟩ := args2L_ok nov Φ Dom ρ as.length tgt Q elems hcompE hTE
          (a0 + lpFo nov tgt c v as.length a0 + (AcH nov tgt c v as a0).size) as.length s3 p3
          (by intro j hj; rw [n3 j (by omega)]; show s1.m j = _; rw [hCmm j hj]; exact hm j hj) hEc
        have g1 := lift2x P3 Q hQP x _ ((hCe.trans hA3).trans hE3)
        obtain ⟨x1, hx1⟩ : ∃ x1 : HSt, x1 = ⟨s3e, x.h, x.sp, x.c, x.hb⟩ := ⟨_, rfl⟩
        rw [← hx1] at g1
        have x1s : x1.s = s3e := by rw [hx1]
        have x1h : x1.h = x.h := by rw [hx1]
        have x1sp : x1.sp = x.sp := by rw [hx1]
        have hx1m : ∀ j < as.length, x1.s.m j = x.s.m j := fun j hj => by
          rw [x1s, n3e j (by omega), n3 j (by omega)]; show s1.m j = _; exact hCmm j hj
        have hx1sl : ∀ j (h : j < as.length), lateN as[j] = none → x1.s.m (as.length + j) = encode (sem2 Φ ρ as[j]) :=
          fun j hj hl => by
            rw [x1s, n3e (as.length + j) (by omega)]
            simpa using m3 j hj hl
        have hx1el : ∀ i (h : i < elems.length), x1.s.m (2 * as.length + i) = encode (sem2 Φ ρ elems[i]) := fun i hi => by
          have := m3e i hi ((helems _ (List.getElem_mem hi)).2.2.2)
          rw [x1s, show 2 * as.length + i = as.length + as.length + i by omega]; exact this
        have hx1stk : x1.s.stk = x.s.stk := by rw [x1s, k3e, k3]; exact hCstk.2
        obtain ⟨vs, hvsd⟩ : ∃ vs : List W, vs = elems.map (fun e => encode (sem2 Φ ρ e)) := ⟨_, rfl⟩
        have hvl : vs.length = kk := by rw [hvsd]; simp [hkk]
        have hvsi : ∀ i (hi : i < vs.length), vs[i] = encode (sem2 Φ ρ (elems[i]'(by omega))) := by
          intro i hi; subst hvsd; simp
        have hav : appVals Φ c as elems (k + 1) ρ = vs ++ appVals Φ c as elems k (envOf (as.map (sem2 Φ ρ))) := by
          rw [hvsd]; simp [appVals, hct']
        have havl : (appVals Φ c as elems (k + 1) ρ).length = kk + (appVals Φ c as elems k (envOf (as.map (sem2 Φ ρ)))).length := by
          rw [hav]; simp [hvl]
        have hLv : (L ++ vs).length = L.length + kk := by simp [hvl]
        have hxacc : AccInv x1 ps pl L := accInv_congr (x := x) x1h (hx1m ps hpsn) (hx1m pl hpln) hacc
        obtain ⟨y1, g2, p2', hacc2, hm2ps, hh2, hsp2, hlr2, hstk2, hfr2⟩ :=
          append_inv P3 (gposH nov tgt c v as elems a0) ps pl kk t1 (t1 + 1) (2 * as.length) o hAP x1 (by rw [x1s]; exact p3e)
            (by omega) (by omega) h3 (by omega) (by omega) (by omega) (by intro i hi; omega) L vs hvl
            (by intro i hi; rw [hvsi i hi]; exact hx1el i (by omega)) hxacc
            (by omega) (by rw [hx1m ps hpsn]; omega) (by rw [x1h, hx1m ps hpsn]; omega)
        obtain ⟨s4, h4, k4, hall4, _⟩ := stI_ok nov Φ hΦ hnov ρ hρ hvs as.length as (fun x hx => (has x hx).1) 0
          { y1.s with pc := 0 } rfl (by
            intro j hj hl
            show y1.s.m (as.length + 0 + j) = _
            rw [hfr2 _ (by omega) (by omega) (by omega) (by omega)]
            simpa using hx1sl j hj hl)
        obtain ⟨hp4, hm4⟩ := hall4 hall
        have hGS' : ∀ k x, ((stI nov as.length 0 as).map I2.base ++ #[I2.bk (((gposH nov tgt c v as elems a0) + (19 + 2 * kk)) + (stI nov as.length 0 as).size - a0), I2.base (I.movz 0)])[k]? = some x →
            Q[((gposH nov tgt c v as elems a0) + (19 + 2 * kk)) + k]? = some x := by
          intro k x hk; exact hQ3 k x (by unfold stH stTail; exact hk)
        have hGI := place_left hGS'
        have hGB := place_right hGS'
        have hpcI : y1.s.pc = ((gposH nov tgt c v as elems a0) + (19 + 2 * kk)) := by rw [p2']; omega
        have h4e := embed_at h4 Q ((gposH nov tgt c v as elems a0) + (19 + 2 * kk)) hpcI hGI
        have hbk : ({ s4 with pc := s4.pc + ((gposH nov tgt c v as elems a0) + (19 + 2 * kk)) } : St).pc = ((gposH nov tgt c v as elems a0) + (19 + 2 * kk)) + (stI nov as.length 0 as).size := by
          simp [hp4]; omega
        obtain ⟨s5, hs5⟩ : ∃ s5, s5 = step2 (I2.bk (((gposH nov tgt c v as elems a0) + (19 + 2 * kk)) + (stI nov as.length 0 as).size - a0))
            { s4 with pc := s4.pc + ((gposH nov tgt c v as elems a0) + (19 + 2 * kk)) } := ⟨_, rfl⟩
        have g5 : Steps2 Q { s4 with pc := s4.pc + ((gposH nov tgt c v as elems a0) + (19 + 2 * kk)) } s5 := by
          rw [hs5]
          exact Steps2.go' _ _ hbk (by simpa using hGB 0 (I2.bk (((gposH nov tgt c v as elems a0) + (19 + 2 * kk)) + (stI nov as.length 0 as).size - a0)) (by simp)) (Steps2.refl _)
        have g4 := lift2x P3 Q hQP y1 s5 (h4e.trans g5)
        obtain ⟨x2, hx2⟩ : ∃ x2 : HSt, x2 = ⟨s5, y1.h, y1.sp, y1.c, y1.hb⟩ := ⟨_, rfl⟩
        rw [← hx2] at g4
        have x2s : x2.s = s5 := by rw [hx2]
        have x2h : x2.h = y1.h := by rw [hx2]
        have x2sp : x2.sp = y1.sp := by rw [hx2]
        have hvsIn : ∀ v' ∈ as.map (sem2 Φ ρ), InR v' := by
          intro v' hv'; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
          exact sem2_inR Φ hΦ ρ hρ x (has x hx).1
        have hvsAll : ∀ v' ∈ as.map (sem2 Φ ρ), ∃ z, v' = some z := by
          intro v' hv'; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
          exact hall x hx
        have hvall : (as.map (sem2 Φ ρ)).all Option.isSome = true := (all_some_iff2 Φ ρ as).2 hall
        have s5pc : s5.pc = a0 := by
          rw [hs5]; simp [step2]; rw [hp4]; omega
        have s5m : ∀ j < as.length, s5.m j = encode (envOf (as.map (sem2 Φ ρ)) j) := by
          intro j hj
          have hjl : j < (as.map (sem2 Φ ρ)).length := by simpa using hj
          rw [envOf_eq _ hvsAll j hjl]
          rw [hs5]; simp [step2]
          simpa [List.getElem_map] using hm4 j hj
        have s5stk : s5.stk = s4.stk := by rw [hs5]; simp [step2]
        have hpsv : as[ps] = E.var ps := by simpa [List.getElem?_eq_getElem hpsn] using hps
        have hplv : as[pl] = E.op AOp.add (E.var pl) (E.lit kk) := by simpa [List.getElem?_eq_getElem hpln] using hpl
        have hρ'ps : envOf (as.map (sem2 Φ ρ)) ps = ρ ps := by
          have hjl : ps < (as.map (sem2 Φ ρ)).length := by simpa using hpsn
          rw [envOf_eq _ hvsAll ps hjl]; simp [hpsv, sem2]
        have hLlen : L.length = (x.s.m pl).toNat := hacc.2.2.1.symm
        have hρ'pl : envOf (as.map (sem2 Φ ρ)) pl = some (((L ++ vs).length : Nat) : Int) := by
          have hjl : pl < (as.map (sem2 Φ ρ)).length := by simpa using hpln
          rw [envOf_eq _ hvsAll pl hjl]
          simp only [List.getElem_map, hplv]
          rw [pl_next Φ ρ pl kk L.length hρpl (by omega), hLv]
        have hm5ps : s5.m ps = x.s.m ps := by
          have := s5m ps hpsn
          rw [hρ'ps] at this
          rw [this, hm ps hpsn]
        have hm5pl : (s5.m pl).toNat = L.length + kk := by
          have := s5m pl hpln
          rw [hρ'pl, hLv] at this
          rw [this]; exact enc_toNat _ (by omega)
        have hhidx : y1.h ((x.s.m ps).toNat / 8 - 1) = x.h ((x.s.m ps).toNat / 8 - 1) := by
          have := hh2; rw [hx1m ps hpsn, x1h] at this; exact this
        have hy1ps : y1.s.m ps = x.s.m ps := by rw [hm2ps, hx1m ps hpsn]
        have hacc' : AccInv x2 ps pl (L ++ vs) := by
          obtain ⟨a1, a2, a3, a4⟩ := hacc2
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [x2s, hm5ps]; rw [hy1ps] at a1; exact a1
          · rw [x2s, hm5ps]; rw [hy1ps] at a2; exact a2
          · rw [x2s, hm5pl, hLv]
          · intro i hi
            have := a4 i hi
            rw [hy1ps] at this
            rw [x2h, x2s, hm5ps]; exact this
        have hvall' : ∀ j, j < as.length → x2.s.m j = encode (envOf (as.map (sem2 Φ ρ)) j) := fun j hj => by
          rw [x2s]; exact s5m j hj
        obtain ⟨y, g6, p6, r6, k6, sp6, acc6, m6, h6⟩ := ih (envOf (as.map (sem2 Φ ρ))) (envOf_inR_gen _ hvsIn) (envOf_some _) x2 (L ++ vs)
          ((hDt.2 hall)) hOk' (by rw [x2s]; exact s5pc) hvall' hacc'
          (by rw [x2s, hm5ps, hρ'ps]; exact hρps) hρ'pl
          (by rw [x2h, x2s, hm5ps, hhidx, hLv]; omega)
          (by rw [x2s, hm5ps, hLv]; omega)
          (by rw [hLv]; omega)
        have hx2stk : x2.s.stk = x.s.stk := by
          rw [x2s, s5stk, k4]; show y1.s.stk = _; rw [hstk2, hx1stk]
        have hx2sp : x2.sp = x.sp := by rw [x2sp, hsp2, x1sp]
        refine ⟨y, (((g1.trans g2).trans g4).trans g6), p6, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [r6]; simp [LΦ, hcf', callSem, hvall]
        · rw [k6, hx2stk]
        · rw [sp6, hx2sp]
        · rw [hav, ← List.append_assoc]; exact acc6
        · rw [m6, x2s, hm5ps]
        · rw [x2s, hm5ps] at h6; rw [h6, x2h, hhidx]

/-! ### 本体が I3 の関数(`fcodeH3`)と、append を持つ自分への末尾呼びの関数全体の契約 -/

/-- `fcodeHT` の本体が `I3` の列 `B` のもの(本体が器・メモリを触れる) -/
def fcodeHT3 (n : Nat) (B : Array I3) : Array I3 :=
  (recEntry n).map I3.base ++ B ++ #[I3.base I2.leave, I3.base I2.ret]

def fcodeH3 (a n cp cl el d : Nat) (B : Array I3) : Array I3 :=
  fcodeHE n ++ growCode cp cl el d ++ #[I3.base (I2.jmp (a + 2 * n + 27))] ++ fcodeHT3 n B

theorem fcodeH3_pre (a n cp cl el d : Nat) (B : Array I3) (k : Nat) (hk : k < 1 + n + 24 + 1) :
    (fcodeH3 a n cp cl el d B)[k]? = (fcodeH a n cp cl el d #[])[k]? := by
  have hs := growCode_size24 cp cl el d
  unfold fcodeH3 fcodeH
  have e : ∀ T : Array I3, (fcodeHE n ++ growCode cp cl el d ++ #[I3.base (I2.jmp (a + 2 * n + 27))] ++ T)[k]? =
      (fcodeHE n ++ growCode cp cl el d ++ #[I3.base (I2.jmp (a + 2 * n + 27))])[k]? := fun T =>
    arr_left _ _ _ (by simp [hs, fcodeHE_size]; omega)
  rw [e, e]

theorem fcodeH3_T (a n cp cl el d : Nat) (B : Array I3) (k : Nat) :
    (fcodeH3 a n cp cl el d B)[1 + n + 24 + 1 + k]? = (fcodeHT3 n B)[k]? := by
  have hs := growCode_size24 cp cl el d
  unfold fcodeH3
  have := arr_right (fcodeHE n ++ growCode cp cl el d ++ #[I3.base (I2.jmp (a + 2 * n + 27))]) (fcodeHT3 n B) k
  rw [Array.size_append, Array.size_append, hs, fcodeHE_size] at this
  simp only [Array.size_singleton] at this
  exact this

theorem fcodeHT3_body (n : Nat) (B : Array I3) (k : Nat) (hk : k < B.size) :
    (fcodeHT3 n B)[(1 + n) + k]? = some B[k] := by
  have hr := recEntry_size n
  unfold fcodeHT3
  rw [arr_left _ _ _ (by simp [hr]; omega)]
  have := arr_right ((recEntry n).map I3.base) B k
  rw [Array.size_map, hr] at this; rw [this]; simp [hk]

theorem fcodeHT3_leave (n : Nat) (B : Array I3) : (fcodeHT3 n B)[(1 + n) + B.size]? = some (I3.base I2.leave) := by
  have hr := recEntry_size n
  unfold fcodeHT3
  have := arr_right ((recEntry n).map I3.base ++ B) #[I3.base I2.leave, I3.base I2.ret] 0
  rw [Array.size_append, Array.size_map, hr, Nat.add_zero] at this
  rw [this]; rfl

theorem fcodeHT3_ret (n : Nat) (B : Array I3) : (fcodeHT3 n B)[(1 + n) + B.size + 1]? = some (I3.base I2.ret) := by
  have hr := recEntry_size n
  unfold fcodeHT3
  have := arr_right ((recEntry n).map I3.base ++ B) #[I3.base I2.leave, I3.base I2.ret] 1
  rw [Array.size_append, Array.size_map, hr] at this
  rw [this]; rfl


theorem fcodeH3_out_at (a n cp cl el d : Nat) (B : Array I3) (P : Array I3)
    (hG : ∀ (k : Nat) (x : I3), (fcodeH3 a n cp cl el d B)[k]? = some x → P[a + k]? = some x)
    (hcl : cl < n) (hel : el < n) (hcp : cp < n) (hne : cl ≠ cp)
    (R : Nat → Option Int) (Out : (Nat → W) → (Nat → W) → Prop)
    (x : HSt) (hs : x.s.pc = a) (hr : ∀ k < n, k ≠ cp → x.s.r k = encode (R k))
    (hn : (x.s.r cl).toNat + d * (x.s.r el).toNat < 2 ^ 50) (hd : d < 2 ^ 50)
    (hsa : (x.s.r cp).toNat % 8 = 0) (hsrc : x.sp.toNat ≤ (x.s.r cp).toNat)
    (hs64 : (x.s.r cp).toNat + 8 * (x.s.r cl).toNat < 2 ^ 64)
    (hsp : x.sp.toNat % 16 = 0) (hroom : 8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) + 32 ≤ x.sp.toNat)
    (hsp62 : x.sp.toNat + 16 < 2 ^ 62)
    (hbody : ∀ (y : HSt) (L : List W), y.s.pc = a + 2 * n + 27 → (∀ k < n, k ≠ cp → y.s.m k = encode (R k)) →
      (∃ p : Nat, p < 2 ^ 62 ∧ y.s.m cp = encode (some (p : Int))) →
      AccInv y cp cl L → L.length = (x.s.r cl).toNat →
      (y.h ((y.s.m cp).toNat / 8 - 1)).toNat = (x.s.r cl).toNat + d * (x.s.r el).toNat →
      (y.s.m cp).toNat + 8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) < 2 ^ 64 →
      (y.s.m cp).toNat + 8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) ≤ x.sp.toNat →
      L = (List.range (x.s.r cl).toNat).map (fun j => x.h ((x.s.r cp).toNat / 8 + j)) →
      (∀ (k : Nat) (x' : I3), B[k]? = some x' → P[a + 2 * n + 27 + k]? = some x') →
      ∃ y' : HSt, Steps3 P y y' ∧ y'.s.pc = a + 2 * n + 27 + B.size ∧ Out y'.s.r y'.h ∧ y'.s.stk = y.s.stk ∧
        y'.sp = y.sp) :
    ∃ Z : HSt, Steps3 P x Z ∧ Z.s.pc = x.s.lr ∧ Out Z.s.r Z.h ∧ Z.s.m = x.s.m ∧ Z.s.lr = x.s.lr ∧
      Z.s.stk = x.s.stk ∧
      Z.sp.toNat = x.sp.toNat - (((8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) + 15) / 16) * 16 + 16) := by
  have hE0 : ∀ k x', (fcodeH a n cp cl el d #[])[k]? = some x' → k < 1 + n + 24 + 1 → (fcodeH3 a n cp cl el d B)[k]? = some x' := by
    intro k x' h hk; rw [fcodeH3_pre a n cp cl el d B k hk]; exact h
  -- enter
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.base I2.enter) x := ⟨_, rfl⟩
  have g1 : Steps3 P x x1 := by
    rw [hx1]; exact Steps3.go' _ a hs (by simpa using hG 0 _ (hE0 0 _ (fcodeH_enter a n cp cl el d #[]) (by omega))) (Steps3.refl _)
  have x1pc : x1.s.pc = a + 1 := by simp [hx1, step3, step2, hs]
  have x1r : x1.s.r = x.s.r := by simp [hx1, step3, step2]
  have x1h : x1.h = x.h := by simp [hx1, step3]
  have x1sp : x1.sp = x.sp := by simp [hx1, step3]
  have x1k : x1.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by simp [hx1, step3, step2]
  have x1l : x1.s.lr = x.s.lr := by simp [hx1, step3, step2]
  obtain ⟨y1, g2, y1pc, y1h, y1sp, y1r, y1m, _, y1l, y1k⟩ := pstore3_ok P (a + 1) n (fun i hi => by
      have := hG (1 + i) _ (hE0 (1 + i) _ (fcodeH_pstore a n cp cl el d #[] i hi) (by omega))
      simpa [Nat.add_assoc] using this) x1 x1pc
  have mcl : y1.s.m cl = x.s.r cl := by rw [y1m cl hcl, x1r]
  have mel : y1.s.m el = x.s.r el := by rw [y1m el hel, x1r]
  have mcp : y1.s.m cp = x.s.r cp := by rw [y1m cp hcp, x1r]
  obtain ⟨y, g3, ypc, ysp, ymcp, ymo, yh0, yhc, _, yl, yk⟩ := growEntry_ok P (a + 1 + n) cp cl el d
    (fun k x' hk => by
      have := hG (1 + n + k) x' (hE0 (1 + n + k) x' (fcodeH_grow a n cp cl el d #[] k x' hk) (by
        have : k < 24 := by
          cases Nat.lt_or_ge k 24 with
          | inl h' => exact h'
          | inr h' => rw [Array.getElem?_eq_none (by rw [growCode_size24]; exact h')] at hk; cases hk
        omega))
      simpa [Nat.add_assoc] using this)
    y1 (by rw [y1pc]) (by rw [mcl, mel]; exact hn) hd (by rw [mcp]; exact hsa) (by rw [mcp, y1sp, x1sp]; exact hsrc)
    (by rw [mcp, mcl]; exact hs64) (by rw [y1sp, x1sp]; exact hsp) (by rw [mcl, mel, y1sp, x1sp]; exact hroom)
  rw [mcl, mel, y1sp, x1sp] at ysp
  rw [mcl, mel] at yh0
  rw [mcl, mcp, y1h, x1h] at yhc
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = step3 (I3.base (I2.jmp (a + 2 * n + 27))) y := ⟨_, rfl⟩
  have g4 : Steps3 P y y2 := by
    rw [hy2]
    exact Steps3.go' _ (a + (1 + n + 24)) (by rw [ypc]; omega)
      (hG (1 + n + 24) _ (hE0 _ _ (fcodeH_jmp a n cp cl el d #[]) (by omega))) (Steps3.refl _)
  have y2pc : y2.s.pc = a + 2 * n + 27 := by simp [hy2, step3, step2]
  have y2m : y2.s.m = y.s.m := by simp [hy2, step3, step2]
  have y2k : y2.s.stk = y.s.stk := by simp [hy2, step3, step2]
  have y2sp : y2.sp = y.sp := by simp [hy2, step3]
  have y2h : y2.h = y.h := by simp [hy2, step3]
  -- 器の不変条件
  have hNb : (x.s.r cl).toNat + d * (x.s.r el).toNat < 2 ^ 64 := by omega
  have hptr : (y.s.m cp).toNat = y.sp.toNat + 16 := ymcp
  obtain ⟨L, hL⟩ : ∃ L : List W, L = (List.range (x.s.r cl).toNat).map (fun j => x.h ((x.s.r cp).toNat / 8 + j)) := ⟨_, rfl⟩
  have hLl : L.length = (x.s.r cl).toNat := by rw [hL]; simp
  have hacc : AccInv y2 cp cl L := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [y2m, hptr]; omega
    · rw [y2m, hptr]; omega
    · rw [y2m, ymo cl hne, mcl, hLl]
    · intro i hi
      rw [y2m, y2h, hptr]
      have hi' : i < (x.s.r cl).toNat := by omega
      have hLi : L[i] = x.h ((x.s.r cp).toNat / 8 + i) := by subst hL; simp
      rw [hLi]
      exact yhc i hi'
  have hcap : (y2.h ((y2.s.m cp).toNat / 8 - 1)).toNat = (x.s.r cl).toNat + d * (x.s.r el).toNat := by
    rw [y2m, y2h, hptr, yh0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hpt : (y2.s.m cp).toNat + 8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) < 2 ^ 64 := by
    rw [y2m, hptr]; omega
  obtain ⟨y', hbs, bpc, br0, bk, bsp⟩ := hbody y2 L y2pc (by
      intro k hk hkc
      rw [y2m, ymo k hkc, y1m k hk, x1r]; exact hr k hk hkc)
    ⟨(y.s.m cp).toNat, by rw [hptr]; omega, by
      rw [y2m]
      show y.s.m cp = BitVec.ofInt 64 (((y.s.m cp).toNat : Nat) : Int)
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
    hacc hLl hcap hpt (by rw [y2m, hptr, ysp]; omega) hL
    (fun k x' hk => by
      have hlt : k < B.size := by
        cases Nat.lt_or_ge k B.size with
        | inl h => exact h
        | inr h => simp [Array.getElem?_eq_none h] at hk
      have h1 := hG (1 + n + 24 + 1 + ((1 + n) + k)) _ (by
        rw [fcodeH3_T a n cp cl el d B]
        exact fcodeHT3_body n B k hlt)
      have h2 : B[k] = x' := by simpa [Array.getElem?_eq_getElem hlt] using hk
      subst h2
      have e : a + (1 + n + 24 + 1 + ((1 + n) + k)) = a + 2 * n + 27 + k := by omega
      rw [e] at h1
      exact h1)
  have spk : y'.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by rw [bk, y2k, yk, y1k, x1k]
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = step3 (I3.base I2.leave) y' := ⟨_, rfl⟩
  have g6 : Steps3 P y' u2 := by
    rw [hu2]
    exact Steps3.go' _ (a + (1 + n + 24 + 1 + ((1 + n) + B.size))) (by simp [bpc]; omega) (hG (1 + n + 24 + 1 + ((1 + n) + B.size)) _ (by
      rw [fcodeH3_T a n cp cl el d B]; exact fcodeHT3_leave n B)) (Steps3.refl _)
  have u2s : u2.s = { y'.s with pc := y'.s.pc + 1, m := x.s.m, lr := x.s.lr, stk := x.s.stk } := by
    simp [hu2, step3, step2, spk]
  have u2pc : u2.s.pc = a + (1 + n + 24 + 1 + ((1 + n) + B.size + 1)) := by
    rw [u2s]; simp [bpc]; omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = step3 (I3.base I2.ret) u2 := ⟨_, rfl⟩
  have g7 : Steps3 P u2 Z := by
    rw [hZ]
    exact Steps3.go' _ _ u2pc (hG (1 + n + 24 + 1 + ((1 + n) + B.size + 1)) _ (by
      rw [fcodeH3_T a n cp cl el d B]; exact fcodeHT3_ret n B)) (Steps3.refl _)
  refine ⟨Z, g1.trans (g2.trans (g3.trans (g4.trans (hbs.trans (g6.trans g7))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hZ, step3, step2, u2s]
  · have e1 : Z.s.r = y'.s.r := by simp [hZ, step3, step2, u2s]
    have e2 : Z.h = y'.h := by simp [hZ, step3, hu2]
    rw [e1, e2]; exact br0
  · simp [hZ, step3, step2, u2s]
  · simp [hZ, step3, step2, u2s]
  · simp [hZ, step3, step2, u2s]
  · simp [hZ, step3, hu2, bsp, y2sp]; omega



theorem fcodeH3_ok_at (a n cp cl el d : Nat) (B : Array I3) (P : Array I3)
    (hG : ∀ (k : Nat) (x : I3), (fcodeH3 a n cp cl el d B)[k]? = some x → P[a + k]? = some x)
    (hcl : cl < n) (hel : el < n) (hcp : cp < n) (hne : cl ≠ cp)
    (R : Nat → Option Int) (res : Option Int)
    (x : HSt) (hs : x.s.pc = a) (hr : ∀ k < n, k ≠ cp → x.s.r k = encode (R k))
    (hn : (x.s.r cl).toNat + d * (x.s.r el).toNat < 2 ^ 50) (hd : d < 2 ^ 50)
    (hsa : (x.s.r cp).toNat % 8 = 0) (hsrc : x.sp.toNat ≤ (x.s.r cp).toNat)
    (hs64 : (x.s.r cp).toNat + 8 * (x.s.r cl).toNat < 2 ^ 64)
    (hsp : x.sp.toNat % 16 = 0) (hroom : 8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) + 32 ≤ x.sp.toNat)
    (hsp62 : x.sp.toNat + 16 < 2 ^ 62)
    (hbody : ∀ (y : HSt) (L : List W), y.s.pc = a + 2 * n + 27 → (∀ k < n, k ≠ cp → y.s.m k = encode (R k)) →
      (∃ p : Nat, p < 2 ^ 62 ∧ y.s.m cp = encode (some (p : Int))) →
      AccInv y cp cl L → L.length = (x.s.r cl).toNat →
      (y.h ((y.s.m cp).toNat / 8 - 1)).toNat = (x.s.r cl).toNat + d * (x.s.r el).toNat →
      (y.s.m cp).toNat + 8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) < 2 ^ 64 →
      (∀ (k : Nat) (x' : I3), B[k]? = some x' → P[a + 2 * n + 27 + k]? = some x') →
      ∃ y' : HSt, Steps3 P y y' ∧ y'.s.pc = a + 2 * n + 27 + B.size ∧ y'.s.r 0 = encode res ∧ y'.s.stk = y.s.stk ∧
        y'.sp = y.sp) :
    ∃ Z : HSt, Steps3 P x Z ∧ Z.s.pc = x.s.lr ∧ Z.s.r 0 = encode res ∧ Z.s.m = x.s.m ∧ Z.s.lr = x.s.lr ∧
      Z.s.stk = x.s.stk ∧
      Z.sp.toNat = x.sp.toNat - (((8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) + 15) / 16) * 16 + 16) := by
  obtain ⟨Z, g, pc, o, rest⟩ := fcodeH3_out_at a n cp cl el d B P hG hcl hel hcp hne R (fun r _ => r 0 = encode res) x hs hr hn hd hsa hsrc hs64 hsp hroom hsp62
    (fun y L h1 h2 h3 h4 h5 h6 h7 h7' h7'' h8 => by
      obtain ⟨y', a1, a2, a3, a4, a5⟩ := hbody y L h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨y', a1, a2, a3, a4, a5⟩)
  exact ⟨Z, g, pc, o, rest⟩

theorem gposH_eq (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as elems : List E) (kk a0 : Nat) :
    gposH nov tgt c v as elems a0 = a0 + (part1H nov tgt c v as elems kk a0).size := by
  have hCs : (compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).size = (compileC nov as.length 0 0 c).size :=
    compileC_size nov as.length c 0 _ 0
  have hFo : lpFo nov tgt c v as.length a0 = (compileC nov as.length 0 0 c).size + (lpV nov tgt c v as.length a0).size + 1 := rfl
  have hpsz : (part1H nov tgt c v as elems kk a0).size = (compileC nov as.length 0 0 c).size +
      (lpV nov tgt c v as.length a0).size + 1 + (AcH nov tgt c v as a0).size + (EcH nov tgt c v as elems a0).size := by
    simp only [part1H, Array.size_append, Array.size_map, Array.size_singleton, hCs]
  unfold gposH; rw [hFo, hpsz]; omega

/-- 関数 `fcodeH3` の本体: `part1H`・append の領域・`stH` を並べた `I3` の列 -/
def loopBody3 (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as elems : List E) (kk a0 ps pl t1 o : Nat) : Array I3 :=
  ((part1H nov tgt c v as elems kk a0).map I3.base ++ (appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o).toArray) ++
    (stH nov tgt c v as elems kk a0).map I3.base

theorem loopBody3_size (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as elems : List E) (kk a0 ps pl t1 o : Nat) :
    (loopBody3 nov tgt c v as elems kk a0 ps pl t1 o).size =
      (part1H nov tgt c v as elems kk a0).size + (19 + 2 * kk) + (stH nov tgt c v as elems kk a0).size := by
  simp [loopBody3, appendCode_length]; omega

theorem loopBody3_p1 (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as elems : List E) (kk a0 ps pl t1 o : Nat)
    (k : Nat) (x : I2) (h : (part1H nov tgt c v as elems kk a0)[k]? = some x) :
    (loopBody3 nov tgt c v as elems kk a0 ps pl t1 o)[k]? = some (I3.base x) := by
  have hk : k < (part1H nov tgt c v as elems kk a0).size := by
    cases Nat.lt_or_ge k (part1H nov tgt c v as elems kk a0).size with
    | inl h' => exact h'
    | inr h' => rw [Array.getElem?_eq_none h'] at h; cases h
  unfold loopBody3
  rw [arr_left _ _ _ (by simp; omega), arr_left _ _ _ (by simp; omega)]
  simp [Array.getElem?_map, h]

theorem loopBody3_app (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as elems : List E) (kk a0 ps pl t1 o : Nat)
    (i : Nat) (hi : i < (appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o).length) :
    (loopBody3 nov tgt c v as elems kk a0 ps pl t1 o)[(part1H nov tgt c v as elems kk a0).size + i]? =
      some (appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o)[i] := by
  unfold loopBody3
  rw [arr_left _ _ _ (by simp; omega)]
  have := arr_right ((part1H nov tgt c v as elems kk a0).map I3.base) (appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o).toArray i
  rw [Array.size_map] at this
  rw [this]; simp [hi]

theorem loopBody3_st (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as elems : List E) (kk a0 ps pl t1 o : Nat)
    (k : Nat) (x : I2) (h : (stH nov tgt c v as elems kk a0)[k]? = some x) :
    (loopBody3 nov tgt c v as elems kk a0 ps pl t1 o)[(part1H nov tgt c v as elems kk a0).size + (19 + 2 * kk) + k]? = some (I3.base x) := by
  unfold loopBody3
  have := arr_right ((part1H nov tgt c v as elems kk a0).map I3.base ++ (appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o).toArray)
    ((stH nov tgt c v as elems kk a0).map I3.base) k
  rw [Array.size_append, Array.size_map] at this
  simp only [List.size_toArray, appendCode_length] at this
  rw [this]; simp [Array.getElem?_map, h]


/-- **ループの中の append を持つ自分への末尾呼びの関数全体の契約**(`selftailH_fn_ok` の append 版)。
本体は `loopBody3`(`part1H`・append の領域・`stH`)で、累積の仮引数 `cp`(ptr)・`cl`(len)に `kk` 個ずつ足していく
(`as[cp] = var cp`・`as[cl] = var cl + lit kk`)。入口の `growCode` が作る器(容量 `N = ‖acc‖ + d×‖食う器‖`)に、
各回の要素の値 `appVals` が末尾へ足される(足した全体が `N` に入ることが仮定 `hcapA`)。`Q` は本体の `I2` の写し
(`I3.base` はそのまま・それ以外は `jmp 自分`)。 -/
theorem selftailHA_fn_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (Q : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 Q s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (v : E) (as elems : List E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2 ∧ v.arOk ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (helems : ∀ e ∈ elems, e.lits2 ∧ e.arOk ar ∧ e.maxVar ≤ as.length ∧ lateN e = none)
    (a cp cl el d kk t1 o : Nat) (P : Array I3)
    (hkk : elems.length = kk) (hps : as[cp]? = some (E.var cp)) (hpl : as[cl]? = some (E.op AOp.add (E.var cl) (E.lit kk)))
    (hne : cl ≠ cp) (ht1 : 2 * as.length + kk ≤ t1)
    (hG : ∀ (k : Nat) (x : I3), (fcodeH3 a as.length cp cl el d
        (loopBody3 nov tgt c v as elems kk (a + 2 * as.length + 27) cp cl t1 o))[k]? = some x → P[a + k]? = some x)
    (hQP : ∀ (k : Nat) (x : I2), Q[k]? = some x → x = I2.jmp k ∨ P[k]? = some (I3.base x))
    (hPQ : ∀ (k : Nat) (x : I2), P[k]? = some (I3.base x) → Q[k]? = some x)
    (hcl : cl < as.length) (hel : el < as.length) (hcp : cp < as.length)
    (k : Nat) (vs : List (Option Int)) (hlen : vs.length = as.length) (hall : ∀ w ∈ vs, ∃ z, w = some z) (hin : ∀ w ∈ vs, InR w)
    (res0 : Option Int)
    (hD : ∀ p : Nat, p < 2 ^ 62 → LDom Φ Dom c v as k (updCp (envOf vs) cp p))
    (hOk : ∀ p : Nat, p < 2 ^ 62 → LOk Φ Dom c as elems k (updCp (envOf vs) cp p))
    (hres : ∀ p : Nat, p < 2 ^ 62 → LΦ Φ c v as k (updCp (envOf vs) cp p) = res0)
    (x : HSt) (hs : x.s.pc = a) (hr : ∀ j (h : j < vs.length), j ≠ cp → x.s.r j = encode vs[j])
    (hvcl : envOf vs cl = some ((x.s.r cl).toNat : Int))
    (hcapA : ∀ p : Nat, p < 2 ^ 62 → (x.s.r cl).toNat + (appVals Φ c as elems k (updCp (envOf vs) cp p)).length ≤
      (x.s.r cl).toNat + d * (x.s.r el).toNat)
    (hn : (x.s.r cl).toNat + d * (x.s.r el).toNat < 2 ^ 50) (hd : d < 2 ^ 50)
    (hsa : (x.s.r cp).toNat % 8 = 0) (hsrc : x.sp.toNat ≤ (x.s.r cp).toNat)
    (hs64 : (x.s.r cp).toNat + 8 * (x.s.r cl).toNat < 2 ^ 64)
    (hsp : x.sp.toNat % 16 = 0) (hroom : 8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) + 32 ≤ x.sp.toNat)
    (hsp62 : x.sp.toNat + 16 < 2 ^ 62) :
    ∃ Z : HSt, Steps3 P x Z ∧ Z.s.pc = x.s.lr ∧ Z.s.r 0 = encode res0 ∧ Z.s.m = x.s.m ∧ Z.s.lr = x.s.lr ∧
      Z.s.stk = x.s.stk ∧
      Z.sp.toNat = x.sp.toNat - (((8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) + 15) / 16) * 16 + 16) := by
  refine fcodeH3_ok_at a as.length cp cl el d _ P hG hcl hel hcp hne (envOf vs) res0 x hs ?_ hn hd hsa hsrc hs64 hsp hroom hsp62 ?_
  · intro j hj hjc
    have hj' : j < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
    have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
    rw [this]; exact hr j hj' hjc
  · intro y L hpc hfr ⟨p, hp, hcp'⟩ hacc hLl hcap hpt hPB
    have hpn : (y.s.m cp).toNat = p := by rw [hcp']; exact enc_toNat p (by omega)
    have hM : (p : Int) ≤ M := by
      unfold M; have h2 : (p : Int) < 2 ^ 62 := by exact_mod_cast hp
      omega
    have hg0 := gposH_eq nov tgt c v as elems kk (a + 2 * as.length + 27)
    have hapl := hcapA p hp
    obtain ⟨u, hu, pu, ru, ku, usp, -⟩ := loopH_ok nov Φ Dom hΦ hnov1 hnov tgt ar Q hcall c v as elems hc hcv hv has helems cp cl kk t1 o
      (a + 2 * as.length + 27) P hkk hps hpl hcp hcl hne.symm ht1
      (fun i hi => by
        have := hPB _ _ (loopBody3_app nov tgt c v as elems kk (a + 2 * as.length + 27) cp cl t1 o i hi)
        rw [hg0, Nat.add_assoc]; exact this)
      (fun k' x' h => hPQ _ _ (hPB _ _ (loopBody3_p1 nov tgt c v as elems kk (a + 2 * as.length + 27) cp cl t1 o k' x' h)))
      (fun k' x' h => by
        have := hPB _ _ (loopBody3_st nov tgt c v as elems kk (a + 2 * as.length + 27) cp cl t1 o k' x' h)
        have e : ∀ A B C D : Nat, A + B + C + D = A + (B + C + D) := by intros; omega
        rw [hg0, e]; exact hPQ _ _ this)
      hQP k (updCp (envOf vs) cp p)
      (fun j => by
        unfold updCp; by_cases hj : j = cp
        · simp [hj]; intro z hz; cases hz; unfold InR at *; constructor <;> omega
        · simp [hj]; exact envOf_inR_gen vs hin j)
      (fun j => by
        unfold updCp; by_cases hj : j = cp
        · exact ⟨p, by simp [hj]⟩
        · simp [hj]; exact envOf_some vs j)
      y L (hD p hp) (hOk p hp) hpc
      (fun j hj => by
        unfold updCp; by_cases hjc : j = cp
        · subst hjc; simpa using hcp'
        · simp [hjc]; exact hfr j hj hjc)
      hacc (by rw [hpn]; simp [updCp])
      (by simp [updCp, hne, hvcl, hLl])
      (by rw [hLl] at *; omega) (by rw [hpn]; omega) (by omega)
    refine ⟨u, hu, ?_, ?_, ?_, usp⟩
    · rw [pu, loopBody3_size]; omega
    · rw [ru, hres p hp]
    · exact ku

/-! ### `gen_copy_result`: 累積を置き場へ写して返す -/

/-- `gen_copy_result`(リスト): 累積(器 `cp`/`cl`)を置き場 `sd`(入る個数 `slim`)へ写して `x0 = 置き場, x1 = 長さ` で返す。
入らなければ `x0 = x1 = 0`(`__`)。 -/
def copyResCode (cp cl slim sd : Nat) : Array I3 :=
  #[I3.base (I2.base (I.ldr 0 cp)), I3.base (I2.base (I.ldr 1 cl)), I3.base (I2.base (I.ldr 10 slim)),
    I3.cmpH 1 10, I3.bhi 12, I3.base (I2.base (I.ldr 12 sd)), I3.base (I2.base (I.movi 14 0))] ++ copyLoop ++
  #[I3.base (I2.base (I.ldr 0 sd)), I3.base (I2.base (I.ldr 1 cl)), I3.base (I2.base (I.b 3)),
    I3.base (I2.base (I.movi 0 0)), I3.base (I2.base (I.movi 1 0))]

theorem copyResCode_size (cp cl slim sd : Nat) : (copyResCode cp cl slim sd).size = 18 := by
  simp [copyResCode, copyLoop_size]


theorem copyRes_loop_pos (cp cl slim sd k : Nat) (x : I3) (h : copyLoop[k]? = some x) :
    (copyResCode cp cl slim sd)[7 + k]? = some x := by
  have hk : k < copyLoop.size := by
    cases Nat.lt_or_ge k copyLoop.size with
    | inl h' => exact h'
    | inr h' => rw [Array.getElem?_eq_none h'] at h; cases h
  rw [copyLoop_size] at hk
  unfold copyResCode
  rw [arr_left _ _ _ (by simp [copyLoop_size]; omega)]
  have := arr_right #[I3.base (I2.base (I.ldr 0 cp)), I3.base (I2.base (I.ldr 1 cl)), I3.base (I2.base (I.ldr 10 slim)),
    I3.cmpH 1 10, I3.bhi 12, I3.base (I2.base (I.ldr 12 sd)), I3.base (I2.base (I.movi 14 0))] copyLoop k
  simpa using this.trans h

theorem s3_ldr (d k : Nat) (x : HSt) : step3 (I3.base (I2.base (I.ldr d k))) x =
    { x with s := { (x.s.set d (x.s.m k)) with pc := x.s.pc + 1 } } := rfl

theorem s3_movi (d : Nat) (n : Int) (x : HSt) : step3 (I3.base (I2.base (I.movi d n))) x =
    { x with s := { (x.s.set d (BitVec.ofInt 64 n)) with pc := x.s.pc + 1 } } := rfl

set_option maxHeartbeats 1000000 in
/-- 入る(`len ≤ 入る個数`)とき: 置き場へ語を写し、`x0 = 置き場`・`x1 = 長さ`。写した語は元と同じ、他のメモリ・枠は変わらない -/
theorem copyRes_ok (P : Array I3) (b cp cl slim sd : Nat)
    (hP : ∀ k x, (copyResCode cp cl slim sd)[k]? = some x → P[b + k]? = some x)
    (x : HSt) (hpc : x.s.pc = b)
    (hsa : (x.s.m cp).toNat % 8 = 0) (hda : (x.s.m sd).toNat % 8 = 0)
    (hs : (x.s.m cp).toNat + 8 * (x.s.m cl).toNat < 2 ^ 64) (hd : (x.s.m sd).toNat + 8 * (x.s.m cl).toNat < 2 ^ 64)
    (hdis : (x.s.m sd).toNat / 8 + (x.s.m cl).toNat ≤ (x.s.m cp).toNat / 8 ∨
      (x.s.m cp).toNat / 8 + (x.s.m cl).toNat ≤ (x.s.m sd).toNat / 8)
    (hfit : (x.s.m cl).toNat ≤ (x.s.m slim).toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 18 ∧ y.s.r 0 = x.s.m sd ∧ y.s.r 1 = x.s.m cl ∧
      (∀ j, j < (x.s.m cl).toNat → y.h ((x.s.m sd).toNat / 8 + j) = x.h ((x.s.m cp).toNat / 8 + j)) ∧
      (∀ k, (∀ j, j < (x.s.m cl).toNat → k ≠ (x.s.m sd).toNat / 8 + j) → y.h k = x.h k) ∧
      y.s.m = x.s.m ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  have e0 : (copyResCode cp cl slim sd)[0]? = some (I3.base (I2.base (I.ldr 0 cp))) := rfl
  have e1 : (copyResCode cp cl slim sd)[1]? = some (I3.base (I2.base (I.ldr 1 cl))) := rfl
  have e2 : (copyResCode cp cl slim sd)[2]? = some (I3.base (I2.base (I.ldr 10 slim))) := rfl
  have e3 : (copyResCode cp cl slim sd)[3]? = some (I3.cmpH 1 10) := rfl
  have e4 : (copyResCode cp cl slim sd)[4]? = some (I3.bhi 12) := rfl
  have e5 : (copyResCode cp cl slim sd)[5]? = some (I3.base (I2.base (I.ldr 12 sd))) := rfl
  have e6 : (copyResCode cp cl slim sd)[6]? = some (I3.base (I2.base (I.movi 14 0))) := rfl
  have e13 : (copyResCode cp cl slim sd)[13]? = some (I3.base (I2.base (I.ldr 0 sd))) := rfl
  have e14 : (copyResCode cp cl slim sd)[14]? = some (I3.base (I2.base (I.ldr 1 cl))) := rfl
  have e15 : (copyResCode cp cl slim sd)[15]? = some (I3.base (I2.base (I.b 3))) := rfl
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.base (I2.base (I.ldr 0 cp))) x := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.base (I2.base (I.ldr 1 cl))) x1 := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x3, x3 = step3 (I3.base (I2.base (I.ldr 10 slim))) x2 := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ x4, x4 = step3 (I3.cmpH 1 10) x3 := ⟨_, rfl⟩
  obtain ⟨x5, hx5⟩ : ∃ x5, x5 = step3 (I3.bhi 12) x4 := ⟨_, rfl⟩
  obtain ⟨x6, hx6⟩ : ∃ x6, x6 = step3 (I3.base (I2.base (I.ldr 12 sd))) x5 := ⟨_, rfl⟩
  obtain ⟨x7, hx7⟩ : ∃ x7, x7 = step3 (I3.base (I2.base (I.movi 14 0))) x6 := ⟨_, rfl⟩
  have p1 : x1.s.pc = b + 1 := by rw [hx1, s3_ldr]; simp [hpc]
  have p2 : x2.s.pc = b + 2 := by rw [hx2, s3_ldr]; simp [p1]
  have p3 : x3.s.pc = b + 3 := by rw [hx3, s3_ldr]; simp [p2]
  have p4 : x4.s.pc = b + 4 := by rw [hx4]; simp [step3, p3]
  have m1 : x1.s.m = x.s.m := by rw [hx1, s3_ldr]; rfl
  have m2 : x2.s.m = x.s.m := by rw [hx2, s3_ldr]; exact m1
  have m3 : x3.s.m = x.s.m := by rw [hx3, s3_ldr]; exact m2
  have m4 : x4.s.m = x.s.m := by rw [hx4]; exact m3
  have r1 : x1.s.r 0 = x.s.m cp := by rw [hx1, s3_ldr]; simp [St.set]
  have r2 : x2.s.r 1 = x.s.m cl := by rw [hx2, s3_ldr]; simp [St.set, m1]
  have r2' : x2.s.r 0 = x.s.m cp := by rw [hx2, s3_ldr]; simp [St.set, r1]
  have r3 : x3.s.r 10 = x.s.m slim := by rw [hx3, s3_ldr]; simp [St.set, m2]
  have r3' : x3.s.r 1 = x.s.m cl := by rw [hx3, s3_ldr]; simp [St.set, r2]
  have r3'' : x3.s.r 0 = x.s.m cp := by rw [hx3, s3_ldr]; simp [St.set, r2']
  have r4a : x4.s.r 0 = x.s.m cp := by rw [hx4]; exact r3''
  have r4b : x4.s.r 1 = x.s.m cl := by rw [hx4]; exact r3'
  have c4 : x4.c = false := by
    rw [hx4]; simp [step3, r3, r3']; omega
  have h4 : x4.h = x.h := by simp [hx4, hx3, hx2, hx1, s3_ldr, step3]
  have sp4 : x4.sp = x.sp := by simp [hx4, hx3, hx2, hx1, s3_ldr, step3]
  have x5s : x5 = { x4 with s := { x4.s with pc := x4.s.pc + 1 } } := by
    rw [hx5]; simp [step3, c4]
  have x6s : x6 = { x5 with s := { (x5.s.set 12 (x5.s.m sd)) with pc := x5.s.pc + 1 } } := by rw [hx6, s3_ldr]
  have x7s : x7 = { x6 with s := { (x6.s.set 14 (BitVec.ofInt 64 0)) with pc := x6.s.pc + 1 } } := by rw [hx7, s3_movi]
  have p5 : x5.s.pc = b + 5 := by rw [x5s]; simp [p4]
  have p6 : x6.s.pc = b + 6 := by rw [x6s]; simp [p5]
  have p7 : x7.s.pc = b + 7 := by rw [x7s]; simp [p6]
  have m5 : x5.s.m = x.s.m := by rw [x5s]; exact m4
  have m6 : x6.s.m = x.s.m := by rw [x6s]; exact m5
  have m7 : x7.s.m = x.s.m := by rw [x7s]; simp [St.set, m6]
  have h7 : x7.h = x.h := by rw [x7s, x6s, x5s]; exact h4
  have sp7 : x7.sp = x.sp := by rw [x7s, x6s, x5s]; exact sp4
  have lr7 : x7.s.lr = x.s.lr := by
    rw [x7s, x6s, x5s, hx4, hx3, hx2, hx1, s3_ldr, s3_ldr, s3_ldr]; simp [St.set, step3]
  have stk7 : x7.s.stk = x.s.stk := by
    rw [x7s, x6s, x5s, hx4, hx3, hx2, hx1, s3_ldr, s3_ldr, s3_ldr]; simp [St.set, step3]
  have rr0 : x7.s.r 0 = x.s.m cp := by
    rw [x7s, x6s, x5s]; simp [St.set, r4a]
  have rr1 : x7.s.r 1 = BitVec.ofNat 64 (x.s.m cl).toNat := by
    rw [x7s, x6s, x5s]; simp [St.set, r4b]
  have rr12 : x7.s.r 12 = x.s.m sd := by
    rw [x7s, x6s, x5s]; simp [St.set]; rw [m4]
  have rr14 : (x7.s.r 14).toNat = 0 := by
    rw [x7s]; simp [St.set]
  have g1 : Steps3 P x x7 := by
    refine Steps3.go' _ b hpc (hP 0 _ e0) ?_
    rw [← hx1]
    refine Steps3.go' _ (b + 1) p1 (hP 1 _ e1) ?_
    rw [← hx2]
    refine Steps3.go' _ (b + 2) p2 (hP 2 _ e2) ?_
    rw [← hx3]
    refine Steps3.go' _ (b + 3) p3 (hP 3 _ e3) ?_
    rw [← hx4]
    refine Steps3.go' _ (b + 4) p4 (hP 4 _ e4) ?_
    rw [← hx5]
    refine Steps3.go' _ (b + 5) p5 (hP 5 _ e5) ?_
    rw [← hx6]
    refine Steps3.go' _ (b + 6) p6 (hP 6 _ e6) ?_
    rw [← hx7]
    exact Steps3.refl _
  obtain ⟨y1, g2, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := copyLoop_ok P (b + 7)
    (fun k x' hk => by
      have := hP (7 + k) x' (copyRes_loop_pos cp cl slim sd k x' hk)
      simpa [Nat.add_assoc] using this)
    (x.s.m cp) (x.s.m sd) (x.s.m cl).toNat hsa hda hs hd hdis ((x.s.m cl).toNat - 0) x7 (by simp [rr14]) (by rw [p7])
    (by omega) rr0 rr1 (by rw [rr12])
  have hm1 : y1.s.m = x.s.m := by rw [q6, m7]
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = step3 (I3.base (I2.base (I.ldr 0 sd))) y1 := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ y3, y3 = step3 (I3.base (I2.base (I.ldr 1 cl))) y2 := ⟨_, rfl⟩
  obtain ⟨y4, hy4⟩ : ∃ y4, y4 = step3 (I3.base (I2.base (I.b 3))) y3 := ⟨_, rfl⟩
  have y2s : y2 = { y1 with s := { (y1.s.set 0 (y1.s.m sd)) with pc := y1.s.pc + 1 } } := by rw [hy2, s3_ldr]
  have y3s : y3 = { y2 with s := { (y2.s.set 1 (y2.s.m cl)) with pc := y2.s.pc + 1 } } := by rw [hy3, s3_ldr]
  have y4s : y4 = { y3 with s := { y3.s with pc := y3.s.pc + 3 } } := by rw [hy4]; rfl
  have yp2 : y2.s.pc = b + 14 := by rw [y2s]; simp [q1]
  have yp3 : y3.s.pc = b + 15 := by rw [y3s]; simp [yp2]
  have yp4 : y4.s.pc = b + 18 := by rw [y4s]; simp [yp3]
  have g3 : Steps3 P y1 y4 := by
    refine Steps3.go' _ (b + 13) (by rw [q1]) (hP 13 _ e13) ?_
    rw [← hy2]
    refine Steps3.go' _ (b + 14) yp2 (hP 14 _ e14) ?_
    rw [← hy3]
    refine Steps3.go' _ (b + 15) yp3 (hP 15 _ e15) ?_
    rw [← hy4]
    exact Steps3.refl _
  refine ⟨y4, g1.trans (g2.trans g3), yp4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [y4s, y3s, y2s]; simp [St.set, hm1]
  · rw [y4s, y3s, y2s]; simp [St.set, hm1]
  · intro j hj
    rw [y4s, y3s, y2s]
    have := q3 j (by omega) hj
    simpa [h7] using this
  · intro k hk
    rw [y4s, y3s, y2s]
    have := q4 k (fun j _ hj => hk j hj)
    simpa [h7] using this
  · rw [y4s, y3s, y2s]; simp [St.set, hm1]
  · rw [y4s, y3s, y2s]; simp [q5, sp7]
  · rw [y4s, y3s, y2s]; simp [St.set, q7, lr7]
  · rw [y4s, y3s, y2s]; simp [St.set, q8, stk7]


set_option maxHeartbeats 1000000 in
/-- 入らない(`入る個数 < len`)とき: `x0 = x1 = 0`(`__`)。メモリ・枠は変わらない -/
theorem copyRes_fail (P : Array I3) (b cp cl slim sd : Nat)
    (hP : ∀ k x, (copyResCode cp cl slim sd)[k]? = some x → P[b + k]? = some x)
    (x : HSt) (hpc : x.s.pc = b) (hfail : (x.s.m slim).toNat < (x.s.m cl).toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 18 ∧ y.s.r 0 = 0 ∧ y.s.r 1 = 0 ∧ y.h = x.h ∧
      y.s.m = x.s.m ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  have e0 : (copyResCode cp cl slim sd)[0]? = some (I3.base (I2.base (I.ldr 0 cp))) := rfl
  have e1 : (copyResCode cp cl slim sd)[1]? = some (I3.base (I2.base (I.ldr 1 cl))) := rfl
  have e2 : (copyResCode cp cl slim sd)[2]? = some (I3.base (I2.base (I.ldr 10 slim))) := rfl
  have e3 : (copyResCode cp cl slim sd)[3]? = some (I3.cmpH 1 10) := rfl
  have e4 : (copyResCode cp cl slim sd)[4]? = some (I3.bhi 12) := rfl
  have e16 : (copyResCode cp cl slim sd)[16]? = some (I3.base (I2.base (I.movi 0 0))) := rfl
  have e17 : (copyResCode cp cl slim sd)[17]? = some (I3.base (I2.base (I.movi 1 0))) := rfl
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.base (I2.base (I.ldr 0 cp))) x := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.base (I2.base (I.ldr 1 cl))) x1 := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x3, x3 = step3 (I3.base (I2.base (I.ldr 10 slim))) x2 := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ x4, x4 = step3 (I3.cmpH 1 10) x3 := ⟨_, rfl⟩
  have p1 : x1.s.pc = b + 1 := by rw [hx1, s3_ldr]; simp [hpc]
  have p2 : x2.s.pc = b + 2 := by rw [hx2, s3_ldr]; simp [p1]
  have p3 : x3.s.pc = b + 3 := by rw [hx3, s3_ldr]; simp [p2]
  have p4 : x4.s.pc = b + 4 := by rw [hx4]; simp [step3, p3]
  have m1 : x1.s.m = x.s.m := by rw [hx1, s3_ldr]; rfl
  have m2 : x2.s.m = x.s.m := by rw [hx2, s3_ldr]; exact m1
  have m3 : x3.s.m = x.s.m := by rw [hx3, s3_ldr]; exact m2
  have m4 : x4.s.m = x.s.m := by rw [hx4]; exact m3
  have r1 : x1.s.r 0 = x.s.m cp := by rw [hx1, s3_ldr]; simp [St.set]
  have r2 : x2.s.r 1 = x.s.m cl := by rw [hx2, s3_ldr]; simp [St.set, m1]
  have r2' : x2.s.r 0 = x.s.m cp := by rw [hx2, s3_ldr]; simp [St.set, r1]
  have r3 : x3.s.r 10 = x.s.m slim := by rw [hx3, s3_ldr]; simp [St.set, m2]
  have r3' : x3.s.r 1 = x.s.m cl := by rw [hx3, s3_ldr]; simp [St.set, r2]
  have r3'' : x3.s.r 0 = x.s.m cp := by rw [hx3, s3_ldr]; simp [St.set, r2']
  have r4a : x4.s.r 0 = x.s.m cp := by rw [hx4]; exact r3''
  have r4b : x4.s.r 1 = x.s.m cl := by rw [hx4]; exact r3'
  have c4 : x4.c = true := by
    rw [hx4]; simp [step3, r3, r3']; omega
  obtain ⟨x5, hx5⟩ : ∃ x5, x5 = step3 (I3.bhi 12) x4 := ⟨_, rfl⟩
  have x5s : x5 = { x4 with s := { x4.s with pc := x4.s.pc + 12 } } := by
    rw [hx5]; simp [step3, c4]
  have p5 : x5.s.pc = b + 16 := by rw [x5s]; simp [p4]
  obtain ⟨x6, hx6⟩ : ∃ x6, x6 = step3 (I3.base (I2.base (I.movi 0 0))) x5 := ⟨_, rfl⟩
  obtain ⟨x7, hx7⟩ : ∃ x7, x7 = step3 (I3.base (I2.base (I.movi 1 0))) x6 := ⟨_, rfl⟩
  have x6s : x6 = { x5 with s := { (x5.s.set 0 (BitVec.ofInt 64 0)) with pc := x5.s.pc + 1 } } := by rw [hx6, s3_movi]
  have x7s : x7 = { x6 with s := { (x6.s.set 1 (BitVec.ofInt 64 0)) with pc := x6.s.pc + 1 } } := by rw [hx7, s3_movi]
  have p6 : x6.s.pc = b + 17 := by rw [x6s]; simp [p5]
  have p7 : x7.s.pc = b + 18 := by rw [x7s]; simp [p6]
  have g1 : Steps3 P x x7 := by
    refine Steps3.go' _ b hpc (hP 0 _ e0) ?_
    rw [← hx1]
    refine Steps3.go' _ (b + 1) p1 (hP 1 _ e1) ?_
    rw [← hx2]
    refine Steps3.go' _ (b + 2) p2 (hP 2 _ e2) ?_
    rw [← hx3]
    refine Steps3.go' _ (b + 3) p3 (hP 3 _ e3) ?_
    rw [← hx4]
    refine Steps3.go' _ (b + 4) p4 (hP 4 _ e4) ?_
    rw [← hx5]
    refine Steps3.go' _ (b + 16) p5 (hP 16 _ e16) ?_
    rw [← hx6]
    refine Steps3.go' _ (b + 17) p6 (hP 17 _ e17) ?_
    rw [← hx7]
    exact Steps3.refl _
  refine ⟨x7, g1, p7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [x7s, x6s]; simp [St.set]
  · rw [x7s, x6s]; simp [St.set]
  · rw [x7s, x6s, x5s, hx4, hx3, hx2, hx1, s3_ldr, s3_ldr, s3_ldr]; simp [step3]
  · rw [x7s, x6s, x5s]; simp [St.set]; exact m4
  · rw [x7s, x6s, x5s, hx4, hx3, hx2, hx1, s3_ldr, s3_ldr, s3_ldr]; simp [step3]
  · rw [x7s, x6s, x5s, hx4, hx3, hx2, hx1, s3_ldr, s3_ldr, s3_ldr]; simp [St.set, step3]
  · rw [x7s, x6s, x5s, hx4, hx3, hx2, hx1, s3_ldr, s3_ldr, s3_ldr]; simp [St.set, step3]

/-- 器の不変条件 `AccInv x cp cl L` から: 入る(`L.length ≤ 入る個数`)なら、置き場の語が `L` と同じになり `x1 = L.length`。
入らなければ `x0 = x1 = 0`。 -/
theorem copyRes_acc (P : Array I3) (b cp cl slim sd : Nat)
    (hP : ∀ k x, (copyResCode cp cl slim sd)[k]? = some x → P[b + k]? = some x)
    (x : HSt) (L : List W) (hpc : x.s.pc = b) (hacc : AccInv x cp cl L)
    (hda : (x.s.m sd).toNat % 8 = 0)
    (hs : (x.s.m cp).toNat + 8 * L.length < 2 ^ 64) (hd : (x.s.m sd).toNat + 8 * L.length < 2 ^ 64)
    (hdis : (x.s.m sd).toNat / 8 + L.length ≤ (x.s.m cp).toNat / 8 ∨ (x.s.m cp).toNat / 8 + L.length ≤ (x.s.m sd).toNat / 8) :
    (L.length ≤ (x.s.m slim).toNat →
      ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 18 ∧ y.s.r 0 = x.s.m sd ∧ (y.s.r 1).toNat = L.length ∧
        (∀ i (hi : i < L.length), y.h ((x.s.m sd).toNat / 8 + i) = L[i]) ∧ y.s.m = x.s.m ∧ y.sp = x.sp) ∧
    ((x.s.m slim).toNat < L.length →
      ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 18 ∧ y.s.r 0 = 0 ∧ y.s.r 1 = 0 ∧ y.h = x.h ∧ y.s.m = x.s.m ∧ y.sp = x.sp) := by
  obtain ⟨a1, a2, a3, a4⟩ := hacc
  constructor
  · intro hfit
    obtain ⟨y, g, p, r0, r1, hc, _, hm, hsp, _, _⟩ := copyRes_ok P b cp cl slim sd hP x hpc a1 hda (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨y, g, p, r0, by rw [r1, a3], fun i hi => ?_, hm, hsp⟩
    rw [hc i (by omega)]; exact a4 i hi
  · intro hf
    obtain ⟨y, g, p, r0, r1, hh, hm, hsp, _, _⟩ := copyRes_fail P b cp cl slim sd hP x hpc (by omega)
    exact ⟨y, g, p, r0, r1, hh, hm, hsp⟩

/-! ### 値の枝を「累積の写し」に置き換えた全体の合成 -/

def lpFoG (nov : AOp → E → E → Bool) (c : Cn) (n vsz : Nat) : Nat := (compileC nov n 0 0 c).size + vsz + 1

def AcG (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (as : List E) (vsz a0 : Nat) : Array I2 :=
  argsCodeL nov as.length tgt (a0 + lpFoG nov c as.length vsz) 0 as

def EcG (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (as elems : List E) (vsz a0 : Nat) : Array I2 :=
  argsCodeL nov as.length tgt (a0 + lpFoG nov c as.length vsz + (AcG nov tgt c as vsz a0).size) as.length elems

def gposG (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (as elems : List E) (vsz a0 : Nat) : Nat :=
  a0 + lpFoG nov c as.length vsz + (AcG nov tgt c as vsz a0).size + (EcG nov tgt c as elems vsz a0).size

def stG (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (as elems : List E) (vsz kk a0 : Nat) : Array I2 :=
  stTail nov as.length 0 as (gposG nov tgt c as elems vsz a0 + (19 + 2 * kk)) a0

/-- 値の枝を除いた「止まる条件」(引数が `Term`) -/
def LDomG (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (c : Cn) (as : List E) :
    Nat → (Nat → Option Int) → Prop
  | 0, _ => False
  | k + 1, ρ => (ctruth ρ c = false → (∀ x ∈ as, Term Φ Dom ρ x) ∧
        ((∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z) → LDomG Φ Dom c as k (envOf (as.map (sem2 Φ ρ)))))

set_option maxHeartbeats 1000000 in
theorem loopHG_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (Q : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 Q s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (as elems : List E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (helems : ∀ e ∈ elems, e.lits2 ∧ e.arOk ar ∧ e.maxVar ≤ as.length ∧ lateN e = none)
    (ps pl kk t1 o a0 vsz : Nat) (P3 : Array I3) (keep : List Nat) (Wf : Nat → W) (Out : List W → (Nat → W) → (Nat → W) → Prop)
    (hkk : elems.length = kk) (hps : as[ps]? = some (E.var ps)) (hpl : as[pl]? = some (E.op AOp.add (E.var pl) (E.lit kk)))
    (hpsn : ps < as.length) (hpln : pl < as.length) (h3 : ps ≠ pl) (ht1 : 2 * as.length + kk ≤ t1)
    (hkeep : ∀ j ∈ keep, j < as.length ∧ as[j]? = some (E.var j))
    (hAP : ∀ i (hi : i < (appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o).length),
      P3[gposG nov tgt c as elems vsz a0 + i]? = some (appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o)[i])
    (hQC : ∀ k x, ((compileC nov as.length 0 (lpFoG nov c as.length vsz) c).map I2.base)[k]? = some x → Q[a0 + k]? = some x)
    (hQA : ∀ k x, (AcG nov tgt c as vsz a0)[k]? = some x → Q[(a0 + lpFoG nov c as.length vsz) + k]? = some x)
    (hQE : ∀ k x, (EcG nov tgt c as elems vsz a0)[k]? = some x →
      Q[(a0 + lpFoG nov c as.length vsz + (AcG nov tgt c as vsz a0).size) + k]? = some x)
    (hQ3 : ∀ k x, (stG nov tgt c as elems vsz kk a0)[k]? = some x → Q[gposG nov tgt c as elems vsz a0 + (19 + 2 * kk) + k]? = some x)
    (hPJ : P3[a0 + (compileC nov as.length 0 0 c).size + vsz]? = some (I3.base (I2.base (I.b
      ((AcG nov tgt c as vsz a0).size + (EcG nov tgt c as elems vsz a0).size + (19 + 2 * kk) + (stG nov tgt c as elems vsz kk a0).size + 1)))))
    (hQP : ∀ (k : Nat) (x : I2), Q[k]? = some x → x = I2.jmp k ∨ P3[k]? = some (I3.base x))
    (hVB : ∀ (L : List W) (x : HSt), x.s.pc = a0 + (compileC nov as.length 0 0 c).size → AccInv x ps pl L →
      (∀ j ∈ keep, x.s.m j = Wf j) → L.length ≤ (x.h ((x.s.m ps).toNat / 8 - 1)).toNat →
      (x.s.m ps).toNat + 8 * L.length < 2 ^ 64 → L.length < 2 ^ 50 →
      ∃ y : HSt, Steps3 P3 x y ∧ y.s.pc = a0 + (compileC nov as.length 0 0 c).size + vsz ∧ Out L y.s.r y.h ∧
        y.s.stk = x.s.stk ∧ y.sp = x.sp) :
    ∀ k (ρ : Nat → Option Int), (∀ j, InR (ρ j)) → (∀ j, ∃ z, ρ j = some z) → ∀ (x : HSt) (L : List W),
      LDomG Φ Dom c as k ρ → LOk Φ Dom c as elems k ρ → x.s.pc = a0 → (∀ j < as.length, x.s.m j = encode (ρ j)) →
      AccInv x ps pl L → ρ ps = some ((x.s.m ps).toNat : Int) → ρ pl = some (L.length : Int) →
      (∀ j ∈ keep, x.s.m j = Wf j) →
      L.length + (appVals Φ c as elems k ρ).length ≤ (x.h ((x.s.m ps).toNat / 8 - 1)).toNat →
      (x.s.m ps).toNat + 8 * (L.length + (appVals Φ c as elems k ρ).length) < 2 ^ 64 →
      L.length + (appVals Φ c as elems k ρ).length < 2 ^ 50 →
      ∃ y : HSt, Steps3 P3 x y ∧
        y.s.pc = gposG nov tgt c as elems vsz a0 + (19 + 2 * kk) + (stG nov tgt c as elems vsz kk a0).size ∧
        Out (L ++ appVals Φ c as elems k ρ) y.s.r y.h ∧ y.s.stk = x.s.stk ∧ y.sp = x.sp := by
  intro k
  induction k with
  | zero => intro ρ _ _ x L hD; exact absurd hD (by simp [LDomG])
  | succ k ih =>
      intro ρ hρ hvs x L hD hOk hs hm hacc hρps hρpl hkw hcap hptr hlen
      have hCs : (compileC nov as.length 0 (lpFoG nov c as.length vsz) c).size = (compileC nov as.length 0 0 c).size :=
        compileC_size nov as.length c 0 _ 0
      obtain ⟨s1, hC, hct, hcf, hcm⟩ := compileC_ok nov ρ (fun o l r h => hnov1 o l r h ρ) hρ hvs as.length c 0 (lpFoG nov c as.length vsz)
        { x.s with pc := 0 } hc hcv rfl (by intro j hj; exact hm j hj) (by rw [hCs]; unfold lpFoG; omega)
      have hCe := embed_at hC Q a0 hs hQC
      have hCmm : ∀ j < as.length, s1.m j = x.s.m j := fun j hj => by simpa using hcm j (by omega)
      have hCstk := Steps.ls_eq hC
      by_cases hct' : ctruth ρ c = true
      · -- 条件が成り立つ: 値の枝 `hVB`
        have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + (compileC nov as.length 0 0 c).size := by
          simp [hct hct', hCs]; omega
        have gC := lift2x P3 Q hQP x _ hCe
        obtain ⟨x1, hx1⟩ : ∃ x1 : HSt, x1 = ⟨{ s1 with pc := s1.pc + a0 }, x.h, x.sp, x.c, x.hb⟩ := ⟨_, rfl⟩
        rw [← hx1] at gC
        have x1s : x1.s = { s1 with pc := s1.pc + a0 } := by rw [hx1]
        have x1h : x1.h = x.h := by rw [hx1]
        have x1sp : x1.sp = x.sp := by rw [hx1]
        have hx1m : ∀ j < as.length, x1.s.m j = x.s.m j := fun j hj => by rw [x1s]; exact hCmm j hj
        have hav : appVals Φ c as elems (k + 1) ρ = [] := by simp [appVals, hct']
        rw [hav] at hcap hptr hlen
        simp only [List.append_nil, List.length_nil, Nat.add_zero] at hcap hptr hlen
        have hacc1 : AccInv x1 ps pl L := accInv_congr (x := x) x1h (hx1m ps hpsn) (hx1m pl hpln) hacc
        obtain ⟨y, gV, pV, oV, kV, spV⟩ := hVB L x1 (by rw [x1s]; exact hpc1) hacc1
          (fun j hj => by rw [hx1m j (hkeep j hj).1]; exact hkw j hj)
          (by rw [x1h, hx1m ps hpsn]; exact hcap) (by rw [hx1m ps hpsn]; exact hptr) hlen
        obtain ⟨y2, hy2⟩ : ∃ y2, y2 = step3 (I3.base (I2.base (I.b
          ((AcG nov tgt c as vsz a0).size + (EcG nov tgt c as elems vsz a0).size + (19 + 2 * kk) + (stG nov tgt c as elems vsz kk a0).size + 1)))) y := ⟨_, rfl⟩
        have g3 : Steps3 P3 y y2 := by
          rw [hy2]
          exact Steps3.go' _ _ pV hPJ (Steps3.refl _)
        have y2pc : y2.s.pc = gposG nov tgt c as elems vsz a0 + (19 + 2 * kk) + (stG nov tgt c as elems vsz kk a0).size := by
          simp [hy2, step3, step2, step, pV]; unfold gposG lpFoG; omega
        refine ⟨y2, ((gC.trans gV).trans g3), y2pc, ?_, ?_, ?_⟩
        · rw [hav, List.append_nil]; simpa [hy2, step3, step2, step] using oV
        · simp [hy2, step3, step2, step]; rw [kV, x1s]; simpa using hCstk.2
        · simp [hy2, step3]; rw [spV, x1sp]
      · have hcf' : ctruth ρ c = false := by simpa using hct'
        obtain ⟨hall, hallE, hTE, hOk'⟩ : (∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z) ∧ (∀ x ∈ elems, ∃ z, sem2 Φ ρ x = some z) ∧
            (∀ x ∈ elems, Term Φ Dom ρ x) ∧ LOk Φ Dom c as elems k (envOf (as.map (sem2 Φ ρ))) := by
          rcases hOk with h | ⟨_, h1, h2, h3, h4⟩
          · exact absurd h hct'
          · exact ⟨h1, h2, h3, h4⟩
        have hDt := hD hcf'
        have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + lpFoG nov c as.length vsz := by
          simp [hcf hcf']; omega
        have hAc := hQA
        have hEc := hQE
        have hcompA : ∀ x ∈ as, ∀ a d, CompOk nov Φ Dom ρ as.length tgt Q x a d := fun x hx =>
          compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs as.length tgt ar Q hcall x (has x hx).1 (has x hx).2.1 (has x hx).2.2
        have hcompE : ∀ x ∈ elems, ∀ a d, CompOk nov Φ Dom ρ as.length tgt Q x a d := fun x hx =>
          compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs as.length tgt ar Q hcall x (helems x hx).1 (helems x hx).2.1 (helems x hx).2.2.1
        obtain ⟨s3, hA3, p3, m3, n3, k3⟩ := args2L_ok nov Φ Dom ρ as.length tgt Q as hcompA hDt.1
          (a0 + lpFoG nov c as.length vsz) 0 { s1 with pc := s1.pc + a0 } hpc1
          (by intro j hj; show s1.m j = _; rw [hCmm j hj]; exact hm j hj) hAc
        obtain ⟨s3e, hE3, p3e, m3e, n3e, k3e⟩ := args2L_ok nov Φ Dom ρ as.length tgt Q elems hcompE hTE
          (a0 + lpFoG nov c as.length vsz + (AcG nov tgt c as vsz a0).size) as.length s3 p3
          (by intro j hj; rw [n3 j (by omega)]; show s1.m j = _; rw [hCmm j hj]; exact hm j hj) hEc
        have g1 := lift2x P3 Q hQP x _ ((hCe.trans hA3).trans hE3)
        obtain ⟨x1, hx1⟩ : ∃ x1 : HSt, x1 = ⟨s3e, x.h, x.sp, x.c, x.hb⟩ := ⟨_, rfl⟩
        rw [← hx1] at g1
        have x1s : x1.s = s3e := by rw [hx1]
        have x1h : x1.h = x.h := by rw [hx1]
        have x1sp : x1.sp = x.sp := by rw [hx1]
        have hx1m : ∀ j < as.length, x1.s.m j = x.s.m j := fun j hj => by
          rw [x1s, n3e j (by omega), n3 j (by omega)]; show s1.m j = _; exact hCmm j hj
        have hx1sl : ∀ j (h : j < as.length), lateN as[j] = none → x1.s.m (as.length + j) = encode (sem2 Φ ρ as[j]) :=
          fun j hj hl => by
            rw [x1s, n3e (as.length + j) (by omega)]
            simpa using m3 j hj hl
        have hx1el : ∀ i (h : i < elems.length), x1.s.m (2 * as.length + i) = encode (sem2 Φ ρ elems[i]) := fun i hi => by
          have := m3e i hi ((helems _ (List.getElem_mem hi)).2.2.2)
          rw [x1s, show 2 * as.length + i = as.length + as.length + i by omega]; exact this
        have hx1stk : x1.s.stk = x.s.stk := by rw [x1s, k3e, k3]; exact hCstk.2
        obtain ⟨vs, hvsd⟩ : ∃ vs : List W, vs = elems.map (fun e => encode (sem2 Φ ρ e)) := ⟨_, rfl⟩
        have hvl : vs.length = kk := by rw [hvsd]; simp [hkk]
        have hvsi : ∀ i (hi : i < vs.length), vs[i] = encode (sem2 Φ ρ (elems[i]'(by omega))) := by
          intro i hi; subst hvsd; simp
        have hav : appVals Φ c as elems (k + 1) ρ = vs ++ appVals Φ c as elems k (envOf (as.map (sem2 Φ ρ))) := by
          rw [hvsd]; simp [appVals, hct']
        have havl : (appVals Φ c as elems (k + 1) ρ).length = kk + (appVals Φ c as elems k (envOf (as.map (sem2 Φ ρ)))).length := by
          rw [hav]; simp [hvl]
        have hLv : (L ++ vs).length = L.length + kk := by simp [hvl]
        have hxacc : AccInv x1 ps pl L := accInv_congr (x := x) x1h (hx1m ps hpsn) (hx1m pl hpln) hacc
        obtain ⟨y1, g2, p2', hacc2, hm2ps, hh2, hsp2, hlr2, hstk2, hfr2⟩ :=
          append_inv P3 (gposG nov tgt c as elems vsz a0) ps pl kk t1 (t1 + 1) (2 * as.length) o hAP x1 (by rw [x1s]; exact p3e)
            (by omega) (by omega) h3 (by omega) (by omega) (by omega) (by intro i hi; omega) L vs hvl
            (by intro i hi; rw [hvsi i hi]; exact hx1el i (by omega)) hxacc
            (by omega) (by rw [hx1m ps hpsn]; omega) (by rw [x1h, hx1m ps hpsn]; omega)
        obtain ⟨s4, h4, k4, hall4, _⟩ := stI_ok nov Φ hΦ hnov ρ hρ hvs as.length as (fun x hx => (has x hx).1) 0
          { y1.s with pc := 0 } rfl (by
            intro j hj hl
            show y1.s.m (as.length + 0 + j) = _
            rw [hfr2 _ (by omega) (by omega) (by omega) (by omega)]
            simpa using hx1sl j hj hl)
        obtain ⟨hp4, hm4⟩ := hall4 hall
        have hGS' : ∀ k x, ((stI nov as.length 0 as).map I2.base ++ #[I2.bk (((gposG nov tgt c as elems vsz a0) + (19 + 2 * kk)) + (stI nov as.length 0 as).size - a0), I2.base (I.movz 0)])[k]? = some x →
            Q[((gposG nov tgt c as elems vsz a0) + (19 + 2 * kk)) + k]? = some x := by
          intro k x hk; exact hQ3 k x (by unfold stG stTail; exact hk)
        have hGI := place_left hGS'
        have hGB := place_right hGS'
        have hpcI : y1.s.pc = ((gposG nov tgt c as elems vsz a0) + (19 + 2 * kk)) := by rw [p2']; omega
        have h4e := embed_at h4 Q ((gposG nov tgt c as elems vsz a0) + (19 + 2 * kk)) hpcI hGI
        have hbk : ({ s4 with pc := s4.pc + ((gposG nov tgt c as elems vsz a0) + (19 + 2 * kk)) } : St).pc = ((gposG nov tgt c as elems vsz a0) + (19 + 2 * kk)) + (stI nov as.length 0 as).size := by
          simp [hp4]; omega
        obtain ⟨s5, hs5⟩ : ∃ s5, s5 = step2 (I2.bk (((gposG nov tgt c as elems vsz a0) + (19 + 2 * kk)) + (stI nov as.length 0 as).size - a0))
            { s4 with pc := s4.pc + ((gposG nov tgt c as elems vsz a0) + (19 + 2 * kk)) } := ⟨_, rfl⟩
        have g5 : Steps2 Q { s4 with pc := s4.pc + ((gposG nov tgt c as elems vsz a0) + (19 + 2 * kk)) } s5 := by
          rw [hs5]
          exact Steps2.go' _ _ hbk (by simpa using hGB 0 (I2.bk (((gposG nov tgt c as elems vsz a0) + (19 + 2 * kk)) + (stI nov as.length 0 as).size - a0)) (by simp)) (Steps2.refl _)
        have g4 := lift2x P3 Q hQP y1 s5 (h4e.trans g5)
        obtain ⟨x2, hx2⟩ : ∃ x2 : HSt, x2 = ⟨s5, y1.h, y1.sp, y1.c, y1.hb⟩ := ⟨_, rfl⟩
        rw [← hx2] at g4
        have x2s : x2.s = s5 := by rw [hx2]
        have x2h : x2.h = y1.h := by rw [hx2]
        have x2sp : x2.sp = y1.sp := by rw [hx2]
        have hvsIn : ∀ v' ∈ as.map (sem2 Φ ρ), InR v' := by
          intro v' hv'; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
          exact sem2_inR Φ hΦ ρ hρ x (has x hx).1
        have hvsAll : ∀ v' ∈ as.map (sem2 Φ ρ), ∃ z, v' = some z := by
          intro v' hv'; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
          exact hall x hx
        have hvall : (as.map (sem2 Φ ρ)).all Option.isSome = true := (all_some_iff2 Φ ρ as).2 hall
        have hga : a0 ≤ gposG nov tgt c as elems vsz a0 := by unfold gposG; omega
        have s5pc : s5.pc = a0 := by
          rw [hs5]; simp [step2]; rw [hp4]; omega
        have s5m : ∀ j < as.length, s5.m j = encode (envOf (as.map (sem2 Φ ρ)) j) := by
          intro j hj
          have hjl : j < (as.map (sem2 Φ ρ)).length := by simpa using hj
          rw [envOf_eq _ hvsAll j hjl]
          rw [hs5]; simp [step2]
          simpa [List.getElem_map] using hm4 j hj
        have s5m' : ∀ j (hj : j < as.length), s5.m j = encode (envOf (as.map (sem2 Φ ρ)) j) := s5m
        have s5stk : s5.stk = s4.stk := by rw [hs5]; simp [step2]
        have hpsv : as[ps] = E.var ps := by simpa [List.getElem?_eq_getElem hpsn] using hps
        have hplv : as[pl] = E.op AOp.add (E.var pl) (E.lit kk) := by simpa [List.getElem?_eq_getElem hpln] using hpl
        have hρ'ps : envOf (as.map (sem2 Φ ρ)) ps = ρ ps := by
          have hjl : ps < (as.map (sem2 Φ ρ)).length := by simpa using hpsn
          rw [envOf_eq _ hvsAll ps hjl]; simp [hpsv, sem2]
        have hLlen : L.length = (x.s.m pl).toNat := hacc.2.2.1.symm
        have hρ'pl : envOf (as.map (sem2 Φ ρ)) pl = some (((L ++ vs).length : Nat) : Int) := by
          have hjl : pl < (as.map (sem2 Φ ρ)).length := by simpa using hpln
          rw [envOf_eq _ hvsAll pl hjl]
          simp only [List.getElem_map, hplv]
          rw [pl_next Φ ρ pl kk L.length hρpl (by omega), hLv]
        have hm5ps : s5.m ps = x.s.m ps := by
          have := s5m ps hpsn
          rw [hρ'ps] at this
          rw [this, hm ps hpsn]
        have hm5pl : (s5.m pl).toNat = L.length + kk := by
          have := s5m pl hpln
          rw [hρ'pl, hLv] at this
          rw [this]; exact enc_toNat _ (by omega)
        have hhidx : y1.h ((x.s.m ps).toNat / 8 - 1) = x.h ((x.s.m ps).toNat / 8 - 1) := by
          have := hh2; rw [hx1m ps hpsn, x1h] at this; exact this
        have hy1ps : y1.s.m ps = x.s.m ps := by rw [hm2ps, hx1m ps hpsn]
        have hacc' : AccInv x2 ps pl (L ++ vs) := by
          obtain ⟨a1, a2, a3, a4⟩ := hacc2
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [x2s, hm5ps]; rw [hy1ps] at a1; exact a1
          · rw [x2s, hm5ps]; rw [hy1ps] at a2; exact a2
          · rw [x2s, hm5pl, hLv]
          · intro i hi
            have := a4 i hi
            rw [hy1ps] at this
            rw [x2h, x2s, hm5ps]; exact this
        have hvall' : ∀ j, j < as.length → x2.s.m j = encode (envOf (as.map (sem2 Φ ρ)) j) := fun j hj => by
          rw [x2s]; exact s5m j hj
        have hDk := hDt.2 hall
        have hkeep' : ∀ j ∈ keep, x2.s.m j = Wf j := by
          intro j hj
          have hjn := (hkeep j hj).1
          have hsj : as[j] = E.var j := by simpa [List.getElem?_eq_getElem hjn] using (hkeep j hj).2
          rw [x2s, s5m' j hjn]
          have : envOf (as.map (sem2 Φ ρ)) j = ρ j := by
            have hjl : j < (as.map (sem2 Φ ρ)).length := by simpa using hjn
            rw [envOf_eq _ hvsAll j hjl]; simp [hsj, sem2]
          rw [this, ← hm j hjn]; exact hkw j hj
        obtain ⟨y, g6, p6, o6, k6, sp6⟩ := ih (envOf (as.map (sem2 Φ ρ))) (envOf_inR_gen _ hvsIn) (envOf_some _) x2 (L ++ vs)
          hDk hOk' (by rw [x2s]; exact s5pc) hvall' hacc'
          (by rw [x2s, hm5ps, hρ'ps]; exact hρps) hρ'pl hkeep'
          (by rw [x2h, x2s, hm5ps, hhidx, hLv]; omega)
          (by rw [x2s, hm5ps, hLv]; omega)
          (by rw [hLv]; omega)
        have hx2stk : x2.s.stk = x.s.stk := by
          rw [x2s, s5stk, k4]; show y1.s.stk = _; rw [hstk2, hx1stk]
        have hx2sp : x2.sp = x.sp := by rw [x2sp, hsp2, x1sp]
        refine ⟨y, (((g1.trans g2).trans g4).trans g6), p6, ?_, ?_, ?_⟩
        · rw [hav, ← List.append_assoc]; exact o6
        · rw [k6, hx2stk]
        · rw [sp6, hx2sp]

theorem getq {α : Type} (B : Array α) (i j : Nat) (z : α) (h : i = j) (hB : B[i]? = some z) : B[j]? = some z := h ▸ hB

theorem app_pos_left {α : Type} (X Y : Array α) (k : Nat) (z : α) (hk : k < X.size) (hz : X[k]? = some z) :
    (X ++ Y)[k]? = some z := by rw [arr_left _ _ _ hk]; exact hz

theorem app_pos_right {α : Type} (X Y : Array α) (k : Nat) (z : α) (hz : Y[k]? = some z) :
    (X ++ Y)[X.size + k]? = some z := by rw [arr_right]; exact hz

/-- 値の枝が「累積を置き場へ写して返す」ブロックのループの本体(`I3`) -/
def loopBodyC (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (as elems : List E) (kk a0 ps pl t1 o slim sd : Nat) : Array I3 :=
  (compileC nov as.length 0 (lpFoG nov c as.length 18) c).map (fun i => I3.base (I2.base i)) ++ copyResCode ps pl slim sd ++
    #[I3.base (I2.base (I.b ((AcG nov tgt c as 18 a0).size + (EcG nov tgt c as elems 18 a0).size + (19 + 2 * kk) +
      (stG nov tgt c as elems 18 kk a0).size + 1)))] ++ (AcG nov tgt c as 18 a0).map I3.base ++
    (EcG nov tgt c as elems 18 a0).map I3.base ++ (appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o).toArray ++
    (stG nov tgt c as elems 18 kk a0).map I3.base

theorem loopBodyC_size (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (as elems : List E) (kk a0 ps pl t1 o slim sd : Nat) :
    (loopBodyC nov tgt c as elems kk a0 ps pl t1 o slim sd).size =
      lpFoG nov c as.length 18 + (AcG nov tgt c as 18 a0).size + (EcG nov tgt c as elems 18 a0).size + (19 + 2 * kk) +
        (stG nov tgt c as elems 18 kk a0).size := by
  have hCs : (compileC nov as.length 0 (lpFoG nov c as.length 18) c).size = (compileC nov as.length 0 0 c).size :=
    compileC_size nov as.length c 0 _ 0
  simp only [loopBodyC, Array.size_append, Array.size_map, Array.size_singleton, List.size_toArray, List.size_toArray, appendCode_length,
    copyResCode_size, hCs]
  unfold lpFoG
  simp only [List.length_cons, List.length_nil]

section pos
variable (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (as elems : List E) (kk a0 ps pl t1 o slim sd : Nat)

theorem bodyC_hCs : (compileC nov as.length 0 (lpFoG nov c as.length 18) c).size = (compileC nov as.length 0 0 c).size :=
  compileC_size nov as.length c 0 _ 0

theorem bodyC_C (k : Nat) (x : I2) (h : ((compileC nov as.length 0 (lpFoG nov c as.length 18) c).map I2.base)[k]? = some x) :
    (loopBodyC nov tgt c as elems kk a0 ps pl t1 o slim sd)[k]? = some (I3.base x) := by
  have hk : k < (compileC nov as.length 0 (lpFoG nov c as.length 18) c).size := by
    cases Nat.lt_or_ge k (compileC nov as.length 0 (lpFoG nov c as.length 18) c).size with
    | inl h' => exact h'
    | inr h' => rw [Array.getElem?_map, Array.getElem?_eq_none h'] at h; cases h
  rw [Array.getElem?_map] at h
  obtain ⟨i, hi, rfl⟩ : ∃ i, (compileC nov as.length 0 (lpFoG nov c as.length 18) c)[k]? = some i ∧ x = I2.base i := by
    cases hh : (compileC nov as.length 0 (lpFoG nov c as.length 18) c)[k]? with
    | none => rw [hh] at h; cases h
    | some i => rw [hh] at h; exact ⟨i, rfl, by simpa using h.symm⟩
  unfold loopBodyC
  have hz : ((compileC nov as.length 0 (lpFoG nov c as.length 18) c).map (fun i => I3.base (I2.base i)))[k]? = some (I3.base (I2.base i)) := by
    simp [Array.getElem?_map, hi]
  refine app_pos_left _ _ _ _ (by simp; omega) (app_pos_left _ _ _ _ (by simp; omega) (app_pos_left _ _ _ _ (by simp; omega)
    (app_pos_left _ _ _ _ (by simp; omega) (app_pos_left _ _ _ _ (by simp; omega)
    (app_pos_left _ _ _ _ (by simp; omega) hz)))))


theorem bodyC_V (k : Nat) (x : I3) (h : (copyResCode ps pl slim sd)[k]? = some x) :
    (loopBodyC nov tgt c as elems kk a0 ps pl t1 o slim sd)[(compileC nov as.length 0 0 c).size + k]? = some x := by
  have hk : k < 18 := by
    cases Nat.lt_or_ge k 18 with
    | inl h' => exact h'
    | inr h' => rw [Array.getElem?_eq_none (by rw [copyResCode_size]; exact h')] at h; cases h
  have hCs := bodyC_hCs nov c as
  unfold loopBodyC
  refine getq _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_
    (app_pos_left _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_ (app_pos_right _ _ k x h))))))
  · simp only [Array.size_append, Array.size_map, Array.size_singleton, List.size_toArray, List.length_singleton, List.length_cons, List.length_nil, appendCode_length, copyResCode_size, hCs] <;> try omega
  all_goals (simp only [Array.size_append, Array.size_map, Array.size_singleton, List.size_toArray, List.length_singleton, List.length_cons, List.length_nil, appendCode_length, copyResCode_size, hCs] <;> try omega)

theorem bodyC_J : (loopBodyC nov tgt c as elems kk a0 ps pl t1 o slim sd)[(compileC nov as.length 0 0 c).size + 18]? =
    some (I3.base (I2.base (I.b ((AcG nov tgt c as 18 a0).size + (EcG nov tgt c as elems 18 a0).size + (19 + 2 * kk) +
      (stG nov tgt c as elems 18 kk a0).size + 1)))) := by
  have hCs := bodyC_hCs nov c as
  unfold loopBodyC
  refine getq _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_
    (app_pos_left _ _ _ _ ?_ (app_pos_right _ _ 0 _ (by simp))))))
  · simp only [Array.size_append, Array.size_map, Array.size_singleton, List.size_toArray, List.length_singleton, List.length_cons, List.length_nil, appendCode_length, copyResCode_size, hCs] <;> try omega
  all_goals (simp only [Array.size_append, Array.size_map, Array.size_singleton, List.size_toArray, List.length_singleton, List.length_cons, List.length_nil, appendCode_length, copyResCode_size, hCs] <;> try omega)

theorem bodyC_A (k : Nat) (x : I2) (h : (AcG nov tgt c as 18 a0)[k]? = some x) :
    (loopBodyC nov tgt c as elems kk a0 ps pl t1 o slim sd)[lpFoG nov c as.length 18 + k]? = some (I3.base x) := by
  have hk : k < (AcG nov tgt c as 18 a0).size := by
    cases Nat.lt_or_ge k (AcG nov tgt c as 18 a0).size with
    | inl h' => exact h'
    | inr h' => rw [Array.getElem?_eq_none h'] at h; cases h
  have hCs := bodyC_hCs nov c as
  have hz : ((AcG nov tgt c as 18 a0).map I3.base)[k]? = some (I3.base x) := by simp [Array.getElem?_map, h]
  unfold loopBodyC
  refine getq _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_
    (app_pos_right _ _ k _ hz))))
  · have hL : lpFoG nov c as.length 18 = (compileC nov as.length 0 0 c).size + 18 + 1 := rfl
    simp only [Array.size_append, Array.size_map, Array.size_singleton, List.size_toArray, List.length_singleton, List.length_cons, List.length_nil, appendCode_length, copyResCode_size, hCs] <;> try omega
  all_goals (simp only [Array.size_append, Array.size_map, Array.size_singleton, List.size_toArray, List.length_singleton, List.length_cons, List.length_nil, appendCode_length, copyResCode_size, hCs] <;> try omega)


theorem bodyC_E (k : Nat) (x : I2) (h : (EcG nov tgt c as elems 18 a0)[k]? = some x) :
    (loopBodyC nov tgt c as elems kk a0 ps pl t1 o slim sd)[lpFoG nov c as.length 18 + (AcG nov tgt c as 18 a0).size + k]? = some (I3.base x) := by
  have hk : k < (EcG nov tgt c as elems 18 a0).size := by
    cases Nat.lt_or_ge k (EcG nov tgt c as elems 18 a0).size with
    | inl h' => exact h'
    | inr h' => rw [Array.getElem?_eq_none h'] at h; cases h
  have hCs := bodyC_hCs nov c as
  have hL : lpFoG nov c as.length 18 = (compileC nov as.length 0 0 c).size + 18 + 1 := rfl
  have hz : ((EcG nov tgt c as elems 18 a0).map I3.base)[k]? = some (I3.base x) := by simp [Array.getElem?_map, h]
  unfold loopBodyC
  refine getq _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_ (app_pos_right _ _ k _ hz)))
  · simp only [Array.size_append, Array.size_map, Array.size_singleton, List.size_toArray, List.length_singleton, List.length_cons, List.length_nil, appendCode_length, copyResCode_size, hCs] <;> try omega
  all_goals (simp only [Array.size_append, Array.size_map, Array.size_singleton, List.size_toArray, List.length_singleton, List.length_cons, List.length_nil, appendCode_length, copyResCode_size, hCs] <;> try omega)

theorem bodyC_AP (i : Nat) (hi : i < (appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o).length) :
    (loopBodyC nov tgt c as elems kk a0 ps pl t1 o slim sd)[lpFoG nov c as.length 18 + (AcG nov tgt c as 18 a0).size +
      (EcG nov tgt c as elems 18 a0).size + i]? = some ((appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o)[i]) := by
  have hCs := bodyC_hCs nov c as
  have hL : lpFoG nov c as.length 18 = (compileC nov as.length 0 0 c).size + 18 + 1 := rfl
  have hi' := hi
  rw [appendCode_length] at hi'
  have hz : ((appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o).toArray)[i]? = some ((appendCode ps pl kk t1 (t1 + 1) (2 * as.length) o)[i]) := by
    simp [hi]
  unfold loopBodyC
  refine getq _ _ _ _ ?_ (app_pos_left _ _ _ _ ?_ (app_pos_right _ _ i _ hz))
  · simp only [Array.size_append, Array.size_map, Array.size_singleton, List.size_toArray, List.length_singleton, List.length_cons, List.length_nil, appendCode_length, copyResCode_size, hCs] <;> try omega
  all_goals (simp only [Array.size_append, Array.size_map, Array.size_singleton, List.size_toArray, List.length_singleton, List.length_cons, List.length_nil, appendCode_length, copyResCode_size, hCs] <;> try omega)


theorem bodyC_S (k : Nat) (x : I2) (h : (stG nov tgt c as elems 18 kk a0)[k]? = some x) :
    (loopBodyC nov tgt c as elems kk a0 ps pl t1 o slim sd)[lpFoG nov c as.length 18 + (AcG nov tgt c as 18 a0).size +
      (EcG nov tgt c as elems 18 a0).size + (19 + 2 * kk) + k]? = some (I3.base x) := by
  have hk : k < (stG nov tgt c as elems 18 kk a0).size := by
    cases Nat.lt_or_ge k (stG nov tgt c as elems 18 kk a0).size with
    | inl h' => exact h'
    | inr h' => rw [Array.getElem?_eq_none h'] at h; cases h
  have hCs := bodyC_hCs nov c as
  have hL : lpFoG nov c as.length 18 = (compileC nov as.length 0 0 c).size + 18 + 1 := rfl
  have hz : ((stG nov tgt c as elems 18 kk a0).map I3.base)[k]? = some (I3.base x) := by simp [Array.getElem?_map, h]
  unfold loopBodyC
  refine getq _ _ _ _ ?_ (app_pos_right _ _ k _ hz)
  simp only [Array.size_append, Array.size_map, Array.size_singleton, List.size_toArray, List.length_singleton, List.length_cons, List.length_nil, appendCode_length, copyResCode_size, hCs] <;> try omega



def CopyOut (slimW sdW : W) (L : List W) (r : Nat → W) (h : Nat → W) : Prop :=
  (L.length ≤ slimW.toNat → r 0 = sdW ∧ (r 1).toNat = L.length ∧ ∀ i (hi : i < L.length), h (sdW.toNat / 8 + i) = L[i]) ∧
  (slimW.toNat < L.length → r 0 = 0 ∧ r 1 = 0)

theorem loopHC_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (Q : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 Q s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (as elems : List E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (helems : ∀ e ∈ elems, e.lits2 ∧ e.arOk ar ∧ e.maxVar ≤ as.length ∧ lateN e = none)
    (ps pl kk t1 o a0 slim sd : Nat) (P3 : Array I3) (Wf : Nat → W)
    (hkk : elems.length = kk) (hps : as[ps]? = some (E.var ps)) (hpl : as[pl]? = some (E.op AOp.add (E.var pl) (E.lit kk)))
    (hpsn : ps < as.length) (hpln : pl < as.length) (h3 : ps ≠ pl) (ht1 : 2 * as.length + kk ≤ t1)
    (hslim : slim < as.length ∧ as[slim]? = some (E.var slim)) (hsd : sd < as.length ∧ as[sd]? = some (E.var sd))
    (hPB : ∀ (k : Nat) (x' : I3), (loopBodyC nov tgt c as elems kk a0 ps pl t1 o slim sd)[k]? = some x' → P3[a0 + k]? = some x')
    (hPQ : ∀ (k : Nat) (x : I2), P3[k]? = some (I3.base x) → Q[k]? = some x)
    (hQP : ∀ (k : Nat) (x : I2), Q[k]? = some x → x = I2.jmp k ∨ P3[k]? = some (I3.base x))
    (hdisW : (Wf sd).toNat / 8 + (Wf slim).toNat ≤ (Wf ps).toNat / 8 ∨ (Wf ps).toNat / 8 + (Wf slim).toNat ≤ (Wf sd).toNat / 8)
    (hdaW : (Wf sd).toNat % 8 = 0) (hdW : (Wf sd).toNat + 8 * (Wf slim).toNat < 2 ^ 64) :
    ∀ k (ρ : Nat → Option Int), (∀ j, InR (ρ j)) → (∀ j, ∃ z, ρ j = some z) → ∀ (x : HSt) (L : List W),
      LDomG Φ Dom c as k ρ → LOk Φ Dom c as elems k ρ → x.s.pc = a0 → (∀ j < as.length, x.s.m j = encode (ρ j)) →
      AccInv x ps pl L → ρ ps = some ((x.s.m ps).toNat : Int) → ρ pl = some (L.length : Int) →
      (∀ j ∈ [ps, slim, sd], x.s.m j = Wf j) →
      L.length + (appVals Φ c as elems k ρ).length ≤ (x.h ((x.s.m ps).toNat / 8 - 1)).toNat →
      (x.s.m ps).toNat + 8 * (L.length + (appVals Φ c as elems k ρ).length) < 2 ^ 64 →
      L.length + (appVals Φ c as elems k ρ).length < 2 ^ 50 →
      ∃ y : HSt, Steps3 P3 x y ∧
        y.s.pc = gposG nov tgt c as elems 18 a0 + (19 + 2 * kk) + (stG nov tgt c as elems 18 kk a0).size ∧
        CopyOut (Wf slim) (Wf sd) (L ++ appVals Φ c as elems k ρ) y.s.r y.h ∧ y.s.stk = x.s.stk ∧ y.sp = x.sp := by
  have hCs := bodyC_hCs nov c as
  have hL : lpFoG nov c as.length 18 = (compileC nov as.length 0 0 c).size + 18 + 1 := rfl
  refine loopHG_ok nov Φ Dom hΦ hnov1 hnov tgt ar Q hcall c as elems hc hcv has helems ps pl kk t1 o a0 18 P3 [ps, slim, sd] Wf
    (fun L r h => CopyOut (Wf slim) (Wf sd) L r h) hkk hps hpl hpsn hpln h3 ht1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact ⟨hpsn, hps⟩
    · exact hslim
    · exact hsd
  · intro i hi
    exact getq _ _ _ _ (by unfold gposG; omega) (hPB _ _ (bodyC_AP nov tgt c as elems kk a0 ps pl t1 o slim sd i hi))
  · intro k x hx
    exact hPQ _ _ (hPB _ _ (bodyC_C nov tgt c as elems kk a0 ps pl t1 o slim sd k x hx))
  · intro k x hx
    exact hPQ _ _ (getq _ _ _ _ (by omega) (hPB _ _ (bodyC_A nov tgt c as elems kk a0 ps pl t1 o slim sd k x hx)))
  · intro k x hx
    exact hPQ _ _ (getq _ _ _ _ (by omega) (hPB _ _ (bodyC_E nov tgt c as elems kk a0 ps pl t1 o slim sd k x hx)))
  · intro k x hx
    exact hPQ _ _ (getq _ _ _ _ (by unfold gposG; omega) (hPB _ _ (bodyC_S nov tgt c as elems kk a0 ps pl t1 o slim sd k x hx)))
  · exact getq _ _ _ _ (by omega) (hPB _ _ (bodyC_J nov tgt c as elems kk a0 ps pl t1 o slim sd))
  · exact hQP
  · intro L x hpc hacc hkw hcap hptr hlen
    have hps' : x.s.m ps = Wf ps := hkw ps (by simp)
    have hsl : x.s.m slim = Wf slim := hkw slim (by simp)
    have hsdv : x.s.m sd = Wf sd := hkw sd (by simp)
    have hP : ∀ k z, (copyResCode ps pl slim sd)[k]? = some z → P3[a0 + (compileC nov as.length 0 0 c).size + k]? = some z := by
      intro k z hz
      exact getq _ _ _ _ (by omega) (hPB _ _ (bodyC_V nov tgt c as elems kk a0 ps pl t1 o slim sd k z hz))
    obtain ⟨a1, a2, a3, a4⟩ := hacc
    by_cases hfit : L.length ≤ (Wf slim).toNat
    · have hd' : (x.s.m sd).toNat + 8 * (x.s.m pl).toNat < 2 ^ 64 := by rw [hsdv, a3]; omega
      have hdis' : (x.s.m sd).toNat / 8 + (x.s.m pl).toNat ≤ (x.s.m ps).toNat / 8 ∨
          (x.s.m ps).toNat / 8 + (x.s.m pl).toNat ≤ (x.s.m sd).toNat / 8 := by
        rw [hsdv, hps', a3]; omega
      obtain ⟨y, g, p, r0, r1, hc, _, hm, hsp, _, hstk⟩ := copyRes_ok P3 (a0 + (compileC nov as.length 0 0 c).size) ps pl slim sd hP x hpc
        a1 (by rw [hsdv]; exact hdaW) (by omega) hd' hdis' (by rw [hsl, a3]; exact hfit)
      refine ⟨y, g, p, ⟨fun _ => ⟨by rw [r0, hsdv], by rw [r1, a3], fun i hi => ?_⟩, fun h => by omega⟩, hstk, hsp⟩
      have := hc i (by rw [a3]; exact hi)
      rw [hsdv, hps'] at this
      rw [this]
      have h4 := a4 i hi
      rw [hps'] at h4
      exact h4
    · obtain ⟨y, g, p, r0, r1, _, hm, hsp, _, hstk⟩ := copyRes_fail P3 (a0 + (compileC nov as.length 0 0 c).size) ps pl slim sd hP x hpc
        (by rw [hsl, a3]; omega)
      exact ⟨y, g, p, ⟨fun h => by omega, fun _ => ⟨r0, r1⟩⟩, hstk, hsp⟩

end pos


/-- 関数レベルの契約(値の枝を「累積の写し」にしたもの)。入口の `growCode` が器を作り、毎回の要素を `appVals` で足し、
条件が成り立ったら累積を置き場 `sd`(入る個数 `slim`)へ写して `x0 = 置き場, x1 = 長さ`(入らなければ `0, 0`)で戻る。
置き場は呼び出し側の枠(`x.sp` 以上)にあり、`slim ≤ 器の容量`。 -/
theorem selftailHC_fn_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (Q : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 Q s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (as elems : List E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (helems : ∀ e ∈ elems, e.lits2 ∧ e.arOk ar ∧ e.maxVar ≤ as.length ∧ lateN e = none)
    (a cp cl el d kk t1 o slim sd : Nat) (P : Array I3)
    (hkk : elems.length = kk) (hps : as[cp]? = some (E.var cp)) (hpl : as[cl]? = some (E.op AOp.add (E.var cl) (E.lit kk)))
    (hne : cl ≠ cp) (ht1 : 2 * as.length + kk ≤ t1)
    (hslim : slim < as.length ∧ as[slim]? = some (E.var slim)) (hsd : sd < as.length ∧ as[sd]? = some (E.var sd))
    (hslcp : slim ≠ cp) (hsdcp : sd ≠ cp)
    (hG : ∀ (k : Nat) (x : I3), (fcodeH3 a as.length cp cl el d
        (loopBodyC nov tgt c as elems kk (a + 2 * as.length + 27) cp cl t1 o slim sd))[k]? = some x → P[a + k]? = some x)
    (hQP : ∀ (k : Nat) (x : I2), Q[k]? = some x → x = I2.jmp k ∨ P[k]? = some (I3.base x))
    (hPQ : ∀ (k : Nat) (x : I2), P[k]? = some (I3.base x) → Q[k]? = some x)
    (hcl : cl < as.length) (hel : el < as.length) (hcp : cp < as.length)
    (k : Nat) (vs : List (Option Int)) (hlen : vs.length = as.length) (hall : ∀ w ∈ vs, ∃ z, w = some z) (hin : ∀ w ∈ vs, InR w)
    (AV : List W)
    (hD : ∀ p : Nat, p < 2 ^ 62 → LDomG Φ Dom c as k (updCp (envOf vs) cp p))
    (hOk : ∀ p : Nat, p < 2 ^ 62 → LOk Φ Dom c as elems k (updCp (envOf vs) cp p))
    (hAV : ∀ p : Nat, p < 2 ^ 62 → appVals Φ c as elems k (updCp (envOf vs) cp p) = AV)
    (x : HSt) (hs : x.s.pc = a) (hr : ∀ j (h : j < vs.length), j ≠ cp → x.s.r j = encode vs[j])
    (hvcl : envOf vs cl = some ((x.s.r cl).toNat : Int))
    (hcapA : (x.s.r cl).toNat + AV.length ≤ (x.s.r cl).toNat + d * (x.s.r el).toNat)
    (hn : (x.s.r cl).toNat + d * (x.s.r el).toNat < 2 ^ 50) (hd : d < 2 ^ 50)
    (hsa : (x.s.r cp).toNat % 8 = 0) (hsrc : x.sp.toNat ≤ (x.s.r cp).toNat)
    (hs64 : (x.s.r cp).toNat + 8 * (x.s.r cl).toNat < 2 ^ 64)
    (hsp : x.sp.toNat % 16 = 0) (hroom : 8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) + 32 ≤ x.sp.toNat)
    (hsp62 : x.sp.toNat + 16 < 2 ^ 62)
    (hslimc : (x.s.r slim).toNat ≤ (x.s.r cl).toNat + d * (x.s.r el).toNat)
    (hdst : x.sp.toNat ≤ (x.s.r sd).toNat) (hda : (x.s.r sd).toNat % 8 = 0)
    (hdW : (x.s.r sd).toNat + 8 * (x.s.r slim).toNat < 2 ^ 64) :
    ∃ Z : HSt, Steps3 P x Z ∧ Z.s.pc = x.s.lr ∧
      CopyOut (x.s.r slim) (x.s.r sd) (((List.range (x.s.r cl).toNat).map (fun j => x.h ((x.s.r cp).toNat / 8 + j))) ++ AV) Z.s.r Z.h ∧
      Z.s.m = x.s.m ∧ Z.s.lr = x.s.lr ∧ Z.s.stk = x.s.stk ∧
      Z.sp.toNat = x.sp.toNat - (((8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) + 15) / 16) * 16 + 16) := by
  have hrr : ∀ k < as.length, k ≠ cp → x.s.r k = encode (envOf vs k) := by
    intro j hj hjc
    have hj' : j < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
    have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
    rw [this]; exact hr j hj' hjc
  have hbb : ∀ (y : HSt) (L : List W), y.s.pc = a + 2 * as.length + 27 → (∀ k < as.length, k ≠ cp → y.s.m k = encode (envOf vs k)) →
      (∃ p : Nat, p < 2 ^ 62 ∧ y.s.m cp = encode (some (p : Int))) → AccInv y cp cl L → L.length = (x.s.r cl).toNat →
      (y.h ((y.s.m cp).toNat / 8 - 1)).toNat = (x.s.r cl).toNat + d * (x.s.r el).toNat →
      (y.s.m cp).toNat + 8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) < 2 ^ 64 →
      (y.s.m cp).toNat + 8 * ((x.s.r cl).toNat + d * (x.s.r el).toNat) ≤ x.sp.toNat →
      L = (List.range (x.s.r cl).toNat).map (fun j => x.h ((x.s.r cp).toNat / 8 + j)) →
      (∀ (k : Nat) (x' : I3), (loopBodyC nov tgt c as elems kk (a + 2 * as.length + 27) cp cl t1 o slim sd)[k]? = some x' → P[a + 2 * as.length + 27 + k]? = some x') →
      ∃ y' : HSt, Steps3 P y y' ∧ y'.s.pc = a + 2 * as.length + 27 + (loopBodyC nov tgt c as elems kk (a + 2 * as.length + 27) cp cl t1 o slim sd).size ∧
        CopyOut (x.s.r slim) (x.s.r sd) (((List.range (x.s.r cl).toNat).map (fun j => x.h ((x.s.r cp).toNat / 8 + j))) ++ AV) y'.s.r y'.h ∧ y'.s.stk = y.s.stk ∧ y'.sp = y.sp := by
    intro y L hpc hfr ⟨p, hp, hcp'⟩ hacc hLl hcap hpt hptx hL0 hPB
    have hpn : (y.s.m cp).toNat = p := by rw [hcp']; exact enc_toNat p (by omega)
    have hM : (p : Int) ≤ M := by
      unfold M; have h2 : (p : Int) < 2 ^ 62 := by exact_mod_cast hp
      omega
    have hys : y.s.m slim = x.s.r slim := by
      have h1 := hfr slim hslim.1 hslcp
      have h2 : envOf vs slim = vs[slim]'(by omega) := by
        obtain ⟨z, hz⟩ := hall vs[slim] (List.getElem_mem (by omega : slim < vs.length))
        simp [envOf, List.getElem?_eq_getElem (by omega : slim < vs.length), hz]
      rw [h1, h2]; exact (hr slim (by omega) hslcp).symm
    have hyd : y.s.m sd = x.s.r sd := by
      have h1 := hfr sd hsd.1 hsdcp
      have h2 : envOf vs sd = vs[sd]'(by omega) := by
        obtain ⟨z, hz⟩ := hall vs[sd] (List.getElem_mem (by omega : sd < vs.length))
        simp [envOf, List.getElem?_eq_getElem (by omega : sd < vs.length), hz]
      rw [h1, h2]; exact (hr sd (by omega) hsdcp).symm
    have hapl := hAV p hp
    obtain ⟨u, hu, pu, ru, ku, usp⟩ := loopHC_ok nov Φ Dom hΦ hnov1 hnov tgt ar Q hcall c as elems hc hcv has helems cp cl kk t1 o
      (a + 2 * as.length + 27) slim sd P y.s.m hkk hps hpl hcp hcl hne.symm ht1 hslim hsd
      (fun k' x' h => by
        have := hPB _ _ h
        rw [show a + 2 * as.length + 27 + k' = a + 2 * as.length + 27 + k' from rfl] at this
        exact this)
      hPQ hQP
      (Or.inr (by have := hacc.1; rw [hys, hyd]; omega))
      (by rw [hyd]; exact hda) (by rw [hyd, hys]; exact hdW)
      k (updCp (envOf vs) cp p)
      (fun j => by
        unfold updCp; by_cases hj : j = cp
        · simp [hj]; intro z hz; cases hz; unfold InR at *; constructor <;> omega
        · simp [hj]; exact envOf_inR_gen vs hin j)
      (fun j => by
        unfold updCp; by_cases hj : j = cp
        · exact ⟨p, by simp [hj]⟩
        · simp [hj]; exact envOf_some vs j)
      y L (hD p hp) (hOk p hp) hpc
      (fun j hj => by
        unfold updCp; by_cases hjc : j = cp
        · subst hjc; simpa using hcp'
        · simp [hjc]; exact hfr j hj hjc)
      hacc (by rw [hpn]; simp [updCp])
      (by simp [updCp, hne, hvcl, hLl])
      (fun j _ => rfl)
      (by rw [hapl, hLl] at *; omega) (by rw [hpn]; rw [hapl, hLl] at *; omega) (by rw [hapl, hLl] at *; omega)
    refine ⟨u, hu, ?_, ?_, ku, usp⟩
    · rw [pu, loopBodyC_size]; unfold gposG; omega
    · have := ru
      rw [hapl, hL0, hys, hyd] at this
      exact this
  obtain ⟨Z, g, pc, o', rest⟩ := fcodeH3_out_at a as.length cp cl el d _ P hG hcl hel hcp hne (envOf vs)
    (fun r h => CopyOut (x.s.r slim) (x.s.r sd) (((List.range (x.s.r cl).toNat).map (fun j => x.h ((x.s.r cp).toNat / 8 + j))) ++ AV) r h)
    x hs hrr hn hd hsa hsrc hs64 hsp hroom hsp62 hbb
  · exact ⟨Z, g, pc, o', rest⟩

/-! ### `copy_bytes`: 文字列(`x11` から `x12` バイト/文字)を、セル `cur` が持つ位置へ写して位置を進める -/

/-- `sign_asm.py` の `copy_bytes`: `ldr x9,[cur]; mov x14,#0; (写しのループ: x11 → x9, 個数 x12, 一時 x13); add x9,x9,x12,lsl #sh; str x9,[cur]`。
`sh = 0`(ascii)・`sh = 2`(utf32)。 -/
def copyBytesCode (sh cur : Nat) : Array I3 :=
  #[I3.base (I2.base (I.ldr 9 cur)), I3.base (I2.base (I.movi 14 0))] ++ copyLoopSR sh 11 12 9 13 ++
    #[I3.addL 9 9 12 sh, I3.base (I2.base (I.str 9 cur))]

theorem copyBytesCode_size (sh cur : Nat) : (copyBytesCode sh cur).size = 10 := rfl

theorem s3_addL (d a bb sh : Nat) (x : HSt) : step3 (I3.addL d a bb sh) x =
    { x with s := { (x.s.set d (x.s.r a + (x.s.r bb <<< sh))) with pc := x.s.pc + 1 } } := rfl

theorem s3_str (a k : Nat) (x : HSt) : step3 (I3.base (I2.base (I.str a k))) x =
    { x with s := { x.s with m := fun i => if i = k then x.s.r a else x.s.m i, pc := x.s.pc + 1 } } := by
  simp [step3, step2, step]

set_option maxHeartbeats 1000000 in
/-- `copy_bytes` の正しさ: 元 `x11`(`len = x12` 個・1 個 `w = 2^sh` バイト)を、`cur` が持つ位置 `dst` へ写す。
写した領域は元と同じ、他の文字列領域・`h`・`sp`・`lr`・`stk` は変わらない。`cur` は `dst + len × w` に進み、他のセルは変わらない。
元と先が重ならない・桁あふれなし(`hdis`・`hs`・`hd`)。 -/
theorem copyBytes_ok (P : Array I3) (b sh w cur : Nat) (hw : 2 ^ sh = w) (hw0 : 0 < w) (hrd : w ≤ 8)
    (hP : ∀ k x, (copyBytesCode sh cur)[k]? = some x → P[b + k]? = some x)
    (x : HSt) (hpc : x.s.pc = b)
    (hs : (x.s.r 11).toNat + (x.s.r 12).toNat * w < 2 ^ 64) (hd : (x.s.m cur).toNat + (x.s.r 12).toNat * w < 2 ^ 64)
    (hdis : (x.s.m cur).toNat + (x.s.r 12).toNat * w ≤ (x.s.r 11).toNat ∨
      (x.s.r 11).toNat + (x.s.r 12).toNat * w ≤ (x.s.m cur).toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 10 ∧ (y.s.m cur).toNat = (x.s.m cur).toNat + (x.s.r 12).toNat * w ∧
      (∀ j, j ≠ cur → y.s.m j = x.s.m j) ∧
      (∀ j, j < (x.s.r 12).toNat * w → y.hb ((x.s.m cur).toNat + j) = x.hb ((x.s.r 11).toNat + j)) ∧
      (∀ k, (∀ j, j < (x.s.r 12).toNat * w → k ≠ (x.s.m cur).toNat + j) → y.hb k = x.hb k) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  have e0 : (copyBytesCode sh cur)[0]? = some (I3.base (I2.base (I.ldr 9 cur))) := rfl
  have e1 : (copyBytesCode sh cur)[1]? = some (I3.base (I2.base (I.movi 14 0))) := rfl
  have e8 : (copyBytesCode sh cur)[8]? = some (I3.addL 9 9 12 sh) := rfl
  have e9 : (copyBytesCode sh cur)[9]? = some (I3.base (I2.base (I.str 9 cur))) := rfl
  have eL : ∀ k z, (copyLoopSR sh 11 12 9 13)[k]? = some z → (copyBytesCode sh cur)[2 + k]? = some z := by
    intro k z hz
    have hk : k < 6 := by
      cases Nat.lt_or_ge k 6 with
      | inl h' => exact h'
      | inr h' => rw [Array.getElem?_eq_none (by rw [copyLoopSR_size]; exact h')] at hz; cases hz
    unfold copyBytesCode
    rw [arr_left _ _ _ (by simp [copyLoopSR_size]; omega)]
    have := arr_right #[I3.base (I2.base (I.ldr 9 cur)), I3.base (I2.base (I.movi 14 0))] (copyLoopSR sh 11 12 9 13) k
    simpa using this.trans hz
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.base (I2.base (I.ldr 9 cur))) x := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.base (I2.base (I.movi 14 0))) x1 := ⟨_, rfl⟩
  have x1s : x1 = { x with s := { (x.s.set 9 (x.s.m cur)) with pc := x.s.pc + 1 } } := by rw [hx1, s3_ldr]
  have x2s : x2 = { x1 with s := { (x1.s.set 14 (BitVec.ofInt 64 0)) with pc := x1.s.pc + 1 } } := by rw [hx2, s3_movi]
  have p1 : x1.s.pc = b + 1 := by rw [x1s]; simp [hpc]
  have p2 : x2.s.pc = b + 2 := by rw [x2s]; simp [p1]
  have g1 : Steps3 P x x2 := by
    refine Steps3.go' _ b hpc (hP 0 _ e0) ?_
    rw [← hx1]
    refine Steps3.go' _ (b + 1) p1 (hP 1 _ e1) ?_
    rw [← hx2]
    exact Steps3.refl _
  have r11 : x2.s.r 11 = x.s.r 11 := by rw [x2s, x1s]; simp [St.set]
  have r12 : x2.s.r 12 = x.s.r 12 := by rw [x2s, x1s]; simp [St.set]
  have r9 : x2.s.r 9 = x.s.m cur := by rw [x2s, x1s]; simp [St.set]
  have r14 : (x2.s.r 14).toNat = 0 := by rw [x2s]; simp [St.set]
  have m2 : x2.s.m = x.s.m := by rw [x2s, x1s]; simp [St.set]
  have h2 : x2.h = x.h := by rw [x2s, x1s]
  have b2 : x2.hb = x.hb := by rw [x2s, x1s]
  have sp2 : x2.sp = x.sp := by rw [x2s, x1s]
  have l2 : x2.s.lr = x.s.lr := by rw [x2s, x1s]; simp [St.set]
  have k2 : x2.s.stk = x.s.stk := by rw [x2s, x1s]; simp [St.set]
  have hl64 : (x.s.r 12).toNat < 2 ^ 64 := (x.s.r 12).isLt
  obtain ⟨y1, g2, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := copyLoopSR_ok P (b + 2) sh w 11 12 9 13
    (by decide)
    hw hw0
    (fun k z hk => by
      have := hP (2 + k) z (eL k z hk)
      simpa [Nat.add_assoc] using this)
    (x.s.r 11) (x.s.m cur) (x.s.r 12).toNat hs hd hdis hrd ((x.s.r 12).toNat - 0) x2 (by simp [r14]) (by rw [p2])
    (by omega) r11 (by rw [r12, BitVec.ofNat_toNat, BitVec.setWidth_eq]) r9
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = step3 (I3.addL 9 9 12 sh) y1 := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ y3, y3 = step3 (I3.base (I2.base (I.str 9 cur))) y2 := ⟨_, rfl⟩
  have y2s : y2 = { y1 with s := { (y1.s.set 9 (y1.s.r 9 + (y1.s.r 12 <<< sh))) with pc := y1.s.pc + 1 } } := by rw [hy2, s3_addL]
  have y3s : y3 = { y2 with s := { y2.s with m := fun i => if i = cur then y2.s.r 9 else y2.s.m i, pc := y2.s.pc + 1 } } := by
    rw [hy3, s3_str]
  have y1pc : y1.s.pc = b + 2 + 6 := q1
  have py2 : y2.s.pc = b + 9 := by rw [y2s]; simp [y1pc]
  have py3 : y3.s.pc = b + 10 := by rw [y3s]; simp [py2]
  have g3 : Steps3 P y1 y3 := by
    refine Steps3.go' _ (b + 8) (by rw [y1pc]) (hP 8 _ e8) ?_
    rw [← hy2]
    refine Steps3.go' _ (b + 9) py2 (hP 9 _ e9) ?_
    rw [← hy3]
    exact Steps3.refl _
  have hy1r12 : (y1.s.r 12).toNat = (x.s.r 12).toNat := by
    rw [q11, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hl64
  have r9y : y2.s.r 9 = x.s.m cur + (y1.s.r 12 <<< sh) := by rw [y2s]; simp [St.set, q12]
  have r9n : (y2.s.r 9).toNat = (x.s.m cur).toNat + (x.s.r 12).toNat * w := by
    rw [r9y]
    have := addr_nat (x.s.m cur) (y1.s.r 12) sh (x.s.r 12).toNat hy1r12 (by rw [hw]; exact hd)
    rw [this, hw]
  have y2m : y2.s.m = y1.s.m := by rw [y2s]; simp [St.set]
  refine ⟨y3, g1.trans (g2.trans g3), py3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [y3s]; simp [r9n]
  · intro j hj
    rw [y3s]; simp [hj, y2m, q7, m2]
  · intro j hj
    have e : y3.hb = y1.hb := by rw [y3s, y2s]
    rw [e]; exact (q3 j (by rw [r14]; omega) hj).trans (by rw [b2])
  · intro k hk
    have e : y3.hb = y1.hb := by rw [y3s, y2s]
    rw [e, q4 k (fun j h1 h2 => hk j h2)]; rw [b2]
  · rw [y3s, y2s]; simp [q5, h2]
  · rw [y3s, y2s]; simp [q6, sp2]
  · rw [y3s, y2s]; simp [q8, l2]
  · rw [y3s, y2s]; simp [q9, k2]




/-- `copy_bytes` の幅変換版(`narrow`。ascii の元 `x11` を utf32 の先へ): `ldr x9,[cur]; mov x14,#0; ループ(ldrb w13,[x11,x14]; str w13,[x9,x14,lsl #2]);
add x9,x9,x12,lsl #2; str x9,[cur]` -/
def copyBytesNCode (cur : Nat) : Array I3 :=
  #[I3.base (I2.base (I.ldr 9 cur)), I3.base (I2.base (I.movi 14 0))] ++ copyLoopSN 11 12 9 13 ++
    #[I3.addL 9 9 12 2, I3.base (I2.base (I.str 9 cur))]

theorem copyBytesNCode_size (cur : Nat) : (copyBytesNCode cur).size = 10 := rfl

set_option maxHeartbeats 1000000 in
/-- `copyBytesNCode` の正しさ: 元 `x11`(`len = x12` 文字・1 文字 1 バイト)を、`cur` が持つ位置 `dst` へ 1 文字 4 バイト(元の 1 バイト,0,0,0)で写す。
`cur` は `dst + len × 4` に進み、他のセル・他の文字列領域・`h`・`sp`・`lr`・`stk` は元のまま。 -/
theorem copyBytesN_ok (P : Array I3) (b cur : Nat)
    (hP : ∀ k x, (copyBytesNCode cur)[k]? = some x → P[b + k]? = some x)
    (x : HSt) (hpc : x.s.pc = b)
    (hs : (x.s.r 11).toNat + (x.s.r 12).toNat < 2 ^ 64) (hd : (x.s.m cur).toNat + (x.s.r 12).toNat * 4 < 2 ^ 64)
    (hdis : (x.s.m cur).toNat + (x.s.r 12).toNat * 4 ≤ (x.s.r 11).toNat ∨
      (x.s.r 11).toNat + (x.s.r 12).toNat ≤ (x.s.m cur).toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 10 ∧ (y.s.m cur).toNat = (x.s.m cur).toNat + (x.s.r 12).toNat * 4 ∧
      (∀ j, j ≠ cur → y.s.m j = x.s.m j) ∧
      (∀ j, j < (x.s.r 12).toNat * 4 → y.hb ((x.s.m cur).toNat + j) =
        if j % 4 = 0 then x.hb ((x.s.r 11).toNat + j / 4) else 0) ∧
      (∀ k, (∀ j, j < (x.s.r 12).toNat * 4 → k ≠ (x.s.m cur).toNat + j) → y.hb k = x.hb k) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  have e0 : (copyBytesNCode cur)[0]? = some (I3.base (I2.base (I.ldr 9 cur))) := rfl
  have e1 : (copyBytesNCode cur)[1]? = some (I3.base (I2.base (I.movi 14 0))) := rfl
  have e8 : (copyBytesNCode cur)[8]? = some (I3.addL 9 9 12 2) := rfl
  have e9 : (copyBytesNCode cur)[9]? = some (I3.base (I2.base (I.str 9 cur))) := rfl
  have eL : ∀ k z, (copyLoopSN 11 12 9 13)[k]? = some z → (copyBytesNCode cur)[2 + k]? = some z := by
    intro k z hz
    have hk : k < 6 := by
      cases Nat.lt_or_ge k 6 with
      | inl h' => exact h'
      | inr h' => rw [Array.getElem?_eq_none (by rw [copyLoopSN_size]; exact h')] at hz; cases hz
    unfold copyBytesNCode
    rw [arr_left _ _ _ (by simp [copyLoopSN_size]; omega)]
    have := arr_right #[I3.base (I2.base (I.ldr 9 cur)), I3.base (I2.base (I.movi 14 0))] (copyLoopSN 11 12 9 13) k
    simpa using this.trans hz
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.base (I2.base (I.ldr 9 cur))) x := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.base (I2.base (I.movi 14 0))) x1 := ⟨_, rfl⟩
  have x1s : x1 = { x with s := { (x.s.set 9 (x.s.m cur)) with pc := x.s.pc + 1 } } := by rw [hx1, s3_ldr]
  have x2s : x2 = { x1 with s := { (x1.s.set 14 (BitVec.ofInt 64 0)) with pc := x1.s.pc + 1 } } := by rw [hx2, s3_movi]
  have p1 : x1.s.pc = b + 1 := by rw [x1s]; simp [hpc]
  have p2 : x2.s.pc = b + 2 := by rw [x2s]; simp [p1]
  have g1 : Steps3 P x x2 := by
    refine Steps3.go' _ b hpc (hP 0 _ e0) ?_
    rw [← hx1]
    refine Steps3.go' _ (b + 1) p1 (hP 1 _ e1) ?_
    rw [← hx2]
    exact Steps3.refl _
  have r11 : x2.s.r 11 = x.s.r 11 := by rw [x2s, x1s]; simp [St.set]
  have r12 : x2.s.r 12 = x.s.r 12 := by rw [x2s, x1s]; simp [St.set]
  have r9 : x2.s.r 9 = x.s.m cur := by rw [x2s, x1s]; simp [St.set]
  have r14 : (x2.s.r 14).toNat = 0 := by rw [x2s]; simp [St.set]
  have m2 : x2.s.m = x.s.m := by rw [x2s, x1s]; simp [St.set]
  have h2 : x2.h = x.h := by rw [x2s, x1s]
  have b2 : x2.hb = x.hb := by rw [x2s, x1s]
  have sp2 : x2.sp = x.sp := by rw [x2s, x1s]
  have l2 : x2.s.lr = x.s.lr := by rw [x2s, x1s]; simp [St.set]
  have k2 : x2.s.stk = x.s.stk := by rw [x2s, x1s]; simp [St.set]
  have hl64 : (x.s.r 12).toNat < 2 ^ 64 := (x.s.r 12).isLt
  obtain ⟨y1, g2, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := copyLoopSN_ok P (b + 2) 11 12 9 13
    (by decide)
    (fun k z hk => by
      have := hP (2 + k) z (eL k z hk)
      simpa [Nat.add_assoc] using this)
    (x.s.r 11) (x.s.m cur) (x.s.r 12).toNat hs hd hdis ((x.s.r 12).toNat - 0) x2 (by simp [r14]) (by rw [p2])
    (by omega) r11 (by rw [r12, BitVec.ofNat_toNat, BitVec.setWidth_eq]) r9
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = step3 (I3.addL 9 9 12 2) y1 := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ y3, y3 = step3 (I3.base (I2.base (I.str 9 cur))) y2 := ⟨_, rfl⟩
  have y2s : y2 = { y1 with s := { (y1.s.set 9 (y1.s.r 9 + (y1.s.r 12 <<< 2))) with pc := y1.s.pc + 1 } } := by rw [hy2, s3_addL]
  have y3s : y3 = { y2 with s := { y2.s with m := fun i => if i = cur then y2.s.r 9 else y2.s.m i, pc := y2.s.pc + 1 } } := by
    rw [hy3, s3_str]
  have y1pc : y1.s.pc = b + 2 + 6 := q1
  have py2 : y2.s.pc = b + 9 := by rw [y2s]; simp [y1pc]
  have py3 : y3.s.pc = b + 10 := by rw [y3s]; simp [py2]
  have g3 : Steps3 P y1 y3 := by
    refine Steps3.go' _ (b + 8) (by rw [y1pc]) (hP 8 _ e8) ?_
    rw [← hy2]
    refine Steps3.go' _ (b + 9) py2 (hP 9 _ e9) ?_
    rw [← hy3]
    exact Steps3.refl _
  have hy1r12 : (y1.s.r 12).toNat = (x.s.r 12).toNat := by
    rw [q11, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hl64
  have r9y : y2.s.r 9 = x.s.m cur + (y1.s.r 12 <<< 2) := by rw [y2s]; simp [St.set, q12]
  have r9n : (y2.s.r 9).toNat = (x.s.m cur).toNat + (x.s.r 12).toNat * 4 := by
    rw [r9y]
    have := addr_nat (x.s.m cur) (y1.s.r 12) 2 (x.s.r 12).toNat hy1r12 (by simpa using hd)
    rw [this]
  have y2m : y2.s.m = y1.s.m := by rw [y2s]; simp [St.set]
  refine ⟨y3, g1.trans (g2.trans g3), py3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [y3s]; simp [r9n]
  · intro j hj
    rw [y3s]; simp [hj, y2m, q7, m2]
  · intro j hj
    have e : y3.hb = y1.hb := by rw [y3s, y2s]
    rw [e]; exact (q3 j (by rw [r14]; omega) hj).trans (by rw [b2])
  · intro k hk
    have e : y3.hb = y1.hb := by rw [y3s, y2s]
    rw [e, q4 k (fun j h1 h2 => hk j h2)]; rw [b2]
  · rw [y3s, y2s]; simp [q5, h2]
  · rw [y3s, y2s]; simp [q6, sp2]
  · rw [y3s, y2s]; simp [q8, l2]
  · rw [y3s, y2s]; simp [q9, k2]




/-- `copy_bytes` の幅変換版(`narrow`。ascii の元 `x11` を 8バイト幅 の先へ): `ldr x9,[cur]; mov x14,#0; ループ(ldrb w13,[x11,x14]; str w13,[x9,x14,lsl #3]);
add x9,x9,x12,lsl #3; str x9,[cur]` -/
def copyBytesWCode (cur : Nat) : Array I3 :=
  #[I3.base (I2.base (I.ldr 9 cur)), I3.base (I2.base (I.movi 14 0))] ++ copyLoopSW 11 12 9 13 ++
    #[I3.addL 9 9 12 3, I3.base (I2.base (I.str 9 cur))]

theorem copyBytesWCode_size (cur : Nat) : (copyBytesWCode cur).size = 10 := rfl

set_option maxHeartbeats 1000000 in
/-- `copyBytesWCode` の正しさ: 元 `x11`(`len = x12` 文字・1 文字 1 バイト)を、`cur` が持つ位置 `dst` へ 1 文字 8 バイト(元の 1 バイト,0,0,0)で写す。
`cur` は `dst + len × 4` に進み、他のセル・他の文字列領域・`h`・`sp`・`lr`・`stk` は元のまま。 -/
theorem copyBytesW_ok (P : Array I3) (b cur : Nat)
    (hP : ∀ k x, (copyBytesWCode cur)[k]? = some x → P[b + k]? = some x)
    (x : HSt) (hpc : x.s.pc = b)
    (hs : (x.s.r 11).toNat + (x.s.r 12).toNat < 2 ^ 64) (hd : (x.s.m cur).toNat + (x.s.r 12).toNat * 8 < 2 ^ 64)
    (hdis : (x.s.m cur).toNat + (x.s.r 12).toNat * 8 ≤ (x.s.r 11).toNat ∨
      (x.s.r 11).toNat + (x.s.r 12).toNat ≤ (x.s.m cur).toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 10 ∧ (y.s.m cur).toNat = (x.s.m cur).toNat + (x.s.r 12).toNat * 8 ∧
      (∀ j, j ≠ cur → y.s.m j = x.s.m j) ∧
      (∀ j, j < (x.s.r 12).toNat * 8 → y.hb ((x.s.m cur).toNat + j) =
        if j % 8 = 0 then x.hb ((x.s.r 11).toNat + j / 8) else 0) ∧
      (∀ k, (∀ j, j < (x.s.r 12).toNat * 8 → k ≠ (x.s.m cur).toNat + j) → y.hb k = x.hb k) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  have e0 : (copyBytesWCode cur)[0]? = some (I3.base (I2.base (I.ldr 9 cur))) := rfl
  have e1 : (copyBytesWCode cur)[1]? = some (I3.base (I2.base (I.movi 14 0))) := rfl
  have e8 : (copyBytesWCode cur)[8]? = some (I3.addL 9 9 12 3) := rfl
  have e9 : (copyBytesWCode cur)[9]? = some (I3.base (I2.base (I.str 9 cur))) := rfl
  have eL : ∀ k z, (copyLoopSW 11 12 9 13)[k]? = some z → (copyBytesWCode cur)[2 + k]? = some z := by
    intro k z hz
    have hk : k < 6 := by
      cases Nat.lt_or_ge k 6 with
      | inl h' => exact h'
      | inr h' => rw [Array.getElem?_eq_none (by rw [copyLoopSW_size]; exact h')] at hz; cases hz
    unfold copyBytesWCode
    rw [arr_left _ _ _ (by simp [copyLoopSW_size]; omega)]
    have := arr_right #[I3.base (I2.base (I.ldr 9 cur)), I3.base (I2.base (I.movi 14 0))] (copyLoopSW 11 12 9 13) k
    simpa using this.trans hz
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (I3.base (I2.base (I.ldr 9 cur))) x := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (I3.base (I2.base (I.movi 14 0))) x1 := ⟨_, rfl⟩
  have x1s : x1 = { x with s := { (x.s.set 9 (x.s.m cur)) with pc := x.s.pc + 1 } } := by rw [hx1, s3_ldr]
  have x2s : x2 = { x1 with s := { (x1.s.set 14 (BitVec.ofInt 64 0)) with pc := x1.s.pc + 1 } } := by rw [hx2, s3_movi]
  have p1 : x1.s.pc = b + 1 := by rw [x1s]; simp [hpc]
  have p2 : x2.s.pc = b + 2 := by rw [x2s]; simp [p1]
  have g1 : Steps3 P x x2 := by
    refine Steps3.go' _ b hpc (hP 0 _ e0) ?_
    rw [← hx1]
    refine Steps3.go' _ (b + 1) p1 (hP 1 _ e1) ?_
    rw [← hx2]
    exact Steps3.refl _
  have r11 : x2.s.r 11 = x.s.r 11 := by rw [x2s, x1s]; simp [St.set]
  have r12 : x2.s.r 12 = x.s.r 12 := by rw [x2s, x1s]; simp [St.set]
  have r9 : x2.s.r 9 = x.s.m cur := by rw [x2s, x1s]; simp [St.set]
  have r14 : (x2.s.r 14).toNat = 0 := by rw [x2s]; simp [St.set]
  have m2 : x2.s.m = x.s.m := by rw [x2s, x1s]; simp [St.set]
  have h2 : x2.h = x.h := by rw [x2s, x1s]
  have b2 : x2.hb = x.hb := by rw [x2s, x1s]
  have sp2 : x2.sp = x.sp := by rw [x2s, x1s]
  have l2 : x2.s.lr = x.s.lr := by rw [x2s, x1s]; simp [St.set]
  have k2 : x2.s.stk = x.s.stk := by rw [x2s, x1s]; simp [St.set]
  have hl64 : (x.s.r 12).toNat < 2 ^ 64 := (x.s.r 12).isLt
  obtain ⟨y1, g2, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := copyLoopSW_ok P (b + 2) 11 12 9 13
    (by decide)
    (fun k z hk => by
      have := hP (2 + k) z (eL k z hk)
      simpa [Nat.add_assoc] using this)
    (x.s.r 11) (x.s.m cur) (x.s.r 12).toNat hs hd hdis ((x.s.r 12).toNat - 0) x2 (by simp [r14]) (by rw [p2])
    (by omega) r11 (by rw [r12, BitVec.ofNat_toNat, BitVec.setWidth_eq]) r9
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = step3 (I3.addL 9 9 12 3) y1 := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ y3, y3 = step3 (I3.base (I2.base (I.str 9 cur))) y2 := ⟨_, rfl⟩
  have y2s : y2 = { y1 with s := { (y1.s.set 9 (y1.s.r 9 + (y1.s.r 12 <<< 3))) with pc := y1.s.pc + 1 } } := by rw [hy2, s3_addL]
  have y3s : y3 = { y2 with s := { y2.s with m := fun i => if i = cur then y2.s.r 9 else y2.s.m i, pc := y2.s.pc + 1 } } := by
    rw [hy3, s3_str]
  have y1pc : y1.s.pc = b + 2 + 6 := q1
  have py2 : y2.s.pc = b + 9 := by rw [y2s]; simp [y1pc]
  have py3 : y3.s.pc = b + 10 := by rw [y3s]; simp [py2]
  have g3 : Steps3 P y1 y3 := by
    refine Steps3.go' _ (b + 8) (by rw [y1pc]) (hP 8 _ e8) ?_
    rw [← hy2]
    refine Steps3.go' _ (b + 9) py2 (hP 9 _ e9) ?_
    rw [← hy3]
    exact Steps3.refl _
  have hy1r12 : (y1.s.r 12).toNat = (x.s.r 12).toNat := by
    rw [q11, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hl64
  have r9y : y2.s.r 9 = x.s.m cur + (y1.s.r 12 <<< 3) := by rw [y2s]; simp [St.set, q12]
  have r9n : (y2.s.r 9).toNat = (x.s.m cur).toNat + (x.s.r 12).toNat * 8 := by
    rw [r9y]
    have := addr_nat (x.s.m cur) (y1.s.r 12) 3 (x.s.r 12).toNat hy1r12 (by simpa using hd)
    rw [this]
  have y2m : y2.s.m = y1.s.m := by rw [y2s]; simp [St.set]
  refine ⟨y3, g1.trans (g2.trans g3), py3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [y3s]; simp [r9n]
  · intro j hj
    rw [y3s]; simp [hj, y2m, q7, m2]
  · intro j hj
    have e : y3.hb = y1.hb := by rw [y3s, y2s]
    rw [e]; exact (q3 j (by rw [r14]; omega) hj).trans (by rw [b2])
  · intro k hk
    have e : y3.hb = y1.hb := by rw [y3s, y2s]
    rw [e, q4 k (fun j h1 h2 => hk j h2)]; rw [b2]
  · rw [y3s, y2s]; simp [q5, h2]
  · rw [y3s, y2s]; simp [q6, sp2]
  · rw [y3s, y2s]; simp [q8, l2]
  · rw [y3s, y2s]; simp [q9, k2]




theorem hP_split {P : Array I3} {b : Nat} {X Y : Array I3}
    (h : ∀ k z, (X ++ Y)[k]? = some z → P[b + k]? = some z) :
    (∀ k z, X[k]? = some z → P[b + k]? = some z) ∧ (∀ k z, Y[k]? = some z → P[b + X.size + k]? = some z) := by
  constructor
  · intro k z hz
    have hk : k < X.size := by
      cases Nat.lt_or_ge k X.size with
      | inl h' => exact h'
      | inr h' => rw [Array.getElem?_eq_none h'] at hz; cases hz
    exact h k z (by rw [arr_left _ _ _ hk]; exact hz)
  · intro k z hz
    have := h (X.size + k) z (by rw [arr_right]; exact hz)
    rwa [← Nat.add_assoc] at this

theorem at_pc {P : Array I3} {pc q : Nat} {z : I3} (h : P[q]? = some z) (e : q = pc) : P[pc]? = some z := e ▸ h

theorem go1 {P : Array I3} {x : HSt} (i : I3) (k : Nat) (hk : x.s.pc = k) (h : P[k]? = some i) :
    Steps3 P x (step3 i x) := Steps3.go' i k hk h (Steps3.refl _)

/-- 10 進の桁(上の位から) -/
def digs (v : Nat) : List Nat :=
  if h : v < 10 then [v] else digs (v / 10) ++ [v % 10]
termination_by v
decreasing_by omega

theorem digs_len_pos (v : Nat) : 0 < (digs v).length := by
  unfold digs; split <;> simp

/-- 桁を書くループ(`udiv x13,x0,x12; msub x14,x13,x12,x0; add x14,x14,#48; sub x9,x9,#1; strb w14,[x9]; mov x0,x13; cbnz x0,loop`) -/
def digLoop : Array I3 :=
  #[I3.udiv 13 0 12, I3.base (I2.base (I.msub 14 13 12 0)), I3.addI 14 14 48, I3.subI 9 9 1, I3.strC 0 14 9,
    I3.base (I2.base (I.mov 0 13)), I3.cbnzB 0 6]

theorem digLoop_ok (P : Array I3) (b : Nat)
    (hP : ∀ k z, digLoop[k]? = some z → P[b + k]? = some z) :
    ∀ (v : Nat), v < 2 ^ 64 → ∀ x : HSt, x.s.pc = b → (x.s.r 0).toNat = v → x.s.r 12 = 10 →
    (digs v).length ≤ (x.s.r 9).toNat →
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 7 ∧ (y.s.r 9).toNat = (x.s.r 9).toNat - (digs v).length ∧
      (∀ j d, (digs v)[j]? = some d → y.hb ((y.s.r 9).toNat + j) = BitVec.ofNat 8 (48 + d)) ∧
      (∀ k, (k < (y.s.r 9).toNat ∨ (x.s.r 9).toNat ≤ k) → y.hb k = x.hb k) ∧
      y.s.r 12 = 10 ∧ y.s.r 0 = 0 ∧ y.s.m = x.s.m ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk ∧ y.s.r 11 = x.s.r 11 := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
  intro hv x hpc h0 h12 hlen
  obtain ⟨x1, h1⟩ : ∃ t, t = step3 (I3.udiv 13 0 12) x := ⟨_, rfl⟩
  obtain ⟨x2, h2⟩ : ∃ t, t = step3 (I3.base (I2.base (I.msub 14 13 12 0))) x1 := ⟨_, rfl⟩
  obtain ⟨x3, h3⟩ : ∃ t, t = step3 (I3.addI 14 14 48) x2 := ⟨_, rfl⟩
  obtain ⟨x4, h4⟩ : ∃ t, t = step3 (I3.subI 9 9 1) x3 := ⟨_, rfl⟩
  obtain ⟨x5, h5⟩ : ∃ t, t = step3 (I3.strC 0 14 9) x4 := ⟨_, rfl⟩
  obtain ⟨x6, h6⟩ : ∃ t, t = step3 (I3.base (I2.base (I.mov 0 13))) x5 := ⟨_, rfl⟩
  have p1 : x1.s.pc = b + 1 := by simp [h1, step3, hpc]
  have p2 : x2.s.pc = b + 2 := by simp [h2, step3, step2, step, p1]
  have p3 : x3.s.pc = b + 3 := by simp [h3, step3, p2]
  have p4 : x4.s.pc = b + 4 := by simp [h4, step3, p3]
  have p5 : x5.s.pc = b + 5 := by simp [h5, step3, p4]
  have p6 : x6.s.pc = b + 6 := by simp [h6, step3, step2, step, p5]
  have g6 : Steps3 P x x6 := by
    have a1 : Steps3 P x x1 := by rw [h1]; exact go1 _ _ hpc (by simpa using hP 0 _ (by simp [digLoop]))
    have a2 : Steps3 P x1 x2 := by rw [h2]; exact go1 _ _ p1 (by simpa using hP 1 _ (by simp [digLoop]))
    have a3 : Steps3 P x2 x3 := by rw [h3]; exact go1 _ _ p2 (by simpa using hP 2 _ (by simp [digLoop]))
    have a4 : Steps3 P x3 x4 := by rw [h4]; exact go1 _ _ p3 (by simpa using hP 3 _ (by simp [digLoop]))
    have a5 : Steps3 P x4 x5 := by rw [h5]; exact go1 _ _ p4 (by simpa using hP 4 _ (by simp [digLoop]))
    have a6 : Steps3 P x5 x6 := by rw [h6]; exact go1 _ _ p5 (by simpa using hP 5 _ (by simp [digLoop]))
    exact a1.trans (a2.trans (a3.trans (a4.trans (a5.trans a6))))
  have hq : (x.s.r 0 / x.s.r 12).toNat = v / 10 := by
    rw [BitVec.toNat_udiv, h0, h12]; simp
  have hd : (x.s.r 0 - (x.s.r 0 / x.s.r 12) * x.s.r 12).toNat = v % 10 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, hq, h12]
    simp
    omega
  have hdg : digs v = if v < 10 then [v] else digs (v / 10) ++ [v % 10] := by rw [digs]; simp
  have hp1 : 1 ≤ (x.s.r 9).toNat := by have := digs_len_pos v; omega
  have f6 : x6.s.r 0 = x.s.r 0 / x.s.r 12 ∧ x6.s.r 12 = 10 ∧ (x6.s.r 9).toNat = (x.s.r 9).toNat - 1 ∧
      x6.hb = wrb x.hb ((x.s.r 9).toNat - 1) 1 (v % 10 + 48) ∧ x6.s.m = x.s.m ∧ x6.h = x.h ∧ x6.sp = x.sp ∧
      x6.s.lr = x.s.lr ∧ x6.s.stk = x.s.stk ∧ x6.s.r 11 = x.s.r 11 := by
    have e14 : x3.s.r 14 = x.s.r 0 - (x.s.r 0 / x.s.r 12) * x.s.r 12 + BitVec.ofNat 64 48 := by
      simp [h3, h2, h1, step3, step2, step, St.set]
    have e9 : x4.s.r 9 = x.s.r 9 - 1 := by simp [h4, h3, h2, h1, step3, step2, step, St.set]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [h6, h5, h4, h3, h2, h1, step3, step2, step, St.set]
    · simp [h6, h5, h4, h3, h2, h1, step3, step2, step, St.set, h12]
    · simp [h6, h5, h4, h3, h2, h1, step3, step2, step, St.set]
      omega
    · have hb4 : x4.hb = x.hb := by simp [h4, h3, h2, h1, step3, step2, step]
      have t9 : (x4.s.r 9).toNat = (x.s.r 9).toNat - 1 := by rw [e9]; simp [BitVec.toNat_sub]; omega
      have r14 : x4.s.r 14 = x3.s.r 14 := by simp [h4, step3, St.set]
      have t14 : (x4.s.r 14).toNat = v % 10 + 48 := by
        rw [r14, e14, BitVec.toNat_add, hd]; simp; omega
      simp [h6, h5, step3, step2, step]
      rw [hb4, t9, t14]
    · simp [h6, h5, h4, h3, h2, h1, step3, step2, step, St.set]
    · simp [h6, h5, h4, h3, h2, h1, step3, step2, step, St.set]
    · simp [h6, h5, h4, h3, h2, h1, step3, step2, step, St.set]
    · simp [h6, h5, h4, h3, h2, h1, step3, step2, step, St.set]
    · simp [h6, h5, h4, h3, h2, h1, step3, step2, step, St.set]
    · simp [h6, h5, h4, h3, h2, h1, step3, step2, step, St.set]
  obtain ⟨x7, h7⟩ : ∃ t, t = step3 (I3.cbnzB 0 6) x6 := ⟨_, rfl⟩
  have g7 : Steps3 P x6 x7 := by rw [h7]; exact go1 _ _ p6 (by simpa using hP 6 _ (by simp [digLoop]))
  by_cases hz : v / 10 = 0
  · have hv10 : v < 10 := by omega
    have hr0 : x6.s.r 0 = 0 := by
      apply BitVec.eq_of_toNat_eq; rw [f6.1, hq]; simp [hz]
    have p7 : x7.s.pc = b + 7 := by simp [h7, step3, hr0, p6]
    have dv : digs v = [v] := by rw [hdg]; simp [hv10]
    refine ⟨x7, g6.trans g7, p7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [h7, step3, hr0, dv, f6.2.2.1]
    · intro j d hj
      rw [dv] at hj
      have hj0 : j = 0 ∧ d = v := by
        rcases j with _ | j <;> simp at hj
        · exact ⟨rfl, hj.symm⟩
      obtain ⟨rfl, rfl⟩ := hj0
      have hx7 : x7.hb = x6.hb := by simp [h7, step3, hr0]
      have hr9 : x7.s.r 9 = x6.s.r 9 := by simp [h7, step3, hr0]
      rw [hx7, hr9, f6.2.2.2.1]
      simp only [wrb]
      rw [if_pos (by rw [f6.2.2.1]; omega)]
      congr 1
      rw [f6.2.2.1]
      have e0 : (x.s.r 9).toNat - 1 + 0 - ((x.s.r 9).toNat - 1) = 0 := by omega
      rw [e0]; simp; omega
    · intro k hk
      have hx7 : x7.hb = x6.hb := by simp [h7, step3, hr0]
      have hr9 : x7.s.r 9 = x6.s.r 9 := by simp [h7, step3, hr0]
      rw [hx7, f6.2.2.2.1]
      simp only [wrb]
      rw [if_neg]
      rw [hr9, f6.2.2.1] at hk
      omega
    · simp [h7, step3, hr0, f6.2.1]
    · simp [h7, step3, hr0]
    · simp [h7, step3, hr0, f6.2.2.2.2.1]
    · simp [h7, step3, hr0, f6.2.2.2.2.2.1]
    · simp [h7, step3, hr0, f6.2.2.2.2.2.2.1]
    · simp [h7, step3, hr0, f6.2.2.2.2.2.2.2.1]
    · simp [h7, step3, hr0, f6.2.2.2.2.2.2.2.2.1]
    · simp [h7, step3, hr0, f6.2.2.2.2.2.2.2.2.2]
  · have hv10 : 10 ≤ v := by omega
    have hr0 : x6.s.r 0 ≠ 0 := by
      intro h; have := congrArg BitVec.toNat h; rw [f6.1, hq] at this; simp at this; omega
    have hr0' : (x6.s.r 0 = 0) = False := eq_false hr0
    have p7 : x7.s.pc = b := by
      simp only [h7, step3]; rw [if_pos hr0]; simp [p6]
    have f7 : x7.s.r 0 = x6.s.r 0 ∧ x7.s.r 9 = x6.s.r 9 ∧ x7.s.r 12 = x6.s.r 12 ∧ x7.hb = x6.hb ∧ x7.s.m = x6.s.m ∧
        x7.h = x6.h ∧ x7.sp = x6.sp ∧ x7.s.lr = x6.s.lr ∧ x7.s.stk = x6.s.stk ∧ x7.s.r 11 = x6.s.r 11 := by
      simp only [h7, step3]; rw [if_pos hr0]; simp
    have dv : digs v = digs (v / 10) ++ [v % 10] := by rw [hdg]; simp [show ¬ v < 10 by omega]
    have hlen' : (digs (v / 10)).length ≤ (x7.s.r 9).toNat := by
      rw [f7.2.1, f6.2.2.1]; rw [dv] at hlen; simp at hlen; omega
    obtain ⟨y, gy, py, y9, ydig, yfr, y12, y0, ym, yh, ysp, ylr, ystk⟩ :=
      ih (v / 10) (by omega) (by omega) x7 p7 (by rw [f7.1, f6.1, hq]) (by rw [f7.2.2.1, f6.2.1]) hlen'
    refine ⟨y, g6.trans (g7.trans gy), by rw [py], ?_, ?_, ?_, y12, y0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [y9, f7.2.1, f6.2.2.1, dv]; simp; omega
    · intro j d hj
      rw [dv] at hj
      have hlt : (digs (v / 10)).length + 1 = (digs v).length := by rw [dv]; simp
      rcases Nat.lt_or_ge j (digs (v / 10)).length with hl | hl
      · rw [List.getElem?_append_left hl] at hj
        have := ydig j d hj
        rw [y9, f7.2.1, f6.2.2.1]
        rw [y9, f7.2.1, f6.2.2.1] at this
        exact this
      · rw [List.getElem?_append_right hl] at hj
        have hj0 : j - (digs (v / 10)).length = 0 ∧ d = v % 10 := by
          rcases h : j - (digs (v / 10)).length with _ | k <;> simp [h] at hj
          · exact ⟨rfl, hj.symm⟩
        have hjL : j = (digs (v / 10)).length := by omega
        have hlen2 : (digs v).length = (digs (v / 10)).length + 1 := by rw [dv]; simp
        have := yfr ((x.s.r 9).toNat - 1) (Or.inr (by rw [f7.2.1, f6.2.2.1]; omega))
        rw [f7.2.2.2.1, f6.2.2.2.1] at this
        simp only [wrb] at this
        rw [if_pos (by omega)] at this
        rw [y9, f7.2.1, f6.2.2.1, hj0.2]
        have e : (x.s.r 9).toNat - 1 - (digs (v / 10)).length + j = (x.s.r 9).toNat - 1 := by omega
        rw [e, this]; simp; rw [Nat.add_comm]
    · intro k hk
      have hl9 : (y.s.r 9).toNat + (digs (v / 10)).length = (x.s.r 9).toNat - 1 := by
        rw [y9, f7.2.1, f6.2.2.1]; have := digs_len_pos (v / 10); rw [dv] at hlen; simp at hlen; omega
      have := yfr k (by
        rcases hk with hk | hk
        · exact Or.inl hk
        · exact Or.inr (by rw [f7.2.1, f6.2.2.1]; omega))
      rw [this, f7.2.2.2.1, f6.2.2.2.1]
      simp only [wrb]
      rw [if_neg]
      rcases hk with hk | hk <;> omega
    · rw [ym, f7.2.2.2.2.1, f6.2.2.2.2.1]
    · rw [yh, f7.2.2.2.2.2.1, f6.2.2.2.2.2.1]
    · rw [ysp, f7.2.2.2.2.2.2.1, f6.2.2.2.2.2.2.1]
    · rw [ylr, f7.2.2.2.2.2.2.2.1, f6.2.2.2.2.2.2.2.1]
    · rw [ystk.1, f7.2.2.2.2.2.2.2.2.1, f6.2.2.2.2.2.2.2.2.1]
    · rw [ystk.2, f7.2.2.2.2.2.2.2.2.2, f6.2.2.2.2.2.2.2.2.2]

theorem digs_len_le : ∀ v k : Nat, 1 ≤ k → v < 10 ^ k → (digs v).length ≤ k := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
  intro k hk hv
  rw [digs]
  by_cases h10 : v < 10
  · simp [h10]; omega
  · simp only [h10, dite_false, List.length_append, List.length_singleton]
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with hc | hc
      · have : k = 1 := by omega
        subst this; simp at hv; omega
      · exact hc
    have : v / 10 < 10 ^ (k - 1) := by
      have e : 10 ^ k = 10 * 10 ^ (k - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      omega
    have := ih (v / 10) (by omega) (k - 1) (by omega) this
    omega

/-- 数 `n`(`x0`)の綴り: 負なら '-'、そのあと絶対値の桁 -/
def spellAbs (n : W) : Nat := (if n.toInt < 0 then 0 - n else n).toNat

def spellL (n : W) : List Nat :=
  (if n.toInt < 0 then [45] else []) ++ (digs (spellAbs n)).map (fun d => 48 + d)

/-- `gen_build_str` の数の項の綴り(`x0` = 数。`x29 + end` の手前へ右詰めで書く。`x9` = 先頭・`x12` = 長さ)。
`add x9,x29,#end` は `movi 9 end`(枠のバイトは `hb` の番地 = `x29` からの位置とみなす)。 -/
def spellCode (en : Nat) : Array I3 :=
  #[I3.base (I2.base (I.movi 9 en)), I3.base (I2.base (I.mov 11 0)), I3.base (I2.base (I.cmpI 0 0)), I3.cnegLt 0 0,
    I3.base (I2.base (I.movi 12 10))] ++ digLoop ++
  #[I3.tbzI 11 63 4, I3.base (I2.base (I.movi 10 45)), I3.subI 9 9 1, I3.strC 0 10 9, I3.base (I2.base (I.b 2)),
    I3.base (I2.base (I.movi 9 en)), I3.base (I2.base (I.movi 12 en)), I3.subR 12 12 9]

theorem spellCode_size (en : Nat) : (spellCode en).size = 20 := rfl

theorem spell_core (P : Array I3) (b en : Nat)
    (hA1 : P[b + 1]? = some (I3.base (I2.base (I.mov 11 0)))) (hA2 : P[b + 2]? = some (I3.base (I2.base (I.cmpI 0 0))))
    (hA3 : P[b + 3]? = some (I3.cnegLt 0 0)) (hA4 : P[b + 4]? = some (I3.base (I2.base (I.movi 12 10))))
    (hD : ∀ k z, digLoop[k]? = some z → P[b + 5 + k]? = some z)
    (hB : ∀ k z, (#[I3.tbzI 11 63 4, I3.base (I2.base (I.movi 10 45)), I3.subI 9 9 1, I3.strC 0 10 9, I3.base (I2.base (I.b 2)),
        I3.base (I2.base (I.movi 9 en)), I3.base (I2.base (I.movi 12 en)), I3.subR 12 12 9] : Array I3)[k]? = some z → P[b + 12 + k]? = some z)
    (hen : 21 ≤ en) (hen2 : en < 2 ^ 63) (x : HSt) (hpc : x.s.pc = b + 1) (hx9 : x.s.r 9 = BitVec.ofInt 64 en) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 20 ∧ (y.s.r 12).toNat = (spellL (x.s.r 0)).length ∧
      (y.s.r 9).toNat + (y.s.r 12).toNat = en ∧
      (∀ j d, (spellL (x.s.r 0))[j]? = some d → y.hb ((y.s.r 9).toNat + j) = BitVec.ofNat 8 d) ∧
      (∀ k, (k < (y.s.r 9).toNat ∨ en ≤ k) → y.hb k = x.hb k) ∧
      y.s.m = x.s.m ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  have dls : digLoop.size = 7 := rfl
  obtain ⟨x1, h1⟩ : ∃ t, t = x := ⟨_, rfl⟩
  obtain ⟨x2, h2⟩ : ∃ t, t = step3 (I3.base (I2.base (I.mov 11 0))) x1 := ⟨_, rfl⟩
  obtain ⟨x3, h3⟩ : ∃ t, t = step3 (I3.base (I2.base (I.cmpI 0 0))) x2 := ⟨_, rfl⟩
  obtain ⟨x4, h4⟩ : ∃ t, t = step3 (I3.cnegLt 0 0) x3 := ⟨_, rfl⟩
  obtain ⟨x5, h5⟩ : ∃ t, t = step3 (I3.base (I2.base (I.movi 12 10))) x4 := ⟨_, rfl⟩
  have p1 : x1.s.pc = b + 1 := by rw [h1]; exact hpc
  have p2 : x2.s.pc = b + 2 := by simp [h2, step3, step2, step, p1]
  have p3 : x3.s.pc = b + 3 := by simp [h3, step3, step2, step, St.flagsSub, p2]
  have p4 : x4.s.pc = b + 4 := by simp [h4, step3, p3]
  have p5 : x5.s.pc = b + 5 := by simp [h5, step3, step2, step, p4]
  have g5 : Steps3 P x x5 := by
    have a1 : Steps3 P x x1 := by rw [h1]; exact Steps3.refl _
    have a2 : Steps3 P x1 x2 := by rw [h2]; exact go1 _ _ p1 hA1
    have a3 : Steps3 P x2 x3 := by rw [h3]; exact go1 _ _ p2 hA2
    have a4 : Steps3 P x3 x4 := by rw [h4]; exact go1 _ _ p3 hA3
    have a5 : Steps3 P x4 x5 := by rw [h5]; exact go1 _ _ p4 hA4
    exact a1.trans (a2.trans (a3.trans (a4.trans a5)))
  have r20 : x2.s.r 0 = x.s.r 0 := by simp [h2, h1, step3, step2, step, St.set]
  have e3 : x3.s = St.flagsSub { x2.s with pc := x2.s.pc + 1 } (x2.s.r 0) (immW 0) := by
    simp [h3, step3, step2, step]
  have hlt : (x3.s.n != x3.s.v) = decide ((x.s.r 0).toInt < 0) := by
    have e := hold_lt { x2.s with pc := x2.s.pc + 1 } (x2.s.r 0) (immW 0)
    rw [e3]
    refine e.trans ?_
    rw [r20, immW_zero]; simp
  have f5 : x5.s.r 0 = (if (x.s.r 0).toInt < 0 then 0 - x.s.r 0 else x.s.r 0) ∧ x5.s.r 9 = BitVec.ofInt 64 en ∧
      x5.s.r 11 = x.s.r 0 ∧ x5.s.r 12 = 10 ∧ x5.hb = x.hb ∧ x5.s.m = x.s.m ∧ x5.h = x.h ∧ x5.sp = x.sp ∧
      x5.s.lr = x.s.lr ∧ x5.s.stk = x.s.stk := by
    have r30 : x3.s.r 0 = x.s.r 0 := by rw [← r20]; simp [h3, step3, step2, step, St.flagsSub]
    have e4 : x4.s.r 0 = (if (x.s.r 0).toInt < 0 then 0 - x.s.r 0 else x.s.r 0) := by
      have : x4.s.r 0 = if (x3.s.n != x3.s.v) = true then 0 - x3.s.r 0 else x3.s.r 0 := by
        simp [h4, step3, St.set]
      rw [this, r30, hlt]; simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [h5, step3, step2, step, St.set]; exact e4
    all_goals simp [h5, h4, h3, h2, h1, hx9, step3, step2, step, St.set, St.flagsSub]
  have dls : digLoop.size = 7 := rfl
  have hv64 : spellAbs (x.s.r 0) < 2 ^ 64 := by unfold spellAbs; exact BitVec.isLt _
  have hdl : (digs (spellAbs (x.s.r 0))).length ≤ 20 := digs_len_le _ 20 (by omega) (by
    have : (2 : Nat) ^ 64 < 10 ^ 20 := by decide
    omega)
  have hr9 : (x5.s.r 9).toNat = en := by
    rw [f5.2.1]; simp [BitVec.toNat_ofInt]; omega
  have hr0n : (x5.s.r 0).toNat = spellAbs (x.s.r 0) := by rw [f5.1]; rfl
  obtain ⟨y1, gy, py, y9, ydig, yfr, y12, y0, ym, yh, ysp, ylr, ystk, y11⟩ :=
    digLoop_ok P (b + 5) (fun k z hk => at_pc (hD k z hk) (by omega)) (spellAbs (x.s.r 0)) hv64 x5 p5 hr0n f5.2.2.2.1
      (by omega)
  rw [hr9] at y9 yfr
  have tail : ∀ z : HSt, z.s.pc = b + 16 → ∃ y : HSt, Steps3 P z y ∧ y.s.pc = b + 20 ∧
      y.s.r 12 = BitVec.ofInt 64 en - z.s.r 9 ∧ y.s.r 9 = z.s.r 9 ∧ y.hb = z.hb ∧ y.s.m = z.s.m ∧ y.h = z.h ∧
      y.sp = z.sp ∧ y.s.lr = z.s.lr ∧ y.s.stk = z.s.stk := by
    intro z hz
    obtain ⟨t1, ht1⟩ : ∃ t, t = step3 (I3.base (I2.base (I.b 2))) z := ⟨_, rfl⟩
    obtain ⟨t2, ht2⟩ : ∃ t, t = step3 (I3.base (I2.base (I.movi 12 en))) t1 := ⟨_, rfl⟩
    obtain ⟨t3, ht3⟩ : ∃ t, t = step3 (I3.subR 12 12 9) t2 := ⟨_, rfl⟩
    have q1 : t1.s.pc = b + 18 := by simp [ht1, step3, step2, step, hz]
    have q2 : t2.s.pc = b + 19 := by simp [ht2, step3, step2, step, q1]
    have q3 : t3.s.pc = b + 20 := by simp [ht3, step3, q2]
    refine ⟨t3, ?_, q3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have a1 : Steps3 P z t1 := by rw [ht1]; exact go1 _ _ hz (at_pc (hB 4 _ (by simp)) (by omega))
      have a2 : Steps3 P t1 t2 := by rw [ht2]; exact go1 _ _ q1 (at_pc (hB 6 _ (by simp)) (by omega))
      have a3 : Steps3 P t2 t3 := by rw [ht3]; exact go1 _ _ q2 (at_pc (hB 7 _ (by simp)) (by omega))
      exact a1.trans (a2.trans a3)
    all_goals simp [ht3, ht2, ht1, step3, step2, step, St.set]
  have hbit : (x.s.r 0).getLsbD 63 = decide ((x.s.r 0).toInt < 0) := by
    have h1 : (x.s.r 0).msb = (x.s.r 0).getLsbD 63 := BitVec.msb_eq_getLsbD_last _
    rw [← h1, BitVec.msb_eq_toInt]
  have y11' : y1.s.r 11 = x.s.r 0 := by rw [y11]; exact f5.2.2.1
  have f1 : y1.hb = x.hb → True := fun _ => trivial
  have yhb5 : ∀ k, (k < (y1.s.r 9).toNat ∨ en ≤ k) → y1.hb k = x.hb k := fun k hk => by rw [yfr k hk, f5.2.2.2.2.1]
  have ymx : y1.s.m = x.s.m := by rw [ym, f5.2.2.2.2.2.1]
  have yhx : y1.h = x.h := by rw [yh, f5.2.2.2.2.2.2.1]
  have yspx : y1.sp = x.sp := by rw [ysp, f5.2.2.2.2.2.2.2.1]
  have ylrx : y1.s.lr = x.s.lr := by rw [ylr, f5.2.2.2.2.2.2.2.2.1]
  have ystkx : y1.s.stk = x.s.stk := by rw [ystk, f5.2.2.2.2.2.2.2.2.2]
  obtain ⟨u1, hu1⟩ : ∃ t, t = step3 (I3.tbzI 11 63 4) y1 := ⟨_, rfl⟩
  have gu1 : Steps3 P y1 u1 := by
    rw [hu1]; exact go1 _ _ (by rw [py]) (at_pc (hB 0 _ (by simp)) (by omega))
  by_cases hneg : (x.s.r 0).toInt < 0
  · have hb1 : (x.s.r 0).getLsbD 63 = true := by rw [hbit]; simp [hneg]
    have cnd : (y1.s.r 11).getLsbD 63 = true := by rw [y11']; exact hb1
    have cnd' : (y1.s.r 11)[63] = true := by simpa using cnd
    obtain ⟨u2, hu2⟩ : ∃ t, t = step3 (I3.base (I2.base (I.movi 10 45))) u1 := ⟨_, rfl⟩
    obtain ⟨u3, hu3⟩ : ∃ t, t = step3 (I3.subI 9 9 1) u2 := ⟨_, rfl⟩
    obtain ⟨u4, hu4⟩ : ∃ t, t = step3 (I3.strC 0 10 9) u3 := ⟨_, rfl⟩
    have pu1 : u1.s.pc = b + 13 := by simp [hu1, step3, cnd, cnd', py]
    have pu2 : u2.s.pc = b + 14 := by simp [hu2, step3, step2, step, pu1]
    have pu3 : u3.s.pc = b + 15 := by simp [hu3, step3, pu2]
    have pu4 : u4.s.pc = b + 16 := by simp [hu4, step3, pu3]
    have gn : Steps3 P u1 u4 := by
      have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ pu1 (at_pc (hB 1 _ (by simp)) (by omega))
      have a3 : Steps3 P u2 u3 := by rw [hu3]; exact go1 _ _ pu2 (at_pc (hB 2 _ (by simp)) (by omega))
      have a4 : Steps3 P u3 u4 := by rw [hu4]; exact go1 _ _ pu3 (at_pc (hB 3 _ (by simp)) (by omega))
      exact a2.trans (a3.trans a4)
    have hy9 : 21 - 20 ≤ (y1.s.r 9).toNat := by omega
    have fu : u4.s.r 9 = y1.s.r 9 - 1 ∧ u4.hb = wrb y1.hb ((y1.s.r 9).toNat - 1) 1 45 ∧ u4.s.m = y1.s.m ∧
        u4.h = y1.h ∧ u4.sp = y1.sp ∧ u4.s.lr = y1.s.lr ∧ u4.s.stk = y1.s.stk := by
      have e9 : (y1.s.r 9 - 1).toNat = (y1.s.r 9).toNat - 1 := by
        rw [BitVec.toNat_sub]; simp; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hu4, hu3, hu2, hu1, step3, step2, step, St.set, cnd, cnd']
      · simp [hu4, hu3, hu2, hu1, step3, step2, step, St.set, cnd, cnd']
        rw [show (18446744073709551615 + (y1.s.r 9).toNat) % 18446744073709551616 = (y1.s.r 9).toNat - 1 by omega]
      all_goals simp [hu4, hu3, hu2, hu1, step3, step2, step, St.set, cnd, cnd']
    obtain ⟨y, gt, pt, t12, t9, thb, tm, th, tsp, tlr, tstk⟩ := tail u4 pu4
    have e9 : (y1.s.r 9 - 1).toNat = (y1.s.r 9).toNat - 1 := by
      rw [BitVec.toNat_sub]; simp; omega
    have hsl : spellL (x.s.r 0) = 45 :: (digs (spellAbs (x.s.r 0))).map (fun d => 48 + d) := by simp [spellL, hneg]
    have y9' : (y.s.r 9).toNat = (y1.s.r 9).toNat - 1 := by rw [t9, fu.1, e9]
    have y12' : (y.s.r 12).toNat = (digs (spellAbs (x.s.r 0))).length + 1 := by
      rw [t12, fu.1, BitVec.toNat_sub]
      have : (BitVec.ofInt 64 en).toNat = en := by simp [BitVec.toNat_ofInt]; omega
      rw [this, e9]
      have := (y1.s.r 9).isLt
      omega
    refine ⟨y, g5.trans (gy.trans (gu1.trans (gn.trans gt))), pt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [y12', hsl]; simp
    · rw [y9', y12']; omega
    · intro j d hj
      rw [hsl] at hj
      rw [y9', thb, fu.2.1]
      simp only [wrb]
      rcases j with _ | j
      · simp at hj
        subst hj
        rw [if_pos (by omega)]; simp
      · simp [List.getElem?_map] at hj
        obtain ⟨d0, hd0, rfl⟩ := hj
        rw [if_neg (by omega)]
        have := ydig j d0 hd0
        have e : (y1.s.r 9).toNat - 1 + (j + 1) = (y1.s.r 9).toNat + j := by omega
        rw [e]; exact this
    · intro k hk
      rw [y9'] at hk
      rw [thb, fu.2.1]
      simp only [wrb]
      rw [if_neg (by omega)]
      exact yhb5 k (by omega)
    · rw [tm, fu.2.2.1, ymx]
    · rw [th, fu.2.2.2.1, yhx]
    · rw [tsp, fu.2.2.2.2.1, yspx]
    · rw [tlr, fu.2.2.2.2.2.1, ylrx]
    · rw [tstk, fu.2.2.2.2.2.2, ystkx]
  · have hb0 : (x.s.r 0).getLsbD 63 = false := by rw [hbit]; simp [hneg]
    have cnd : (y1.s.r 11).getLsbD 63 = false := by rw [y11']; exact hb0
    have cnd' : (y1.s.r 11)[63] = false := by simpa using cnd
    have pu1 : u1.s.pc = b + 16 := by simp [hu1, step3, cnd, cnd', py]
    have fu1 : u1.hb = y1.hb ∧ u1.s.r 9 = y1.s.r 9 ∧ u1.s.m = y1.s.m ∧ u1.h = y1.h ∧ u1.sp = y1.sp ∧
        u1.s.lr = y1.s.lr ∧ u1.s.stk = y1.s.stk := by
      simp [hu1, step3, cnd, cnd']
    obtain ⟨y, gt, pt, t12, t9, thb, tm, th, tsp, tlr, tstk⟩ := tail u1 pu1
    have L9 : (y1.s.r 9).toNat + (digs (spellAbs (x.s.r 0))).length = en := by omega
    have hsl : spellL (x.s.r 0) = (digs (spellAbs (x.s.r 0))).map (fun d => 48 + d) := by simp [spellL, hneg]
    have y9' : (y.s.r 9).toNat = (y1.s.r 9).toNat := by rw [t9, fu1.2.1]
    have y12' : (y.s.r 12).toNat = (digs (spellAbs (x.s.r 0))).length := by
      rw [t12, fu1.2.1, BitVec.toNat_sub]
      have : (BitVec.ofInt 64 en).toNat = en := by simp [BitVec.toNat_ofInt]; omega
      rw [this]
      have := (y1.s.r 9).isLt
      omega
    refine ⟨y, g5.trans (gy.trans (gu1.trans gt)), pt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [y12', hsl]; simp
    · rw [y9', y12']; omega
    · intro j d hj
      rw [hsl] at hj
      simp [List.getElem?_map] at hj
      obtain ⟨d0, hd0, rfl⟩ := hj
      rw [y9', thb, fu1.1]
      exact ydig j d0 hd0
    · intro k hk
      rw [y9'] at hk
      rw [thb, fu1.1]; exact yhb5 k hk
    · rw [tm, fu1.2.2.1, ymx]
    · rw [th, fu1.2.2.2.1, yhx]
    · rw [tsp, fu1.2.2.2.2.1, yspx]
    · rw [tlr, fu1.2.2.2.2.2.1, ylrx]
    · rw [tstk, fu1.2.2.2.2.2.2, ystkx]


theorem spell_ok (P : Array I3) (b en : Nat) (hP : ∀ k z, (spellCode en)[k]? = some z → P[b + k]? = some z)
    (hen : 21 ≤ en) (hen2 : en < 2 ^ 63) (x : HSt) (hpc : x.s.pc = b) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 20 ∧ (y.s.r 12).toNat = (spellL (x.s.r 0)).length ∧
      (y.s.r 9).toNat + (y.s.r 12).toNat = en ∧
      (∀ j d, (spellL (x.s.r 0))[j]? = some d → y.hb ((y.s.r 9).toNat + j) = BitVec.ofNat 8 d) ∧
      (∀ k, (k < (y.s.r 9).toNat ∨ en ≤ k) → y.hb k = x.hb k) ∧
      y.s.m = x.s.m ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  unfold spellCode at hP
  obtain ⟨hAD, hB⟩ := hP_split hP
  obtain ⟨hA, hD⟩ := hP_split hAD
  simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil] at hD hB
  have dls : digLoop.size = 7 := rfl
  obtain ⟨x1, h1⟩ : ∃ t, t = step3 (I3.base (I2.base (I.movi 9 en))) x := ⟨_, rfl⟩
  have p1 : x1.s.pc = b + 1 := by simp [h1, step3, step2, step, hpc]
  have g1 : Steps3 P x x1 := by rw [h1]; exact go1 _ _ hpc (by simpa using hA 0 _ (by simp))
  have e9 : x1.s.r 9 = BitVec.ofInt 64 en := by simp [h1, step3, step2, step, St.set]
  obtain ⟨y, gy, rest⟩ := spell_core P b en (by simpa using hA 1 _ (by simp)) (by simpa using hA 2 _ (by simp))
    (by simpa using hA 3 _ (by simp)) (by simpa using hA 4 _ (by simp))
    (fun k z hk => at_pc (hD k z hk) (by omega)) (fun k z hk => at_pc (hB k z hk) (by omega)) hen hen2 x1 p1 e9
  have r0 : x1.s.r 0 = x.s.r 0 := by simp [h1, step3, step2, step, St.set]
  have hbx : x1.hb = x.hb := by simp [h1, step3, step2, step]
  have mx : x1.s.m = x.s.m := by simp [h1, step3, step2, step]
  have hx : x1.h = x.h := by simp [h1, step3, step2, step]
  have spx : x1.sp = x.sp := by simp [h1, step3, step2, step]
  have lrx : x1.s.lr = x.s.lr := by simp [h1, step3, step2, step]
  have stx : x1.s.stk = x.s.stk := by simp [h1, step3, step2, step]
  obtain ⟨py, y12, y9, ydig, yfr, ym, yh, ysp, ylr, ystk⟩ := rest
  refine ⟨y, g1.trans gy, py, ?_, y9, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [y12, r0]
  · intro j d hj; rw [r0] at ydig; exact ydig j d hj
  · intro k hk; rw [yfr k hk, hbx]
  · rw [ym, mx]
  · rw [yh, hx]
  · rw [ysp, spx]
  · rw [ylr, lrx]
  · rw [ystk, stx]



/-- 数の項の綴り(`__` になりうる数): `__`(`NICHE`)なら何も書かず長さ 0 -/
def spellM (n : W) : List Nat := if n = NICHE then [] else spellL n

/-- `__` になりうる数の綴り: `add x9,x29,#end; movz x13,#0x8000,lsl #48; cmp x0,x13; b.eq z; (綴り); z: add x9,x29,#end; …` の 23 命令 -/
def spellMuCode (en : Nat) : Array I3 :=
  #[I3.base (I2.base (I.movi 9 en)), I3.base (I2.base (I.movz 13)), I3.base (I2.base (I.cmpR 0 13)), I3.base (I2.base (I.bc Cond.eq 17))] ++
  (#[I3.base (I2.base (I.mov 11 0)), I3.base (I2.base (I.cmpI 0 0)), I3.cnegLt 0 0, I3.base (I2.base (I.movi 12 10))] ++ digLoop ++
  #[I3.tbzI 11 63 4, I3.base (I2.base (I.movi 10 45)), I3.subI 9 9 1, I3.strC 0 10 9, I3.base (I2.base (I.b 2)),
    I3.base (I2.base (I.movi 9 en)), I3.base (I2.base (I.movi 12 en)), I3.subR 12 12 9])

theorem spellMuCode_size (en : Nat) : (spellMuCode en).size = 23 := by
  have : digLoop.size = 7 := rfl
  simp [spellMuCode, this]

set_option maxHeartbeats 1000000 in
theorem spellMu_ok (P : Array I3) (b en : Nat) (hP : ∀ k z, (spellMuCode en)[k]? = some z → P[b + k]? = some z)
    (hen : 21 ≤ en) (hen2 : en < 2 ^ 63) (x : HSt) (hpc : x.s.pc = b) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 23 ∧ (y.s.r 12).toNat = (spellM (x.s.r 0)).length ∧
      (y.s.r 9).toNat + (y.s.r 12).toNat = en ∧
      (∀ j d, (spellM (x.s.r 0))[j]? = some d → y.hb ((y.s.r 9).toNat + j) = BitVec.ofNat 8 d) ∧
      (∀ k, (k < (y.s.r 9).toNat ∨ en ≤ k) → y.hb k = x.hb k) ∧
      y.s.m = x.s.m ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  unfold spellMuCode at hP
  obtain ⟨hH, hR⟩ := hP_split hP
  obtain ⟨hAD, hB⟩ := hP_split hR
  obtain ⟨hA, hD⟩ := hP_split hAD
  simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil] at hH hD hB
  have dls : digLoop.size = 7 := rfl
  obtain ⟨x1, h1⟩ : ∃ t, t = step3 (I3.base (I2.base (I.movi 9 en))) x := ⟨_, rfl⟩
  obtain ⟨x2, h2⟩ : ∃ t, t = step3 (I3.base (I2.base (I.movz 13))) x1 := ⟨_, rfl⟩
  obtain ⟨x3, h3⟩ : ∃ t, t = step3 (I3.base (I2.base (I.cmpR 0 13))) x2 := ⟨_, rfl⟩
  obtain ⟨x4, h4⟩ : ∃ t, t = step3 (I3.base (I2.base (I.bc Cond.eq 17))) x3 := ⟨_, rfl⟩
  have p1 : x1.s.pc = b + 1 := by simp [h1, step3, step2, step, hpc]
  have p2 : x2.s.pc = b + 2 := by simp [h2, step3, step2, step, p1]
  have p3 : x3.s.pc = b + 3 := by simp [h3, step3, step2, step, St.flagsSub, p2]
  have g4 : Steps3 P x x4 := by
    have a1 : Steps3 P x x1 := by rw [h1]; exact go1 _ _ hpc (by simpa using hH 0 _ (by simp))
    have a2 : Steps3 P x1 x2 := by rw [h2]; exact go1 _ _ p1 (by simpa using hH 1 _ (by simp))
    have a3 : Steps3 P x2 x3 := by rw [h3]; exact go1 _ _ p2 (by simpa using hH 2 _ (by simp))
    have a4 : Steps3 P x3 x4 := by rw [h4]; exact go1 _ _ p3 (by simpa using hH 3 _ (by simp))
    exact a1.trans (a2.trans (a3.trans a4))
  have f3 : x3.s.r 0 = x.s.r 0 ∧ x3.s.r 9 = BitVec.ofInt 64 en ∧ x3.s.z = decide (x.s.r 0 = NICHE) ∧ x3.hb = x.hb ∧
      x3.s.m = x.s.m ∧ x3.h = x.h ∧ x3.sp = x.sp ∧ x3.s.lr = x.s.lr ∧ x3.s.stk = x.s.stk := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [h3, h2, h1, step3, step2, step, St.set, St.flagsSub]
  have f4 : x4.s.r = x3.s.r ∧ x4.hb = x3.hb ∧ x4.s.m = x3.s.m ∧ x4.h = x3.h ∧ x4.sp = x3.sp ∧ x4.s.lr = x3.s.lr ∧ x4.s.stk = x3.s.stk := by
    cases hz : x3.s.z <;> simp [h4, step3, step2, step, Cond.holds, hz]
  by_cases hn : x.s.r 0 = NICHE
  · have hz : x3.s.z = true := by rw [f3.2.2.1]; simp [hn]
    have p4 : x4.s.pc = b + 20 := by simp [h4, step3, step2, step, Cond.holds, hz, p3]
    obtain ⟨z1, hz1⟩ : ∃ t, t = step3 (I3.base (I2.base (I.movi 9 en))) x4 := ⟨_, rfl⟩
    obtain ⟨z2, hz2⟩ : ∃ t, t = step3 (I3.base (I2.base (I.movi 12 en))) z1 := ⟨_, rfl⟩
    obtain ⟨z3, hz3⟩ : ∃ t, t = step3 (I3.subR 12 12 9) z2 := ⟨_, rfl⟩
    have q1 : z1.s.pc = b + 21 := by simp [hz1, step3, step2, step, p4]
    have q2 : z2.s.pc = b + 22 := by simp [hz2, step3, step2, step, q1]
    have q3 : z3.s.pc = b + 23 := by simp [hz3, step3, q2]
    have gz : Steps3 P x4 z3 := by
      have a1 : Steps3 P x4 z1 := by rw [hz1]; exact go1 _ _ p4 (at_pc (hB 5 _ (by simp)) (by omega))
      have a2 : Steps3 P z1 z2 := by rw [hz2]; exact go1 _ _ q1 (at_pc (hB 6 _ (by simp)) (by omega))
      have a3 : Steps3 P z2 z3 := by rw [hz3]; exact go1 _ _ q2 (at_pc (hB 7 _ (by simp)) (by omega))
      exact a1.trans (a2.trans a3)
    have e9 : z3.s.r 9 = BitVec.ofInt 64 en := by simp [hz3, hz2, hz1, step3, step2, step, St.set]
    have e12 : z3.s.r 12 = 0 := by simp [hz3, hz2, hz1, step3, step2, step, St.set]
    have hen' : (BitVec.ofInt 64 en).toNat = en := by simp [BitVec.toNat_ofInt]; omega
    refine ⟨z3, g4.trans gz, q3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e12]; simp [spellM, hn]
    · rw [e9, e12, hen']; simp
    · intro j d hj; simp [spellM, hn] at hj
    · intro k hk
      simp [hz3, hz2, hz1, step3, step2, step, f4.2.1, f3.2.2.2.1]
    · simp [hz3, hz2, hz1, step3, step2, step, f4.2.2.1, f3.2.2.2.2.1]
    · simp [hz3, hz2, hz1, step3, step2, step, f4.2.2.2.1, f3.2.2.2.2.2.1]
    · simp [hz3, hz2, hz1, step3, step2, step, f4.2.2.2.2.1, f3.2.2.2.2.2.2.1]
    · simp [hz3, hz2, hz1, step3, step2, step, f4.2.2.2.2.2.1, f3.2.2.2.2.2.2.2.1]
    · simp [hz3, hz2, hz1, step3, step2, step, f4.2.2.2.2.2.2, f3.2.2.2.2.2.2.2.2]
  · have hz : x3.s.z = false := by rw [f3.2.2.1]; simp [hn]
    have p4 : x4.s.pc = b + 4 := by simp [h4, step3, step2, step, Cond.holds, hz, p3]
    have a0 : P[b + 4]? = some (I3.base (I2.base (I.mov 11 0))) := by simpa using hA 0 _ (by simp)
    have a1 : P[b + 5]? = some (I3.base (I2.base (I.cmpI 0 0))) := by simpa using hA 1 _ (by simp)
    have a2 : P[b + 6]? = some (I3.cnegLt 0 0) := by simpa using hA 2 _ (by simp)
    have a3 : P[b + 7]? = some (I3.base (I2.base (I.movi 12 10))) := by simpa using hA 3 _ (by simp)
    have r0 : x4.s.r 0 = x.s.r 0 := by rw [f4.1, f3.1]
    have r9 : x4.s.r 9 = BitVec.ofInt 64 en := by rw [f4.1, f3.2.1]
    obtain ⟨y, gy, py, y12, y9, ydig, yfr, ym, yh, ysp, ylr, ystk⟩ := spell_core P (b + 3) en (at_pc a0 (by omega)) (at_pc a1 (by omega))
      (at_pc a2 (by omega)) (at_pc a3 (by omega)) (fun k z hk => at_pc (hD k z hk) (by omega))
      (fun k z hk => at_pc (hB k z hk) (by omega)) hen hen2 x4 (by omega) r9
    have hM : spellM (x.s.r 0) = spellL (x.s.r 0) := by simp [spellM, hn]
    refine ⟨y, g4.trans gy, by omega, ?_, y9, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [y12, r0, hM]
    · intro j d hj; rw [hM] at hj; rw [r0] at ydig; exact ydig j d hj
    · intro k hk; rw [yfr k hk, f4.2.1, f3.2.2.2.1]
    · rw [ym, f4.2.2.1, f3.2.2.2.2.1]
    · rw [yh, f4.2.2.2.1, f3.2.2.2.2.2.1]
    · rw [ysp, f4.2.2.2.2.1, f3.2.2.2.2.2.2.1]
    · rw [ylr, f4.2.2.2.2.2.1, f3.2.2.2.2.2.2.2.1]
    · rw [ystk, f4.2.2.2.2.2.2, f3.2.2.2.2.2.2.2.2]

/-! ### `gen_build_str`: 文字列・文字の連結(数・呼びの項は別) -/

/-- 数の項の数: `x0` に置かれる値 `n` と、`__` になりうるか(`mu`) -/
structure IN where
  n : W
  mu : Bool

/-- 並べる項: 文字列(読み込みのコード `ld` が `x11` = 先頭・`x12` = 長さ を置く)・文字(`ld` が `x0` に文字を置く。値は `cc` のセルに預ける) -/
inductive BIt
  | str (ld : Array I3) (src len : W)
  | chr (ld : Array I3) (cc : Nat) (ch : W)
  | int (ld : Array I3) (c0 c1 en : Nat) (n : IN)
  | call (cl : Array I3) (r : Nat) (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))

def BIt.ld : BIt → Array I3
  | .str ld _ _ => ld
  | .chr ld _ _ => ld
  | .int ld _ _ _ _ => ld
  | .call cl _ _ _ => cl

/-- 項の読み込みコードの契約: どこに置かれても、`m`・`h`・`hb`・`sp`・`lr`・`stk` を変えずに、`x11`/`x12`(文字なら `x0`)へ値を置いて抜ける -/
def LdOk : BIt → Prop
  | .str ld s l => ∀ (P : Array I3) (b : Nat), (∀ k z, ld[k]? = some z → P[b + k]? = some z) → ∀ x : HSt, x.s.pc = b →
      ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + ld.size ∧ y.s.r 11 = s ∧ y.s.r 12 = l ∧ y.s.m = x.s.m ∧ y.h = x.h ∧ y.hb = x.hb ∧
        y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk
  | .chr ld _ c => ∀ (P : Array I3) (b : Nat), (∀ k z, ld[k]? = some z → P[b + k]? = some z) → ∀ x : HSt, x.s.pc = b →
      ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + ld.size ∧ y.s.r 0 = c ∧ y.s.m = x.s.m ∧ y.h = x.h ∧ y.hb = x.hb ∧
        y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk
  | .int ld _ _ _ n => ∀ (P : Array I3) (b : Nat), (∀ k z, ld[k]? = some z → P[b + k]? = some z) → ∀ x : HSt, x.s.pc = b →
      ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + ld.size ∧ y.s.r 0 = n.n ∧ y.s.m = x.s.m ∧ y.h = x.h ∧ y.hb = x.hb ∧
        y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk
  | .call _ _ _ _ => True

/-- 状態の仮定つきの読み込みの契約: 安定なセル(`S`)が元の値(`M0`)のままである状態でだけ値を置く(仮引数のセルを読む `ldr` など) -/
def LdOkQ (S : Nat → Prop) (M0 : Nat → W) : BIt → Prop
  | .str ld s l => ∀ (P : Array I3) (b : Nat), (∀ k z, ld[k]? = some z → P[b + k]? = some z) → ∀ x : HSt, x.s.pc = b → (∀ k, S k → x.s.m k = M0 k) →
      ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + ld.size ∧ y.s.r 11 = s ∧ y.s.r 12 = l ∧ y.s.m = x.s.m ∧ y.h = x.h ∧ y.hb = x.hb ∧
        y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk
  | .chr ld _ c => ∀ (P : Array I3) (b : Nat), (∀ k z, ld[k]? = some z → P[b + k]? = some z) → ∀ x : HSt, x.s.pc = b → (∀ k, S k → x.s.m k = M0 k) →
      ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + ld.size ∧ y.s.r 0 = c ∧ y.s.m = x.s.m ∧ y.h = x.h ∧ y.hb = x.hb ∧
        y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk
  | .int ld _ _ _ n => ∀ (P : Array I3) (b : Nat), (∀ k z, ld[k]? = some z → P[b + k]? = some z) → ∀ x : HSt, x.s.pc = b → (∀ k, S k → x.s.m k = M0 k) →
      ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + ld.size ∧ y.s.r 0 = n.n ∧ y.s.m = x.s.m ∧ y.h = x.h ∧ y.hb = x.hb ∧
        y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk
  | .call _ _ _ _ => True

/-- 状態に依らない `LdOk` は、どんな安定なセルの仮定のもとでも成り立つ -/
theorem LdOk_Q (S : Nat → Prop) (M0 : Nat → W) : ∀ it, LdOk it → LdOkQ S M0 it
  | .str .., h => fun P b hP x hpc _ => h P b hP x hpc
  | .chr .., h => fun P b hP x hpc _ => h P b hP x hpc
  | .int .., h => fun P b hP x hpc _ => h P b hP x hpc
  | .call .., _ => trivial

/-- 器を組み立てて返す呼び(`bl`)の契約: 置き場 `[x8, x8 + r × w)` に `ob` を書いて `x1 = r`(`r` は残りの個数 `cap` のセル以下)、他は変えない -/
def CallOkT (sh scur cap : Nat) (Fr : Nat → Prop) (Tmp : Nat → Prop) (S : Nat → Prop) (M0 : Nat → W) (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop) : BIt → Prop
  | .call cl r ob sr => ∀ (P : Array I3) (b : Nat), Env P b → (∀ k z, cl[k]? = some z → P[b + k]? = some z) → ∀ x : HSt, x.s.pc = b → Pr (x.s.m scur).toNat →
      (∀ k v, sr k = some v → x.hb k = v) → r ≤ (x.s.m cap).toNat → ob.length = r * 2 ^ sh → (∀ k, S k → x.s.m k = M0 k) →
      ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + cl.size ∧ (y.s.r 1).toNat = r ∧
        (∀ j, j < r * 2 ^ sh → ob[j]? = some (y.hb ((x.s.m scur).toNat + j))) ∧
        (∀ k, (∀ j, j < r * 2 ^ sh → k ≠ (x.s.m scur).toNat + j) → ¬ Fr k → y.hb k = x.hb k) ∧
        (∀ j, ¬ Tmp j → y.s.m j = x.s.m j) ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk
  | _ => True

/-- 呼びの在り処の条件を、命令列の範囲 `[lo, hi)` の呼びの位置すべてについて言う(呼びの位置 `b` ごとの `Env P b`) -/
def EnvOn (Env : Array I3 → Nat → Prop) (P : Array I3) (lo hi : Nat) : Prop :=
  ∀ b', lo ≤ b' → b' < hi → Env P b'

theorem EnvOn_mono (Env : Array I3 → Nat → Prop) (P : Array I3) (lo hi lo' hi' : Nat) (h : EnvOn Env P lo hi)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : EnvOn Env P lo' hi' :=
  fun b' a c => h b' (by omega) (by omega)

/-- 呼び先の本体(枠の先頭 `g`・前処理 `pre`・本体 `body`)の命令列の範囲での在り処の条件 -/
def EnvBody (Env : Array I3 → Nat → Prop) (P : Array I3) (pre body : Array I3) (g : Nat) : Prop :=
  EnvOn Env P (g + 1 + pre.size) (g + 1 + pre.size + body.size)

/-- 呼びの契約(呼び元の実引数の一時セル `Tmp` は変わりうる。ほかのセルは元のまま)。`Tmp` が空なら従来の契約 -/
def CallOk (sh scur cap : Nat) (Fr : Nat → Prop) (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop) : BIt → Prop :=
  CallOkT sh scur cap Fr (fun _ => False) (fun _ => False) (fun _ => 0) Env Pr

/-- 数の項の綴り(`spellL`)の長さは 1 以上 21 以下 -/
theorem spellL_len_pos (n : W) : 0 < (spellL n).length := by
  unfold spellL; have := digs_len_pos (spellAbs n); simp; omega

theorem spellL_len_le (n : W) : (spellL n).length ≤ 21 := by
  unfold spellL
  have h1 := digs_len_le (spellAbs n) 20 (by omega) (by
    have : spellAbs n < 2 ^ 64 := by unfold spellAbs; exact BitVec.isLt _
    have h2 : (2 : Nat) ^ 64 < 10 ^ 20 := by decide
    omega)
  split <;> simp <;> omega

/-- 数の項の綴り(`__` になりうる数は `__` のとき長さ 0) -/
def spl (n : IN) : List Nat := if n.mu then spellM n.n else spellL n.n

theorem spl_len_le (n : IN) : (spl n).length ≤ 21 := by
  unfold spl; split
  · unfold spellM; split
    · simp
    · exact spellL_len_le _
  · exact spellL_len_le _

def spSz (n : IN) : Nat := if n.mu then 23 else 20

def spellCodeF (n : IN) (en : Nat) : Array I3 := if n.mu then spellMuCode en else spellCode en

theorem spellCodeF_size (n : IN) (en : Nat) : (spellCodeF n en).size = spSz n := by
  unfold spellCodeF spSz; split
  · exact spellMuCode_size en
  · exact spellCode_size en

theorem spellF_ok (n : IN) (P : Array I3) (b en : Nat) (hP : ∀ k z, (spellCodeF n en)[k]? = some z → P[b + k]? = some z)
    (hen : 21 ≤ en) (hen2 : en < 2 ^ 63) (x : HSt) (hpc : x.s.pc = b) (hx0 : x.s.r 0 = n.n) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + spSz n ∧ (y.s.r 12).toNat = (spl n).length ∧
      (y.s.r 9).toNat + (y.s.r 12).toNat = en ∧
      (∀ j d, (spl n)[j]? = some d → y.hb ((y.s.r 9).toNat + j) = BitVec.ofNat 8 d) ∧
      (∀ k, (k < (y.s.r 9).toNat ∨ en ≤ k) → y.hb k = x.hb k) ∧
      y.s.m = x.s.m ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  unfold spellCodeF at hP
  unfold spSz spl
  by_cases hm : n.mu = true
  · rw [if_pos hm] at hP; simp only [hm, if_true]
    have := spellMu_ok P b en hP hen hen2 x hpc
    rw [hx0] at this; exact this
  · rw [if_neg hm] at hP; simp only [hm, if_false]
    have := spell_ok P b en hP hen hen2 x hpc
    rw [hx0] at this; exact this


/-- 数える段の 1 項: 文字列は長さを足す。文字は値をセルに預け、0(`__`)でなければ 1 を足す -/
def cntBlk (tot : Nat) : BIt → Array I3
  | .str ld _ _ => ld ++ #[bb (I.ldr 9 tot), I3.addR 9 9 12, bb (I.str 9 tot)]
  | .chr ld cc _ => ld ++ #[bb (I.str 0 cc), I3.cbzI 0 4, bb (I.ldr 9 tot), I3.addI 9 9 1, bb (I.str 9 tot)]
  | .int ld c0 c1 en n => ld ++ spellCodeF n en ++ #[bb (I.str 9 c0), bb (I.str 12 c1), bb (I.ldr 9 tot), I3.addR 9 9 12, bb (I.str 9 tot)]
  | .call _ _ _ _ => #[]

def cntCode (tot : Nat) : List BIt → Array I3
  | [] => #[]
  | it :: r => cntBlk tot it ++ cntCode tot r

/-- 書く段の 1 項: 文字列は `copy_bytes`(読み込みをもう一度)、文字は預けた値を `blockS` で書く -/
def wrBlk (sh scur : Nat) : BIt → Array I3
  | .call cl _ _ _ => cl ++ #[bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)]
  | .str ld _ _ => ld ++ copyBytesCode sh scur
  | .chr _ cc _ => (blockS sh scur cc).toArray
  | .int _ c0 c1 _ _ => #[bb (I.ldr 11 c0), bb (I.ldr 12 c1)] ++ (if sh = 2 then copyBytesNCode scur else if sh = 3 then copyBytesWCode scur else copyBytesCode sh scur)

def wrCode (sh scur : Nat) : List BIt → Array I3
  | [] => #[]
  | it :: r => wrBlk sh scur it ++ wrCode sh scur r

/-- 要る長さ(文字単位): 文字列は長さ、文字は 0 なら 0・さもなくば 1 -/
def cnt : List BIt → Nat
  | [] => 0
  | .str _ _ l :: r => l.toNat + cnt r
  | .chr _ _ c :: r => (if c = 0 then 0 else 1) + cnt r
  | .int _ _ _ _ n :: r => (spl n).length + cnt r
  | .call _ _ _ _ :: r => cnt r

/-- 書かれる長さ(文字単位): 数える段が数えない `inpl` の呼びの長さ `r` も入る -/
def tw : List BIt → Nat
  | [] => 0
  | .str _ _ l :: r => l.toNat + tw r
  | .chr _ _ c :: r => (if c = 0 then 0 else 1) + tw r
  | .int _ _ _ _ n :: r => (spl n).length + tw r
  | .call _ k _ _ :: r => k + tw r

theorem cnt_le_tw : ∀ items : List BIt, cnt items ≤ tw items
  | [] => Nat.le_refl _
  | .str _ _ l :: r => by simp only [cnt, tw]; have := cnt_le_tw r; omega
  | .chr _ _ c :: r => by simp only [cnt, tw]; have := cnt_le_tw r; omega
  | .int _ _ _ _ n :: r => by simp only [cnt, tw]; have := cnt_le_tw r; omega
  | .call _ k _ _ :: r => by simp only [cnt, tw]; have := cnt_le_tw r; omega

/-- 文字を預けるセルの更新 -/
def ccUpd : List BIt → (Nat → W) → (Nat → W)
  | [], m => m
  | .str _ _ _ :: r, m => ccUpd r m
  | .call _ _ _ _ :: r, m => ccUpd r m
  | .chr _ cc c :: r, m => ccUpd r (fun j => if j = cc then c else m j)
  | .int _ c0 c1 en n :: r, m => ccUpd r (fun j => if j = c1 then BitVec.ofNat 64 (spl n).length else
      if j = c0 then BitVec.ofNat 64 (en - (spl n).length) else m j)

/-- 数の項の綴りを書く(枠のバイト `[en - 長さ, en)` へ): 数える段のあとのバイト領域 -/
def hbUpd : List BIt → (Nat → BitVec 8) → (Nat → BitVec 8)
  | [], hb => hb
  | .str _ _ _ :: r, hb => hbUpd r hb
  | .call _ _ _ _ :: r, hb => hbUpd r hb
  | .chr _ _ _ :: r, hb => hbUpd r hb
  | .int _ _ _ en n :: r, hb => hbUpd r (fun k => if en - (spl n).length ≤ k ∧ k < en then
      BitVec.ofNat 8 ((spl n).getD (k - (en - (spl n).length)) 0) else hb k)

theorem s3_addR (d a c : Nat) (x : HSt) : step3 (I3.addR d a c) x =
    { x with s := { (x.s.set d (x.s.r a + x.s.r c)) with pc := x.s.pc + 1 } } := rfl

theorem s3_subR (d a c : Nat) (x : HSt) : step3 (I3.subR d a c) x =
    { x with s := { (x.s.set d (x.s.r a - x.s.r c)) with pc := x.s.pc + 1 } } := rfl

theorem s3_addI (d a n : Nat) (x : HSt) : step3 (I3.addI d a n) x =
    { x with s := { (x.s.set d (x.s.r a + BitVec.ofNat 64 n)) with pc := x.s.pc + 1 } } := rfl

theorem s3_str' (a k : Nat) (x : HSt) : step3 (bb (I.str a k)) x =
    { x with s := { x.s with m := fun i => if i = k then x.s.r a else x.s.m i, pc := x.s.pc + 1 } } := by
  simp [bb, step3, step2, step]

theorem ccUpd_ne (tot : Nat) : ∀ (items : List BIt) (m m' : Nat → W), (∀ j, j ≠ tot → m j = m' j) →
    ∀ j, j ≠ tot → ccUpd items m j = ccUpd items m' j := by
  intro items
  induction items with
  | nil => intro m m' h j hj; exact h j hj
  | cons it rest ih =>
      intro m m' h j hj
      cases it with
      | str ld s l => exact ih m m' h j hj
      | call cl r ob sr => exact ih m m' h j hj
      | chr ld cc c =>
          exact ih _ _ (fun j' hj' => by simp [h j' hj']) j hj
      | int ld c0 c1 en n =>
          exact ih _ _ (fun j' hj' => by simp [h j' hj']) j hj

theorem cntCode_size (tot : Nat) (it : BIt) (rest : List BIt) :
    (cntCode tot (it :: rest)).size = (cntBlk tot it).size + (cntCode tot rest).size := by
  simp [cntCode]

/-- 仮引数のセルを読む読み込み(`ldr x11,[a]; ldr x12,[l]`): 安定なセル `a`・`l` の値が `M0` のとき、先頭 `M0 a`・長さ `M0 l` の文字列 -/
theorem ldStrMem_ok (S : Nat → Prop) (M0 : Nat → W) (a l : Nat) (ha : S a) (hl : S l) (hal : a ≠ l) :
    LdOkQ S M0 (BIt.str #[bb (I.ldr 11 a), bb (I.ldr 12 l)] (M0 a) (M0 l)) := by
  intro P b hP x hpc hx
  have hA : P[b]? = some (bb (I.ldr 11 a)) := hP 0 _ (by simp)
  have hB : P[b + 1]? = some (bb (I.ldr 12 l)) := hP 1 _ (by simp)
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.ldr 11 a)) x := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (bb (I.ldr 12 l)) u1 := ⟨_, rfl⟩
  have pu1 : u1.s.pc = b + 1 := by simp [hu1, bb, step3, step2, step, hpc]
  have pu2 : u2.s.pc = b + 2 := by simp [hu2, bb, step3, step2, step, pu1]
  refine ⟨u2, ?_, by simp [pu2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have a1 : Steps3 P x u1 := by rw [hu1]; exact go1 _ _ hpc hA
    have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ pu1 hB
    exact a1.trans a2
  · simp [hu2, hu1, bb, step3, step2, step, St.set, hx a ha]
  · simp [hu2, hu1, bb, step3, step2, step, St.set, hx l hl]
  all_goals simp [hu2, hu1, bb, step3, step2, step, St.set]

/-- 仮引数のセルの文字: `ldr x0,[a]` -/
theorem ldChrMem_ok (S : Nat → Prop) (M0 : Nat → W) (a cc : Nat) (ha : S a) :
    LdOkQ S M0 (BIt.chr #[bb (I.ldr 0 a)] cc (M0 a)) := by
  intro P b hP x hpc hx
  have hA : P[b]? = some (bb (I.ldr 0 a)) := hP 0 _ (by simp)
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.ldr 0 a)) x := ⟨_, rfl⟩
  have pu1 : u1.s.pc = b + 1 := by simp [hu1, bb, step3, step2, step, hpc]
  refine ⟨u1, ?_, by simp [pu1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu1]; exact go1 _ _ hpc hA
  · simp [hu1, bb, step3, step2, step, St.set, hx a ha]
  all_goals simp [hu1, bb, step3, step2, step, St.set]

/-- 仮引数のセルの数: `ldr x0,[a]` -/
theorem ldIntMem_ok (S : Nat → Prop) (M0 : Nat → W) (a c0 c1 en : Nat) (mu : Bool) (ha : S a) :
    LdOkQ S M0 (BIt.int #[bb (I.ldr 0 a)] c0 c1 en ⟨M0 a, mu⟩) := by
  intro P b hP x hpc hx
  have hA : P[b]? = some (bb (I.ldr 0 a)) := hP 0 _ (by simp)
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.ldr 0 a)) x := ⟨_, rfl⟩
  have pu1 : u1.s.pc = b + 1 := by simp [hu1, bb, step3, step2, step, hpc]
  refine ⟨u1, ?_, by simp [pu1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu1]; exact go1 _ _ hpc hA
  · simp [hu1, bb, step3, step2, step, St.set, hx a ha]
  all_goals simp [hu1, bb, step3, step2, step, St.set]

theorem cnt_okQ (S : Nat → Prop) (M0 : Nat → W) (tot : Nat) (P : Array I3) :
    ∀ (items : List BIt) (b : Nat), (∀ k z, (cntCode tot items)[k]? = some z → P[b + k]? = some z) →
    (∀ it ∈ items, LdOkQ S M0 it) →
    (∀ k, S k → k ≠ tot ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → k ≠ cc) ∧ (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k ≠ c0 ∧ k ≠ c1)) →
    (∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot) →
    (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot ∧ 21 ≤ en ∧ en < 2 ^ 63) →
    ∀ x : HSt, x.s.pc = b → (∀ k, S k → x.s.m k = M0 k) → (x.s.m tot).toNat + cnt items < 2 ^ 64 →
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (cntCode tot items).size ∧ (y.s.m tot).toNat = (x.s.m tot).toNat + cnt items ∧
      (∀ j, j ≠ tot → y.s.m j = ccUpd items x.s.m j) ∧ y.h = x.h ∧ y.hb = hbUpd items x.hb ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧
      y.s.stk = x.s.stk := by
  intro items
  induction items with
  | nil =>
      intro b hP hL hS hw hi x hpc hx hT
      exact ⟨x, Steps3.refl _, by simp [cntCode, hpc], by simp [cnt], fun j _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons it rest ih =>
      intro b hP hL hS hw hi x hpc hx hT
      obtain ⟨hb1, hb2⟩ := hP_split hP
      have hSr : ∀ k, S k → k ≠ tot ∧ (∀ ld cc c, BIt.chr ld cc c ∈ rest → k ≠ cc) ∧ (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ rest → k ≠ c0 ∧ k ≠ c1) := fun k hk =>
        ⟨(hS k hk).1, fun ld cc c h => (hS k hk).2.1 ld cc c (List.mem_cons_of_mem _ h), fun ld c0 c1 en n h => (hS k hk).2.2 ld c0 c1 en n (List.mem_cons_of_mem _ h)⟩
      have hLr : ∀ it' ∈ rest, LdOkQ S M0 it' := fun it' h => hL it' (List.mem_cons_of_mem _ h)
      have hwr : ∀ ld cc c, BIt.chr ld cc c ∈ rest → cc ≠ tot := fun ld cc c h => hw ld cc c (List.mem_cons_of_mem _ h)
      have hir : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ rest → c0 ≠ tot ∧ c1 ≠ tot ∧ 21 ≤ en ∧ en < 2 ^ 63 := fun ld c0 c1 en n h => hi ld c0 c1 en n (List.mem_cons_of_mem _ h)
      have hLit : LdOkQ S M0 it := hL it (List.mem_cons_self ..)
      cases it with
      | str ld s l =>
          simp only [cntBlk] at hb1 hb2 hLit
          obtain ⟨hl1, hl2⟩ := hP_split hb1
          obtain ⟨y1, g1, p1, r11, r12, m1, h1, hb1', sp1, l1, k1⟩ := hLit P b hl1 x hpc hx
          simp only [cnt] at hT
          obtain ⟨t1, ht1⟩ : ∃ t1, t1 = step3 (bb (I.ldr 9 tot)) y1 := ⟨_, rfl⟩
          obtain ⟨t2, ht2⟩ : ∃ t2, t2 = step3 (I3.addR 9 9 12) t1 := ⟨_, rfl⟩
          obtain ⟨t3, ht3⟩ : ∃ t3, t3 = step3 (bb (I.str 9 tot)) t2 := ⟨_, rfl⟩
          have e1 : t1 = { y1 with s := { (y1.s.set 9 (y1.s.m tot)) with pc := y1.s.pc + 1 } } := by rw [ht1]; exact s3_ldr 9 tot y1
          have e2 : t2 = { t1 with s := { (t1.s.set 9 (t1.s.r 9 + t1.s.r 12)) with pc := t1.s.pc + 1 } } := by rw [ht2, s3_addR]
          have e3 : t3 = { t2 with s := { t2.s with m := fun i => if i = tot then t2.s.r 9 else t2.s.m i, pc := t2.s.pc + 1 } } := by
            rw [ht3, s3_str']
          have pt1 : t1.s.pc = b + ld.size + 1 := by rw [e1]; simp [p1]
          have pt2 : t2.s.pc = b + ld.size + 2 := by rw [e2]; simp [pt1]
          have pt3 : t3.s.pc = b + ld.size + 3 := by rw [e3]; simp [pt2]
          have g2 : Steps3 P y1 t3 := by
            refine Steps3.go' _ (b + ld.size) p1 (by simpa using hl2 0 _ rfl) ?_
            rw [← ht1]
            refine Steps3.go' _ (b + ld.size + 1) pt1 (by simpa using hl2 1 _ rfl) ?_
            rw [← ht2]
            refine Steps3.go' _ (b + ld.size + 2) pt2 (by simpa using hl2 2 _ rfl) ?_
            rw [← ht3]; exact Steps3.refl _
          have t1m : t1.s.m = x.s.m := by rw [e1]; simpa [St.set] using m1
          have t1r9 : t1.s.r 9 = x.s.m tot := by rw [e1]; simp [St.set, m1]
          have t1r12 : t1.s.r 12 = l := by rw [e1]; simpa [St.set] using r12
          have t2m : t2.s.m = x.s.m := by rw [e2]; simpa [St.set] using t1m
          have t2r9 : t2.s.r 9 = x.s.m tot + l := by rw [e2]; simp [St.set, t1r9, t1r12]
          have t3m : t3.s.m = fun i => if i = tot then x.s.m tot + l else x.s.m i := by
            rw [e3]; funext i; simp [t2r9, t2m]
          have hsum : (x.s.m tot + l).toNat = (x.s.m tot).toNat + l.toNat := by
            rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
          have fh : t3.h = x.h := by rw [e3, e2, e1]; simpa using h1
          have fb : t3.hb = x.hb := by rw [e3, e2, e1]; simpa using hb1'
          have fs : t3.sp = x.sp := by rw [e3, e2, e1]; simpa using sp1
          have fl : t3.s.lr = x.s.lr := by rw [e3, e2, e1]; simpa using l1
          have fk : t3.s.stk = x.s.stk := by rw [e3, e2, e1]; simpa using k1
          obtain ⟨y, gy, ypc, ytot, ym, yh, yb, ysp, ylr, ystk⟩ := ih (b + (ld ++ #[bb (I.ldr 9 tot), I3.addR 9 9 12, bb (I.str 9 tot)]).size)
            (fun k z hz => by have := hb2 k z hz; exact this) hLr hSr hwr hir t3
            (by rw [pt3]; simp; omega) (fun k hk => by simp only [t3m]; simp [(hS k hk).1, hx k hk]) (by rw [t3m]; simp only [if_true, hsum]; omega)
          refine ⟨y, g1.trans (g2.trans gy), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [ypc, cntCode_size]; simp [cntBlk]; omega
          · have ht : (t3.s.m tot).toNat = (x.s.m tot).toNat + l.toNat := by rw [t3m]; simp only [if_true]; exact hsum
            rw [ytot, ht]; simp [cnt]; omega
          · intro j hj
            rw [ym j hj]
            simp only [ccUpd]
            exact ccUpd_ne tot rest _ _ (fun j' hj' => by rw [t3m]; simp [hj']) j hj
          · rw [yh, fh]
          · rw [yb, fb]; rfl
          · rw [ysp, fs]
          · rw [ylr, fl]
          · rw [ystk, fk]
      | chr ld cc c =>
          simp only [cntBlk] at hb1 hb2 hLit
          obtain ⟨hl1, hl2⟩ := hP_split hb1
          obtain ⟨y1, g1, p1, r0, m1, h1, hb1', sp1, l1, k1⟩ := hLit P b hl1 x hpc hx
          have hcc : cc ≠ tot := hw ld cc c (List.mem_cons_self ..)
          simp only [cnt] at hT
          obtain ⟨t1, ht1⟩ : ∃ t1, t1 = step3 (bb (I.str 0 cc)) y1 := ⟨_, rfl⟩
          have e1 : t1 = { y1 with s := { y1.s with m := fun i => if i = cc then y1.s.r 0 else y1.s.m i, pc := y1.s.pc + 1 } } := by
            rw [ht1, s3_str']
          have pt1 : t1.s.pc = b + ld.size + 1 := by rw [e1]; simp [p1]
          have t1r0 : t1.s.r 0 = c := by rw [e1]; simpa using r0
          have t1m : t1.s.m = fun i => if i = cc then c else x.s.m i := by rw [e1]; funext i; simp [r0, m1]
          have t1tot : t1.s.m tot = x.s.m tot := by rw [t1m]; simp [hcc.symm]
          have fh1 : t1.h = x.h := by rw [e1]; simpa using h1
          have fb1 : t1.hb = x.hb := by rw [e1]; simpa using hb1'
          have fs1 : t1.sp = x.sp := by rw [e1]; simpa using sp1
          have fl1 : t1.s.lr = x.s.lr := by rw [e1]; simpa using l1
          have fk1 : t1.s.stk = x.s.stk := by rw [e1]; simpa using k1
          obtain ⟨t2, ht2⟩ : ∃ t2, t2 = step3 (I3.cbzI 0 4) t1 := ⟨_, rfl⟩
          by_cases hc0 : c = 0
          · have e2 : t2 = { t1 with s := { t1.s with pc := t1.s.pc + 4 } } := by rw [ht2]; simp [step3, t1r0, hc0]
            have g2 : Steps3 P y1 t2 := by
              refine Steps3.go' _ (b + ld.size) p1 (by simpa using hl2 0 _ rfl) ?_
              rw [← ht1]
              refine Steps3.go' _ (b + ld.size + 1) pt1 (by simpa using hl2 1 _ rfl) ?_
              rw [← ht2]; exact Steps3.refl _
            have pt2 : t2.s.pc = b + ld.size + 5 := by rw [e2]; simp [pt1]
            have t2m : t2.s.m = fun i => if i = cc then c else x.s.m i := by rw [e2]; simpa using t1m
            obtain ⟨y, gy, ypc, ytot, ym, yh, yb, ysp, ylr, ystk⟩ := ih (b + (ld ++ #[bb (I.str 0 cc), I3.cbzI 0 4, bb (I.ldr 9 tot), I3.addI 9 9 1, bb (I.str 9 tot)]).size)
              (fun k z hz => by have := hb2 k z hz; exact this) hLr hSr hwr hir t2
              (by rw [pt2]; simp; omega) (fun k hk => by simp only [t2m]; simp [(hS k hk).2.1 ld cc c (List.mem_cons_self ..), hx k hk]) (by rw [t2m]; simp [hcc.symm, hc0] at hT ⊢; omega)
            refine ⟨y, g1.trans (g2.trans gy), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ypc, cntCode_size]; simp [cntBlk]; omega
            · rw [ytot, t2m]; simp [hcc.symm, hc0, cnt]
            · intro j hj
              rw [ym j hj]
              simp only [ccUpd]
              rw [t2m]
            · rw [yh, e2]; simpa using fh1
            · rw [yb, e2]; simp only [hbUpd]; simpa using congrArg (hbUpd rest) fb1
            · rw [ysp, e2]; simpa using fs1
            · rw [ylr, e2]; simpa using fl1
            · rw [ystk, e2]; simpa using fk1
          · have e2 : t2 = { t1 with s := { t1.s with pc := t1.s.pc + 1 } } := by
              rw [ht2]; simp [step3, t1r0]; exact hc0
            obtain ⟨t3, ht3⟩ : ∃ t3, t3 = step3 (bb (I.ldr 9 tot)) t2 := ⟨_, rfl⟩
            obtain ⟨t4, ht4⟩ : ∃ t4, t4 = step3 (I3.addI 9 9 1) t3 := ⟨_, rfl⟩
            obtain ⟨t5, ht5⟩ : ∃ t5, t5 = step3 (bb (I.str 9 tot)) t4 := ⟨_, rfl⟩
            have pt2 : t2.s.pc = b + ld.size + 2 := by rw [e2]; simp [pt1]
            have e3 : t3 = { t2 with s := { (t2.s.set 9 (t2.s.m tot)) with pc := t2.s.pc + 1 } } := by rw [ht3]; exact s3_ldr 9 tot t2
            have e4 : t4 = { t3 with s := { (t3.s.set 9 (t3.s.r 9 + BitVec.ofNat 64 1)) with pc := t3.s.pc + 1 } } := by rw [ht4, s3_addI]
            have e5 : t5 = { t4 with s := { t4.s with m := fun i => if i = tot then t4.s.r 9 else t4.s.m i, pc := t4.s.pc + 1 } } := by
              rw [ht5, s3_str']
            have pt3 : t3.s.pc = b + ld.size + 3 := by rw [e3]; simp [pt2]
            have pt4 : t4.s.pc = b + ld.size + 4 := by rw [e4]; simp [pt3]
            have pt5 : t5.s.pc = b + ld.size + 5 := by rw [e5]; simp [pt4]
            have g2 : Steps3 P y1 t5 := by
              refine Steps3.go' _ (b + ld.size) p1 (by simpa using hl2 0 _ rfl) ?_
              rw [← ht1]
              refine Steps3.go' _ (b + ld.size + 1) pt1 (by simpa using hl2 1 _ rfl) ?_
              rw [← ht2]
              refine Steps3.go' _ (b + ld.size + 2) pt2 (by simpa using hl2 2 _ rfl) ?_
              rw [← ht3]
              refine Steps3.go' _ (b + ld.size + 3) pt3 (by simpa using hl2 3 _ rfl) ?_
              rw [← ht4]
              refine Steps3.go' _ (b + ld.size + 4) pt4 (by simpa using hl2 4 _ rfl) ?_
              rw [← ht5]; exact Steps3.refl _
            have t2m : t2.s.m = t1.s.m := by rw [e2]
            have t3m : t3.s.m = t1.s.m := by rw [e3]; simpa [St.set] using t2m
            have t3r9 : t3.s.r 9 = x.s.m tot := by rw [e3]; simp [St.set, t2m, t1tot]
            have t4r9 : t4.s.r 9 = x.s.m tot + BitVec.ofNat 64 1 := by rw [e4]; simp [St.set, t3r9]
            have t4m : t4.s.m = t1.s.m := by rw [e4]; simpa [St.set] using t3m
            have t5m : t5.s.m = fun i => if i = tot then x.s.m tot + BitVec.ofNat 64 1 else t1.s.m i := by
              rw [e5]; funext i; simp [t4r9, t4m]
            have hc0' : (if c = 0 then 0 else 1) = 1 := if_neg hc0
            rw [hc0'] at hT
            have hsum : (x.s.m tot + BitVec.ofNat 64 1).toNat = (x.s.m tot).toNat + 1 := by
              rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega
            have fh : t5.h = x.h := by rw [e5, e4, e3, e2]; simpa using fh1
            have fb : t5.hb = x.hb := by rw [e5, e4, e3, e2]; simpa using fb1
            have fs : t5.sp = x.sp := by rw [e5, e4, e3, e2]; simpa using fs1
            have fl : t5.s.lr = x.s.lr := by rw [e5, e4, e3, e2]; simpa using fl1
            have fk : t5.s.stk = x.s.stk := by rw [e5, e4, e3, e2]; simpa using fk1
            have ht : (t5.s.m tot).toNat = (x.s.m tot).toNat + 1 := by rw [t5m]; simp only [if_true]; exact hsum
            obtain ⟨y, gy, ypc, ytot, ym, yh, yb, ysp, ylr, ystk⟩ := ih (b + (ld ++ #[bb (I.str 0 cc), I3.cbzI 0 4, bb (I.ldr 9 tot), I3.addI 9 9 1, bb (I.str 9 tot)]).size)
              (fun k z hz => by have := hb2 k z hz; exact this) hLr hSr hwr hir t5
              (by rw [pt5]; simp; omega) (fun k hk => by simp only [t5m, t1m]; simp [(hS k hk).1, (hS k hk).2.1 ld cc c (List.mem_cons_self ..), hx k hk]) (by omega)
            refine ⟨y, g1.trans (g2.trans gy), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ypc, cntCode_size]; simp [cntBlk]; omega
            · rw [ytot, ht]; simp only [cnt]; rw [hc0']; omega
            · intro j hj
              rw [ym j hj]
              simp only [ccUpd]
              exact ccUpd_ne tot rest _ _ (fun j' hj' => by rw [t5m, t1m]; simp [hj']) j hj
            · rw [yh, fh]
            · rw [yb, fb]; rfl
            · rw [ysp, fs]
            · rw [ylr, fl]
            · rw [ystk, fk]
      | int ld c0 c1 en n =>
          simp only [cntBlk] at hb1 hb2 hLit
          obtain ⟨hl12, hl3⟩ := hP_split hb1
          obtain ⟨hl1, hs2⟩ := hP_split hl12
          obtain ⟨y1, g1, p1, r0, m1, h1, hb1', sp1, l1, k1⟩ := hLit P b hl1 x hpc hx
          obtain ⟨hc0t, hc1t, hen1, hen2⟩ := hi ld c0 c1 en n (List.mem_cons_self ..)
          simp only [cnt] at hT
          have hL21 := spl_len_le n
          have hsz : (ld ++ spellCodeF n en).size = ld.size + spSz n := by simp [spellCodeF_size]
          obtain ⟨y2, g2, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := spellF_ok n P (b + ld.size) en hs2 hen1 hen2 y1 p1 r0
          have hr9 : y2.s.r 9 = BitVec.ofNat 64 (en - (spl n).length) :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          have hr12 : y2.s.r 12 = BitVec.ofNat 64 (spl n).length :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          obtain ⟨t1, ht1⟩ : ∃ t, t = step3 (bb (I.str 9 c0)) y2 := ⟨_, rfl⟩
          obtain ⟨t2, ht2⟩ : ∃ t, t = step3 (bb (I.str 12 c1)) t1 := ⟨_, rfl⟩
          obtain ⟨t3, ht3⟩ : ∃ t, t = step3 (bb (I.ldr 9 tot)) t2 := ⟨_, rfl⟩
          obtain ⟨t4, ht4⟩ : ∃ t, t = step3 (I3.addR 9 9 12) t3 := ⟨_, rfl⟩
          obtain ⟨t5, ht5⟩ : ∃ t, t = step3 (bb (I.str 9 tot)) t4 := ⟨_, rfl⟩
          have pt1 : t1.s.pc = b + ld.size + spSz n + 1 := by simp [ht1, bb, step3, step2, step, q1]
          have pt2 : t2.s.pc = b + ld.size + spSz n + 2 := by simp [ht2, bb, step3, step2, step, pt1]
          have pt3 : t3.s.pc = b + ld.size + spSz n + 3 := by simp [ht3, bb, step3, step2, step, pt2]
          have pt4 : t4.s.pc = b + ld.size + spSz n + 4 := by simp [ht4, step3, pt3]
          have pt5 : t5.s.pc = b + ld.size + spSz n + 5 := by simp [ht5, bb, step3, step2, step, pt4]
          have g3 : Steps3 P y2 t5 := by
            have a1 : Steps3 P y2 t1 := by rw [ht1]; exact go1 _ _ (by rw [q1]) (at_pc (hl3 0 _ (by simp)) (by omega))
            have a2 : Steps3 P t1 t2 := by rw [ht2]; exact go1 _ _ pt1 (at_pc (hl3 1 _ (by simp)) (by omega))
            have a3 : Steps3 P t2 t3 := by rw [ht3]; exact go1 _ _ pt2 (at_pc (hl3 2 _ (by simp)) (by omega))
            have a4 : Steps3 P t3 t4 := by rw [ht4]; exact go1 _ _ pt3 (at_pc (hl3 3 _ (by simp)) (by omega))
            have a5 : Steps3 P t4 t5 := by rw [ht5]; exact go1 _ _ pt4 (at_pc (hl3 4 _ (by simp)) (by omega))
            exact a1.trans (a2.trans (a3.trans (a4.trans a5)))
          have hmx : y2.s.m = x.s.m := by rw [q6, m1]
          have t5m : t5.s.m = fun i => if i = tot then x.s.m tot + BitVec.ofNat 64 (spl n).length else
              if i = c1 then BitVec.ofNat 64 (spl n).length else if i = c0 then BitVec.ofNat 64 (en - (spl n).length) else x.s.m i := by
            funext i
            simp [ht5, ht4, ht3, ht2, ht1, bb, step3, step2, step, St.set, hr9, hr12, hmx, Ne.symm hc0t, Ne.symm hc1t]
          have hsum : (x.s.m tot + BitVec.ofNat 64 (spl n).length).toNat = (x.s.m tot).toNat + (spl n).length := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (spl n).length < 2 ^ 64)]
            exact Nat.mod_eq_of_lt (by omega)
          have t5hb : t5.hb = fun k => if en - (spl n).length ≤ k ∧ k < en then
              BitVec.ofNat 8 ((spl n).getD (k - (en - (spl n).length)) 0) else x.hb k := by
            have e : t5.hb = y2.hb := by simp [ht5, ht4, ht3, ht2, ht1, bb, step3, step2, step, St.set]
            rw [e]; funext k
            by_cases hk : en - (spl n).length ≤ k ∧ k < en
            · rw [if_pos hk]
              have hj : k - (en - (spl n).length) < (spl n).length := by omega
              have hd : (spl n)[k - (en - (spl n).length)]? = some ((spl n).getD (k - (en - (spl n).length)) 0) := by
                rw [List.getD_eq_getElem?_getD]
                simp [List.getElem?_eq_getElem hj]
              have := q4 _ _ hd
              have e9 : (y2.s.r 9).toNat = en - (spl n).length := by omega
              rw [e9] at this
              have e2 : en - (spl n).length + (k - (en - (spl n).length)) = k := by omega
              rw [e2] at this; exact this
            · rw [if_neg hk, q5 k (by omega), hb1']
          have fh : t5.h = x.h := by simp [ht5, ht4, ht3, ht2, ht1, bb, step3, step2, step]; rw [q7, h1]
          have fs : t5.sp = x.sp := by simp [ht5, ht4, ht3, ht2, ht1, bb, step3, step2, step]; rw [q8, sp1]
          have fl : t5.s.lr = x.s.lr := by simp [ht5, ht4, ht3, ht2, ht1, bb, step3, step2, step]; rw [q9, l1]
          have fk : t5.s.stk = x.s.stk := by simp [ht5, ht4, ht3, ht2, ht1, bb, step3, step2, step]; rw [q10, k1]
          have htot : (t5.s.m tot).toNat = (x.s.m tot).toNat + (spl n).length := by rw [t5m]; simp only [if_true]; exact hsum
          obtain ⟨y, gy, ypc, ytot, ym, yh, yb, ysp, ylr, ystk⟩ := ih (b + (ld ++ spellCodeF n en ++ #[bb (I.str 9 c0), bb (I.str 12 c1), bb (I.ldr 9 tot), I3.addR 9 9 12, bb (I.str 9 tot)]).size)
            (fun k z hz => by have := hb2 k z hz; exact this) hLr hSr hwr hir t5
            (by rw [pt5]; simp [spellCodeF_size]; omega) (fun k hk => by simp only [t5m]; simp [(hS k hk).1, ((hS k hk).2.2 ld c0 c1 en n (List.mem_cons_self ..)).1, ((hS k hk).2.2 ld c0 c1 en n (List.mem_cons_self ..)).2, hx k hk]) (by rw [htot]; omega)
          refine ⟨y, g1.trans (g2.trans (g3.trans gy)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [ypc, cntCode_size]; simp [cntBlk, spellCodeF_size]; omega
          · rw [ytot, htot]; simp only [cnt]; omega
          · intro j hj
            rw [ym j hj]
            simp only [ccUpd]
            exact ccUpd_ne tot rest _ _ (fun j' hj' => by rw [t5m]; simp [hj']) j hj
          · rw [yh, fh]
          · rw [yb, t5hb]; rfl
          · rw [ysp, fs]
          · rw [ylr, fl]
          · rw [ystk, fk]
      | call cl r ob sr =>
          simp only [cntBlk, Array.size_empty, Nat.add_zero] at hb1 hb2
          simp only [cnt] at hT
          obtain ⟨y, gy, ypc, ytot, ym, yh, yb, ysp, ylr, ystk⟩ := ih b hb2 hLr hSr hwr hir x hpc hx hT
          refine ⟨y, gy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [ypc]; simp [cntCode, cntBlk]
          · rw [ytot]; simp [cnt]
          · intro j hj; rw [ym j hj]; simp only [ccUpd]
          · exact yh
          · rw [yb]; simp only [hbUpd]
          · exact ysp
          · exact ylr
          · exact ystk

/-- 1 項が書く(元の `hb` を見て決まる)バイト列 -/
def unitBytes (sh : Nat) (hb : Nat → BitVec 8) : BIt → List (BitVec 8)
  | .str _ s l => (List.range (l.toNat * 2 ^ sh)).map (fun j => hb (s.toNat + j))
  | .chr _ _ c => if c = 0 then [] else (List.range (2 ^ sh)).map (fun k => BitVec.ofNat 8 (c.toNat / 256 ^ k))
  | .call _ _ ob _ => ob
  | .int _ _ _ _ n => (List.range ((spl n).length * 2 ^ sh)).map (fun j =>
      if j % 2 ^ sh = 0 then BitVec.ofNat 8 ((spl n).getD (j / 2 ^ sh) 0) else 0)

def outB (sh : Nat) (hb : Nat → BitVec 8) : List BIt → List (BitVec 8)
  | [] => []
  | it :: r => unitBytes sh hb it ++ outB sh hb r

theorem unitBytes_len (sh : Nat) (hb : Nat → BitVec 8) (it : BIt)
    (hob : ∀ cl r ob sr, it = BIt.call cl r ob sr → ob.length = r * 2 ^ sh) :
    (unitBytes sh hb it).length = (tw [it]) * 2 ^ sh := by
  cases it with
  | str ld s l => simp [unitBytes, tw]
  | chr ld cc c =>
      by_cases h : c = 0
      · simp [unitBytes, tw, h]
      · simp only [unitBytes, tw, if_neg h]; simp
  | int ld c0 c1 en n => simp [unitBytes, tw]
  | call cl r ob sr => simp [unitBytes, tw, hob cl r ob sr rfl]

theorem outB_len (sh : Nat) (hb : Nat → BitVec 8) : ∀ items,
    (∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ob.length = r * 2 ^ sh) → (outB sh hb items).length = tw items * 2 ^ sh := by
  intro items
  induction items with
  | nil => intro _; simp [outB, tw]
  | cons it rest ih =>
      intro hob
      have h1 := unitBytes_len sh hb it (fun cl r ob sr h => hob cl r ob sr (h ▸ List.mem_cons_self ..))
      simp only [outB, List.length_append, ih (fun cl r ob sr h => hob cl r ob sr (List.mem_cons_of_mem _ h))]
      rw [h1]
      cases it with
      | str ld s l => simp [tw, Nat.add_mul]
      | chr ld cc c =>
          by_cases h : c = 0
          · simp [tw, h, Nat.add_mul]
          · simp only [tw, if_neg h]; simp [Nat.add_mul]
      | int ld c0 c1 en n => simp [tw, Nat.add_mul]
      | call cl r ob sr => simp [tw, Nat.add_mul]

theorem outB_congr (sh : Nat) (hb hb' : Nat → BitVec 8) : ∀ items : List BIt,
    (∀ ld s l, BIt.str ld s l ∈ items → ∀ j, j < l.toNat * 2 ^ sh → hb' (s.toNat + j) = hb (s.toNat + j)) →
    outB sh hb' items = outB sh hb items := by
  intro items
  induction items with
  | nil => intro _; rfl
  | cons it rest ih =>
      intro h
      simp only [outB]
      rw [ih (fun ld s l hm => h ld s l (List.mem_cons_of_mem _ hm))]
      congr 1
      cases it with
      | str ld s l =>
          simp only [unitBytes]
          apply List.map_congr_left
          intro j hj
          exact h ld s l (List.mem_cons_self ..) j (by simpa using hj)
      | chr ld cc c => rfl
      | int ld c0 c1 en n => rfl
      | call cl r ob sr => rfl

theorem wrCode_size (sh scur : Nat) (it : BIt) (rest : List BIt) :
    (wrCode sh scur (it :: rest)).size = (wrBlk sh scur it).size + (wrCode sh scur rest).size := by
  simp [wrCode]

/-- 数の項の預けたもの: セル `c0`(綴りの先頭)・`c1`(長さ)と、綴りのバイト -/
def IntCtx (scur : Nat) (x : HSt) (items : List BIt) : Prop :=
  ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items →
    c0 ≠ scur ∧ c1 ≠ scur ∧ 21 ≤ en ∧ en < 2 ^ 63 ∧
    x.s.m c0 = BitVec.ofNat 64 (en - (spl n).length) ∧ x.s.m c1 = BitVec.ofNat 64 (spl n).length ∧
    (∀ j, j < (spl n).length → x.hb (en - (spl n).length + j) = BitVec.ofNat 8 ((spl n).getD j 0))

theorem IntCtx_step (scur : Nat) (x y : HSt) (items rest : List BIt) (D m : Nat)
    (hsub : ∀ it ∈ rest, it ∈ items) (hIC : IntCtx scur x items)
    (hm : ∀ j, j ≠ scur → y.s.m j = x.s.m j)
    (hhb : ∀ k, (∀ j, j < m → k ≠ D + j) → y.hb k = x.hb k)
    (hdisj : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ rest → D + m ≤ en - 21 ∨ en ≤ D) : IntCtx scur y rest := by
  intro ld c0 c1 en n hmem
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hIC ld c0 c1 en n (hsub _ hmem)
  have hL := spl_len_le n
  refine ⟨h1, h2, h3, h4, by rw [hm c0 h1]; exact h5, by rw [hm c1 h2]; exact h6, ?_⟩
  intro j hj
  rw [hhb _ (by intro j' hj'; rcases hdisj ld c0 c1 en n hmem with h | h <;> omega)]
  exact h7 j hj

theorem IntCtx_stepF (scur : Nat) (Fr : Nat → Prop) (x y : HSt) (items rest : List BIt) (D m : Nat)
    (hsub : ∀ it ∈ rest, it ∈ items) (hIC : IntCtx scur x items)
    (hm : ∀ j, j ≠ scur → y.s.m j = x.s.m j)
    (hhb : ∀ k, (∀ j, j < m → k ≠ D + j) → ¬ Fr k → y.hb k = x.hb k)
    (hdisj : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ rest → D + m ≤ en - 21 ∨ en ≤ D)
    (hFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ rest → ∀ k, en - 21 ≤ k → k < en → ¬ Fr k) : IntCtx scur y rest := by
  intro ld c0 c1 en n hmem
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hIC ld c0 c1 en n (hsub _ hmem)
  have hL := spl_len_le n
  refine ⟨h1, h2, h3, h4, by rw [hm c0 h1]; exact h5, by rw [hm c1 h2]; exact h6, ?_⟩
  intro j hj
  rw [hhb _ (by intro j' hj'; rcases hdisj ld c0 c1 en n hmem with h | h <;> omega)
    (hFi ld c0 c1 en n hmem _ (by omega) (by omega))]
  exact h7 j hj

/-- 呼びの項の文脈: 契約 `CallOk` と、残りの個数のセルが `r` 以上であること -/
def CallCtx (sh scur cap : Nat) (Fr : Nat → Prop) (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop) (x : HSt) (items : List BIt) : Prop :=
  (∀ it ∈ items, CallOk sh scur cap Fr Env Pr it) ∧
  (∀ cl r ob sr, BIt.call cl r ob sr ∈ items → (r ≤ (x.s.m cap).toNat ∧ ob.length = r * 2 ^ sh) ∧ ∀ k v, sr k = some v → x.hb k = v)

theorem CallCtx_step (sh scur cap : Nat) (Fr : Nat → Prop) (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop) (hcap : cap ≠ scur) (x y : HSt) (items rest : List BIt)
    (hsub : ∀ it ∈ rest, it ∈ items) (hC : CallCtx sh scur cap Fr Env Pr x items)
    (hm : ∀ j, j ≠ scur → y.s.m j = x.s.m j)
    (hbk : ∀ cl r ob sr, BIt.call cl r ob sr ∈ rest → ∀ k v, sr k = some v → y.hb k = x.hb k) : CallCtx sh scur cap Fr Env Pr y rest :=
  ⟨fun it h => hC.1 it (hsub it h), fun cl r ob sr h => by
    have := hC.2 cl r ob sr (hsub _ h)
    rw [hm cap hcap]; exact ⟨this.1, fun k v hv => by rw [hbk cl r ob sr h k v hv]; exact this.2 k v hv⟩⟩


theorem cnt_ok (tot : Nat) (P : Array I3) :
    ∀ (items : List BIt) (b : Nat), (∀ k z, (cntCode tot items)[k]? = some z → P[b + k]? = some z) →
    (∀ it ∈ items, LdOk it) → (∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot) →
    (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot ∧ 21 ≤ en ∧ en < 2 ^ 63) →
    ∀ x : HSt, x.s.pc = b → (x.s.m tot).toNat + cnt items < 2 ^ 64 →
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (cntCode tot items).size ∧ (y.s.m tot).toNat = (x.s.m tot).toNat + cnt items ∧
      (∀ j, j ≠ tot → y.s.m j = ccUpd items x.s.m j) ∧ y.h = x.h ∧ y.hb = hbUpd items x.hb ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧
      y.s.stk = x.s.stk := by
  intro items b hP hL hw hi x hpc hT
  exact cnt_okQ (fun _ => False) (fun _ => 0) tot P items b hP (fun it h => LdOk_Q _ _ it (hL it h)) (fun k hk => hk.elim) hw hi x hpc
    (fun k hk => hk.elim) hT

theorem IntCtx_stepFT (scur : Nat) (Fr : Nat → Prop) (Tmp : Nat → Prop) (x y : HSt) (items rest : List BIt) (D m : Nat)
    (hsub : ∀ it ∈ rest, it ∈ items) (hIC : IntCtx scur x items)
    (hm : ∀ j, j ≠ scur → ¬ Tmp j → y.s.m j = x.s.m j)
    (hTi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ rest → ¬ Tmp c0 ∧ ¬ Tmp c1)
    (hhb : ∀ k, (∀ j, j < m → k ≠ D + j) → ¬ Fr k → y.hb k = x.hb k)
    (hdisj : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ rest → D + m ≤ en - 21 ∨ en ≤ D)
    (hFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ rest → ∀ k, en - 21 ≤ k → k < en → ¬ Fr k) : IntCtx scur y rest := by
  intro ld c0 c1 en n hmem
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hIC ld c0 c1 en n (hsub _ hmem)
  have hL := spl_len_le n
  refine ⟨h1, h2, h3, h4, by rw [hm c0 h1 (hTi ld c0 c1 en n hmem).1]; exact h5, by rw [hm c1 h2 (hTi ld c0 c1 en n hmem).2]; exact h6, ?_⟩
  intro j hj
  rw [hhb _ (by intro j' hj'; rcases hdisj ld c0 c1 en n hmem with h | h <;> omega)
    (hFi ld c0 c1 en n hmem _ (by omega) (by omega))]
  exact h7 j hj

/-- 呼びの項の文脈(一時セル `Tmp` つき) -/
def CallCtxT (sh scur cap : Nat) (Fr : Nat → Prop) (Tmp : Nat → Prop) (S : Nat → Prop) (M0 : Nat → W) (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop) (x : HSt) (items : List BIt) : Prop :=
  (∀ it ∈ items, CallOkT sh scur cap Fr Tmp S M0 Env Pr it) ∧
  (∀ cl r ob sr, BIt.call cl r ob sr ∈ items → (r ≤ (x.s.m cap).toNat ∧ ob.length = r * 2 ^ sh) ∧ ∀ k v, sr k = some v → x.hb k = v)

theorem CallCtxT_step (sh scur cap : Nat) (Fr : Nat → Prop) (Tmp : Nat → Prop) (S : Nat → Prop) (M0 : Nat → W) (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop) (hcap : cap ≠ scur) (hTcap : ¬ Tmp cap) (x y : HSt) (items rest : List BIt)
    (hsub : ∀ it ∈ rest, it ∈ items) (hC : CallCtxT sh scur cap Fr Tmp S M0 Env Pr x items)
    (hm : ∀ j, j ≠ scur → ¬ Tmp j → y.s.m j = x.s.m j)
    (hbk : ∀ cl r ob sr, BIt.call cl r ob sr ∈ rest → ∀ k v, sr k = some v → y.hb k = x.hb k) : CallCtxT sh scur cap Fr Tmp S M0 Env Pr y rest :=
  ⟨fun it h => hC.1 it (hsub it h), fun cl r ob sr h => by
    have := hC.2 cl r ob sr (hsub _ h)
    rw [hm cap hcap hTcap]; exact ⟨this.1, fun k v hv => by rw [hbk cl r ob sr h k v hv]; exact this.2 k v hv⟩⟩

theorem wr_okQ (S : Nat → Prop) (M0 : Nat → W) (P : Array I3) (sh w scur : Nat) (hw : 2 ^ sh = w) (hw0 : 0 < w) (hrd : w ≤ 8) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (cap : Nat) (hcap : cap ≠ scur) (Fr : Nat → Prop) (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop) (Tmp : Nat → Prop) :
    ∀ (items : List BIt) (b : Nat), EnvOn Env P b (b + (wrCode sh scur items).size) → (∀ k z, (wrCode sh scur items)[k]? = some z → P[b + k]? = some z) →
    (∀ it ∈ items, LdOkQ S M0 it) → (∀ k, S k → k ≠ scur) → (∀ j, Tmp j → j ≠ scur ∧ j ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → j ≠ cc) ∧ (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, S k → j ≠ k)) → (∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ scur) →
    ∀ x : HSt, x.s.pc = b → (∀ k, S k → x.s.m k = M0 k) → (∀ ld cc c, BIt.chr ld cc c ∈ items → x.s.m cc = c) →
    (x.s.m scur).toNat + (tw items + 1) * w < 2 ^ 64 →
    (∀ ld s l, BIt.str ld s l ∈ items → s.toNat + l.toNat * w < 2 ^ 64 ∧
        ((x.s.m scur).toNat + tw items * w ≤ s.toNat ∨ s.toNat + l.toNat * w ≤ (x.s.m scur).toNat)) →
    CallCtxT sh scur cap Fr Tmp S M0 Env Pr x items →
    IntCtx scur x items →
    (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → (x.s.m scur).toNat + tw items * w ≤ en - 21 ∨ en ≤ (x.s.m scur).toNat) →
    (∀ ld s l, BIt.str ld s l ∈ items → ∀ j, j < l.toNat * w → ¬ Fr (s.toNat + j)) →
    (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → ∀ k, en - 21 ≤ k → k < en → ¬ Fr k) →
    (∀ j, j < tw items * w → ¬ Fr ((x.s.m scur).toNat + j)) →
    (∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → ¬ Fr k ∧ ∀ j, j < tw items * w → k ≠ (x.s.m scur).toNat + j) →
    (∀ D, (x.s.m scur).toNat ≤ D → D ≤ (x.s.m scur).toNat + tw items * w → Pr D) →
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (wrCode sh scur items).size ∧
      (y.s.m scur).toNat = (x.s.m scur).toNat + tw items * w ∧ (∀ j, j ≠ scur → ¬ Tmp j → y.s.m j = x.s.m j) ∧
      (∀ j, j < tw items * w → (outB sh x.hb items)[j]? = some (y.hb ((x.s.m scur).toNat + j))) ∧
      (∀ k, (∀ j, j < tw items * w → k ≠ (x.s.m scur).toNat + j) → ¬ Fr k → y.hb k = x.hb k) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  intro items
  induction items with
  | nil =>
      intro b hE hP hL hS hTm hw' x hpc hxS hcc hD hdis hCC hIC hID hFs hFi hFd hFc hPr
      exact ⟨x, Steps3.refl _, by simp [wrCode, hpc], by simp [tw], fun j _ _ => rfl, fun j hj => by simp [tw] at hj,
        fun k _ _ => rfl, rfl, rfl, rfl⟩
  | cons it rest ih =>
      intro b hE hP hL hS hTm hw' x hpc hxS hcc hD hdis hCC hIC hID hFs hFi hFd hFc hPr
      have hEt : EnvOn Env P (b + (wrBlk sh scur it).size) (b + (wrBlk sh scur it).size + (wrCode sh scur rest).size) :=
        fun b' h1 h2 => hE b' (by omega) (by rw [wrCode_size]; omega)
      obtain ⟨hb1, hb2⟩ := hP_split hP
      have hSr : ∀ k, S k → k ≠ scur := hS
      have hTmr : (∀ j, Tmp j → j ≠ scur ∧ j ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ rest → j ≠ cc) ∧ (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ rest → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, S k → j ≠ k)) := fun j hj => ⟨(hTm j hj).1, (hTm j hj).2.1, fun ld cc c h => (hTm j hj).2.2.1 ld cc c (List.mem_cons_of_mem _ h), fun ld c0 c1 en n h => (hTm j hj).2.2.2.1 ld c0 c1 en n (List.mem_cons_of_mem _ h), (hTm j hj).2.2.2.2⟩
      have hLr : ∀ it' ∈ rest, LdOkQ S M0 it' := fun it' h => hL it' (List.mem_cons_of_mem _ h)
      have hwr : ∀ ld cc c, BIt.chr ld cc c ∈ rest → cc ≠ scur := fun ld cc c h => hw' ld cc c (List.mem_cons_of_mem _ h)
      have hLit : LdOkQ S M0 it := hL it (List.mem_cons_self ..)
      cases it with
      | str ld s l =>
          simp only [wrBlk] at hb1 hb2
          obtain ⟨hl1, hl2⟩ := hP_split hb1
          obtain ⟨y1, g1, p1, r11, r12, m1, h1, hb1', sp1, l1, k1⟩ := hLit P b hl1 x hpc hxS
          have hcn : tw (BIt.str ld s l :: rest) = l.toNat + tw rest := rfl
          rw [hcn] at hD hdis
          have hds := hdis ld s l (List.mem_cons_self ..)
          have hm : (l.toNat + tw rest + 1) * w = l.toNat * w + (tw rest + 1) * w := by rw [Nat.add_assoc, Nat.add_mul]
          have hm2 : (l.toNat + tw rest) * w = l.toNat * w + tw rest * w := Nat.add_mul ..
          rw [hm] at hD
          obtain ⟨y2, g2, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := copyBytes_ok P (b + ld.size) sh w scur hw hw0 hrd hl2 y1 p1
            (by rw [r11, r12]; exact hds.1) (by rw [m1, r12]; omega)
            (by rw [m1, r11, r12]; rcases hds.2 with h | h
                · left; rw [hm2] at h; omega
                · right; exact h)
          simp only [r11, r12, m1] at q2 q3 q4 q5
          have hxcc : ∀ ld' cc c, BIt.chr ld' cc c ∈ rest → y2.s.m cc = c := fun ld' cc c hm' => by
            rw [q3 cc (hwr ld' cc c hm')]; exact hcc ld' cc c (List.mem_cons_of_mem _ hm')
          have hpc2 : y2.s.pc = b + (ld ++ copyBytesCode sh scur).size := by
            rw [q1]; simp [copyBytesCode_size]; omega
          have hhbX : ∀ k, (∀ j, j < l.toNat * w → k ≠ (x.s.m scur).toNat + j) → y2.hb k = x.hb k := fun k hk => by rw [q5 k hk, hb1']
          obtain ⟨y, gy, ypc, ym1, ym2, yb1, yb2, yh, ysp, ystk⟩ := ih (b + (ld ++ copyBytesCode sh scur).size) hEt
            (fun k z hz => by have := hb2 k z hz; exact this) hLr hSr hTmr hwr y2 hpc2 (fun k hk => by rw [q3 k (hS k hk)]; exact hxS k hk) hxcc
            (by rw [q2]; omega)
            (fun ld' s' l' hm' => by
              obtain ⟨hh1, hh2⟩ := hdis ld' s' l' (List.mem_cons_of_mem _ hm')
              refine ⟨hh1, ?_⟩
              rw [q2]
              rcases hh2 with h | h
              · left; omega
              · right; omega)
            (CallCtxT_step sh scur cap Fr Tmp S M0 Env Pr hcap (fun hT => (hTm cap hT).2.1 rfl) x y2 (BIt.str ld s l :: rest) rest (fun it' h => List.mem_cons_of_mem _ h) hCC
              (fun j hj _ => by rw [q3 j hj])
                (fun cl' r' ob' sr' hm' k v hv => hhbX k (fun j hj => (hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).2 j (by rw [hcn, hm2]; omega))))
              (IntCtx_step scur x y2 (BIt.str ld s l :: rest) rest (x.s.m scur).toNat (l.toNat * w) (fun it' h => List.mem_cons_of_mem _ h) hIC
              (fun j hj => by rw [q3 j hj])
              (fun k hk => by rw [q5 k hk, hb1'])
              (fun ld' c0' c1' en' n' hm' => by
                have := hID ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')
                rw [hcn, hm2] at this
                omega))
            (fun ld' c0' c1' en' n' hm' => by
              have := hID ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')
              rw [q2]; rw [hcn, hm2] at this
              omega)
            (fun ld' s' l' hm' => hFs ld' s' l' (List.mem_cons_of_mem _ hm'))
            (fun ld' c0' c1' en' n' hm' => hFi ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm'))
            (fun j hj => by have := hFd (l.toNat * w + j) (by rw [hcn, hm2]; omega); rw [q2, Nat.add_assoc]; exact this)
            (fun cl' r' ob' sr' hm' k v hv => ⟨(hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).1, fun j hj => by have := (hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).2 (l.toNat * w + j) (by rw [hcn, hm2]; omega); rw [q2]; omega⟩)
            (fun D h1 h2 => hPr D (by rw [q2] at h1; omega) (by rw [q2] at h2; rw [hcn, hm2]; omega))
          have hsrc_ok : ∀ ld' s' l', BIt.str ld' s' l' ∈ rest → ∀ jj, jj < l'.toNat * 2 ^ sh → y2.hb (s'.toNat + jj) = x.hb (s'.toNat + jj) := by
            intro ld' s' l' hm' jj hjj
            rw [hw] at hjj
            obtain ⟨hh1, hh2⟩ := hdis ld' s' l' (List.mem_cons_of_mem _ hm')
            rw [q5 (s'.toNat + jj) (by intro j' hj'; rcases hh2 with h | h <;> omega), hb1']
          have hlen : (unitBytes sh x.hb (BIt.str ld s l)).length = l.toNat * w := by simp [unitBytes, hw]
          refine ⟨y, g1.trans (g2.trans gy), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [ypc, wrCode_size]; simp [wrBlk, copyBytesCode_size]; omega
          · rw [ym1, q2, hcn]; omega
          · intro j hj hT; rw [ym2 j hj hT, q3 j hj]
          · intro j hj
            rw [hcn] at hj
            simp only [outB]
            by_cases hjl : j < l.toNat * w
            · rw [List.getElem?_append_left (by rw [hlen]; exact hjl)]
              have hb3 := yb2 ((x.s.m scur).toNat + j) (by intro j' hj'; rw [q2]; omega) (hFd j (by rw [hcn]; exact hj))
              rw [hb3, q4 j hjl, hb1']
              simp [unitBytes, hw, hjl]
            · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
              have h5 := yb1 (j - l.toNat * w) (by omega)
              rw [outB_congr sh x.hb y2.hb rest hsrc_ok] at h5
              rw [h5, q2]
              congr 2; omega
          · intro k hk hFk
            rw [hcn] at hk
            rw [yb2 k (by intro j' hj'; rw [q2]; exact hk (l.toNat * w + j') (by omega) |> fun h => by omega) hFk,
              q5 k (by intro j hj; exact hk j (by omega)), hb1']
          · rw [yh, q6, h1]
          · rw [ysp, q7, sp1]
          · rw [ystk, q9, k1]
      | chr ld cc c =>
          simp only [wrBlk] at hb1 hb2
          have hccne : cc ≠ scur := hw' ld cc c (List.mem_cons_self ..)
          have hxc : x.s.m cc = c := hcc ld cc c (List.mem_cons_self ..)
          have hmul : ∀ n : Nat, (n + 1) * w = n * w + w := fun n => by rw [Nat.add_mul]; simp
          have hq : (x.s.m scur).toNat + w < 2 ^ 64 := by
            have := hmul (tw (BIt.chr ld cc c :: rest)); omega
          obtain ⟨y1, g1, p1, h1, sp1, l1, k1, m1, hz1, hnz1⟩ := blk_ok P b sh w scur cc hw
            (fun k hk => hb1 k _ (by simp [hk, blockS])) x hpc hccne hq
          have hrm : ∀ j, j ≠ scur → y1.s.m j = x.s.m j := m1
          have hxcc : ∀ ld' cc' c', BIt.chr ld' cc' c' ∈ rest → y1.s.m cc' = c' := fun ld' cc' c' hm' => by
            rw [m1 cc' (hwr ld' cc' c' hm')]; exact hcc ld' cc' c' (List.mem_cons_of_mem _ hm')
          have hpc1 : y1.s.pc = b + (wrBlk sh scur (BIt.chr ld cc c)).size := by
            rw [p1]; simp [wrBlk, blockS]
          by_cases hc0 : c = 0
          · have hz : (x.s.m cc).toNat = 0 := by rw [hxc, hc0]; rfl
            obtain ⟨hbq, hmq⟩ := hz1 hz
            have hcn : tw (BIt.chr ld cc c :: rest) = tw rest := by simp only [tw]; rw [if_pos hc0]; omega
            rw [hcn] at hD hdis
            have hhbX : ∀ k, (∀ j, j < 0 → k ≠ (x.s.m scur).toNat + j) → y1.hb k = x.hb k := fun k hk => by rw [hbq]
            obtain ⟨y, gy, ypc, ym1, ym2, yb1, yb2, yh, ysp, ystk⟩ := ih (b + (wrBlk sh scur (BIt.chr ld cc c)).size) hEt
              (fun k z hz => by have := hb2 k z hz; exact this) hLr hSr hTmr hwr y1 hpc1 (fun k hk => by rw [hrm k (hS k hk)]; exact hxS k hk) hxcc
              (by rw [hmq]; have := hmul (tw rest); omega)
              (fun ld' s' l' hm' => by
                have := hdis ld' s' l' (List.mem_cons_of_mem _ hm')
                rw [hmq]; exact this)
              (CallCtxT_step sh scur cap Fr Tmp S M0 Env Pr hcap (fun hT => (hTm cap hT).2.1 rfl) x y1 (BIt.chr ld cc c :: rest) rest (fun it' h => List.mem_cons_of_mem _ h) hCC
                (fun j hj _ => by rw [m1 j hj])
                (fun cl' r' ob' sr' hm' k v hv => hhbX k (fun j hj => (hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).2 j (by rw [hcn]; omega))))
                (IntCtx_step scur x y1 (BIt.chr ld cc c :: rest) rest (x.s.m scur).toNat 0 (fun it' h => List.mem_cons_of_mem _ h) hIC
                (fun j hj => by rw [m1 j hj]) (fun k hk => by rw [hbq])
                (fun ld' c0' c1' en' n' hm' => by
                  have := hID ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')
                  rw [hcn] at this; omega))
              (fun ld' c0' c1' en' n' hm' => by
                have := hID ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')
                rw [hmq]; rw [hcn] at this; exact this)
              (fun ld' s' l' hm' => hFs ld' s' l' (List.mem_cons_of_mem _ hm'))
              (fun ld' c0' c1' en' n' hm' => hFi ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm'))
              (fun j hj => by have := hFd j (by rw [hcn]; omega); rw [hmq]; exact this)
              (fun cl' r' ob' sr' hm' k v hv => ⟨(hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).1, fun j hj => by have := (hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).2 j (by rw [hcn]; omega); rw [hmq]; omega⟩)
              (fun D h1 h2 => hPr D (by rw [hmq] at h1; omega) (by rw [hmq] at h2; rw [hcn]; omega))
            refine ⟨y, g1.trans gy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ypc, wrCode_size]; omega
            · rw [ym1, hmq, hcn]
            · intro j hj hT; rw [ym2 j hj hT, m1 j hj]
            · intro j hj
              rw [hcn] at hj
              have := yb1 j hj
              rw [hbq, hmq] at this
              simp only [outB, unitBytes, if_pos hc0, List.nil_append]
              exact this
            · intro k hk hFk
              rw [hcn] at hk
              rw [yb2 k (by intro j hj; rw [hmq]; exact hk j hj) hFk, hbq]
            · rw [yh, h1]
            · rw [ysp, sp1]
            · rw [ystk, k1]
          · have hz : (x.s.m cc).toNat ≠ 0 := by
              rw [hxc]; intro h; apply hc0; exact BitVec.eq_of_toNat_eq (by simpa using h)
            obtain ⟨hbq, hmq⟩ := hnz1 hz
            rw [hxc] at hbq
            have hcn : tw (BIt.chr ld cc c :: rest) = 1 + tw rest := by simp only [tw]; rw [if_neg hc0]
            rw [hcn] at hD hdis
            have hm1 : (1 + tw rest + 1) * w = w + (tw rest + 1) * w := by
              rw [show 1 + tw rest + 1 = (tw rest + 1) + 1 by omega, hmul]; omega
            have hm2 : (1 + tw rest) * w = w + tw rest * w := by rw [Nat.add_mul]; simp
            rw [hm1] at hD
            have hhbX : ∀ k, (∀ j, j < w → k ≠ (x.s.m scur).toNat + j) → y1.hb k = x.hb k := fun k hk => by
              rw [hbq]; unfold wrb; rw [if_neg]
              intro hh
              exact hk (k - (x.s.m scur).toNat) (by omega) (by omega)
            obtain ⟨y, gy, ypc, ym1, ym2, yb1, yb2, yh, ysp, ystk⟩ := ih (b + (wrBlk sh scur (BIt.chr ld cc c)).size) hEt
              (fun k z hz => by have := hb2 k z hz; exact this) hLr hSr hTmr hwr y1 hpc1 (fun k hk => by rw [hrm k (hS k hk)]; exact hxS k hk) hxcc
              (by rw [hmq]; omega)
              (fun ld' s' l' hm' => by
                obtain ⟨hh1, hh2⟩ := hdis ld' s' l' (List.mem_cons_of_mem _ hm')
                refine ⟨hh1, ?_⟩
                rw [hmq]
                rcases hh2 with h | h
                · left; rw [hm2] at h; omega
                · right; omega)
              (CallCtxT_step sh scur cap Fr Tmp S M0 Env Pr hcap (fun hT => (hTm cap hT).2.1 rfl) x y1 (BIt.chr ld cc c :: rest) rest (fun it' h => List.mem_cons_of_mem _ h) hCC
                (fun j hj _ => by rw [m1 j hj])
                (fun cl' r' ob' sr' hm' k v hv => hhbX k (fun j hj => (hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).2 j (by rw [hcn, hm2]; omega))))
                (IntCtx_step scur x y1 (BIt.chr ld cc c :: rest) rest (x.s.m scur).toNat w (fun it' h => List.mem_cons_of_mem _ h) hIC
                (fun j hj => by rw [m1 j hj])
                (fun k hk => by
                  rw [hbq]; unfold wrb; rw [if_neg]
                  intro hh
                  exact hk (k - (x.s.m scur).toNat) (by omega) (by omega))
                (fun ld' c0' c1' en' n' hm' => by
                  have := hID ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')
                  rw [hcn, hm2] at this; omega))
              (fun ld' c0' c1' en' n' hm' => by
                have := hID ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')
                rw [hmq]; rw [hcn, hm2] at this; omega)
              (fun ld' s' l' hm' => hFs ld' s' l' (List.mem_cons_of_mem _ hm'))
              (fun ld' c0' c1' en' n' hm' => hFi ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm'))
              (fun j hj => by have := hFd (w + j) (by rw [hcn, hm2]; omega); rw [hmq, Nat.add_assoc]; exact this)
              (fun cl' r' ob' sr' hm' k v hv => ⟨(hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).1, fun j hj => by have := (hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).2 (w + j) (by rw [hcn, hm2]; omega); rw [hmq]; omega⟩)
              (fun D h1 h2 => hPr D (by rw [hmq] at h1; omega) (by rw [hmq] at h2; rw [hcn, hm2]; omega))
            have hsrc_ok : ∀ ld' s' l', BIt.str ld' s' l' ∈ rest → ∀ jj, jj < l'.toNat * 2 ^ sh → y1.hb (s'.toNat + jj) = x.hb (s'.toNat + jj) := by
              intro ld' s' l' hm' jj hjj
              rw [hw] at hjj
              obtain ⟨hh1, hh2⟩ := hdis ld' s' l' (List.mem_cons_of_mem _ hm')
              rw [hbq]
              unfold wrb
              rw [if_neg]
              intro hcn'
              rcases hh2 with h | h <;> omega
            refine ⟨y, g1.trans gy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [ypc, wrCode_size]; omega
            · rw [ym1, hmq, hcn]; omega
            · intro j hj hT; rw [ym2 j hj hT, m1 j hj]
            · intro j hj
              rw [hcn, hm2] at hj
              simp only [outB, unitBytes, if_neg hc0]
              by_cases hjl : j < w
              · rw [List.getElem?_append_left (by simp [hw]; omega)]
                have hb3 := yb2 ((x.s.m scur).toNat + j) (by intro j' hj'; rw [hmq]; omega) (hFd j (by rw [hcn, hm2]; exact hj))
                rw [hb3, hbq]
                unfold wrb
                rw [if_pos (by omega)]
                simp [hw, hjl]
              · rw [List.getElem?_append_right (by simp [hw]; omega)]
                have h5 := yb1 (j - w) (by omega)
                rw [outB_congr sh x.hb y1.hb rest hsrc_ok] at h5
                simp only [List.length_map, List.length_range, hw]
                rw [h5, hmq]
                congr 2; omega
            · intro k hk hFk
              rw [hcn, hm2] at hk
              have hk1 : ∀ j, j < tw rest * w → k ≠ (y1.s.m scur).toNat + j := by
                intro j hj; rw [hmq]; exact hk (w + j) (by omega) |> fun h => by omega
              rw [yb2 k hk1 hFk, hbq]
              unfold wrb
              rw [if_neg]
              intro hh
              exact hk (k - (x.s.m scur).toNat) (by omega) (by omega)
            · rw [yh, h1]
            · rw [ysp, sp1]
            · rw [ystk, k1]
      | int ld c0 c1 en n =>
          simp only [wrBlk] at hb1 hb2
          obtain ⟨hl2, hl3⟩ := hP_split hb1
          obtain ⟨hcc0, hcc1, hen1, hen2, hx0, hx1, hxb⟩ := hIC ld c0 c1 en n (List.mem_cons_self ..)
          have hID1 := hID ld c0 c1 en n (List.mem_cons_self ..)
          have hL21 := spl_len_le n
          have hcn : tw (BIt.int ld c0 c1 en n :: rest) = (spl n).length + tw rest := rfl
          have hm2 : ((spl n).length + tw rest) * w = (spl n).length * w + tw rest * w := Nat.add_mul ..
          have hm1 : ((spl n).length + tw rest + 1) * w = (spl n).length * w + (tw rest + 1) * w := by
            rw [Nat.add_assoc, Nat.add_mul]
          have hLw : (spl n).length ≤ (spl n).length * w := Nat.le_mul_of_pos_right _ hw0
          rw [hcn] at hD hdis hID1
          rw [hm1] at hD
          obtain ⟨t1, ht1⟩ : ∃ t, t = step3 (bb (I.ldr 11 c0)) x := ⟨_, rfl⟩
          obtain ⟨t2, ht2⟩ : ∃ t, t = step3 (bb (I.ldr 12 c1)) t1 := ⟨_, rfl⟩
          have pt1 : t1.s.pc = b + 1 := by simp [ht1, bb, step3, step2, step, hpc]
          have pt2 : t2.s.pc = b + 2 := by simp [ht2, bb, step3, step2, step, pt1]
          have g12 : Steps3 P x t2 := by
            have a1 : Steps3 P x t1 := by rw [ht1]; exact go1 _ _ hpc (by simpa using hl2 0 _ (by simp))
            have a2 : Steps3 P t1 t2 := by rw [ht2]; exact go1 _ _ pt1 (by simpa using hl2 1 _ (by simp))
            exact a1.trans a2
          have t2f : t2.s.r 11 = BitVec.ofNat 64 (en - (spl n).length) ∧ t2.s.r 12 = BitVec.ofNat 64 (spl n).length ∧
              t2.s.m = x.s.m ∧ t2.hb = x.hb ∧ t2.h = x.h ∧ t2.sp = x.sp ∧ t2.s.lr = x.s.lr ∧ t2.s.stk = x.s.stk := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [ht2, ht1, bb, step3, step2, step, St.set, hx0, hx1]
          have e11 : (t2.s.r 11).toNat = en - (spl n).length := by
            rw [t2f.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have e12 : (t2.s.r 12).toNat = (spl n).length := by
            rw [t2f.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hcopy : ∃ y2 : HSt, Steps3 P t2 y2 ∧ y2.s.pc = b + 12 ∧
              (y2.s.m scur).toNat = (x.s.m scur).toNat + (spl n).length * w ∧ (∀ j, j ≠ scur → y2.s.m j = x.s.m j) ∧
              (∀ j, j < (spl n).length * w → y2.hb ((x.s.m scur).toNat + j) =
                if j % w = 0 then x.hb (en - (spl n).length + j / w) else 0) ∧
              (∀ k, (∀ j, j < (spl n).length * w → k ≠ (x.s.m scur).toNat + j) → y2.hb k = x.hb k) ∧
              y2.h = x.h ∧ y2.sp = x.sp ∧ y2.s.lr = x.s.lr ∧ y2.s.stk = x.s.stk := by
            have hmeq : t2.s.m = x.s.m := t2f.2.2.1
            have hhbq : t2.hb = x.hb := t2f.2.2.2.1
            have hhq : t2.h = x.h := t2f.2.2.2.2.1
            have hspq : t2.sp = x.sp := t2f.2.2.2.2.2.1
            have hlrq : t2.s.lr = x.s.lr := t2f.2.2.2.2.2.2.1
            have hskq : t2.s.stk = x.s.stk := t2f.2.2.2.2.2.2.2
            rcases hsh with rfl | rfl | rfl
            · have hw1 : w = 1 := by omega
              subst hw1
              have hcp : ∀ k z, (copyBytesCode 0 scur)[k]? = some z → P[(b + 2) + k]? = some z := fun k z hk =>
                at_pc (hl3 k z (by simpa using hk)) (by simp <;> omega)
              obtain ⟨y2, g2, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := copyBytes_ok P (b + 2) 0 1 scur hw hw0 hrd hcp t2 pt2
                (by rw [e11, e12]; omega) (by rw [hmeq, e12]; omega)
                (by rw [hmeq, e11, e12]; omega)
              rw [hmeq, e12] at q2
              refine ⟨y2, g2, by omega, by omega, fun j hj => by rw [q3 j hj, hmeq], fun j hj => ?_, fun k hk => ?_,
                by rw [q6, hhq], by rw [q7, hspq], by rw [q8, hlrq], by rw [q9, hskq]⟩
              · have := q4 j (by rw [e12]; omega)
                rw [hmeq] at this
                rw [this, hhbq, e11]; simp [Nat.mod_one]
              · have := q5 k (by rw [hmeq, e12]; exact hk)
                rw [this, hhbq]
            · have hw4 : w = 4 := by omega
              subst hw4
              have hcp : ∀ k z, (copyBytesNCode scur)[k]? = some z → P[(b + 2) + k]? = some z := fun k z hk =>
                at_pc (hl3 k z (by simpa using hk)) (by simp <;> omega)
              obtain ⟨y2, g2, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := copyBytesN_ok P (b + 2) scur hcp t2 pt2
                (by rw [e11, e12]; omega) (by rw [hmeq, e12]; omega)
                (by rw [hmeq, e11, e12]; omega)
              rw [hmeq, e12] at q2
              refine ⟨y2, g2, by omega, by omega, fun j hj => by rw [q3 j hj, hmeq], fun j hj => ?_, fun k hk => ?_,
                by rw [q6, hhq], by rw [q7, hspq], by rw [q8, hlrq], by rw [q9, hskq]⟩
              · have := q4 j (by rw [e12]; omega)
                rw [hmeq] at this
                rw [this, hhbq, e11]
              · have := q5 k (by rw [hmeq, e12]; exact hk)
                rw [this, hhbq]
            · have hw8 : w = 8 := by omega
              subst hw8
              have hcp : ∀ k z, (copyBytesWCode scur)[k]? = some z → P[(b + 2) + k]? = some z := fun k z hk =>
                at_pc (hl3 k z (by simpa using hk)) (by simp <;> omega)
              obtain ⟨y2, g2, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := copyBytesW_ok P (b + 2) scur hcp t2 pt2
                (by rw [e11, e12]; omega) (by rw [hmeq, e12]; omega)
                (by rw [hmeq, e11, e12]; omega)
              rw [hmeq, e12] at q2
              refine ⟨y2, g2, by omega, by omega, fun j hj => by rw [q3 j hj, hmeq], fun j hj => ?_, fun k hk => ?_,
                by rw [q6, hhq], by rw [q7, hspq], by rw [q8, hlrq], by rw [q9, hskq]⟩
              · have := q4 j (by rw [e12]; omega)
                rw [hmeq] at this
                rw [this, hhbq, e11]
              · have := q5 k (by rw [hmeq, e12]; exact hk)
                rw [this, hhbq]
          obtain ⟨y2, g2, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hcopy
          have hsz12 : (wrBlk sh scur (BIt.int ld c0 c1 en n)).size = 12 := by
            simp only [wrBlk]; split <;> (try split) <;> simp [copyBytesCode_size, copyBytesNCode_size, copyBytesWCode_size]
          have hpc2 : y2.s.pc = b + (wrBlk sh scur (BIt.int ld c0 c1 en n)).size := by rw [q1, hsz12]
          have hxcc : ∀ ld' cc c', BIt.chr ld' cc c' ∈ rest → y2.s.m cc = c' := fun ld' cc c' hm' => by
            rw [q3 cc (hwr ld' cc c' hm')]; exact hcc ld' cc c' (List.mem_cons_of_mem _ hm')
          have hhbX : ∀ k, (∀ j, j < (spl n).length * w → k ≠ (x.s.m scur).toNat + j) → y2.hb k = x.hb k := fun k hk => by rw [q5 k hk]
          obtain ⟨y, gy, ypc, ym1, ym2, yb1, yb2, yh, ysp, ystk⟩ := ih (b + (wrBlk sh scur (BIt.int ld c0 c1 en n)).size) hEt
            (fun k z hz => by have := hb2 k z hz; exact this) hLr hSr hTmr hwr y2 hpc2 (fun k hk => by rw [q3 k (hS k hk)]; exact hxS k hk) hxcc
            (by rw [q2]; omega)
            (fun ld' s' l' hm' => by
              obtain ⟨hh1, hh2⟩ := hdis ld' s' l' (List.mem_cons_of_mem _ hm')
              refine ⟨hh1, ?_⟩
              rw [q2]
              rcases hh2 with h | h
              · left; rw [hm2] at h; omega
              · right; omega)
            (CallCtxT_step sh scur cap Fr Tmp S M0 Env Pr hcap (fun hT => (hTm cap hT).2.1 rfl) x y2 (BIt.int ld c0 c1 en n :: rest) rest (fun it' h => List.mem_cons_of_mem _ h) hCC (fun j hj _ => by rw [q3 j hj])
                (fun cl' r' ob' sr' hm' k v hv => hhbX k (fun j hj => (hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).2 j (by rw [hcn, hm2]; omega))))
            (IntCtx_step scur x y2 (BIt.int ld c0 c1 en n :: rest) rest (x.s.m scur).toNat ((spl n).length * w)
              (fun it' h => List.mem_cons_of_mem _ h) hIC (fun j hj => by rw [q3 j hj]) (fun k hk => by rw [q5 k hk])
              (fun ld' c0' c1' en' n' hm' => by
                have := hID ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')
                rw [hcn, hm2] at this
                omega))
            (fun ld' c0' c1' en' n' hm' => by
              have := hID ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')
              rw [q2]; rw [hcn, hm2] at this
              omega)
            (fun ld' s' l' hm' => hFs ld' s' l' (List.mem_cons_of_mem _ hm'))
            (fun ld' c0' c1' en' n' hm' => hFi ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm'))
            (fun j hj => by have := hFd ((spl n).length * w + j) (by rw [hcn, hm2]; omega); rw [q2, Nat.add_assoc]; exact this)
            (fun cl' r' ob' sr' hm' k v hv => ⟨(hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).1, fun j hj => by have := (hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).2 ((spl n).length * w + j) (by rw [hcn, hm2]; omega); rw [q2]; omega⟩)
            (fun D h1 h2 => hPr D (by rw [q2] at h1; omega) (by rw [q2] at h2; rw [hcn, hm2]; omega))
          have hsrc_ok : ∀ ld' s' l', BIt.str ld' s' l' ∈ rest → ∀ jj, jj < l'.toNat * 2 ^ sh → y2.hb (s'.toNat + jj) = x.hb (s'.toNat + jj) := by
            intro ld' s' l' hm' jj hjj
            rw [hw] at hjj
            obtain ⟨hh1, hh2⟩ := hdis ld' s' l' (List.mem_cons_of_mem _ hm')
            rw [q5 (s'.toNat + jj) (by intro j' hj'; rw [hm2] at hh2; rcases hh2 with h | h <;> omega)]
          have hlen : (unitBytes sh x.hb (BIt.int ld c0 c1 en n)).length = (spl n).length * w := by simp [unitBytes, hw]
          refine ⟨y, g12.trans (g2.trans gy), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [ypc, wrCode_size]; omega
          · rw [ym1, q2, hcn]; omega
          · intro j hj hT; rw [ym2 j hj hT, q3 j hj]
          · intro j hj
            rw [hcn, hm2] at hj
            simp only [outB]
            by_cases hjl : j < (spl n).length * w
            · rw [List.getElem?_append_left (by rw [hlen]; exact hjl)]
              have hb3 := yb2 ((x.s.m scur).toNat + j) (by intro j' hj'; rw [q2]; omega) (hFd j (by rw [hcn, hm2]; exact hj))
              rw [hb3, q4 j hjl]
              have hjw : j / w < (spl n).length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hjl)
              have hu : (unitBytes sh x.hb (BIt.int ld c0 c1 en n))[j]? =
                  some (if j % w = 0 then BitVec.ofNat 8 ((spl n).getD (j / w) 0) else 0) := by
                simp [unitBytes, hw, hjl]
              rw [hu]
              by_cases hmod : j % w = 0
              · simp [hmod, hxb (j / w) hjw]
              · simp [hmod]
            · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
              have h5 := yb1 (j - (spl n).length * w) (by omega)
              rw [outB_congr sh x.hb y2.hb rest hsrc_ok] at h5
              rw [h5, q2]
              congr 2; omega
          · intro k hk hFk
            rw [hcn, hm2] at hk
            rw [yb2 k (by intro j' hj'; rw [q2]; exact hk ((spl n).length * w + j') (by omega) |> fun h => by omega) hFk,
              q5 k (by intro j hj; exact hk j (by omega))]
          · rw [yh, q6]
          · rw [ysp, q7]
          · rw [ystk, q9]
      | call cl r ob sr =>
          simp only [wrBlk] at hb1 hb2
          obtain ⟨hl1, hl2⟩ := hP_split hb1
          obtain ⟨hCOall, hCR⟩ := hCC
          have hCO := hCOall (BIt.call cl r ob sr) (List.mem_cons_self ..)
          obtain ⟨⟨hrK, hobl⟩, hsrx⟩ := hCR cl r ob sr (List.mem_cons_self ..)
          simp only [CallOkT] at hCO
          have hnT : ¬ Tmp scur := fun h => (hTm scur h).1 rfl
          obtain ⟨y1, g1, p1, r1, ob1, fr1, m1, h1, sp1, k1⟩ := hCO P b (hE b (Nat.le_refl b) (by rw [wrCode_size]; simp [wrBlk]; omega)) hl1 x hpc (hPr _ (by omega) (by omega)) hsrx hrK hobl hxS
          have hcn : tw (BIt.call cl r ob sr :: rest) = r + tw rest := rfl
          rw [hcn] at hD hdis
          have hm2 : (r + tw rest) * w = r * w + tw rest * w := Nat.add_mul ..
          have hm1 : (r + tw rest + 1) * w = r * w + (tw rest + 1) * w := by rw [Nat.add_assoc, Nat.add_mul]
          rw [hm1] at hD
          have hobl' : ob.length = r * w := by rw [← hw]; exact hobl
          obtain ⟨z1, hz1⟩ : ∃ t, t = step3 (bb (I.ldr 9 scur)) y1 := ⟨_, rfl⟩
          obtain ⟨z2, hz2⟩ : ∃ t, t = step3 (I3.addL 9 9 1 sh) z1 := ⟨_, rfl⟩
          obtain ⟨z3, hz3⟩ : ∃ t, t = step3 (bb (I.str 9 scur)) z2 := ⟨_, rfl⟩
          have pz1 : z1.s.pc = b + cl.size + 1 := by simp [hz1, bb, step3, step2, step, p1]
          have pz2 : z2.s.pc = b + cl.size + 2 := by simp [hz2, step3, pz1]
          have pz3 : z3.s.pc = b + cl.size + 3 := by simp [hz3, bb, step3, step2, step, pz2]
          have gz : Steps3 P y1 z3 := by
            have a1 : Steps3 P y1 z1 := by rw [hz1]; exact go1 _ _ p1 (at_pc (hl2 0 _ (by simp)) (by omega))
            have a2 : Steps3 P z1 z2 := by rw [hz2]; exact go1 _ _ pz1 (at_pc (hl2 1 _ (by simp)) (by omega))
            have a3 : Steps3 P z2 z3 := by rw [hz3]; exact go1 _ _ pz2 (at_pc (hl2 2 _ (by simp)) (by omega))
            exact a1.trans (a2.trans a3)
          have hD0 : (x.s.m scur).toNat + r * w < 2 ^ 64 := by omega
          have z3v : z3.s.m = fun i => if i = scur then x.s.m scur + (y1.s.r 1 <<< sh) else y1.s.m i := by
            funext i
            have hs : y1.s.m scur = x.s.m scur := m1 scur hnT
            simp [hz3, hz2, hz1, bb, step3, step2, step, St.set, hs]
          have hsv : (x.s.m scur + (y1.s.r 1 <<< sh)).toNat = (x.s.m scur).toNat + r * w := by
            rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, r1, Nat.shiftLeft_eq, hw]
            have : r * w % 2 ^ 64 = r * w := Nat.mod_eq_of_lt (by omega)
            rw [this]; exact Nat.mod_eq_of_lt (by omega)
          have z3f : z3.hb = y1.hb ∧ z3.h = y1.h ∧ z3.sp = y1.sp ∧ z3.s.lr = y1.s.lr ∧ z3.s.stk = y1.s.stk := by
            simp [hz3, hz2, hz1, bb, step3, step2, step]
          have hmz : ∀ j, j ≠ scur → ¬ Tmp j → z3.s.m j = x.s.m j := fun j hj hT => by rw [z3v]; simp [hj, m1 j hT]
          have hmzs : (z3.s.m scur).toNat = (x.s.m scur).toNat + r * w := by rw [z3v]; simp only [if_true]; exact hsv
          have hxcc : ∀ ld' cc c', BIt.chr ld' cc c' ∈ rest → z3.s.m cc = c' := fun ld' cc c' hm' => by
            rw [hmz cc (hwr ld' cc c' hm') (fun hT => (hTm cc hT).2.2.1 ld' cc c' (List.mem_cons_of_mem _ hm') rfl)]; exact hcc ld' cc c' (List.mem_cons_of_mem _ hm')
          have hpc2 : z3.s.pc = b + (wrBlk sh scur (BIt.call cl r ob sr)).size := by
            rw [pz3]; simp [wrBlk]; omega
          obtain ⟨y, gy, ypc, ym1, ym2, yb1, yb2, yh, ysp, ystk⟩ := ih (b + (wrBlk sh scur (BIt.call cl r ob sr)).size) hEt
            (fun k z hz => by have := hb2 k z hz; exact this) hLr hSr hTmr hwr z3 hpc2 (fun k hk => by rw [hmz k (hS k hk) (fun hT => (hTm k hT).2.2.2.2 k hk rfl)]; exact hxS k hk) hxcc
            (by rw [hmzs]; omega)
            (fun ld' s' l' hm' => by
              obtain ⟨hh1, hh2⟩ := hdis ld' s' l' (List.mem_cons_of_mem _ hm')
              refine ⟨hh1, ?_⟩
              rw [hmzs]
              rcases hh2 with h | h
              · left; rw [hm2] at h; omega
              · right; omega)
            (CallCtxT_step sh scur cap Fr Tmp S M0 Env Pr hcap (fun hT => (hTm cap hT).2.1 rfl) x z3 (BIt.call cl r ob sr :: rest) rest (fun it' h => List.mem_cons_of_mem _ h) ⟨hCOall, hCR⟩ hmz
            (fun cl' r' ob' sr' hm' k v hv => by
              have h := hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv
              rw [z3f.1]
              refine fr1 k (fun j hj => h.2 j ?_) h.1
              have hj2 : j < r * w := by simpa [hw] using hj
              rw [hcn, hm2]; omega))
            (IntCtx_stepFT scur Fr Tmp x z3 (BIt.call cl r ob sr :: rest) rest (x.s.m scur).toNat (r * w) (fun it' h => List.mem_cons_of_mem _ h) hIC
              hmz (fun ld' c0' c1' en' n' hm' => ⟨fun hT => ((hTm c0' hT).2.2.2.1 ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')).1 rfl, fun hT => ((hTm c1' hT).2.2.2.1 ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')).2 rfl⟩) (fun k hk hFk => by rw [z3f.1]; exact fr1 k (fun j hj => hk j (by simpa [hw] using hj)) hFk)
              (fun ld' c0' c1' en' n' hm' => by
                have := hID ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')
                rw [hcn, hm2] at this
                omega)
              (fun ld' c0' c1' en' n' hm' => hFi ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')))
            (fun ld' c0' c1' en' n' hm' => by
              have := hID ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm')
              rw [hmzs]; rw [hcn, hm2] at this
              omega)
            (fun ld' s' l' hm' => hFs ld' s' l' (List.mem_cons_of_mem _ hm'))
            (fun ld' c0' c1' en' n' hm' => hFi ld' c0' c1' en' n' (List.mem_cons_of_mem _ hm'))
            (fun j hj => by have := hFd (r * w + j) (by rw [hcn, hm2]; omega); rw [hmzs, Nat.add_assoc]; exact this)
            (fun cl' r' ob' sr' hm' k v hv => ⟨(hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).1, fun j hj => by have := (hFc cl' r' ob' sr' (List.mem_cons_of_mem _ hm') k v hv).2 (r * w + j) (by rw [hcn, hm2]; omega); rw [hmzs]; omega⟩)
            (fun D h1 h2 => hPr D (by rw [hmzs] at h1; omega) (by rw [hmzs] at h2; rw [hcn, hm2]; omega))
          have hsrc_ok : ∀ ld' s' l', BIt.str ld' s' l' ∈ rest → ∀ jj, jj < l'.toNat * 2 ^ sh → z3.hb (s'.toNat + jj) = x.hb (s'.toNat + jj) := by
            intro ld' s' l' hm' jj hjj
            rw [hw] at hjj
            obtain ⟨hh1, hh2⟩ := hdis ld' s' l' (List.mem_cons_of_mem _ hm')
            rw [z3f.1]
            exact fr1 _ (by intro j' hj'; rcases hh2 with h | h <;> omega) (hFs ld' s' l' (List.mem_cons_of_mem _ hm') jj hjj)
          refine ⟨y, g1.trans (gz.trans gy), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [ypc, wrCode_size]; omega
          · rw [ym1, hmzs, hcn]; omega
          · intro j hj hT; rw [ym2 j hj hT, hmz j hj hT]
          · intro j hj
            rw [hcn, hm2] at hj
            simp only [outB, unitBytes]
            by_cases hjl : j < r * w
            · rw [List.getElem?_append_left (by rw [hobl']; exact hjl)]
              have hb3 := yb2 ((x.s.m scur).toNat + j) (by intro j' hj'; rw [hmzs]; omega) (hFd j (by rw [hcn, hm2]; exact hj))
              rw [hb3, z3f.1]
              have := ob1 j (by rw [hw]; exact hjl)
              exact this
            · rw [List.getElem?_append_right (by rw [hobl']; omega), hobl']
              have h5 := yb1 (j - r * w) (by omega)
              rw [outB_congr sh x.hb z3.hb rest hsrc_ok] at h5
              rw [h5, hmzs]
              congr 2; omega
          · intro k hk hFk
            rw [hcn, hm2] at hk
            rw [yb2 k (by intro j' hj'; rw [hmzs]; exact hk (r * w + j') (by omega) |> fun h => by omega) hFk, z3f.1]
            have hfr' : ∀ j, j < r * 2 ^ sh → k ≠ (x.s.m scur).toNat + j := fun j hj' => by
              have hj2 : j < r * w := by simpa [hw] using hj'
              exact hk j (by omega)
            exact fr1 k hfr' hFk
          · rw [yh, z3f.2.1, h1]
          · rw [ysp, z3f.2.2.1, sp1]
          · rw [ystk, z3f.2.2.2.2, k1]

/-- 文字を預けるセルの並び -/
def ccs : List BIt → List Nat
  | [] => []
  | .str _ _ _ :: r => ccs r
  | .call _ _ _ _ :: r => ccs r
  | .chr _ cc _ :: r => cc :: ccs r
  | .int _ c0 c1 _ _ :: r => c0 :: c1 :: ccs r

theorem mem_ccs (items : List BIt) (ld : Array I3) (cc : Nat) (c : W) (h : BIt.chr ld cc c ∈ items) : cc ∈ ccs items := by
  induction items with
  | nil => cases h
  | cons it rest ih =>
      cases it with
      | str l' s' n' =>
          simp only [ccs]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih h
      | call l' s' n' _ =>
          simp only [ccs]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih h
      | chr l' cc' c' =>
          simp only [ccs]
          rcases List.mem_cons.mp h with h | h
          · cases h; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih h)
      | int l' a' b' e' n' =>
          simp only [ccs]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))

theorem ccUpd_other (items : List BIt) (m : Nat → W) (j : Nat) (h : j ∉ ccs items) : ccUpd items m j = m j := by
  induction items generalizing m with
  | nil => rfl
  | cons it rest ih =>
      cases it with
      | str l' s' n' => exact ih m (by simpa [ccs] using h)
      | call l' s' n' _ => exact ih m (by simpa [ccs] using h)
      | chr l' cc' c' =>
          simp only [ccs, List.mem_cons, not_or] at h
          simp only [ccUpd]
          rw [ih _ h.2]
          simp [h.1]
      | int l' a' b' e' n' =>
          simp only [ccs, List.mem_cons, not_or] at h
          simp only [ccUpd]
          rw [ih _ h.2.2]
          simp [h.1, h.2.1]

theorem ccUpd_chr (items : List BIt) : (ccs items).Nodup → ∀ (m : Nat → W) ld cc c, BIt.chr ld cc c ∈ items → ccUpd items m cc = c := by
  induction items with
  | nil => intro _ m ld cc c h; cases h
  | cons it rest ih =>
      intro hnd m ld cc c h
      cases it with
      | str l' s' n' =>
          simp only [ccs] at hnd
          simp only [ccUpd]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih hnd m ld cc c h
      | call l' s' n' _ =>
          simp only [ccs] at hnd
          simp only [ccUpd]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih hnd m ld cc c h
      | chr l' cc' c' =>
          simp only [ccs, List.nodup_cons] at hnd
          simp only [ccUpd]
          rcases List.mem_cons.mp h with h | h
          · cases h
            rw [ccUpd_other rest _ cc hnd.1]; simp
          · exact ih hnd.2 _ ld cc c h
      | int l' a' b' e' n' =>
          simp only [ccs] at hnd
          have hnd2 : (ccs rest).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
          simp only [ccUpd]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih hnd2 _ ld cc c h

def shiftBlk (sh : Nat) : Array I3 := if sh = 0 then #[] else #[I3.lsrI 1 1 sh]

/-- `gen_build_str`(文字列・文字の項だけ)の全体: 要る長さを数える(文字は預ける)→ 置き場に入るか → 入るなら左から書く → `x0` = 先頭・`x1` = 文字数、
入らなければ何も書かず `x0 = x1 = 0`(`__`) -/
def hasCall : List BIt → Bool
  | [] => false
  | .call _ _ _ _ :: _ => true
  | _ :: r => hasCall r

theorem hasCall_of_mem : ∀ (items : List BIt) cl r ob sr, BIt.call cl r ob sr ∈ items → hasCall items = true := by
  intro items cl r ob sr
  induction items with
  | nil => intro h; cases h
  | cons it rest ih =>
      intro h
      cases it with
      | call a b c d => rfl
      | str a b c =>
          simp only [hasCall]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih h
      | chr a b c =>
          simp only [hasCall]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih h
      | int a b c d e =>
          simp only [hasCall]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih h

/-- 直に書かせる呼びがあれば、残りの個数 `slim − tot` をセル `cap` へ(`sub x10,x10,x9; str x10,[cap]`) -/
def capBlk (cap : Nat) (items : List BIt) : Array I3 :=
  if hasCall items then #[I3.subR 10 10 9, bb (I.str 10 cap)] else #[]

def buildCode (sh tot scur sdest slim cap : Nat) (items : List BIt) : Array I3 :=
  #[bb (I.movi 9 0), bb (I.str 9 tot)] ++ (cntCode tot items ++
    (#[bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10, I3.bhi ((wrCode sh scur items).size + (shiftBlk sh).size + 7 + (capBlk cap items).size)] ++
    (capBlk cap items ++ (#[bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ (wrCode sh scur items ++
    (#[bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh ++
    #[bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)])))))))

theorem ccs_mem (items : List BIt) (cc : Nat) (h : cc ∈ ccs items) :
    (∃ ld c, BIt.chr ld cc c ∈ items) ∨ (∃ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items ∧ (cc = c0 ∨ cc = c1)) := by
  induction items with
  | nil => cases h
  | cons it rest ih =>
      cases it with
      | str l' s' n' =>
          simp only [ccs] at h
          rcases ih h with ⟨ld, c, hm⟩ | ⟨ld, c0, c1, en, n, hm, hc⟩
          · exact Or.inl ⟨ld, c, List.mem_cons_of_mem _ hm⟩
          · exact Or.inr ⟨ld, c0, c1, en, n, List.mem_cons_of_mem _ hm, hc⟩
      | call l' s' n' _ =>
          simp only [ccs] at h
          rcases ih h with ⟨ld, c, hm⟩ | ⟨ld, c0, c1, en, n, hm, hc⟩
          · exact Or.inl ⟨ld, c, List.mem_cons_of_mem _ hm⟩
          · exact Or.inr ⟨ld, c0, c1, en, n, List.mem_cons_of_mem _ hm, hc⟩
      | chr l' cc' c' =>
          simp only [ccs, List.mem_cons] at h
          rcases h with h | h
          · subst h; exact Or.inl ⟨l', c', List.mem_cons_self ..⟩
          · rcases ih h with ⟨ld, c, hm⟩ | ⟨ld, c0, c1, en, n, hm, hc⟩
            · exact Or.inl ⟨ld, c, List.mem_cons_of_mem _ hm⟩
            · exact Or.inr ⟨ld, c0, c1, en, n, List.mem_cons_of_mem _ hm, hc⟩
      | int l' a' b' e' n' =>
          simp only [ccs, List.mem_cons] at h
          rcases h with h | h | h
          · exact Or.inr ⟨l', a', b', e', n', List.mem_cons_self .., Or.inl h⟩
          · exact Or.inr ⟨l', a', b', e', n', List.mem_cons_self .., Or.inr h⟩
          · rcases ih h with ⟨ld, c, hm⟩ | ⟨ld, c0, c1, en, n, hm, hc⟩
            · exact Or.inl ⟨ld, c, List.mem_cons_of_mem _ hm⟩
            · exact Or.inr ⟨ld, c0, c1, en, n, List.mem_cons_of_mem _ hm, hc⟩

theorem ccs_notin (items : List BIt) (j : Nat) (h : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ j)
    (h2 : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ j ∧ c1 ≠ j) : j ∉ ccs items := by
  intro hj
  rcases ccs_mem items j hj with ⟨ld, c, hm⟩ | ⟨ld, c0, c1, en, n, hm, hc⟩
  · exact h ld j c hm rfl
  · rcases hc with hc | hc
    · exact (h2 ld c0 c1 en n hm).1 hc.symm
    · exact (h2 ld c0 c1 en n hm).2 hc.symm

theorem ccUpd_int (items : List BIt) : (ccs items).Nodup → ∀ (m : Nat → W) ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items →
    ccUpd items m c0 = BitVec.ofNat 64 (en - (spl n).length) ∧ ccUpd items m c1 = BitVec.ofNat 64 (spl n).length := by
  induction items with
  | nil => intro _ m ld c0 c1 en n h; cases h
  | cons it rest ih =>
      intro hnd m ld c0 c1 en n h
      cases it with
      | str l' s' n' =>
          simp only [ccs] at hnd
          simp only [ccUpd]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih hnd m ld c0 c1 en n h
      | call l' s' n' _ =>
          simp only [ccs] at hnd
          simp only [ccUpd]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih hnd m ld c0 c1 en n h
      | chr l' cc' c' =>
          simp only [ccs, List.nodup_cons] at hnd
          simp only [ccUpd]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih hnd.2 _ ld c0 c1 en n h
      | int l' a' b' e' n' =>
          simp only [ccs] at hnd
          obtain ⟨ha, hn1⟩ := List.nodup_cons.mp hnd
          obtain ⟨hb, hn2⟩ := List.nodup_cons.mp hn1
          simp only [ccUpd]
          rcases List.mem_cons.mp h with h | h
          · cases h
            have hab : c0 ≠ c1 := fun e => ha (by simp [e])
            refine ⟨?_, ?_⟩
            · rw [ccUpd_other rest _ c0 (fun hh => ha (List.mem_cons_of_mem _ hh))]; simp [hab]
            · rw [ccUpd_other rest _ c1 hb]; simp
          · exact ih hn2 _ ld c0 c1 en n h

theorem hbUpd_other (items : List BIt) (hb : Nat → BitVec 8) (k : Nat)
    (h : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k < en - 21 ∨ en ≤ k) : hbUpd items hb k = hb k := by
  induction items generalizing hb with
  | nil => rfl
  | cons it rest ih =>
      have hr : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ rest → k < en - 21 ∨ en ≤ k :=
        fun ld c0 c1 en n hm => h ld c0 c1 en n (List.mem_cons_of_mem _ hm)
      cases it with
      | str l' s' n' => exact ih hb hr
      | call l' s' n' _ => exact ih hb hr
      | chr l' cc' c' => exact ih hb hr
      | int l' a' b' e' n' =>
          simp only [hbUpd]
          rw [ih _ hr]
          have := h l' a' b' e' n' (List.mem_cons_self ..)
          have hL := spl_len_le n'
          rw [if_neg (by omega)]

def IntDisj : List BIt → Prop
  | [] => True
  | .int _ _ _ en _ :: r => (∀ ld c0 c1 en' n', BIt.int ld c0 c1 en' n' ∈ r → en + 21 ≤ en' ∨ en' + 21 ≤ en) ∧ IntDisj r
  | .str _ _ _ :: r => IntDisj r
  | .call _ _ _ _ :: r => IntDisj r
  | .chr _ _ _ :: r => IntDisj r

theorem hbUpd_buf (items : List BIt) : IntDisj items →
    (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → 21 ≤ en) →
    ∀ (hb : Nat → BitVec 8) ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → ∀ j, j < (spl n).length →
      hbUpd items hb (en - (spl n).length + j) = BitVec.ofNat 8 ((spl n).getD j 0) := by
  induction items with
  | nil => intro _ _ hb ld c0 c1 en n h; cases h
  | cons it rest ih =>
      intro hd h21 hb ld c0 c1 en n h j hj
      have h21r : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ rest → 21 ≤ en :=
        fun ld c0 c1 en n hm => h21 ld c0 c1 en n (List.mem_cons_of_mem _ hm)
      cases it with
      | str l' s' n' =>
          simp only [IntDisj] at hd
          simp only [hbUpd]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih hd h21r hb ld c0 c1 en n h j hj
      | call l' s' n' _ =>
          simp only [IntDisj] at hd
          simp only [hbUpd]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih hd h21r hb ld c0 c1 en n h j hj
      | chr l' cc' c' =>
          simp only [IntDisj] at hd
          simp only [hbUpd]
          rcases List.mem_cons.mp h with h | h
          · cases h
          · exact ih hd h21r hb ld c0 c1 en n h j hj
      | int l' a' b' e' n' =>
          simp only [IntDisj] at hd
          simp only [hbUpd]
          rcases List.mem_cons.mp h with h | h
          · cases h
            have hL := spl_len_le n
            have he := h21 ld c0 c1 en n (List.mem_cons_self ..)
            have hoth := hbUpd_other rest (fun k => if en - (spl n).length ≤ k ∧ k < en then
                BitVec.ofNat 8 ((spl n).getD (k - (en - (spl n).length)) 0) else hb k) (en - (spl n).length + j)
              (fun ld' c0' c1' en' n' hm => by
                have := hd.1 ld' c0' c1' en' n' hm
                have := h21r ld' c0' c1' en' n' hm
                omega)
            rw [hoth, if_pos ⟨by omega, by omega⟩]
            have : en - (spl n).length + j - (en - (spl n).length) = j := by omega
            rw [this]
          · exact ih hd.2 h21r _ ld c0 c1 en n h j hj


theorem shift_ok (P : Array I3) (sh w : Nat) (hw : 2 ^ sh = w) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (q : Nat)
    (hS : ∀ k z, (shiftBlk sh)[k]? = some z → P[q + k]? = some z) (a : HSt) (hpc : a.s.pc = q) :
    ∃ a' : HSt, Steps3 P a a' ∧ a'.s.pc = q + (shiftBlk sh).size ∧ a'.s.r 0 = a.s.r 0 ∧
      (a'.s.r 1).toNat = (a.s.r 1).toNat / w ∧
      a'.h = a.h ∧ a'.hb = a.hb ∧ a'.sp = a.sp ∧ a'.s.lr = a.s.lr ∧ a'.s.stk = a.s.stk := by
  rcases hsh with rfl | rfl | rfl
  · have : w = 1 := by simpa using hw.symm
    subst this
    exact ⟨a, Steps3.refl _, by simp [shiftBlk, hpc], rfl, by simp, rfl, rfl, rfl, rfl, rfl⟩
  · have : w = 4 := by omega
    subst this
    refine ⟨step3 (I3.lsrI 1 1 2) a, go1 _ q hpc (by simpa [shiftBlk] using hS 0 _ (by simp [shiftBlk])), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [shiftBlk, step3, hpc]
    · simp [step3, St.set]
    · simp [step3, St.set, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    · simp [step3]
    · simp [step3]
    · simp [step3]
    · simp [step3]
  · have : w = 8 := by omega
    subst this
    refine ⟨step3 (I3.lsrI 1 1 3) a, go1 _ q hpc (by simpa [shiftBlk] using hS 0 _ (by simp [shiftBlk])), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [shiftBlk, step3, hpc]
    · simp [step3, St.set]
    · simp [step3, St.set, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    · simp [step3]
    · simp [step3]
    · simp [step3]
    · simp [step3]

theorem build_okQ (S : Nat → Prop) (M0 : Nat → W) (P : Array I3) (sh w tot scur sdest slim cap : Nat) (Fr : Nat → Prop) (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop) (Tmp : Nat → Prop) (hw : 2 ^ sh = w) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3)
    (items : List BIt) (b : Nat)
    (hE : EnvOn Env P b (b + (buildCode sh tot scur sdest slim cap items).size))
    (hP : ∀ k z, (buildCode sh tot scur sdest slim cap items)[k]? = some z → P[b + k]? = some z)
    (hL : ∀ it ∈ items, LdOkQ S M0 it)
    (hSS : ∀ k, S k → k ≠ tot ∧ k ≠ scur ∧ k ≠ sdest ∧ k ≠ slim ∧ k ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k ≠ c0 ∧ k ≠ c1))
    (hTmb : ∀ j, Tmp j → j ≠ tot ∧ j ≠ scur ∧ j ≠ sdest ∧ j ≠ slim ∧ j ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → j ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, S k → j ≠ k))
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest)
    (hcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot ∧ cc ≠ scur ∧ cc ≠ slim ∧ cc ≠ sdest)
    (hcapc : cap ≠ tot ∧ cap ≠ scur ∧ cap ≠ slim ∧ cap ≠ sdest)
    (hcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ cap)
    (hcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ cap ∧ c1 ≠ cap)
    (hCO : ∀ it ∈ items, CallOkT sh scur cap Fr Tmp S M0 Env Pr it)
    (hob : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ob.length = r * 2 ^ sh)
    (hFs : ∀ ld s l, BIt.str ld s l ∈ items → ∀ j, j < l.toNat * w → ¬ Fr (s.toNat + j))
    (hFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → ∀ k, en - 21 ≤ k → k < en → ¬ Fr k)
    (hnd : (ccs items).Nodup)
    (hit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot)
    (his : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ scur ∧ c1 ≠ scur)
    (hil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ slim ∧ c1 ≠ slim)
    (hid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ sdest ∧ c1 ≠ sdest)
    (hen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → 21 ≤ en ∧ en < 2 ^ 63)
    (hdj : IntDisj items)
    (x : HSt) (hpc : x.s.pc = b) (hxS : ∀ k, S k → x.s.m k = M0 k)
    (hrK : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → r ≤ (x.s.m slim).toNat - cnt items)
    (hFd : ∀ j, j < tw items * w → ¬ Fr ((x.s.m sdest).toNat + j))
    (hFc : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → ¬ Fr k ∧ ∀ j, j < tw items * w → k ≠ (x.s.m sdest).toNat + j)
    (hsr : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → hbUpd items x.hb k = v)
    (hPr : ∀ D, (x.s.m sdest).toNat ≤ D → D ≤ (x.s.m sdest).toNat + tw items * w → Pr D)
    (hD : (x.s.m sdest).toNat + (tw items + 1) * w < 2 ^ 64)
    (hdis : ∀ ld s l, BIt.str ld s l ∈ items → s.toNat + l.toNat * w < 2 ^ 64 ∧
        ((x.s.m sdest).toNat + tw items * w ≤ s.toNat ∨ s.toNat + l.toNat * w ≤ (x.s.m sdest).toNat))
    (hfr : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items →
        (x.s.m sdest).toNat + tw items * w ≤ en - 21 ∨ en ≤ (x.s.m sdest).toNat)
    (hsb : ∀ ld s l, BIt.str ld s l ∈ items → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ items →
        s.toNat + l.toNat * w ≤ en - 21 ∨ en ≤ s.toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (buildCode sh tot scur sdest slim cap items).size ∧
      (cnt items ≤ (x.s.m slim).toNat → y.s.r 0 = x.s.m sdest ∧ (y.s.r 1).toNat = tw items ∧
        (∀ j, j < tw items * w → (outB sh x.hb items)[j]? = some (y.hb ((x.s.m sdest).toNat + j))) ∧
        (∀ k, (∀ j, j < tw items * w → k ≠ (x.s.m sdest).toNat + j) → ¬ Fr k → y.hb k = hbUpd items x.hb k)) ∧
      ((x.s.m slim).toNat < cnt items → y.s.r 0 = 0 ∧ y.s.r 1 = 0 ∧ y.hb = hbUpd items x.hb) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  have hw0 : 0 < w := by rw [← hw]; exact Nat.two_pow_pos sh
  have hrd : w ≤ 8 := by rcases hsh with h | h | h <;> subst h <;> omega
  obtain ⟨htS, htD, hcS, hcD⟩ := hcell
  have hcle : tw items ≤ tw items * w := Nat.le_mul_of_pos_right _ hw0
  have hmul : (tw items + 1) * w = tw items * w + w := by rw [Nat.add_mul]; simp
  have hcnt64 : cnt items < 2 ^ 64 := by have := cnt_le_tw items; omega
  have hcsz : (buildCode sh tot scur sdest slim cap items).size = (cntCode tot items).size + (wrCode sh scur items).size + (shiftBlk sh).size + 14 + (capBlk cap items).size := by
    simp [buildCode]; omega
  unfold buildCode at hP
  obtain ⟨hA, h1⟩ := hP_split hP
  obtain ⟨hC, h2⟩ := hP_split h1
  obtain ⟨hF, h3⟩ := hP_split h2
  obtain ⟨hX, h3b⟩ := hP_split h3
  obtain ⟨hPre, h4⟩ := hP_split h3b
  obtain ⟨hW, h5⟩ := hP_split h4
  obtain ⟨hR, h6⟩ := hP_split h5
  obtain ⟨hS, hT⟩ := hP_split h6
  simp only [List.size_toArray, List.length_cons, List.length_nil] at h1 h2 h3 h3b h4 h5 h6 hT hC hF hX hPre hW hR hS
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = (cntCode tot items).size := ⟨_, rfl⟩
  obtain ⟨ws, hws⟩ : ∃ ws, ws = (wrCode sh scur items).size := ⟨_, rfl⟩
  obtain ⟨ss, hss⟩ : ∃ ss, ss = (shiftBlk sh).size := ⟨_, rfl⟩
  obtain ⟨es, hes⟩ : ∃ es, es = (capBlk cap items).size := ⟨_, rfl⟩
  rw [← hcs, ← hws, ← hss, ← hes] at hcsz
  -- 初期化
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step3 (bb (I.movi 9 0)) x := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = step3 (bb (I.str 9 tot)) u1 := ⟨_, rfl⟩
  have pu1 : u1.s.pc = b + 1 := by simp [hu1, step3, bb, step2, step, hpc]
  have g1 : Steps3 P x u1 := by
    rw [hu1]; exact Steps3.go' (bb (I.movi 9 0)) b hpc (by simpa using hA 0 _ (by simp)) (Steps3.refl _)
  have g2 : Steps3 P u1 u2 := by
    rw [hu2]; exact Steps3.go' (bb (I.str 9 tot)) (b + 1) pu1 (by simpa using hA 1 _ (by simp)) (Steps3.refl _)
  have gi : Steps3 P x u2 := g1.trans g2
  have pu2 : u2.s.pc = b + 2 := by simp [hu2, step3, bb, step2, step, hu1, hpc]
  have u2m : u2.s.m = fun i => if i = tot then 0 else x.s.m i := by
    funext i; simp [hu2, hu1, step3, bb, step2, step, St.set]
  have u2f : u2.h = x.h ∧ u2.hb = x.hb ∧ u2.sp = x.sp ∧ u2.s.lr = x.s.lr ∧ u2.s.stk = x.s.stk := by
    simp [hu2, hu1, step3, bb, step2, step]
  have u2tot : u2.s.m tot = 0 := by rw [u2m]; simp
  obtain ⟨y, gy, py, ty, my, yh, yhb, ysp, ylr, ystk⟩ := cnt_okQ S M0 tot P items (b + 2)
    (fun k z hk => at_pc (hC k z hk) (by omega)) hL (fun k hk => ⟨(hSS k hk).1, (hSS k hk).2.2.2.2.2.1, (hSS k hk).2.2.2.2.2.2⟩) (fun ld cc c h => (hcc ld cc c h).1)
    (fun ld c0 c1 en n h => ⟨(hit ld c0 c1 en n h).1, (hit ld c0 c1 en n h).2, (hen ld c0 c1 en n h).1, (hen ld c0 c1 en n h).2⟩) u2 pu2
    (fun k hk => by rw [u2m]; simp [(hSS k hk).1, hxS k hk])
    (by rw [u2tot]; simp; omega)
  rw [← hcs] at py
  rw [← hws, ← hss, ← hes] at hF
  have ty' : (y.s.m tot).toNat = cnt items := by rw [ty, u2tot]; simp
  have hyS : ∀ k, S k → y.s.m k = M0 k := fun k hk => by
    rw [my k (hSS k hk).1, ccUpd_other items _ k (ccs_notin items k (fun ld cc c h => Ne.symm ((hSS k hk).2.2.2.2.2.1 ld cc c h)) (fun ld c0 c1 en n h => ⟨Ne.symm ((hSS k hk).2.2.2.2.2.2 ld c0 c1 en n h).1, Ne.symm ((hSS k hk).2.2.2.2.2.2 ld c0 c1 en n h).2⟩)), u2m]
    simp [(hSS k hk).1, hxS k hk]
  have hslim : y.s.m slim = x.s.m slim := by
    rw [my slim (Ne.symm htS), ccUpd_other items _ slim (ccs_notin items slim (fun ld cc c h => (hcc ld cc c h).2.2.1) (fun ld c0 c1 en n h => hil ld c0 c1 en n h)), u2m]
    simp [Ne.symm htS]
  have hsd : y.s.m sdest = x.s.m sdest := by
    rw [my sdest (Ne.symm htD), ccUpd_other items _ sdest (ccs_notin items sdest (fun ld cc c h => (hcc ld cc c h).2.2.2) (fun ld c0 c1 en n h => hid ld c0 c1 en n h)), u2m]
    simp [Ne.symm htD]
  have hccv : ∀ ld cc c, BIt.chr ld cc c ∈ items → y.s.m cc = c := fun ld cc c h => by
    rw [my cc (hcc ld cc c h).1, ccUpd_chr items hnd _ ld cc c h]
  have yhb' : y.hb = hbUpd items x.hb := by rw [yhb, u2f.2.1]
  have yh' : y.h = x.h := by rw [yh]; exact u2f.1
  have ysp' : y.sp = x.sp := by rw [ysp]; exact u2f.2.2.1
  have ylr' : y.s.lr = x.s.lr := by rw [ylr]; exact u2f.2.2.2.1
  have ystk' : y.s.stk = x.s.stk := by rw [ystk]; exact u2f.2.2.2.2
  obtain ⟨v1, hv1⟩ : ∃ v, v = step3 (bb (I.ldr 9 tot)) y := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v, v = step3 (bb (I.ldr 10 slim)) v1 := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ v, v = step3 (I3.cmpH 9 10) v2 := ⟨_, rfl⟩
  have pv1 : v1.s.pc = b + 2 + cs + 1 := by simp [hv1, step3, bb, step2, step, py]
  have pv2 : v2.s.pc = b + 2 + cs + 2 := by simp [hv2, step3, bb, step2, step, pv1]
  have pv3 : v3.s.pc = b + 2 + cs + 3 := by simp [hv3, step3, bb, step2, step, pv2]
  have gv : Steps3 P y v3 := by
    have a1 : Steps3 P y v1 := by rw [hv1]; exact go1 _ _ py (at_pc (hF 0 _ (by simp)) (by omega))
    have a2 : Steps3 P v1 v2 := by rw [hv2]; exact go1 _ _ pv1 (at_pc (hF 1 _ (by simp)) (by omega))
    have a3 : Steps3 P v2 v3 := by rw [hv3]; exact go1 _ _ pv2 (at_pc (hF 2 _ (by simp)) (by omega))
    exact a1.trans (a2.trans a3)
  have cv3 : v3.c = decide ((x.s.m slim).toNat < cnt items) := by
    simp [hv3, hv2, hv1, step3, bb, step2, step, St.set, hslim, ty']
  have v3f : v3.s.m = y.s.m ∧ v3.h = y.h ∧ v3.hb = y.hb ∧ v3.sp = y.sp ∧ v3.s.lr = y.s.lr ∧ v3.s.stk = y.s.stk := by
    simp [hv3, hv2, hv1, step3, bb, step2, step]
  by_cases hfit : cnt items ≤ (x.s.m slim).toNat
  · have c3 : v3.c = false := by rw [cv3]; simp; omega
    obtain ⟨v4, hv4⟩ : ∃ v, v = step3 (I3.bhi (ws + ss + 7 + es)) v3 := ⟨_, rfl⟩
    have r9 : v3.s.r 9 = y.s.m tot := by simp [hv3, hv2, hv1, step3, bb, step2, step, St.set]
    have r10 : v3.s.r 10 = y.s.m slim := by simp [hv3, hv2, hv1, step3, bb, step2, step, St.set]
    have pv4 : v4.s.pc = b + 2 + cs + 4 := by simp [hv4, step3, c3, pv3]
    have v4s : v4.s.r 9 = v3.s.r 9 ∧ v4.s.r 10 = v3.s.r 10 ∧ v4.s.m = v3.s.m ∧ v4.h = v3.h ∧ v4.hb = v3.hb ∧ v4.sp = v3.sp ∧ v4.s.lr = v3.s.lr ∧ v4.s.stk = v3.s.stk := by
      simp [hv4, step3, c3]
    obtain ⟨e4, ge4, pe4, me4, capv, fh, fhb, fsp, flr, fstk⟩ : ∃ e4 : HSt, Steps3 P v4 e4 ∧ e4.s.pc = b + 2 + cs + 4 + es ∧
        (∀ j, j ≠ cap → e4.s.m j = v3.s.m j) ∧ (hasCall items = true → (e4.s.m cap).toNat = (x.s.m slim).toNat - cnt items) ∧
        e4.h = v3.h ∧ e4.hb = v3.hb ∧ e4.sp = v3.sp ∧ e4.s.lr = v3.s.lr ∧ e4.s.stk = v3.s.stk := by
      by_cases hc : hasCall items = true
      · have hes2 : es = 2 := by rw [hes]; simp [capBlk, hc]
        obtain ⟨e1, he1⟩ : ∃ v, v = step3 (I3.subR 10 10 9) v4 := ⟨_, rfl⟩
        obtain ⟨e2, he2⟩ : ∃ v, v = step3 (bb (I.str 10 cap)) e1 := ⟨_, rfl⟩
        have pe1 : e1.s.pc = b + 2 + cs + 5 := by simp [he1, step3, bb, step2, step, pv4]
        have pe2 : e2.s.pc = b + 2 + cs + 6 := by simp [he2, step3, bb, step2, step, pe1]
        have a1 : Steps3 P v4 e1 := by rw [he1]; exact go1 _ _ pv4 (at_pc (hX 0 _ (by simp [capBlk, hc])) (by omega))
        have a2 : Steps3 P e1 e2 := by rw [he2]; exact go1 _ _ pe1 (at_pc (hX 1 _ (by simp [capBlk, hc])) (by omega))
        refine ⟨e2, a1.trans a2, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          simp [he2, he1, step3, bb, step2, step, St.set, hj, v4s.2.2.1]
        · intro _
          have e : e2.s.m cap = y.s.m slim - y.s.m tot := by
            simp [he2, he1, step3, bb, step2, step, St.set, v4s.1, v4s.2.1, r9, r10]
          rw [e, BitVec.toNat_sub, hslim, ty']
          have := (x.s.m slim).isLt
          omega
        all_goals simp [he2, he1, step3, bb, step2, step, v4s.2.2.2.1, v4s.2.2.2.2.1, v4s.2.2.2.2.2.1, v4s.2.2.2.2.2.2.1, v4s.2.2.2.2.2.2.2]
      · have hes0 : es = 0 := by rw [hes]; simp [capBlk, hc]
        refine ⟨v4, Steps3.refl _, by omega, fun j _ => by rw [v4s.2.2.1], fun h => absurd h hc, ?_, ?_, ?_, ?_, ?_⟩
        · exact v4s.2.2.2.1
        · exact v4s.2.2.2.2.1
        · exact v4s.2.2.2.2.2.1
        · exact v4s.2.2.2.2.2.2.1
        · exact v4s.2.2.2.2.2.2.2
    obtain ⟨v5, hv5⟩ : ∃ v, v = step3 (bb (I.ldr 9 sdest)) e4 := ⟨_, rfl⟩
    obtain ⟨v6, hv6⟩ : ∃ v, v = step3 (bb (I.str 9 scur)) v5 := ⟨_, rfl⟩
    have pv5 : v5.s.pc = b + 2 + cs + 5 + es := by simp [hv5, step3, bb, step2, step, pe4]; omega
    have pv6 : v6.s.pc = b + 2 + cs + 6 + es := by simp [hv6, step3, bb, step2, step, pv5]; omega
    have g4 : Steps3 P v3 v6 := by
      have a1 : Steps3 P v3 v4 := by rw [hv4]; exact go1 _ _ pv3 (at_pc (hF 3 _ (by simp)) (by omega))
      have a2 : Steps3 P e4 v5 := by rw [hv5]; exact go1 _ _ pe4 (at_pc (hPre 0 _ (by simp)) (by omega))
      have a3 : Steps3 P v5 v6 := by rw [hv6]; exact go1 _ _ pv5 (at_pc (hPre 1 _ (by simp)) (by omega))
      exact a1.trans (ge4.trans (a2.trans a3))
    have e4sd : e4.s.m sdest = x.s.m sdest := by rw [me4 sdest (Ne.symm hcapc.2.2.2), v3f.1, hsd]
    have v6m : ∀ j, j ≠ cap → v6.s.m j = if j = scur then x.s.m sdest else y.s.m j := by
      intro j hj
      by_cases hjs : j = scur
      · simp [hv6, hv5, step3, bb, step2, step, St.set, hjs, e4sd]
      · simp [hv6, hv5, step3, bb, step2, step, St.set, hjs, me4 j hj, v3f.1]
    have v6cap : v6.s.m cap = e4.s.m cap := by
      simp [hv6, hv5, step3, bb, step2, step, St.set, hcapc.2.1]
    have v6f : v6.h = x.h ∧ v6.hb = hbUpd items x.hb ∧ v6.sp = x.sp ∧ v6.s.lr = x.s.lr ∧ v6.s.stk = x.s.stk := by
      simp [hv6, hv5, step3, bb, step2, step, fh, fhb, fsp, flr, fstk, v3f.2.1, v3f.2.2.1, v3f.2.2.2.1, v3f.2.2.2.2.1, v3f.2.2.2.2.2,
        yh', yhb', ysp', ylr', ystk']
    have hcc6 : ∀ ld cc c, BIt.chr ld cc c ∈ items → v6.s.m cc = c := fun ld cc c h => by
      rw [v6m cc (hcapcc ld cc c h), if_neg (hcc ld cc c h).2.1, hccv ld cc c h]
    have hD0 : (v6.s.m scur).toNat = (x.s.m sdest).toNat := by rw [v6m scur hcapc.2.1.symm, if_pos rfl]
    have hIC6 : IntCtx scur v6 items := by
      intro ld c0 c1 en n hm
      have hc := ccUpd_int items hnd u2.s.m ld c0 c1 en n hm
      have h0 := hit ld c0 c1 en n hm
      have h1 := his ld c0 c1 en n hm
      have hh := hen ld c0 c1 en n hm
      refine ⟨h1.1, h1.2, hh.1, hh.2, ?_, ?_, ?_⟩
      · rw [v6m c0 (hcapi ld c0 c1 en n hm).1, if_neg h1.1, my c0 h0.1, hc.1]
      · rw [v6m c1 (hcapi ld c0 c1 en n hm).2, if_neg h1.2, my c1 h0.2, hc.2]
      · intro j hj
        rw [v6f.2.1]
        exact hbUpd_buf items hdj (fun ld c0 c1 en n h => (hen ld c0 c1 en n h).1) x.hb ld c0 c1 en n hm j hj
    have hsrcB : ∀ ld s l, BIt.str ld s l ∈ items → ∀ j, j < l.toNat * 2 ^ sh → hbUpd items x.hb (s.toNat + j) = x.hb (s.toNat + j) := by
      intro ld s l hm j hj
      rw [hw] at hj
      apply hbUpd_other
      intro ld' c0 c1 en n hm'
      have := hsb ld s l hm ld' c0 c1 en n hm'
      have hh := hen ld' c0 c1 en n hm'
      omega
    obtain ⟨z, gz, pz, mz, mz', ozb, ozo, zh, zsp, zstk⟩ := wr_okQ S M0 P sh w scur hw hw0 hrd hsh cap hcapc.2.1 Fr Env Pr Tmp items (b + 2 + cs + 6 + es)
      (EnvOn_mono Env P b (b + (buildCode sh tot scur sdest slim cap items).size) (b + 2 + cs + 6 + es) (b + 2 + cs + 6 + es + (wrCode sh scur items).size) hE (by omega) (by omega))
      (fun k q hk => at_pc (hW k q hk) (by omega)) hL (fun k hk => (hSS k hk).2.1)
      (fun j hj => ⟨(hTmb j hj).2.1, (hTmb j hj).2.2.2.2.1, (hTmb j hj).2.2.2.2.2.1, (hTmb j hj).2.2.2.2.2.2.1, (hTmb j hj).2.2.2.2.2.2.2⟩) (fun ld cc c h => (hcc ld cc c h).2.1) v6 pv6
      (fun k hk => by rw [v6m k (hSS k hk).2.2.2.2.1, if_neg (hSS k hk).2.1, hyS k hk]) hcc6
      (by rw [hD0]; exact hD)
      (fun ld s l hm => by have := hdis ld s l hm; rw [hD0]; exact this)
      ⟨hCO, fun cl r ob sr hm => ⟨⟨by rw [v6cap, capv (hasCall_of_mem items cl r ob sr hm)]; exact hrK cl r ob sr hm, hob cl r ob sr hm⟩,
        fun k v hv => by rw [v6f.2.1]; exact hsr cl r ob sr hm k v hv⟩⟩
      hIC6 (fun ld c0 c1 en n hm => by rw [hD0]; exact hfr ld c0 c1 en n hm) hFs hFi (fun j hj => by rw [hD0]; exact hFd j hj)
      (fun cl r ob sr hm k v hv => ⟨(hFc cl r ob sr hm k v hv).1, fun j hj => by rw [hD0]; exact (hFc cl r ob sr hm k v hv).2 j hj⟩)
      (fun D h1 h2 => hPr D (by rw [hD0] at h1; exact h1) (by rw [hD0] at h2; exact h2))
    rw [← hws] at pz
    rw [hD0] at mz ozb ozo
    rw [v6f.2.1, outB_congr sh x.hb (hbUpd items x.hb) items hsrcB] at ozb
    have zsd : z.s.m sdest = x.s.m sdest := by rw [mz' sdest hcD.symm (fun hT => (hTmb sdest hT).2.2.1 rfl), v6m sdest (Ne.symm hcapc.2.2.2), if_neg hcD.symm, hsd]
    obtain ⟨w1, hw1⟩ : ∃ v, v = step3 (bb (I.ldr 0 sdest)) z := ⟨_, rfl⟩
    obtain ⟨w2, hw2⟩ : ∃ v, v = step3 (bb (I.ldr 1 scur)) w1 := ⟨_, rfl⟩
    obtain ⟨w3, hw3⟩ : ∃ v, v = step3 (I3.subR 1 1 0) w2 := ⟨_, rfl⟩
    have pw1 : w1.s.pc = b + 2 + cs + 6 + es + ws + 1 := by simp [hw1, step3, bb, step2, step, pz]
    have pw2 : w2.s.pc = b + 2 + cs + 6 + es + ws + 2 := by simp [hw2, step3, bb, step2, step, pw1]
    have pw3 : w3.s.pc = b + 2 + cs + 6 + es + ws + 3 := by simp [hw3, step3, bb, step2, step, pw2]
    have gw : Steps3 P z w3 := by
      have a1 : Steps3 P z w1 := by rw [hw1]; exact go1 _ _ pz (at_pc (hR 0 _ (by simp)) (by omega))
      have a2 : Steps3 P w1 w2 := by rw [hw2]; exact go1 _ _ pw1 (at_pc (hR 1 _ (by simp)) (by omega))
      have a3 : Steps3 P w2 w3 := by rw [hw3]; exact go1 _ _ pw2 (at_pc (hR 2 _ (by simp)) (by omega))
      exact a1.trans (a2.trans a3)
    have w3r0 : w3.s.r 0 = x.s.m sdest := by
      simp [hw3, hw2, hw1, step3, bb, step2, step, St.set, zsd]
    have w3r1 : (w3.s.r 1).toNat = tw items * w := by
      have e : w3.s.r 1 = z.s.m scur - x.s.m sdest := by
        simp [hw3, hw2, hw1, step3, bb, step2, step, St.set, zsd]
      rw [e, BitVec.toNat_sub, mz]
      have := (x.s.m sdest).isLt
      omega
    have w3f : w3.h = z.h ∧ w3.hb = z.hb ∧ w3.sp = z.sp ∧ w3.s.lr = z.s.lr ∧ w3.s.stk = z.s.stk := by
      simp [hw3, hw2, hw1, step3, bb, step2, step]
    obtain ⟨a', ga, pa, ar0, ar1, ah, ahb, asp, alr, astk⟩ := shift_ok P sh w hw hsh (b + 2 + cs + 6 + es + ws + 3)
      (fun k q hk => at_pc (hS k q hk) (by omega)) w3 pw3
    rw [← hss] at pa
    obtain ⟨fin, hfin⟩ : ∃ v, v = step3 (bb (I.b 3)) a' := ⟨_, rfl⟩
    have gf : Steps3 P a' fin := by
      rw [hfin]; exact go1 _ _ (by omega) (at_pc (hT 0 _ (by simp)) (by omega))
    have pfin : fin.s.pc = b + (cs + ws + ss + 14 + es) := by
      simp [hfin, step3, bb, step2, step, pa]; omega
    have ffin : fin.s.r = a'.s.r ∧ fin.h = a'.h ∧ fin.hb = a'.hb ∧ fin.sp = a'.sp ∧ fin.s.lr = a'.s.lr ∧ fin.s.stk = a'.s.stk := by
      simp [hfin, step3, bb, step2, step]
    refine ⟨fin, gi.trans (gy.trans (gv.trans (g4.trans (gz.trans (gw.trans (ga.trans gf)))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pfin, hcsz]
    · intro _
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ffin.1, ar0, w3r0]
      · rw [ffin.1, ar1, w3r1]; exact Nat.mul_div_cancel _ hw0
      · intro j hj
        rw [ffin.2.2.1, ahb, w3f.2.1]
        have := ozb j hj
        rw [← hD0] at this ⊢
        exact this
      · intro k hk hFk
        rw [ffin.2.2.1, ahb, w3f.2.1, ozo k hk hFk, v6f.2.1]
    · intro h; omega
    · rw [ffin.2.1, ah, w3f.1, zh, v6f.1]
    · rw [ffin.2.2.2.1, asp, w3f.2.2.1, zsp, v6f.2.2.1]
    · rw [ffin.2.2.2.2.2, astk, w3f.2.2.2.2, zstk, v6f.2.2.2.2]
  · have c3 : v3.c = true := by rw [cv3]; simp; omega
    obtain ⟨v4, hv4⟩ : ∃ v, v = step3 (I3.bhi (ws + ss + 7 + es)) v3 := ⟨_, rfl⟩
    obtain ⟨v5, hv5⟩ : ∃ v, v = step3 (bb (I.movi 0 0)) v4 := ⟨_, rfl⟩
    obtain ⟨v6, hv6⟩ : ∃ v, v = step3 (bb (I.movi 1 0)) v5 := ⟨_, rfl⟩
    have pv4 : v4.s.pc = b + 2 + cs + 3 + (ws + ss + 7 + es) := by simp [hv4, step3, c3, pv3]
    have pv5 : v5.s.pc = b + 2 + cs + 3 + (ws + ss + 7 + es) + 1 := by simp [hv5, step3, bb, step2, step, pv4]
    have pv6 : v6.s.pc = b + 2 + cs + 3 + (ws + ss + 7 + es) + 2 := by simp [hv6, step3, bb, step2, step, pv5]
    have g4 : Steps3 P v3 v6 := by
      have a1 : Steps3 P v3 v4 := by rw [hv4]; exact go1 _ _ pv3 (at_pc (hF 3 _ (by simp)) (by omega))
      have a2 : Steps3 P v4 v5 := by rw [hv5]; exact go1 _ _ pv4 (at_pc (hT 1 _ (by simp)) (by omega))
      have a3 : Steps3 P v5 v6 := by rw [hv6]; exact go1 _ _ pv5 (at_pc (hT 2 _ (by simp)) (by omega))
      exact a1.trans (a2.trans a3)
    have v6r : v6.s.r 0 = 0 ∧ v6.s.r 1 = 0 := by
      simp [hv6, hv5, hv4, step3, bb, step2, step, St.set, c3]
    have v6f : v6.h = x.h ∧ v6.hb = hbUpd items x.hb ∧ v6.sp = x.sp ∧ v6.s.lr = x.s.lr ∧ v6.s.stk = x.s.stk := by
      simp [hv6, hv5, hv4, step3, bb, step2, step, c3, v3f.2.1, v3f.2.2.1, v3f.2.2.2.1, v3f.2.2.2.2.1, v3f.2.2.2.2.2,
        yh', yhb', ysp', ylr', ystk']
    refine ⟨v6, gi.trans (gy.trans (gv.trans g4)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pv6, hcsz]; omega
    · intro h; omega
    · intro _; exact ⟨v6r.1, v6r.2, v6f.2.1⟩
    · exact v6f.1
    · exact v6f.2.2.1
    · exact v6f.2.2.2.2




/-- `mov sp, x29`(エピローグ): `sp` が `x29` の値(枠の底)に戻る。ほかの `r`・`m`・`h`・`hb`・`lr`・`stk` は変わらない -/
theorem epi_ok (P : Array I3) (fin : HSt) (b : Nat) (hpc : fin.s.pc = b) (hP : P[b]? = some (I3.spMov 29)) :
    ∃ z : HSt, Steps3 P fin z ∧ z.s.pc = b + 1 ∧ z.sp = fin.s.r 29 ∧ z.s.r = fin.s.r ∧ z.s.m = fin.s.m ∧ z.h = fin.h ∧
      z.hb = fin.hb ∧ z.s.lr = fin.s.lr ∧ z.s.stk = fin.s.stk := by
  refine ⟨step3 (I3.spMov 29) fin, Steps3.go' _ b hpc hP (Steps3.refl _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [step3, hpc]

/-- 呼ばれる関数の全体: `enter`・前処理(仮引数の `str` など)・本体・`leave`・`ret` -/
def fnFrame (pre body : Array I3) : Array I3 :=
  #[I3.base I2.enter] ++ (pre ++ (body ++ #[I3.base I2.leave, I3.base I2.ret]))

/-- 呼び元の命令列: 引数の評価・`x8`(置き場)・`x15`(入る個数)・`bl` -/
def callSite (args : Array I3) (scur cap : Nat) (t : Int) : Array I3 :=
  args ++ #[bb (I.ldr 8 scur), bb (I.ldr 15 cap), I3.base (I2.bl t)]

/-- 呼び先の在り処(呼びの位置 `b` ごと): 関数の全体が `g` に載り、位置 `b` に呼び元の命令列があるなら、その `bl` は `g` に飛ぶ。
呼びの位置ごとに言うので、別の場所に同じ命令列(同じ相対距離)があっても、その呼びには関係しない -/
def FnEnv (args pre body : Array I3) (scur cap : Nat) (t : Int) (g : Nat) (P : Array I3) (b : Nat) : Prop :=
  (∀ k z, (fnFrame pre body)[k]? = some z → P[g + k]? = some z) ∧
  ((∀ k z, (callSite args scur cap t)[k]? = some z → P[b + k]? = some z) →
    (Int.ofNat (b + args.size + 2) + t).toNat = g)

/-- 全体の並び(配置)から `FnEnv` を得る: 関数の全体が `g` にあり、呼び元の命令列の位置 `b0` と `bl` の相対距離 `t` が
実際のラベル解決の値 `t = g - (b0 + args.size + 2)` なら、位置 `b0` で `FnEnv` が成り立つ。
`b0` 以外の位置に同じ命令列があるかどうかは関係しない(`FnEnvOn_of_layout` は範囲の中で `b0` だけと言う) -/
theorem FnEnv_of_layout (args pre body : Array I3) (scur cap : Nat) (t : Int) (g b0 : Nat) (P : Array I3)
    (hF : ∀ k z, (fnFrame pre body)[k]? = some z → P[g + k]? = some z)
    (ht : t = (g : Int) - ((b0 + args.size + 2 : Nat) : Int)) :
    FnEnv args pre body scur cap t g P b0 := by
  refine ⟨hF, fun _ => ?_⟩
  have : Int.ofNat (b0 + args.size + 2) = ((b0 + args.size + 2 : Nat) : Int) := rfl
  rw [this, ht]
  omega

/-- 範囲 `[lo, hi)` の中で呼び元の命令列が置かれているのが `b0` だけなら、範囲全体で `FnEnv` が成り立つ -/
theorem FnEnvOn_of_layout (args pre body : Array I3) (scur cap : Nat) (t : Int) (g b0 : Nat) (P : Array I3)
    (hF : ∀ k z, (fnFrame pre body)[k]? = some z → P[g + k]? = some z)
    (ht : t = (g : Int) - ((b0 + args.size + 2 : Nat) : Int)) (lo hi : Nat)
    (huniq : ∀ b, lo ≤ b → b < hi → (∀ k z, (callSite args scur cap t)[k]? = some z → P[b + k]? = some z) → b = b0) :
    EnvOn (FnEnv args pre body scur cap t g) P lo hi := by
  intro b h1 h2
  refine ⟨hF, fun hb => ?_⟩
  have e := huniq b h1 h2 hb
  cases e
  exact (FnEnv_of_layout args pre body scur cap t g _ P hF ht).2 hb

/-- 再帰の呼びの契約(深さについての帰納法): 呼び先の本体が自分を呼ぶとき、深さ `d` の呼びの契約 `CallOkT … (Pr d) (it d)` は、
それより浅い呼び(`d' < d`)の契約から出る(`hstep`)。`hstep` は `callNestQ_ok` が、内側の呼びの契約 `hCO` から外側の呼びの契約を導く形そのもの
(内側の `Pr`・`it` が `Pr d'`・`it d'`、外側が `Pr d`・`it d`)。`Pr d` は「深さ `d` 以下で止まる」入力の条件にあたり、
`hbase` のように最も浅い所は内側の呼びを使わない。これで、再帰の呼びの契約は `hstep` を示せば全部の深さで成り立つ。 -/
theorem callRec_ok (sh scur cap : Nat) (Fr Tmp S : Nat → Prop) (M0 : Nat → W) (Env : Array I3 → Nat → Prop)
    (Pr : Nat → Nat → Prop) (it : Nat → BIt)
    (hstep : ∀ d, (∀ d', d' < d → CallOkT sh scur cap Fr Tmp S M0 Env (Pr d') (it d')) →
      CallOkT sh scur cap Fr Tmp S M0 Env (Pr d) (it d)) :
    ∀ d, CallOkT sh scur cap Fr Tmp S M0 Env (Pr d) (it d) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih => exact hstep d ih

/-- 深さについて単調な `Pr`(`Pr d' → Pr d`、`d' ≤ d`)なら、深さ `d` の契約は `d' ≤ d` の入力にも使える(`CallOk_mono` の深さ版) -/
theorem callRec_mono (sh scur cap : Nat) (Fr Tmp S : Nat → Prop) (M0 : Nat → W) (Env : Array I3 → Nat → Prop)
    (Pr : Nat → Nat → Prop) (it : BIt) (d d' : Nat) (hPr : ∀ m, Pr d' m → Pr d m)
    (h : CallOkT sh scur cap Fr Tmp S M0 Env (Pr d) it) :
    CallOkT sh scur cap Fr Tmp S M0 Env (Pr d') it := by
  cases it with
  | call cl r ob sr =>
      simp only [CallOkT] at h ⊢
      intro P b hE hP x hpc hPr' hsr hr hob hS
      exact h P b hE hP x hpc (hPr _ hPr') hsr hr hob hS
  | str ld s l => simp only [CallOkT]
  | chr ld cc c => simp only [CallOkT]
  | int ld c0 c1 en n => simp only [CallOkT]

/-! ### 分岐つきの呼び(`BIt.cond` は要らない)

再帰の本体は、最も浅い深さだけ内側の呼びを飛ばす。この飛ばしは新しい項の構成子ではなく、既存の呼びの項 `BIt.call cl r ob sr` の
`cl`(命令列)の中の `cbz` で書ける: `r`・`ob`・`sr` は深さごとの項の族 `it d` が元から持っているので、飛ばす深さは `r = 0` の項になる。
`condCall_ok` は、条件のセル `k0`(安定なセル。元の値 `M0 k0`)が 0 なら飛ばして `x1 = 0`(`r = 0`)で抜け、0 でなければ内側の呼びの契約へ渡す。 -/

/-- 分岐つきの呼びの命令列: 条件のセル `k0` を読み、`x1 := 0` を置いてから `cbz` で内側の呼びを飛ばす -/
def condCall (k0 : Nat) (inner : Array I3) : Array I3 :=
  #[bb (I.ldr 9 k0), bb (I.movi 1 0), I3.cbzI 9 (inner.size + 1)] ++ inner

theorem condCall_ok (sh scur cap : Nat) (Fr Tmp S : Nat → Prop) (M0 : Nat → W) (Env Env' : Array I3 → Nat → Prop)
    (Pr : Nat → Prop) (k0 : Nat) (hk0 : S k0) (inner : Array I3) (r : Nat) (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))
    (hEnv : ∀ P b, Env P b → (∀ k z, (condCall k0 inner)[k]? = some z → P[b + k]? = some z) → Env' P (b + 3))
    (hskip : M0 k0 = 0 → r = 0)
    (hcont : M0 k0 ≠ 0 → CallOkT sh scur cap Fr Tmp S M0 Env' Pr (BIt.call inner r ob sr)) :
    CallOkT sh scur cap Fr Tmp S M0 Env Pr (BIt.call (condCall k0 inner) r ob sr) := by
  intro P b hE hP x hpc hPr hsr hr hob hS
  have hp0 : P[b]? = some (bb (I.ldr 9 k0)) := by
    have := hP 0 (bb (I.ldr 9 k0)) (by unfold condCall; rw [Array.getElem?_append_left (by simp)]; rfl); simpa using this
  have hp1 : P[b + 1]? = some (bb (I.movi 1 0)) := by
    have := hP 1 (bb (I.movi 1 0)) (by unfold condCall; rw [Array.getElem?_append_left (by simp)]; rfl); simpa using this
  have hp2 : P[b + 2]? = some (I3.cbzI 9 (inner.size + 1)) := by
    have := hP 2 (I3.cbzI 9 (inner.size + 1)) (by unfold condCall; rw [Array.getElem?_append_left (by simp)]; rfl); simpa using this
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (bb (I.ldr 9 k0)) x := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (bb (I.movi 1 0)) x1 := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x3, x3 = step3 (I3.cbzI 9 (inner.size + 1)) x2 := ⟨_, rfl⟩
  have p1 : x1.s.pc = b + 1 := by rw [hx1]; simp [bb, step3, step2, step, hpc]
  have p2 : x2.s.pc = b + 2 := by rw [hx2]; simp [bb, step3, step2, step, p1]
  have g3 : Steps3 P x x3 := by
    refine Steps3.go' _ b hpc hp0 ?_
    rw [← hx1]
    refine Steps3.go' _ (b + 1) p1 hp1 ?_
    rw [← hx2]
    refine Steps3.go' _ (b + 2) p2 hp2 ?_
    rw [← hx3]; exact Steps3.refl _
  have r9 : x2.s.r 9 = x.s.m k0 := by rw [hx2, hx1]; simp [bb, step3, step2, step, St.set]
  have fm2 : x2.s.m = x.s.m := by rw [hx2, hx1]; rfl
  have fh2 : x2.h = x.h := by rw [hx2, hx1]; rfl
  have fb2 : x2.hb = x.hb := by rw [hx2, hx1]; rfl
  have fs2 : x2.sp = x.sp := by rw [hx2, hx1]; rfl
  have fk2 : x2.s.stk = x.s.stk := by rw [hx2, hx1]; rfl
  have r12 : x2.s.r 1 = 0 := by rw [hx2]; rfl
  by_cases hz : x.s.m k0 = 0
  · have hM : M0 k0 = 0 := by rw [← hS k0 hk0]; exact hz
    have hr0 := hskip hM
    subst hr0
    have e3 : x3 = { x2 with s := { x2.s with pc := x2.s.pc + (inner.size + 1) } } := by
      rw [hx3]; simp [step3, r9, hz]
    have pz : x3.s.pc = b + 3 + inner.size := by rw [e3]; simp [p2]; omega
    have r1 : x3.s.r 1 = 0 := by rw [e3]; exact r12
    have fm : x3.s.m = x.s.m := by rw [e3]; exact fm2
    have fh : x3.h = x.h := by rw [e3]; exact fh2
    have fb : x3.hb = x.hb := by rw [e3]; exact fb2
    have fs : x3.sp = x.sp := by rw [e3]; exact fs2
    have fk : x3.s.stk = x.s.stk := by rw [e3]; exact fk2
    refine ⟨x3, g3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [condCall, pz]; omega
    · simp [r1]
    · intro j hj; omega
    · intro k _ _; rw [fb]
    · intro j _; rw [fm]
    · exact fh
    · exact fs
    · exact fk
  · have hM : M0 k0 ≠ 0 := by rw [← hS k0 hk0]; exact hz
    have e3 : x3 = { x2 with s := { x2.s with pc := x2.s.pc + 1 } } := by
      rw [hx3]; simp only [step3]; rw [if_neg (by rw [r9]; exact hz)]
    have pn : x3.s.pc = b + 3 := by rw [e3]; simp [p2]
    have fm : x3.s.m = x.s.m := by rw [e3]; exact fm2
    have fh : x3.h = x.h := by rw [e3]; exact fh2
    have fb : x3.hb = x.hb := by rw [e3]; exact fb2
    have fs : x3.sp = x.sp := by rw [e3]; exact fs2
    have fk : x3.s.stk = x.s.stk := by rw [e3]; exact fk2
    obtain ⟨y, gy, ypc, yr1, yob, yhb, ym, yh, ysp, ystk⟩ := hcont hM P (b + 3) (hEnv P b hE hP)
      (fun k z hk => by have := hP (3 + k) z (by unfold condCall; rw [Array.getElem?_append_right (by simp)]; simpa using hk); simpa [Nat.add_assoc] using this)
      x3 pn (by rw [fm]; exact hPr) (fun k v h => by rw [fb]; exact hsr k v h) (by rw [fm]; exact hr) hob
      (fun k hk => by rw [fm]; exact hS k hk)
    refine ⟨y, g3.trans gy, ?_, yr1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [condCall, ypc]; omega
    · intro j hj; have := yob j hj; rw [fm] at this; exact this
    · intro k hk hF; have := yhb k (by rw [fm] at *; exact hk) hF; rw [this, fb]
    · intro j hj; have := ym j hj; rw [this, fm]
    · rw [yh, fh]
    · rw [ysp, fs]
    · rw [ystk, fk]

theorem callFnQ_ok (sh scur cap : Nat) (Fr : Nat → Prop) (Pr : Nat → Prop) (Tmp : Nat → Prop) (SC : Nat → Prop) (MC : Nat → W) (hTs : ¬ Tmp scur) (hTc : ¬ Tmp cap) (EnvIn : Array I3 → Nat → Prop) (RQ : W → W → Prop) (args pre body : Array I3) (t : Int) (g : Nat)
    (r : Nat) (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8)) (sdest slim : Nat) (Good : HSt → Prop)
    (hargs : ∀ (P : Array I3) (b : Nat), (∀ k z, args[k]? = some z → P[b + k]? = some z) →
      ∀ x : HSt, x.s.pc = b → (∀ k, SC k → x.s.m k = MC k) → ∃ x' : HSt, Steps3 P x x' ∧ x'.s.pc = b + args.size ∧ (∀ j, ¬ Tmp j → x'.s.m j = x.s.m j) ∧
        x'.h = x.h ∧ x'.hb = x.hb ∧ x'.sp = x.sp ∧ x'.s.stk = x.s.stk ∧ RQ (x'.s.r 0) (x'.s.r 1))
    (hpre : ∀ (P : Array I3), (∀ k z, pre[k]? = some z → P[g + 1 + k]? = some z) →
      ∀ x1 : HSt, x1.s.pc = g + 1 → x1.s.m = (fun _ => 0) → RQ (x1.s.r 0) (x1.s.r 1) → Pr (x1.s.r 8).toNat → r ≤ (x1.s.r 15).toNat → ∃ x2 : HSt, Steps3 P x1 x2 ∧ x2.s.pc = g + 1 + pre.size ∧
        x2.s.m sdest = x1.s.r 8 ∧ x2.s.m slim = x1.s.r 15 ∧ x2.hb = x1.hb ∧ x2.h = x1.h ∧ x2.sp = x1.sp ∧
        x2.s.stk = x1.s.stk ∧ Good x2)
    (hEI : ∀ P b, FnEnv args pre body scur cap t g P b → EnvOn EnvIn P (g + 1 + pre.size) (g + 1 + pre.size + body.size))
    (hbody : ∀ (P : Array I3), EnvOn EnvIn P (g + 1 + pre.size) (g + 1 + pre.size + body.size) → (∀ k z, body[k]? = some z → P[g + 1 + pre.size + k]? = some z) →
      ∀ x2 : HSt, x2.s.pc = g + 1 + pre.size → Good x2 → (∀ k v, sr k = some v → x2.hb k = v) →
        r ≤ (x2.s.m slim).toNat → ob.length = r * 2 ^ sh →
        ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + pre.size + body.size ∧ (y.s.r 1).toNat = r ∧
          (∀ j, j < r * 2 ^ sh → ob[j]? = some (y.hb ((x2.s.m sdest).toNat + j))) ∧
          (∀ k, (∀ j, j < r * 2 ^ sh → k ≠ (x2.s.m sdest).toNat + j) → ¬ Fr k → y.hb k = x2.hb k) ∧
          y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk) :
    CallOkT sh scur cap Fr Tmp SC MC (FnEnv args pre body scur cap t g) Pr (BIt.call (callSite args scur cap t) r ob sr) := by
  intro P b hEnv hcl x hpc hPrx hsr hr hob hSx
  obtain ⟨hG, hbl⟩ := hEnv
  have hcl' : ∀ k z, (args ++ #[bb (I.ldr 8 scur), bb (I.ldr 15 cap), I3.base (I2.bl t)])[k]? = some z → P[b + k]? = some z := hcl
  obtain ⟨hA, hT⟩ := hP_split hcl'
  obtain ⟨hE, hG2⟩ := hP_split hG
  obtain ⟨hPre, hG3⟩ := hP_split hG2
  obtain ⟨hBody, hG4⟩ := hP_split hG3
  have hg : (Int.ofNat (b + args.size + 2) + t).toNat = g := hbl hcl
  obtain ⟨x1, g1, p1, m1, h1, hb1, sp1, k1, hq1⟩ := hargs P b hA x hpc hSx
  obtain ⟨x2, hx2⟩ : ∃ v, v = step3 (bb (I.ldr 8 scur)) x1 := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ v, v = step3 (bb (I.ldr 15 cap)) x2 := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ v, v = step3 (I3.base (I2.bl t)) x3 := ⟨_, rfl⟩
  obtain ⟨x5, hx5⟩ : ∃ v, v = step3 (I3.base I2.enter) x4 := ⟨_, rfl⟩
  have p2 : x2.s.pc = b + args.size + 1 := by simp [hx2, bb, step3, step2, step, p1]
  have p3 : x3.s.pc = b + args.size + 2 := by simp [hx3, bb, step3, step2, step, p2]
  have p4 : x4.s.pc = g := by
    rw [← hg]; simp [hx4, step3, step2, p3]
  have p5 : x5.s.pc = g + 1 := by simp [hx5, step3, step2, p4]
  have gA : Steps3 P x x4 := by
    have a1 : Steps3 P x1 x2 := by rw [hx2]; exact go1 _ _ p1 (at_pc (hT 0 _ (by simp)) (by omega))
    have a2 : Steps3 P x2 x3 := by rw [hx3]; exact go1 _ _ p2 (at_pc (hT 1 _ (by simp)) (by omega))
    have a3 : Steps3 P x3 x4 := by rw [hx4]; exact go1 _ _ p3 (at_pc (hT 2 _ (by simp)) (by omega))
    exact g1.trans (a1.trans (a2.trans a3))
  have g45 : Steps3 P x4 x5 := by rw [hx5]; exact go1 _ _ p4 (at_pc (hE 0 _ (by simp)) (by omega))
  -- 値
  have r8 : x3.s.r 8 = x.s.m scur := by have := m1 scur hTs; simp [hx3, hx2, bb, step3, step2, step, St.set, this]
  have r15 : x3.s.r 15 = x.s.m cap := by have := m1 cap hTc; simp [hx3, hx2, bb, step3, step2, step, St.set, this]
  have f3 : x3.s.m = x1.s.m ∧ x3.h = x.h ∧ x3.hb = x.hb ∧ x3.sp = x.sp ∧ x3.s.stk = x.s.stk := by
    simp [hx3, hx2, bb, step3, step2, step, h1, hb1, sp1, k1]
  have r01 : x3.s.r 0 = x1.s.r 0 ∧ x3.s.r 1 = x1.s.r 1 := by
    simp [hx3, hx2, bb, step3, step2, step, St.set]
  have r01' : x4.s.r 0 = x1.s.r 0 ∧ x4.s.r 1 = x1.s.r 1 := by
    simp [hx4, step3, step2, r01]
  have f4 : x4.s.m = x1.s.m ∧ x4.h = x.h ∧ x4.hb = x.hb ∧ x4.sp = x.sp ∧ x4.s.stk = x.s.stk ∧ x4.s.r 8 = x.s.m scur ∧
      x4.s.r 15 = x.s.m cap ∧ x4.s.lr = b + args.size + 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx4, step3, step2, f3, r8, r15, p3] <;> omega
  have f5 : x5.s.m = (fun _ => 0) ∧ x5.h = x.h ∧ x5.hb = x.hb ∧ x5.sp = x.sp ∧ x5.s.stk = (x1.s.m, b + args.size + 3) :: x.s.stk ∧
      x5.s.r 8 = x.s.m scur ∧ x5.s.r 15 = x.s.m cap ∧ x5.s.r 0 = x1.s.r 0 ∧ x5.s.r 1 = x1.s.r 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx5, step3, step2, f4, r01']
  obtain ⟨x6, g56, p6, d6, s6, hb6, h6, sp6, k6, good⟩ := hpre P (fun k z hk => at_pc (hPre k z hk) (by simp <;> omega)) x5 p5 f5.1
    (by rw [f5.2.2.2.2.2.2.2.1, f5.2.2.2.2.2.2.2.2]; exact hq1)
    (by rw [f5.2.2.2.2.2.1]; exact hPrx) (by rw [f5.2.2.2.2.2.2.1]; exact hr)
  have hsr' : ∀ k v, sr k = some v → x6.hb k = v := fun k v hv => by rw [hb6, f5.2.2.1]; exact hsr k v hv
  have hr' : r ≤ (x6.s.m slim).toNat := by rw [s6, f5.2.2.2.2.2.2.1]; exact hr
  obtain ⟨y, gy, py, r1, ob1, fr1, h7, sp7, k7⟩ := hbody P (hEI P b ⟨hG, hbl⟩) (fun k z hk => at_pc (hBody k z hk) (by simp <;> omega)) x6 p6 good hsr' hr' hob
  obtain ⟨x7, hx7⟩ : ∃ v, v = step3 (I3.base I2.leave) y := ⟨_, rfl⟩
  obtain ⟨x8, hx8⟩ : ∃ v, v = step3 (I3.base I2.ret) x7 := ⟨_, rfl⟩
  have hk7 : y.s.stk = (x1.s.m, b + args.size + 3) :: x.s.stk := by rw [k7, k6, f5.2.2.2.2.1]
  have p7 : x7.s.pc = g + 1 + pre.size + body.size + 1 := by simp [hx7, step3, step2, hk7, py]
  have f7 : x7.s.lr = b + args.size + 3 ∧ x7.s.m = x1.s.m ∧ x7.s.stk = x.s.stk ∧ x7.h = y.h ∧ x7.hb = y.hb ∧ x7.sp = y.sp ∧
      x7.s.r = y.s.r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx7, step3, step2, hk7]
  have gz : Steps3 P y x8 := by
    have a1 : Steps3 P y x7 := by rw [hx7]; exact go1 _ _ py (at_pc (hG4 0 _ (by simp)) (by simp <;> omega))
    have a2 : Steps3 P x7 x8 := by rw [hx8]; exact go1 _ _ p7 (at_pc (hG4 1 _ (by simp)) (by simp <;> omega))
    exact a1.trans a2
  refine ⟨x8, gA.trans (g45.trans (g56.trans (gy.trans gz))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hx8, step3, step2, f7.1, callSite]; omega
  · simp [hx8, step3, step2, f7.2.2.2.2.2.2, r1]
  · intro j hj
    have := ob1 j hj
    rw [d6, f5.2.2.2.2.2.1] at this
    simpa [hx8, step3, step2, f7.2.2.2.2.1] using this
  · intro k hk hFk
    have := fr1 k (by intro j hj; rw [d6, f5.2.2.2.2.2.1]; exact hk j hj) hFk
    simp [hx8, step3, step2, f7.2.2.2.2.1, this, hb6, f5.2.2.1]
  · intro j hj; simp [hx8, step3, step2, f7.2.1, m1 j hj]
  · simp [hx8, step3, step2, f7.2.2.2.1, h7, h6, f5.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.2.1, sp7, sp6, f5.2.2.2.1]
  · simp [hx8, step3, step2, f7.2.2.1]


/-- 数の項の綴りの枠(`hbUpd` が書きうるバイト) -/
def IntBuf (items : List BIt) (k : Nat) : Prop :=
  ∃ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items ∧ en - 21 ≤ k ∧ k < en

/-- 本体 `buildCode` が始まる状態の仮定(`build_ok` の状態に関する仮定) -/
def BuildGood (sh sdest slim : Nat) (Fr : Nat → Prop) (Pr : Nat → Prop) (items : List BIt) (x : HSt) : Prop :=
  (∀ cl r ob sr, BIt.call cl r ob sr ∈ items → r ≤ (x.s.m slim).toNat - cnt items) ∧
  (∀ j, j < tw items * 2 ^ sh → ¬ Fr ((x.s.m sdest).toNat + j)) ∧
  (∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → ¬ Fr k ∧ ∀ j, j < tw items * 2 ^ sh → k ≠ (x.s.m sdest).toNat + j) ∧
  (∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → hbUpd items x.hb k = v) ∧
  (∀ D, (x.s.m sdest).toNat ≤ D → D ≤ (x.s.m sdest).toNat + tw items * 2 ^ sh → Pr D) ∧
  ((x.s.m sdest).toNat + (tw items + 1) * 2 ^ sh < 2 ^ 64) ∧
  (∀ ld s l, BIt.str ld s l ∈ items → s.toNat + l.toNat * 2 ^ sh < 2 ^ 64 ∧
      ((x.s.m sdest).toNat + tw items * 2 ^ sh ≤ s.toNat ∨ s.toNat + l.toNat * 2 ^ sh ≤ (x.s.m sdest).toNat)) ∧
  (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items →
      (x.s.m sdest).toNat + tw items * 2 ^ sh ≤ en - 21 ∨ en ≤ (x.s.m sdest).toNat)

/-- `callFnQ_ok` の本体の契約を `build_okQ` で満たす(呼ばれる関数の枠の中身が `buildCode` のとき) -/
theorem buildBody_okQ (S : Nat → Prop) (M0 : Nat → W) (sh tot scur sdest slim cap : Nat) (Fr : Nat → Prop) (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop) (Tmp : Nat → Prop)
    (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (items : List BIt)
    (hL : ∀ it ∈ items, LdOkQ S M0 it)
    (hSS : ∀ k, S k → k ≠ tot ∧ k ≠ scur ∧ k ≠ sdest ∧ k ≠ slim ∧ k ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k ≠ c0 ∧ k ≠ c1))
    (hTmb : ∀ j, Tmp j → j ≠ tot ∧ j ≠ scur ∧ j ≠ sdest ∧ j ≠ slim ∧ j ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → j ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, S k → j ≠ k))
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest)
    (hcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot ∧ cc ≠ scur ∧ cc ≠ slim ∧ cc ≠ sdest)
    (hcapc : cap ≠ tot ∧ cap ≠ scur ∧ cap ≠ slim ∧ cap ≠ sdest)
    (hcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ cap)
    (hcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ cap ∧ c1 ≠ cap)
    (hCO : ∀ it ∈ items, CallOkT sh scur cap Fr Tmp S M0 Env Pr it)
    (hob : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ob.length = r * 2 ^ sh)
    (hFs : ∀ ld s l, BIt.str ld s l ∈ items → ∀ j, j < l.toNat * 2 ^ sh → ¬ Fr (s.toNat + j))
    (hFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → ∀ k, en - 21 ≤ k → k < en → ¬ Fr k)
    (hnd : (ccs items).Nodup)
    (hit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot)
    (his : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ scur ∧ c1 ≠ scur)
    (hil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ slim ∧ c1 ≠ slim)
    (hid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ sdest ∧ c1 ≠ sdest)
    (hen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → 21 ≤ en ∧ en < 2 ^ 63)
    (hdj : IntDisj items)
    (hsb : ∀ ld s l, BIt.str ld s l ∈ items → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ items →
        s.toNat + l.toNat * 2 ^ sh ≤ en - 21 ∨ en ≤ s.toNat)
    (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))
    (hobsr : ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb items = ob) :
    ∀ (P : Array I3) (b : Nat), EnvOn Env P b (b + (buildCode sh tot scur sdest slim cap items).size) →
      (∀ k z, (buildCode sh tot scur sdest slim cap items)[k]? = some z → P[b + k]? = some z) →
      ∀ x : HSt, x.s.pc = b → (∀ k, S k → x.s.m k = M0 k) → BuildGood sh sdest slim Fr Pr items x → (∀ k v, sr k = some v → x.hb k = v) →
        tw items ≤ (x.s.m slim).toNat → ob.length = tw items * 2 ^ sh →
        ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (buildCode sh tot scur sdest slim cap items).size ∧
          (y.s.r 1).toNat = tw items ∧
          (∀ j, j < tw items * 2 ^ sh → ob[j]? = some (y.hb ((x.s.m sdest).toNat + j))) ∧
          (∀ k, (∀ j, j < tw items * 2 ^ sh → k ≠ (x.s.m sdest).toNat + j) → ¬ (IntBuf items k ∨ Fr k) → y.hb k = x.hb k) ∧
          y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧ y.s.r 0 = x.s.m sdest := by
  intro P b hEnv hP x hpc hxS hgood hsrx hle hobl
  obtain ⟨g1, g2, g3, g4, gP, g5, g6, g7⟩ := hgood
  obtain ⟨y, gy, py, hs, -, hh, hsp, hstk⟩ := build_okQ S M0 P sh (2 ^ sh) tot scur sdest slim cap Fr Env Pr Tmp rfl hsh items b hEnv hP hL hSS hTmb hcell hcc hcapc
    hcapcc hcapi hCO hob hFs hFi hnd hit his hil hid hen hdj x hpc hxS g1 g2 g3 g4 gP g5 g6 g7 hsb
  obtain ⟨hr0, hr1, hoB, hoT⟩ := hs (by have := cnt_le_tw items; omega)
  refine ⟨y, gy, py, hr1, ?_, ?_, hh, hsp, hstk, hr0⟩
  · intro j hj
    rw [← hobsr x.hb hsrx]; exact hoB j hj
  · intro k hk hnk
    rw [hoT k hk (fun h => hnk (Or.inr h))]
    apply hbUpd_other
    intro ld c0 c1 en n hm
    refine Classical.byContradiction fun hcon => ?_
    exact hnk (Or.inl ⟨ld, c0, c1, en, n, hm, by omega, by omega⟩)


/-- 前処理 `ev ++ [str x8, str x15]`(`ev` = 仮引数の `str` など。`x8`・`x15` を変えない): 新しい枠の置き場・個数のセルに `x8`・`x15` を入れる。
`callFnQ_ok` の `hpre` を満たす -/
theorem pre_ok (ev : Array I3) (sdest slim : Nat) (hne : sdest ≠ slim) (Good : HSt → Prop) (Pr : Nat → Prop) (r : Nat)
    (hev : ∀ (P : Array I3) (b : Nat), (∀ k z, ev[k]? = some z → P[b + k]? = some z) → ∀ x : HSt, x.s.pc = b →
      ∃ x' : HSt, Steps3 P x x' ∧ x'.s.pc = b + ev.size ∧ x'.s.r 8 = x.s.r 8 ∧ x'.s.r 15 = x.s.r 15 ∧
        x'.hb = x.hb ∧ x'.h = x.h ∧ x'.sp = x.sp ∧ x'.s.stk = x.s.stk)
    (hgood : ∀ x2 : HSt, Pr (x2.s.m sdest).toNat → r ≤ (x2.s.m slim).toNat → Good x2)
    (g : Nat) :
    ∀ (P : Array I3), (∀ k z, (ev ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)])[k]? = some z → P[g + 1 + k]? = some z) →
      ∀ x1 : HSt, x1.s.pc = g + 1 → x1.s.m = (fun _ => 0) → Pr (x1.s.r 8).toNat → r ≤ (x1.s.r 15).toNat →
      ∃ x2 : HSt, Steps3 P x1 x2 ∧ x2.s.pc = g + 1 + (ev ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]).size ∧
        x2.s.m sdest = x1.s.r 8 ∧ x2.s.m slim = x1.s.r 15 ∧ x2.hb = x1.hb ∧ x2.h = x1.h ∧ x2.sp = x1.sp ∧
        x2.s.stk = x1.s.stk ∧ Good x2 := by
  intro P hP x1 hpc _ hPr hr
  obtain ⟨hE, hS⟩ := hP_split hP
  obtain ⟨e, ge, pe, r8, r15, hbe, he, spe, ke⟩ := hev P (g + 1) hE x1 hpc
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.str 8 sdest)) e := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (bb (I.str 15 slim)) u1 := ⟨_, rfl⟩
  have pu1 : u1.s.pc = g + 1 + ev.size + 1 := by simp [hu1, bb, step3, step2, step, pe]
  have pu2 : u2.s.pc = g + 1 + ev.size + 2 := by simp [hu2, bb, step3, step2, step, pu1]
  have gu : Steps3 P e u2 := by
    have a1 : Steps3 P e u1 := by rw [hu1]; exact go1 _ _ pe (at_pc (hS 0 _ (by simp)) (by simp <;> omega))
    have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ pu1 (at_pc (hS 1 _ (by simp)) (by simp <;> omega))
    exact a1.trans a2
  have m1 : u2.s.m sdest = x1.s.r 8 := by
    simp [hu2, hu1, bb, step3, step2, step, St.set, hne, r8]
  have m2 : u2.s.m slim = x1.s.r 15 := by
    simp [hu2, hu1, bb, step3, step2, step, St.set, r15]
  have fu : u2.hb = x1.hb ∧ u2.h = x1.h ∧ u2.sp = x1.sp ∧ u2.s.stk = x1.s.stk := by
    simp [hu2, hu1, bb, step3, step2, step, hbe, he, spe, ke]
  refine ⟨u2, ge.trans gu, by rw [pu2]; simp; omega, m1, m2, fu.1, fu.2.1, fu.2.2.1, fu.2.2.2, hgood u2 ?_ ?_⟩
  · rw [m1]; exact hPr
  · rw [m2]; exact hr

#print axioms pre_ok
/-- 呼び先の前処理(仮引数 `str x0,[a]; str x1,[l]` と `str x8,[sdest]; str x15,[slim]`): 新しい枠から始めて、仮引数のセルに引数の値、置き場・個数のセルに `x8`・`x15` を入れる -/
theorem preMem_ok (a l sdest slim : Nat) (V0 V1 : W) (hal : a ≠ l) (had : a ≠ sdest) (has : a ≠ slim) (hld : l ≠ sdest) (hls : l ≠ slim)
    (hsl : sdest ≠ slim) (Pr : Nat → Prop) (r : Nat) (Good : HSt → Prop)
    (hgood : ∀ x2 : HSt, Pr (x2.s.m sdest).toNat → r ≤ (x2.s.m slim).toNat → x2.s.m a = V0 → x2.s.m l = V1 → Good x2) (g : Nat) :
    ∀ (P : Array I3), (∀ k z, (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)])[k]? = some z → P[g + 1 + k]? = some z) →
      ∀ x1 : HSt, x1.s.pc = g + 1 → x1.s.m = (fun _ => 0) → (x1.s.r 0 = V0 ∧ x1.s.r 1 = V1) → Pr (x1.s.r 8).toNat → r ≤ (x1.s.r 15).toNat →
      ∃ x2 : HSt, Steps3 P x1 x2 ∧ x2.s.pc = g + 1 + (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]).size ∧
        x2.s.m sdest = x1.s.r 8 ∧ x2.s.m slim = x1.s.r 15 ∧ x2.hb = x1.hb ∧ x2.h = x1.h ∧ x2.sp = x1.sp ∧
        x2.s.stk = x1.s.stk ∧ Good x2 := by
  intro P hP x1 hpc _ hV hPr hr
  have h0 : P[g + 1 + 0]? = some (bb (I.str 0 a)) := hP 0 _ (by simp)
  have h1 : P[g + 1 + 1]? = some (bb (I.str 1 l)) := hP 1 _ (by simp)
  have h2 : P[g + 1 + 2]? = some (bb (I.str 8 sdest)) := hP 2 _ (by simp)
  have h3 : P[g + 1 + 3]? = some (bb (I.str 15 slim)) := hP 3 _ (by simp)
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.str 0 a)) x1 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (bb (I.str 1 l)) u1 := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ v, v = step3 (bb (I.str 8 sdest)) u2 := ⟨_, rfl⟩
  obtain ⟨u4, hu4⟩ : ∃ v, v = step3 (bb (I.str 15 slim)) u3 := ⟨_, rfl⟩
  have pu1 : u1.s.pc = g + 1 + 1 := by simp [hu1, bb, step3, step2, step, hpc]
  have pu2 : u2.s.pc = g + 1 + 2 := by simp [hu2, bb, step3, step2, step, pu1]
  have pu3 : u3.s.pc = g + 1 + 3 := by simp [hu3, bb, step3, step2, step, pu2]
  have pu4 : u4.s.pc = g + 1 + 4 := by simp [hu4, bb, step3, step2, step, pu3]
  have gu : Steps3 P x1 u4 := by
    have a1 : Steps3 P x1 u1 := by rw [hu1]; exact go1 _ _ hpc (by simpa using h0)
    have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ pu1 h1
    have a3 : Steps3 P u2 u3 := by rw [hu3]; exact go1 _ _ pu2 h2
    have a4 : Steps3 P u3 u4 := by rw [hu4]; exact go1 _ _ pu3 h3
    exact a1.trans (a2.trans (a3.trans a4))
  have m1 : u4.s.m sdest = x1.s.r 8 := by
    simp [hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set, hsl]
  have m2 : u4.s.m slim = x1.s.r 15 := by
    simp [hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set]
  have ma : u4.s.m a = V0 := by
    simp [hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set, had, has, hV.1, hal]
  have ml : u4.s.m l = V1 := by
    simp [hu4, hu3, hu2, hu1, bb, step3, step2, step, hld, hls, hal.symm, hV.2]
  have fu : u4.hb = x1.hb ∧ u4.h = x1.h ∧ u4.sp = x1.sp ∧ u4.s.stk = x1.s.stk := by
    simp [hu4, hu3, hu2, hu1, bb, step3, step2, step]
  refine ⟨u4, gu, by rw [pu4]; simp, m1, m2, fu.1, fu.2.1, fu.2.2.1, fu.2.2.2, hgood u4 ?_ ?_ ma ml⟩
  · rw [m1]; exact hPr
  · rw [m2]; exact hr

/-- 葉の呼び先(本体に呼びが無い `buildCode`)の入口の条件: 置き場 `D` だけに依る(`BuildGood` の素・桁あふれの部分) -/
def LeafPr (sh : Nat) (items : List BIt) (D : Nat) : Prop :=
  (D + (tw items + 1) * 2 ^ sh < 2 ^ 64) ∧
  (∀ ld s l, BIt.str ld s l ∈ items → s.toNat + l.toNat * 2 ^ sh < 2 ^ 64 ∧
      (D + tw items * 2 ^ sh ≤ s.toNat ∨ s.toNat + l.toNat * 2 ^ sh ≤ D)) ∧
  (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → D + tw items * 2 ^ sh ≤ en - 21 ∨ en ≤ D)

theorem callLeafQ_ok (sh tot scur sdest slim cap : Nat) (a l : Nat) (V0 V1 : W)
    (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (items : List BIt)
    (hL : ∀ it ∈ items, LdOkQ (fun k => k = a ∨ k = l) (fun k => if k = a then V0 else if k = l then V1 else 0) it)
    (hSS : ∀ k, (k = a ∨ k = l) → k ≠ tot ∧ k ≠ scur ∧ k ≠ sdest ∧ k ≠ slim ∧ k ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k ≠ c0 ∧ k ≠ c1))
    (hal : a ≠ l)
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest)
    (hcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot ∧ cc ≠ scur ∧ cc ≠ slim ∧ cc ≠ sdest)
    (hcapc : cap ≠ tot ∧ cap ≠ scur ∧ cap ≠ slim ∧ cap ≠ sdest)
    (hcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ cap)
    (hcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ cap ∧ c1 ≠ cap)
    (hnc : ∀ cl r ob sr, BIt.call cl r ob sr ∉ items)
    (hnd : (ccs items).Nodup)
    (hit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot)
    (his : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ scur ∧ c1 ≠ scur)
    (hil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ slim ∧ c1 ≠ slim)
    (hid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ sdest ∧ c1 ≠ sdest)
    (hen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → 21 ≤ en ∧ en < 2 ^ 63)
    (hdj : IntDisj items)
    (hsb : ∀ ld s l, BIt.str ld s l ∈ items → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ items →
        s.toNat + l.toNat * 2 ^ sh ≤ en - 21 ∨ en ≤ s.toNat)
    (hne : sdest ≠ slim)
    (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))
    (hobsr : ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb items = ob)
    (args : Array I3) (scur' cap' : Nat) (Tmp : Nat → Prop) (SC : Nat → Prop) (MC : Nat → W) (hTs : ¬ Tmp scur') (hTc : ¬ Tmp cap') (t : Int) (g : Nat)
    (hargs : ∀ (P : Array I3) (b : Nat), (∀ k z, args[k]? = some z → P[b + k]? = some z) →
      ∀ x : HSt, x.s.pc = b → (∀ k, SC k → x.s.m k = MC k) → ∃ x' : HSt, Steps3 P x x' ∧ x'.s.pc = b + args.size ∧ (∀ j, ¬ Tmp j → x'.s.m j = x.s.m j) ∧
        x'.h = x.h ∧ x'.hb = x.hb ∧ x'.sp = x.sp ∧ x'.s.stk = x.s.stk ∧ x'.s.r 0 = V0 ∧ x'.s.r 1 = V1) :
    CallOkT sh scur' cap' (IntBuf items) Tmp SC MC
      (FnEnv args (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]) (buildCode sh tot scur sdest slim cap items) scur' cap' t g)
      (LeafPr sh items) (BIt.call (callSite args scur' cap' t) (tw items) ob sr) := by
  have hCO : ∀ it ∈ items, CallOkT sh scur cap (fun _ => False) (fun _ => False) (fun k => k = a ∨ k = l) (fun k => if k = a then V0 else if k = l then V1 else 0) (fun _ _ => True) (fun _ => True) it := by
    intro it hit'
    cases it with
    | call cl r ob sr => exact absurd hit' (hnc cl r ob sr)
    | _ => trivial
  refine callFnQ_ok sh scur' cap' (IntBuf items) (LeafPr sh items) Tmp SC MC hTs hTc (fun _ _ => True) (fun v0 v1 => v0 = V0 ∧ v1 = V1) args (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)])
    (buildCode sh tot scur sdest slim cap items) t g (tw items) ob sr sdest slim
    (fun x2 => BuildGood sh sdest slim (fun _ => False) (fun _ => True) items x2 ∧ ∀ k, (k = a ∨ k = l) → x2.s.m k = (if k = a then V0 else if k = l then V1 else 0)) hargs
    (preMem_ok a l sdest slim V0 V1 hal (fun h => (hSS a (Or.inl rfl)).2.2.1 h) (fun h => (hSS a (Or.inl rfl)).2.2.2.1 h) (fun h => (hSS l (Or.inr rfl)).2.2.1 h) (fun h => (hSS l (Or.inr rfl)).2.2.2.1 h) hne (LeafPr sh items) (tw items) _ ?_ g) (fun _ _ _ _ _ _ => trivial) ?_
  · intro x2 hP _ hA hB
    obtain ⟨p1, p2, p3⟩ := hP
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, p1, p2, p3⟩, ?_⟩
    · intro cl r ob sr hm; exact absurd hm (hnc cl r ob sr)
    · intro j _ h; exact h
    · intro cl r ob sr hm; exact absurd hm (hnc cl r ob sr)
    · intro cl r ob sr hm; exact absurd hm (hnc cl r ob sr)
    · intro D _ _; trivial
    · intro k hk; rcases hk with rfl | rfl
      · simp [hA]
      · simp [hal.symm, hB]
  · intro P _ hB x2 hpc hgood hsr hr hobl
    obtain ⟨y, gy, py, hr1, hob, hoT, hh, hsp, hstk, -⟩ :=
      buildBody_okQ (fun k => k = a ∨ k = l) (fun k => if k = a then V0 else if k = l then V1 else 0) sh tot scur sdest slim cap (fun _ => False) (fun _ _ => True) (fun _ => True) (fun _ => False) hsh items hL hSS (fun j hj => hj.elim) hcell hcc hcapc hcapcc hcapi
        hCO (fun cl r ob sr hm => absurd hm (hnc cl r ob sr)) (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ => by simp)
        hnd hit his hil hid hen hdj hsb ob sr hobsr P (g + 1 + (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]).size) (fun _ _ _ => trivial)
        (fun k z hk => by have := hB k z hk; simpa [Nat.add_assoc] using this) x2 hpc hgood.2 hgood.1 hsr hr hobl
    exact ⟨y, gy, by simpa [Nat.add_assoc] using py, hr1, hob,
      fun k hk hnk => hoT k hk (fun h => h.elim hnk (fun h' => h')), hh, hsp, hstk⟩

#print axioms callLeafQ_ok
#print axioms preMem_ok
#print axioms callFnQ_ok
#print axioms buildBody_okQ
/-- 呼びの長さ `r` は、数える段の長さを除いた書かれる長さ以下 -/
theorem call_r_le : ∀ (items : List BIt) cl r ob sr, BIt.call cl r ob sr ∈ items → r + cnt items ≤ tw items
  | [], _, _, _, _, h => by simp at h
  | it :: rest, cl, r, ob, sr, h => by
    have hc := cnt_le_tw rest
    rcases List.mem_cons.mp h with h | h
    · subst h; simp only [cnt, tw]; omega
    · have := call_r_le rest cl r ob sr h
      cases it <;> simp only [cnt, tw] <;> omega

/-- 入れ子の呼び先の入口の条件(置き場 `D` だけに依る): 内側の呼びの足跡・元との素・内側の `Pr`、それと `LeafPr` の部分 -/
def NestPr (sh : Nat) (Frin : Nat → Prop) (Prin : Nat → Prop) (items : List BIt) (D : Nat) : Prop :=
  (∀ j, j < tw items * 2 ^ sh → ¬ Frin (D + j)) ∧
  (∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → ¬ Frin k ∧ ∀ j, j < tw items * 2 ^ sh → k ≠ D + j) ∧
  (∀ D', D ≤ D' → D' ≤ D + tw items * 2 ^ sh → Prin D') ∧
  LeafPr sh items D

/-- 呼びの契約の単調性: 足跡を広げ(`Fr ⊆ Fr'`)、在り処・入口の条件を強めて(`Env' → Env`・`Pr' → Pr`)も契約は保たれる。
別の呼び先への呼びが混ざるときは、足跡を和・在り処と入口の条件を積にとって揃える -/
theorem CallOk_mono (sh scur cap : Nat) (Fr Fr' : Nat → Prop) (Env Env' : Array I3 → Nat → Prop) (Pr Pr' : Nat → Prop)
    (hF : ∀ k, Fr k → Fr' k) (hE : ∀ P b, Env' P b → Env P b) (hP : ∀ D, Pr' D → Pr D) :
    ∀ it, CallOk sh scur cap Fr Env Pr it → CallOk sh scur cap Fr' Env' Pr' it
  | .call cl r ob sr, h => by
    intro P b hEn hcl x hpc hPr hsr hr hob hS
    obtain ⟨y, gy, py, r1, ob1, fr1, m1, h1, sp1, k1⟩ := h P b (hE P b hEn) hcl x hpc (hP _ hPr) hsr hr hob hS
    exact ⟨y, gy, py, r1, ob1, fun k hk hnk => fr1 k hk (fun h => hnk (hF k h)), m1, h1, sp1, k1⟩
  | .str .., _ => trivial
  | .chr .., _ => trivial
  | .int .., _ => trivial


/-- 2 つの呼び先を持つ呼び元の契約: 片方の呼び先の契約は、足跡の和・在り処と入口の条件の積の契約に持ち上がる -/
theorem CallOk_join_left (sh scur cap : Nat) (Fr1 Fr2 : Nat → Prop) (Env1 Env2 : Array I3 → Nat → Prop) (Pr1 Pr2 : Nat → Prop) (it : BIt)
    (h : CallOk sh scur cap Fr1 Env1 Pr1 it) :
    CallOk sh scur cap (fun k => Fr1 k ∨ Fr2 k) (fun P b => Env1 P b ∧ Env2 P b) (fun D => Pr1 D ∧ Pr2 D) it :=
  CallOk_mono sh scur cap Fr1 _ Env1 _ Pr1 _ (fun k h => Or.inl h) (fun P b h => h.1) (fun D h => h.1) it h

theorem CallOk_join_right (sh scur cap : Nat) (Fr1 Fr2 : Nat → Prop) (Env1 Env2 : Array I3 → Nat → Prop) (Pr1 Pr2 : Nat → Prop) (it : BIt)
    (h : CallOk sh scur cap Fr2 Env2 Pr2 it) :
    CallOk sh scur cap (fun k => Fr1 k ∨ Fr2 k) (fun P b => Env1 P b ∧ Env2 P b) (fun D => Pr1 D ∧ Pr2 D) it :=
  CallOk_mono sh scur cap Fr2 _ Env2 _ Pr2 _ (fun k h => Or.inr h) (fun P b h => h.2) (fun D h => h.2) it h

#print axioms CallOk_mono
/-- 定数の読み込み: 文字列の先頭・長さを `movi x11, #a; movi x12, #l` で置く読み込みは `LdOk`(状態に依らない) -/
theorem ldStrConst_ok (a l : Int) :
    LdOk (BIt.str #[bb (I.movi 11 a), bb (I.movi 12 l)] (BitVec.ofInt 64 a) (BitVec.ofInt 64 l)) := by
  intro P b hP x hpc
  obtain ⟨hA, hB⟩ : P[b]? = some (bb (I.movi 11 a)) ∧ P[b + 1]? = some (bb (I.movi 12 l)) :=
    ⟨hP 0 _ (by simp), hP 1 _ (by simp)⟩
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.movi 11 a)) x := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (bb (I.movi 12 l)) u1 := ⟨_, rfl⟩
  have pu1 : u1.s.pc = b + 1 := by simp [hu1, bb, step3, step2, step, hpc]
  have pu2 : u2.s.pc = b + 2 := by simp [hu2, bb, step3, step2, step, pu1]
  refine ⟨u2, ?_, by simp [pu2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have a1 : Steps3 P x u1 := by rw [hu1]; exact go1 _ _ hpc hA
    have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ pu1 hB
    exact a1.trans a2
  all_goals simp [hu2, hu1, bb, step3, step2, step, St.set]

/-- 定数の文字: `movi x0, #c` -/
theorem ldChrConst_ok (cc : Nat) (c : Int) :
    LdOk (BIt.chr #[bb (I.movi 0 c)] cc (BitVec.ofInt 64 c)) := by
  intro P b hP x hpc
  have hA : P[b]? = some (bb (I.movi 0 c)) := hP 0 _ (by simp)
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.movi 0 c)) x := ⟨_, rfl⟩
  have pu1 : u1.s.pc = b + 1 := by simp [hu1, bb, step3, step2, step, hpc]
  refine ⟨u1, ?_, by simp [pu1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu1]; exact go1 _ _ hpc hA
  all_goals simp [hu1, bb, step3, step2, step, St.set]

/-- 定数の数: `movi x0, #n` -/
theorem ldIntConst_ok (c0 c1 en : Nat) (mu : Bool) (n : Int) :
    LdOk (BIt.int #[bb (I.movi 0 n)] c0 c1 en ⟨BitVec.ofInt 64 n, mu⟩) := by
  intro P b hP x hpc
  have hA : P[b]? = some (bb (I.movi 0 n)) := hP 0 _ (by simp)
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.movi 0 n)) x := ⟨_, rfl⟩
  have pu1 : u1.s.pc = b + 1 := by simp [hu1, bb, step3, step2, step, hpc]
  refine ⟨u1, ?_, by simp [pu1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu1]; exact go1 _ _ hpc hA
  all_goals simp [hu1, bb, step3, step2, step, St.set]

#print axioms ldStrConst_ok
#print axioms ldChrConst_ok
#print axioms ldIntConst_ok
#print axioms cnt_okQ
#print axioms wr_okQ
#print axioms build_okQ
#print axioms ldStrMem_ok
#print axioms ldChrMem_ok
#print axioms ldIntMem_ok
#print axioms CallCtx_step
#print axioms IntCtx_stepF
#print axioms hasCall_of_mem
#print axioms shift_ok
#print axioms ccUpd_int
#print axioms hbUpd_buf
#print axioms hbUpd_other

/-- 呼び元の実引数列: `ldr x0,[p]; ldr x1,[q]` で引数を読み、一時セル `u`・`v` に退避して読み戻す -/
def argsCode (p q u v : Nat) : Array I3 :=
  #[bb (I.ldr 0 p), bb (I.ldr 1 q), bb (I.str 0 u), bb (I.str 1 v), bb (I.ldr 0 u), bb (I.ldr 1 v)]

theorem argsMem_ok (p q u v : Nat) (huv : u ≠ v) (P : Array I3) (b : Nat)
    (hP : ∀ k z, (argsCode p q u v)[k]? = some z → P[b + k]? = some z) (x : HSt) (hpc : x.s.pc = b) :
    ∃ x' : HSt, Steps3 P x x' ∧ x'.s.pc = b + (argsCode p q u v).size ∧
      (∀ j, j ≠ u → j ≠ v → x'.s.m j = x.s.m j) ∧ x'.h = x.h ∧ x'.hb = x.hb ∧ x'.sp = x.sp ∧ x'.s.stk = x.s.stk ∧
      x'.s.r 0 = x.s.m p ∧ x'.s.r 1 = x.s.m q ∧ x'.s.m u = x.s.m p ∧ x'.s.m v = x.s.m q := by
  have h0 : P[b + 0]? = some (bb (I.ldr 0 p)) := hP 0 _ (by simp [argsCode])
  have h1 : P[b + 1]? = some (bb (I.ldr 1 q)) := hP 1 _ (by simp [argsCode])
  have h2 : P[b + 2]? = some (bb (I.str 0 u)) := hP 2 _ (by simp [argsCode])
  have h3 : P[b + 3]? = some (bb (I.str 1 v)) := hP 3 _ (by simp [argsCode])
  have h4 : P[b + 4]? = some (bb (I.ldr 0 u)) := hP 4 _ (by simp [argsCode])
  have h5 : P[b + 5]? = some (bb (I.ldr 1 v)) := hP 5 _ (by simp [argsCode])
  obtain ⟨u1, hu1⟩ : ∃ t, t = step3 (bb (I.ldr 0 p)) x := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ t, t = step3 (bb (I.ldr 1 q)) u1 := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ t, t = step3 (bb (I.str 0 u)) u2 := ⟨_, rfl⟩
  obtain ⟨u4, hu4⟩ : ∃ t, t = step3 (bb (I.str 1 v)) u3 := ⟨_, rfl⟩
  obtain ⟨u5, hu5⟩ : ∃ t, t = step3 (bb (I.ldr 0 u)) u4 := ⟨_, rfl⟩
  obtain ⟨u6, hu6⟩ : ∃ t, t = step3 (bb (I.ldr 1 v)) u5 := ⟨_, rfl⟩
  have pu1 : u1.s.pc = b + 1 := by simp [hu1, bb, step3, step2, step, hpc]
  have pu2 : u2.s.pc = b + 2 := by simp [hu2, bb, step3, step2, step, pu1]
  have pu3 : u3.s.pc = b + 3 := by simp [hu3, bb, step3, step2, step, pu2]
  have pu4 : u4.s.pc = b + 4 := by simp [hu4, bb, step3, step2, step, pu3]
  have pu5 : u5.s.pc = b + 5 := by simp [hu5, bb, step3, step2, step, pu4]
  have pu6 : u6.s.pc = b + 6 := by simp [hu6, bb, step3, step2, step, pu5]
  have gu : Steps3 P x u6 := by
    have a1 : Steps3 P x u1 := by rw [hu1]; exact go1 _ _ hpc (by simpa using h0)
    have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ pu1 h1
    have a3 : Steps3 P u2 u3 := by rw [hu3]; exact go1 _ _ pu2 h2
    have a4 : Steps3 P u3 u4 := by rw [hu4]; exact go1 _ _ pu3 h3
    have a5 : Steps3 P u4 u5 := by rw [hu5]; exact go1 _ _ pu4 h4
    have a6 : Steps3 P u5 u6 := by rw [hu6]; exact go1 _ _ pu5 h5
    exact a1.trans (a2.trans (a3.trans (a4.trans (a5.trans a6))))
  refine ⟨u6, gu, by rw [pu6]; simp [argsCode], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hju hjv
    simp [hu6, hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set, hju, hjv]
  · simp [hu6, hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step]
  · simp [hu6, hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step]
  · simp [hu6, hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step]
  · simp [hu6, hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step]
  · simp [hu6, hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set, huv]
  · simp [hu6, hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set, huv.symm]
  · simp [hu6, hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set, huv, huv.symm]
  · simp [hu6, hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set, huv, huv.symm]


/-- `callLeafQ_ok` の `hargs`: 実引数列 `argsCode` は、呼び元の安定なセル `p`・`q`(値 `V0`・`V1`)を読んで `x0 = V0`・`x1 = V1` を置き、書き換えるのは一時セル `u`・`v` だけ -/
theorem argsQ_hargs (p q u v : Nat) (V0 V1 : W) (hpq : p ≠ q) (huv : u ≠ v) :
    ∀ (P : Array I3) (b : Nat), (∀ k z, (argsCode p q u v)[k]? = some z → P[b + k]? = some z) →
      ∀ x : HSt, x.s.pc = b → (∀ k, (k = p ∨ k = q) → x.s.m k = (if k = p then V0 else if k = q then V1 else 0)) →
      ∃ x' : HSt, Steps3 P x x' ∧ x'.s.pc = b + (argsCode p q u v).size ∧ (∀ j, ¬ (j = u ∨ j = v) → x'.s.m j = x.s.m j) ∧
        x'.h = x.h ∧ x'.hb = x.hb ∧ x'.sp = x.sp ∧ x'.s.stk = x.s.stk ∧ x'.s.r 0 = V0 ∧ x'.s.r 1 = V1 := by
  intro P b hP x hpc hS
  obtain ⟨x', g, pc, m, h, hb, sp, stk, r0, r1, -, -⟩ := argsMem_ok p q u v huv P b hP x hpc
  have hp := hS p (Or.inl rfl)
  have hq := hS q (Or.inr rfl)
  simp only [if_true] at hp
  simp only [hpq.symm, if_false, if_true] at hq
  exact ⟨x', g, pc, fun j hj => m j (fun h' => hj (Or.inl h')) (fun h' => hj (Or.inr h')), h, hb, sp, stk, by rw [r0, hp], by rw [r1, hq]⟩


theorem callLeafArgs_ok (sh tot scur sdest slim cap : Nat) (a l : Nat) (V0 V1 : W)
    (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (items : List BIt)
    (hL : ∀ it ∈ items, LdOkQ (fun k => k = a ∨ k = l) (fun k => if k = a then V0 else if k = l then V1 else 0) it)
    (hSS : ∀ k, (k = a ∨ k = l) → k ≠ tot ∧ k ≠ scur ∧ k ≠ sdest ∧ k ≠ slim ∧ k ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k ≠ c0 ∧ k ≠ c1))
    (hal : a ≠ l)
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest)
    (hcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot ∧ cc ≠ scur ∧ cc ≠ slim ∧ cc ≠ sdest)
    (hcapc : cap ≠ tot ∧ cap ≠ scur ∧ cap ≠ slim ∧ cap ≠ sdest)
    (hcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ cap)
    (hcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ cap ∧ c1 ≠ cap)
    (hnc : ∀ cl r ob sr, BIt.call cl r ob sr ∉ items)
    (hnd : (ccs items).Nodup)
    (hit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot)
    (his : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ scur ∧ c1 ≠ scur)
    (hil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ slim ∧ c1 ≠ slim)
    (hid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ sdest ∧ c1 ≠ sdest)
    (hen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → 21 ≤ en ∧ en < 2 ^ 63)
    (hdj : IntDisj items)
    (hsb : ∀ ld s l, BIt.str ld s l ∈ items → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ items →
        s.toNat + l.toNat * 2 ^ sh ≤ en - 21 ∨ en ≤ s.toNat)
    (hne : sdest ≠ slim)
    (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))
    (hobsr : ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb items = ob)
    (p q u v : Nat) (hpq : p ≠ q) (huv : u ≠ v) (scur' cap' : Nat) (hus : scur' ≠ u ∧ scur' ≠ v) (huc : cap' ≠ u ∧ cap' ≠ v) (t : Int) (g : Nat) :
    CallOkT sh scur' cap' (IntBuf items) (fun j => j = u ∨ j = v) (fun k => k = p ∨ k = q) (fun k => if k = p then V0 else if k = q then V1 else 0)
      (FnEnv (argsCode p q u v) (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]) (buildCode sh tot scur sdest slim cap items) scur' cap' t g)
      (LeafPr sh items) (BIt.call (callSite (argsCode p q u v) scur' cap' t) (tw items) ob sr) :=
  callLeafQ_ok sh tot scur sdest slim cap a l V0 V1 hsh items hL hSS hal hcell hcc hcapc hcapcc hcapi hnc hnd hit his hil hid hen hdj hsb hne ob sr hobsr (argsCode p q u v) scur' cap' (fun j => j = u ∨ j = v) (fun k => k = p ∨ k = q) (fun k => if k = p then V0 else if k = q then V1 else 0)
    (fun h => h.elim (fun h' => hus.1 h') (fun h' => hus.2 h')) (fun h => h.elim (fun h' => huc.1 h') (fun h' => huc.2 h')) t g
    (fun P b hP x hpc hS => argsQ_hargs p q u v V0 V1 hpq huv P b hP x hpc hS)

#print axioms callLeafArgs_ok


/-- 呼び先の本体に呼びがあってよい `callLeafQ_ok`((Tmp なしの旧版は Q 版に含まれるので外した)): 呼び先の仮引数のセル `a`・`l` の値 `V0`・`V1` を
本体の `ldr` が読み、内側の呼びの契約 `hCO`(足跡 `Frin`・一時セル `Tmpin`・安定なセル `{a,l}`)から、呼び先を呼ぶ `CallOkT` を導く -/
theorem callNestQ_ok (sh tot scur sdest slim cap : Nat) (a l : Nat) (V0 V1 : W)
    (Frin : Nat → Prop) (Envin : Array I3 → Nat → Prop) (Prin : Nat → Prop) (Tmpin : Nat → Prop)
    (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (items : List BIt)
    (hL : ∀ it ∈ items, LdOkQ (fun k => k = a ∨ k = l) (fun k => if k = a then V0 else if k = l then V1 else 0) it)
    (hSS : ∀ k, (k = a ∨ k = l) → k ≠ tot ∧ k ≠ scur ∧ k ≠ sdest ∧ k ≠ slim ∧ k ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k ≠ c0 ∧ k ≠ c1))
    (hTmb : ∀ j, Tmpin j → j ≠ tot ∧ j ≠ scur ∧ j ≠ sdest ∧ j ≠ slim ∧ j ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → j ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, (k = a ∨ k = l) → j ≠ k))
    (hal : a ≠ l)
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest)
    (hcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot ∧ cc ≠ scur ∧ cc ≠ slim ∧ cc ≠ sdest)
    (hcapc : cap ≠ tot ∧ cap ≠ scur ∧ cap ≠ slim ∧ cap ≠ sdest)
    (hcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ cap)
    (hcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ cap ∧ c1 ≠ cap)
    (hCO : ∀ it ∈ items, CallOkT sh scur cap Frin Tmpin (fun k => k = a ∨ k = l) (fun k => if k = a then V0 else if k = l then V1 else 0) Envin Prin it)
    (hob : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ob.length = r * 2 ^ sh)
    (hFs : ∀ ld s l, BIt.str ld s l ∈ items → ∀ j, j < l.toNat * 2 ^ sh → ¬ Frin (s.toNat + j))
    (hFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → ∀ k, en - 21 ≤ k → k < en → ¬ Frin k)
    (hsrI : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → ¬ IntBuf items k)
    (hnd : (ccs items).Nodup)
    (hit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot)
    (his : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ scur ∧ c1 ≠ scur)
    (hil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ slim ∧ c1 ≠ slim)
    (hid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ sdest ∧ c1 ≠ sdest)
    (hen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → 21 ≤ en ∧ en < 2 ^ 63)
    (hdj : IntDisj items)
    (hsb : ∀ ld s l, BIt.str ld s l ∈ items → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ items →
        s.toNat + l.toNat * 2 ^ sh ≤ en - 21 ∨ en ≤ s.toNat)
    (hne : sdest ≠ slim)
    (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))
    (hsub : ∀ cl r ob' sr', BIt.call cl r ob' sr' ∈ items → ∀ k v, sr' k = some v → sr k = some v)
    (hobsr : ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb items = ob)
    (args : Array I3) (scur' cap' : Nat) (Tmp : Nat → Prop) (SC : Nat → Prop) (MC : Nat → W) (hTs : ¬ Tmp scur') (hTc : ¬ Tmp cap') (t : Int) (g : Nat)
    (hargs : ∀ (P : Array I3) (b : Nat), (∀ k z, args[k]? = some z → P[b + k]? = some z) →
      ∀ x : HSt, x.s.pc = b → (∀ k, SC k → x.s.m k = MC k) → ∃ x' : HSt, Steps3 P x x' ∧ x'.s.pc = b + args.size ∧ (∀ j, ¬ Tmp j → x'.s.m j = x.s.m j) ∧
        x'.h = x.h ∧ x'.hb = x.hb ∧ x'.sp = x.sp ∧ x'.s.stk = x.s.stk ∧ x'.s.r 0 = V0 ∧ x'.s.r 1 = V1)
    (hEI : ∀ P b, FnEnv args (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]) (buildCode sh tot scur sdest slim cap items) scur' cap' t g P b → EnvBody Envin P (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]) (buildCode sh tot scur sdest slim cap items) g) :
    CallOkT sh scur' cap' (fun k => IntBuf items k ∨ Frin k) Tmp SC MC
      (FnEnv args (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]) (buildCode sh tot scur sdest slim cap items) scur' cap' t g)
      (NestPr sh Frin Prin items) (BIt.call (callSite args scur' cap' t) (tw items) ob sr) := by
  refine callFnQ_ok sh scur' cap' (fun k => IntBuf items k ∨ Frin k) (NestPr sh Frin Prin items) Tmp SC MC hTs hTc Envin
    (fun v0 v1 => v0 = V0 ∧ v1 = V1) args (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)])
    (buildCode sh tot scur sdest slim cap items) t g (tw items) ob sr sdest slim
    (fun x2 => (NestPr sh Frin Prin items (x2.s.m sdest).toNat ∧ tw items ≤ (x2.s.m slim).toNat) ∧
      ∀ k, (k = a ∨ k = l) → x2.s.m k = (if k = a then V0 else if k = l then V1 else 0)) hargs
    (preMem_ok a l sdest slim V0 V1 hal (fun h => (hSS a (Or.inl rfl)).2.2.1 h) (fun h => (hSS a (Or.inl rfl)).2.2.2.1 h) (fun h => (hSS l (Or.inr rfl)).2.2.1 h) (fun h => (hSS l (Or.inr rfl)).2.2.2.1 h) hne (NestPr sh Frin Prin items) (tw items) _ ?_ g) hEI ?_
  · intro x2 hP hr hA hB
    refine ⟨⟨hP, hr⟩, ?_⟩
    intro k hk; rcases hk with rfl | rfl
    · simp [hA]
    · simp [hal.symm, hB]
  · intro P hEn hB x2 hpc hgood hsr hr hobl
    obtain ⟨⟨⟨n2, n3, n5, d6, d7, d8⟩, -⟩, hstab⟩ := hgood
    have g4 : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → hbUpd items x2.hb k = v := by
      intro cl r ob' sr' hm k v hv
      rw [hbUpd_other]
      · exact hsr k v (hsub cl r ob' sr' hm k v hv)
      · intro ld c0 c1 en n hmi
        refine Classical.byContradiction fun hcon => ?_
        exact hsrI cl r ob' sr' hm k v hv ⟨ld, c0, c1, en, n, hmi, by omega, by omega⟩
    have g1 : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → r ≤ (x2.s.m slim).toNat - cnt items := by
      intro cl r ob' sr' hm
      have := call_r_le items cl r ob' sr' hm
      omega
    obtain ⟨y, gy, py, hr1, hob', hoT, hh, hsp, hstk, -⟩ :=
      buildBody_okQ (fun k => k = a ∨ k = l) (fun k => if k = a then V0 else if k = l then V1 else 0) sh tot scur sdest slim cap Frin Envin Prin Tmpin hsh items hL hSS hTmb hcell hcc hcapc hcapcc hcapi
        hCO hob hFs hFi hnd hit his hil hid hen hdj hsb ob sr hobsr P (g + 1 + (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]).size) hEn
        (fun k z hk => by have := hB k z hk; simpa [Nat.add_assoc] using this) x2 hpc hstab ⟨g1, n2, n3, g4, n5, d6, d7, d8⟩ hsr hr hobl
    exact ⟨y, gy, by simpa [Nat.add_assoc] using py, hr1, hob', hoT, hh, hsp, hstk⟩

#print axioms callNestQ_ok

/-- 自己再帰の 1 歩: 本体の呼びが全部 `condCall k0 inner`(条件のセル `k0` が 0 なら飛ばして `r = 0`、さもなくば内側の呼び `inner`)で包まれているとき、
内側の呼びの契約 `hK`(深さ 1 つ浅い)から、外側の呼びの契約を出す。`callNestQ_ok` の `hCO` を、`condCall_ok` で `hskip`・`hK` から作ったもの。
`enter`/`ret` は呼びごとに新しいセルの組(`m := 0`)を作り、戻りで呼び元のセルを戻すので、再帰の呼び先は呼び元の作業セルを壊さない
(`hTmb` が言うのは内側の呼びの実引数の置き場 `Tmpin` が本体の作業セルに当たらないことだけ)。 -/
theorem callSelfStep_ok (sh tot scur sdest slim cap : Nat) (a l : Nat) (V0 V1 : W)
    (Frin : Nat → Prop) (Envin Env' : Array I3 → Nat → Prop) (Prin : Nat → Prop) (Tmpin : Nat → Prop)
    (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (items : List BIt)
    (hL : ∀ it ∈ items, LdOkQ (fun k => k = a ∨ k = l) (fun k => if k = a then V0 else if k = l then V1 else 0) it)
    (hSS : ∀ k, (k = a ∨ k = l) → k ≠ tot ∧ k ≠ scur ∧ k ≠ sdest ∧ k ≠ slim ∧ k ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k ≠ c0 ∧ k ≠ c1))
    (hTmb : ∀ j, Tmpin j → j ≠ tot ∧ j ≠ scur ∧ j ≠ sdest ∧ j ≠ slim ∧ j ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → j ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, (k = a ∨ k = l) → j ≠ k))
    (hal : a ≠ l)
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest)
    (hcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot ∧ cc ≠ scur ∧ cc ≠ slim ∧ cc ≠ sdest)
    (hcapc : cap ≠ tot ∧ cap ≠ scur ∧ cap ≠ slim ∧ cap ≠ sdest)
    (hcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ cap)
    (hcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ cap ∧ c1 ≠ cap)
    (k0 : Nat) (hk0 : k0 = a ∨ k0 = l) (inner : Array I3)
    (hshape : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → cl = condCall k0 inner)
    (hEnv3 : ∀ P b, Envin P b → (∀ k z, (condCall k0 inner)[k]? = some z → P[b + k]? = some z) → Env' P (b + 3))
    (hskip : ∀ r ob sr, BIt.call (condCall k0 inner) r ob sr ∈ items →
      ((if k0 = a then V0 else if k0 = l then V1 else 0) = 0 → r = 0))
    (hK : ∀ r ob sr, BIt.call (condCall k0 inner) r ob sr ∈ items → (if k0 = a then V0 else if k0 = l then V1 else 0) ≠ 0 →
      CallOkT sh scur cap Frin Tmpin (fun k => k = a ∨ k = l) (fun k => if k = a then V0 else if k = l then V1 else 0) Env' Prin (BIt.call inner r ob sr))
    (hob : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ob.length = r * 2 ^ sh)
    (hFs : ∀ ld s l, BIt.str ld s l ∈ items → ∀ j, j < l.toNat * 2 ^ sh → ¬ Frin (s.toNat + j))
    (hFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → ∀ k, en - 21 ≤ k → k < en → ¬ Frin k)
    (hsrI : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → ¬ IntBuf items k)
    (hnd : (ccs items).Nodup)
    (hit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot)
    (his : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ scur ∧ c1 ≠ scur)
    (hil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ slim ∧ c1 ≠ slim)
    (hid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ sdest ∧ c1 ≠ sdest)
    (hen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → 21 ≤ en ∧ en < 2 ^ 63)
    (hdj : IntDisj items)
    (hsb : ∀ ld s l, BIt.str ld s l ∈ items → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ items →
        s.toNat + l.toNat * 2 ^ sh ≤ en - 21 ∨ en ≤ s.toNat)
    (hne : sdest ≠ slim)
    (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))
    (hsub : ∀ cl r ob' sr', BIt.call cl r ob' sr' ∈ items → ∀ k v, sr' k = some v → sr k = some v)
    (hobsr : ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb items = ob)
    (args : Array I3) (scur' cap' : Nat) (Tmp : Nat → Prop) (SC : Nat → Prop) (MC : Nat → W) (hTs : ¬ Tmp scur') (hTc : ¬ Tmp cap') (t : Int) (g : Nat)
    (hargs : ∀ (P : Array I3) (b : Nat), (∀ k z, args[k]? = some z → P[b + k]? = some z) →
      ∀ x : HSt, x.s.pc = b → (∀ k, SC k → x.s.m k = MC k) → ∃ x' : HSt, Steps3 P x x' ∧ x'.s.pc = b + args.size ∧ (∀ j, ¬ Tmp j → x'.s.m j = x.s.m j) ∧
        x'.h = x.h ∧ x'.hb = x.hb ∧ x'.sp = x.sp ∧ x'.s.stk = x.s.stk ∧ x'.s.r 0 = V0 ∧ x'.s.r 1 = V1)
    (hEI : ∀ P b, FnEnv args (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]) (buildCode sh tot scur sdest slim cap items) scur' cap' t g P b → EnvBody Envin P (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]) (buildCode sh tot scur sdest slim cap items) g) :
    CallOkT sh scur' cap' (fun k => IntBuf items k ∨ Frin k) Tmp SC MC
      (FnEnv args (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]) (buildCode sh tot scur sdest slim cap items) scur' cap' t g)
      (NestPr sh Frin Prin items) (BIt.call (callSite args scur' cap' t) (tw items) ob sr) := by
  have hCO : ∀ it ∈ items, CallOkT sh scur cap Frin Tmpin (fun k => k = a ∨ k = l) (fun k => if k = a then V0 else if k = l then V1 else 0) Envin Prin it := by
    intro it hit
    cases it with
    | call cl r ob sr =>
        have hc := hshape cl r ob sr hit
        subst hc
        exact condCall_ok sh scur cap Frin Tmpin _ _ Envin Env' Prin k0 hk0 inner r ob sr hEnv3 (hskip r ob sr hit) (hK r ob sr hit)
    | str ld s l' => simp only [CallOkT]
    | chr ld cc c => simp only [CallOkT]
    | int ld c0 c1 en n => simp only [CallOkT]
  exact callNestQ_ok sh tot scur sdest slim cap a l V0 V1 Frin Envin Prin Tmpin hsh items hL hSS hTmb hal hcell hcc hcapc hcapcc hcapi hCO hob hFs hFi hsrI hnd hit his hil hid hen hdj hsb hne ob sr hsub hobsr args scur' cap' Tmp SC MC hTs hTc t g hargs hEI

#print axioms callSelfStep_ok

/-- 自己再帰の呼びの契約(深さ `n + 1` の呼びは、深さ `n` の呼びから。`n = 0` の本体は内側の呼びを飛ばす)。`K n` は「深さ `n` の呼び(返す器 = `n` 段)の契約」で、
`hstep` は `callSelfStep_ok`(`n = 0` は `hskip` で飛ばす)で示す。深さごとに変わる `V`(実引数)・`items`・`r`・`ob`・`sr`・`Frin`・`Prin` は `K` の中に隠れる(`callRec_ok` と違い `S`・`M0` も深さで変えられる)。 -/
theorem callSelfRec_ok (K : Nat → Prop) (hstep : ∀ n, (n = 0 ∨ K n) → K (n + 1)) : ∀ n, K (n + 1) := by
  intro n
  induction n with
  | zero => exact hstep 0 (Or.inl rfl)
  | succ m ih => exact hstep (m + 1) (Or.inr ih)

deriving instance DecidableEq for I
deriving instance DecidableEq for I2
deriving instance DecidableEq for I3

/-! ### 自己再帰する最小の関数の実例(`callSelfStep_ok`・`callSelfRec_ok` の前提を全部満たす)

`g(a, l)`: 文字 `A`(65)を 1 つ書いてから、`l ≠ 0` なら `g(a, l - 1)` の結果を続ける(`l = 0` は内側の呼びを飛ばす)。呼びは `condCall l (callSite args …)`
(実引数列 `args` = `ldr x0,[a]; ldr x1,[l]; sub x1,x1,#1`)。深さ `m` の呼びが返す器は `A` が `m` 個。
命令列の配置(`exT = -35`、`condCall` の置き場所の一意性 `exUniq`)は `decide +kernel` で確かめる。前提の充足は任意の深さ `n`(`n + 1 < 2^64`)で
`callSelfStep_ok` に渡して示す(`exStep`)。実 asm は再帰を出さないので、実 asm との照合は無い。 -/

def exA : Nat := 1
def exL : Nat := 2
def exTot : Nat := 3
def exScur : Nat := 4
def exSd : Nat := 5
def exSl : Nat := 6
def exCap : Nat := 7
def exCc : Nat := 8
def exArgs : Array I3 := #[bb (I.ldr 0 exA), bb (I.ldr 1 exL), I3.subI 1 1 1]
def exC : W := BitVec.ofNat 64 65
def exLd : Array I3 := #[bb (I.movi 0 65)]
def exSr : Nat → Option (BitVec 8) := fun _ => none
def exT : Int := -35
def exInner : Array I3 := callSite exArgs exScur exCap exT
def exItems (r : Nat) (ob : List (BitVec 8)) : List BIt :=
  [BIt.chr exLd exCc exC, BIt.call (condCall exL exInner) r ob exSr]
def exPre : Array I3 := #[bb (I.str 0 exA), bb (I.str 1 exL)] ++ #[bb (I.str 8 exSd), bb (I.str 15 exSl)]
def exBody : Array I3 := buildCode 0 exTot exScur exSd exSl exCap (exItems 0 [])
theorem exBody_eq (r : Nat) (ob : List (BitVec 8)) : buildCode 0 exTot exScur exSd exSl exCap (exItems r ob) = exBody := rfl

def exRO : Nat → Nat × List (BitVec 8)
  | 0 => (0, [])
  | n + 1 => (tw (exItems (exRO n).1 (exRO n).2), outB 0 (fun _ => 0) (exItems (exRO n).1 (exRO n).2))
def exIt (n : Nat) : List BIt := exItems (exRO n).1 (exRO n).2
def exM (n : Nat) : Nat → W := fun k => if k = exA then 0 else if k = exL then BitVec.ofNat 64 n else 0
def exFr : Nat → Nat → Prop
  | 0 => fun _ => False
  | n + 1 => fun k => IntBuf (exIt n) k ∨ exFr n k
def exPr : Nat → Nat → Prop
  | 0 => fun _ => True
  | n + 1 => NestPr 0 (exFr n) (exPr n) (exIt n)
def exEnvF (g : Nat) : Array I3 → Nat → Prop := FnEnv exArgs exPre exBody exScur exCap exT g
def exEnvW (g : Nat) : Array I3 → Nat → Prop := fun P b =>
  (∀ k z, (fnFrame exPre exBody)[k]? = some z → P[g + k]? = some z) ∧
  ((∀ k z, (condCall exL exInner)[k]? = some z → P[b + k]? = some z) → (Int.ofNat (b + 3 + exArgs.size + 2) + exT).toNat = g)

theorem exIt_chr (n : Nat) (ld : Array I3) (cc : Nat) (c : W) (h : BIt.chr ld cc c ∈ exIt n) : cc = exCc := by
  simp [exIt, exItems] at h; exact h.2.1
theorem exIt_int (n : Nat) (ld : Array I3) (c0 c1 en : Nat) (m : IN) (h : BIt.int ld c0 c1 en m ∈ exIt n) : False := by
  simp [exIt, exItems] at h
theorem exIt_str (n : Nat) (ld : Array I3) (s l : W) (h : BIt.str ld s l ∈ exIt n) : False := by
  simp [exIt, exItems] at h
theorem exIt_call (n : Nat) (cl : Array I3) (r : Nat) (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))
    (h : BIt.call cl r ob sr ∈ exIt n) : cl = condCall exL exInner ∧ r = (exRO n).1 ∧ ob = (exRO n).2 ∧ sr = exSr := by
  simp [exIt, exItems] at h; exact h

theorem exRO_len : ∀ n, (exRO n).2.length = (exRO n).1 * 2 ^ 0 := by
  intro n
  cases n with
  | zero => simp [exRO]
  | succ m =>
      have := outB_len 0 (fun _ => 0) (exIt m) (by
        intro cl r ob sr h; obtain ⟨-, h2, h3, -⟩ := exIt_call m cl r ob sr h; subst h2; subst h3; exact exRO_len m)
      simpa [exRO, exIt] using this

theorem exFrame_size : (fnFrame exPre exBody).size = 47 := by decide
theorem exUniq : ∀ j, j < 47 → (∀ k, k < 9 → j + k < 47 → (fnFrame exPre exBody)[j + k]? = (condCall exL exInner)[k]?) → 5 ≤ j → j = 27 := by
  decide +kernel

theorem exStep (g : Nat) (n : Nat) (hlt : n + 1 < 2 ^ 64) (hK : n = 0 ∨ (CallOkT 0 exScur exCap (exFr n) (fun _ => False) (fun k => k = exA ∨ k = exL) (exM n) (exEnvF g) (exPr n) (BIt.call exInner (exRO n).1 (exRO n).2 exSr))) :
    CallOkT 0 exScur exCap (exFr (n + 1)) (fun _ => False) (fun k => k = exA ∨ k = exL) (exM (n + 1)) (exEnvF g) (exPr (n + 1))
      (BIt.call exInner (exRO (n + 1)).1 (exRO (n + 1)).2 exSr) := by
  refine callSelfStep_ok 0 exTot exScur exSd exSl exCap exA exL 0 (BitVec.ofNat 64 n) (exFr n) (exEnvW g) (exEnvF g) (exPr n) (fun _ => False) (Or.inl rfl) (exIt n)
    ?hL ?hSS ?hTmb ?hal ?hcell ?hcc ?hcapc ?hcapcc ?hcapi exL (Or.inr rfl) exInner ?hshape ?hEnv3 ?hskip ?hK
    ?hob ?hFs ?hFi ?hsrI ?hnd ?hit ?his ?hil ?hid ?hen ?hdj ?hsb ?hne (exRO (n + 1)).2 exSr ?hsub ?hobsr exArgs exScur exCap (fun _ => False) (fun k => k = exA ∨ k = exL) (exM (n + 1)) (fun h => h) (fun h => h) exT g ?hargs ?hEI
  case hL =>
    intro it hit
    simp only [exIt, exItems, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · intro P b hP x hpc hS
      have hp : P[b]? = some (bb (I.movi 0 65)) := by simpa [exLd] using hP 0 (bb (I.movi 0 65)) (by simp [exLd])
      refine ⟨step3 (bb (I.movi 0 65)) x, Steps3.go' _ b hpc hp (Steps3.refl _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [bb, step3, step2, step, hpc, exLd, exC, St.set]
    · trivial
  case hSS =>
    intro k hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hk with rfl | rfl <;> decide
    · rcases hk with rfl | rfl <;> decide
    · rcases hk with rfl | rfl <;> decide
    · rcases hk with rfl | rfl <;> decide
    · rcases hk with rfl | rfl <;> decide
    · intro ld cc c h; rw [exIt_chr n ld cc c h]; rcases hk with rfl | rfl <;> decide
    · intro ld c0 c1 en m h; exact (exIt_int n ld c0 c1 en m h).elim
  case hTmb => intro j hj; exact hj.elim
  case hal => decide
  case hcell => decide
  case hcc => intro ld cc c h; rw [exIt_chr n ld cc c h]; decide
  case hcapc => decide
  case hcapcc => intro ld cc c h; rw [exIt_chr n ld cc c h]; decide
  case hcapi => intro ld c0 c1 en m h; exact (exIt_int n ld c0 c1 en m h).elim
  case hshape => intro cl r ob sr h; exact (exIt_call n cl r ob sr h).1
  case hFs => intro ld s l h; exact (exIt_str n ld s l h).elim
  case hFi => intro ld c0 c1 en m h; exact (exIt_int n ld c0 c1 en m h).elim
  case hsrI => intro cl r ob sr h k v hv; rw [(exIt_call n cl r ob sr h).2.2.2] at hv; simp [exSr] at hv
  case hit => intro ld c0 c1 en m h; exact (exIt_int n ld c0 c1 en m h).elim
  case his => intro ld c0 c1 en m h; exact (exIt_int n ld c0 c1 en m h).elim
  case hil => intro ld c0 c1 en m h; exact (exIt_int n ld c0 c1 en m h).elim
  case hid => intro ld c0 c1 en m h; exact (exIt_int n ld c0 c1 en m h).elim
  case hen => intro ld c0 c1 en m h; exact (exIt_int n ld c0 c1 en m h).elim
  case hsb => intro ld s l h; exact (exIt_str n ld s l h).elim
  case hne => decide
  case hsub => intro cl r ob sr h k v hv; rw [(exIt_call n cl r ob sr h).2.2.2] at hv; exact hv
  case hnd => simp [exIt, exItems, ccs]
  case hdj => simp [exIt, exItems, IntDisj]
  case hob =>
    intro cl r ob sr h
    obtain ⟨-, h2, h3, -⟩ := exIt_call n cl r ob sr h
    subst h2; subst h3
    exact exRO_len n
  case hobsr =>
    intro hb _
    show outB 0 hb (exIt n) = outB 0 (fun _ => 0) (exIt n)
    simp [exIt, exItems, outB, unitBytes]
  case hskip =>
    intro r ob sr h h0
    obtain ⟨-, h2, -, -⟩ := exIt_call n _ r ob sr h
    subst h2
    simp [exL, exA] at h0
    have h1 := congrArg BitVec.toNat h0
    simp at h1
    have : n = 0 := by omega
    subst this
    simp [exRO]
  case hK =>
    intro r ob sr h hne
    obtain ⟨-, h2, h3, h4⟩ := exIt_call n _ r ob sr h
    subst h2; subst h3; subst h4
    rcases hK with h0 | hk
    · subst h0; simp at hne
    · exact hk
  case hEnv3 =>
    intro P b hW hP
    exact ⟨hW.1, fun _ => hW.2 hP⟩
  case hargs =>
    intro P b hP x hpc hS
    have p0 : P[b]? = some (bb (I.ldr 0 exA)) := by simpa [exArgs] using hP 0 (bb (I.ldr 0 exA)) (by simp [exArgs])
    have p1 : P[b + 1]? = some (bb (I.ldr 1 exL)) := by simpa [exArgs] using hP 1 (bb (I.ldr 1 exL)) (by simp [exArgs])
    have p2 : P[b + 2]? = some (I3.subI 1 1 1) := by simpa [exArgs] using hP 2 (I3.subI 1 1 1) (by simp [exArgs])
    obtain ⟨x1, hx1⟩ : ∃ v, v = step3 (bb (I.ldr 0 exA)) x := ⟨_, rfl⟩
    obtain ⟨x2, hx2⟩ : ∃ v, v = step3 (bb (I.ldr 1 exL)) x1 := ⟨_, rfl⟩
    obtain ⟨x3, hx3⟩ : ∃ v, v = step3 (I3.subI 1 1 1) x2 := ⟨_, rfl⟩
    have q1 : x1.s.pc = b + 1 := by simp [hx1, bb, step3, step2, step, hpc]
    have q2 : x2.s.pc = b + 2 := by simp [hx2, bb, step3, step2, step, q1]
    have ha := hS exA (Or.inl rfl)
    have hl := hS exL (Or.inr rfl)
    simp [exM, exA, exL] at ha hl
    refine ⟨x3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Steps3.go' _ b hpc p0 ?_
      rw [← hx1]; refine Steps3.go' _ (b + 1) q1 p1 ?_
      rw [← hx2]; refine Steps3.go' _ (b + 2) q2 p2 ?_
      rw [← hx3]; exact Steps3.refl _
    · simp [hx3, step3, step2, step, q2, exArgs]
    · intro j _; simp [hx3, hx2, hx1, bb, step3, step2, step, St.set]
    · simp [hx3, hx2, hx1, bb, step3, step2, step]
    · simp [hx3, hx2, hx1, bb, step3, step2, step]
    · simp [hx3, hx2, hx1, bb, step3, step2, step]
    · simp [hx3, hx2, hx1, bb, step3, step2, step]
    · simp [hx3, hx2, hx1, bb, step3, step2, step, St.set, ha, exA, exL]
    · simp [hx3, hx2, hx1, bb, step3, step2, step, St.set, hl, exA, exL]
      bv_omega
  case hEI =>
    intro P b hF b' hlo hhi
    have hF' : FnEnv exArgs exPre exBody exScur exCap exT g P b := hF
    have hsz : (buildCode 0 exTot exScur exSd exSl exCap (exIt n)).size = 40 := by
      show exBody.size = 40
      decide
    have hps : (#[bb (I.str 0 exA), bb (I.str 1 exL)] ++ #[bb (I.str 8 exSd), bb (I.str 15 exSl)] : Array I3).size = 4 := by decide
    have hCs : (condCall exL exInner).size = 9 := by decide
    have hFs' : (fnFrame exPre exBody).size = 47 := exFrame_size
    have has : exArgs.size = 3 := by decide
    refine ⟨hF'.1, fun hP => ?_⟩
    rw [hsz, hps] at hhi
    rw [hps] at hlo
    have hu := exUniq (b' - g) (by omega) (by
      intro k hk hjk
      have h1 : (condCall exL exInner)[k]? = some ((condCall exL exInner)[k]'(by omega)) := Array.getElem?_eq_getElem (by omega)
      have h2 : (fnFrame exPre exBody)[b' - g + k]? = some ((fnFrame exPre exBody)[b' - g + k]'(by omega)) := Array.getElem?_eq_getElem (by omega)
      have h3 := hP k _ h1
      have h4 := hF'.1 (b' - g + k) _ h2
      have h5 : g + (b' - g + k) = b' + k := by omega
      rw [h5, h3] at h4
      rw [h1, h2]
      have := Option.some.inj h4
      rw [this]) (by omega)
    show (Int.ofNat (b' + 3 + exArgs.size + 2) + exT).toNat = g
    rw [has]
    simp only [exT, Int.ofNat_eq_coe]
    omega

/-- 自己再帰する最小の関数(`g(a, l)` = 文字 `A`(65)を 1 つ書き、`l ≠ 0` なら `g(a, l - 1)` の結果を続ける)の呼びの契約: 深さ `m ≥ 1` の呼び(返す器 = `m` 文字)は全部成り立つ -/
theorem exSelf_ok (g : Nat) : ∀ n, n + 1 < 2 ^ 64 →
    CallOkT 0 exScur exCap (exFr (n + 1)) (fun _ => False) (fun k => k = exA ∨ k = exL) (exM (n + 1)) (exEnvF g) (exPr (n + 1))
      (BIt.call exInner (exRO (n + 1)).1 (exRO (n + 1)).2 exSr) := by
  have := callSelfRec_ok (fun m => m < 2 ^ 64 → CallOkT 0 exScur exCap (exFr m) (fun _ => False) (fun k => k = exA ∨ k = exL) (exM m) (exEnvF g) (exPr m)
      (BIt.call exInner (exRO m).1 (exRO m).2 exSr)) (by
    intro n hn hlt
    refine exStep g n hlt ?_
    rcases hn with h0 | hk
    · exact Or.inl h0
    · exact Or.inr (hk (by omega)))
  intro n hn
  exact this n hn

/-- 契約の「変わってよいセル」`Tmp` を広げても契約は成り立つ -/
theorem CallOkT_tmp (sh scur cap : Nat) (Fr Tmp Tmp' S : Nat → Prop) (M0 : Nat → W)
    (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop) (hT : ∀ j, Tmp j → Tmp' j) :
    ∀ it, CallOkT sh scur cap Fr Tmp S M0 Env Pr it → CallOkT sh scur cap Fr Tmp' S M0 Env Pr it
  | .call cl r ob sr, h => by
    intro P b hEn hcl x hpc hPr hsr hr hob hS
    obtain ⟨y, gy, py, r1, ob1, fr1, m1, h1, sp1, k1⟩ := h P b hEn hcl x hpc hPr hsr hr hob hS
    exact ⟨y, gy, py, r1, ob1, fr1, fun j hj => m1 j (fun h => hj (hT j h)), h1, sp1, k1⟩
  | .str .., _ => by simp only [CallOkT]
  | .chr .., _ => by simp only [CallOkT]
  | .int .., _ => by simp only [CallOkT]

/-- 実例の確認: 深さ 3 の器は 3 文字(`A` が 3 つ)、深さ 0 は空 -/
example : (exRO 3).1 = 3 := by decide
example : (exRO 0).1 = 0 := rfl
#print axioms exSelf_ok




/-- 2 段の呼びの端から端: 呼び元 `f` の実引数列 → 呼び先 `g`(本体の呼びは全部、同じ葉 `h`(`Litems`)への、`g` の仮引数のセル `a`・`l` を読む実引数列 `argsCode a l u2 v2` による呼び)
→ 葉 `h`。`g` を呼ぶ `CallOkT` を、`callNestQ_ok` と `callLeafArgs_ok` から導く -/
theorem callNestLeafArgs_ok (sh : Nat) (V0 V1 : W) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (Ltot Lscur Lsdest Lslim Lcap : Nat) (La Ll : Nat)
    (Litems : List BIt)
    (LhL : ∀ it ∈ Litems, LdOkQ (fun k => k = La ∨ k = Ll) (fun k => if k = La then V0 else if k = Ll then V1 else 0) it)
    (LhSS : ∀ k, (k = La ∨ k = Ll) → k ≠ Ltot ∧ k ≠ Lscur ∧ k ≠ Lsdest ∧ k ≠ Lslim ∧ k ≠ Lcap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ Litems → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → k ≠ c0 ∧ k ≠ c1))
    (Lhal : La ≠ Ll)
    (Lhcell : Ltot ≠ Lslim ∧ Ltot ≠ Lsdest ∧ Lscur ≠ Lslim ∧ Lscur ≠ Lsdest)
    (Lhcc : ∀ ld cc c, BIt.chr ld cc c ∈ Litems → cc ≠ Ltot ∧ cc ≠ Lscur ∧ cc ≠ Lslim ∧ cc ≠ Lsdest)
    (Lhcapc : Lcap ≠ Ltot ∧ Lcap ≠ Lscur ∧ Lcap ≠ Lslim ∧ Lcap ≠ Lsdest)
    (Lhcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ Litems → cc ≠ Lcap)
    (Lhcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Lcap ∧ c1 ≠ Lcap)
    (Lhnc : ∀ cl r Lob Lsr, BIt.call cl r Lob Lsr ∉ Litems)
    (Lhnd : (ccs Litems).Nodup)
    (Lhit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Ltot ∧ c1 ≠ Ltot)
    (Lhis : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Lscur ∧ c1 ≠ Lscur)
    (Lhil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Lslim ∧ c1 ≠ Lslim)
    (Lhid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Lsdest ∧ c1 ≠ Lsdest)
    (Lhen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → 21 ≤ en ∧ en < 2 ^ 63)
    (Lhdj : IntDisj Litems)
    (Lhsb : ∀ ld s Ll, BIt.str ld s Ll ∈ Litems → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ Litems →
        s.toNat + Ll.toNat * 2 ^ sh ≤ en - 21 ∨ en ≤ s.toNat)
    (Lhne : Lsdest ≠ Lslim)
     (tot scur sdest slim cap : Nat) (a l : Nat) (u2 v2 : Nat) (huv2 : u2 ≠ v2) (lt : Int) (lg : Nat)
    (items : List BIt)
    (hL : ∀ it ∈ items, LdOkQ (fun k => k = a ∨ k = l) (fun k => if k = a then V0 else if k = l then V1 else 0) it)
    (hSS : ∀ k, (k = a ∨ k = l) → k ≠ tot ∧ k ≠ scur ∧ k ≠ sdest ∧ k ≠ slim ∧ k ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k ≠ c0 ∧ k ≠ c1))
    (hTmb : ∀ j, (j = u2 ∨ j = v2) → j ≠ tot ∧ j ≠ scur ∧ j ≠ sdest ∧ j ≠ slim ∧ j ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → j ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, (k = a ∨ k = l) → j ≠ k))
    (hal : a ≠ l)
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest)
    (hcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot ∧ cc ≠ scur ∧ cc ≠ slim ∧ cc ≠ sdest)
    (hcapc : cap ≠ tot ∧ cap ≠ scur ∧ cap ≠ slim ∧ cap ≠ sdest)
    (hcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ cap)
    (hcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ cap ∧ c1 ≠ cap)
    (hob : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ob.length = r * 2 ^ sh)
    (hFs : ∀ ld s l, BIt.str ld s l ∈ items → ∀ j, j < l.toNat * 2 ^ sh → ¬ IntBuf Litems (s.toNat + j))
    (hFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → ∀ k, en - 21 ≤ k → k < en → ¬ IntBuf Litems k)
    (hsrI : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → ¬ IntBuf items k)
    (hnd : (ccs items).Nodup)
    (hit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot)
    (his : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ scur ∧ c1 ≠ scur)
    (hil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ slim ∧ c1 ≠ slim)
    (hid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ sdest ∧ c1 ≠ sdest)
    (hen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → 21 ≤ en ∧ en < 2 ^ 63)
    (hdj : IntDisj items)
    (hsb : ∀ ld s l, BIt.str ld s l ∈ items → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ items →
        s.toNat + l.toNat * 2 ^ sh ≤ en - 21 ∨ en ≤ s.toNat)
    (hne : sdest ≠ slim)
    (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))
    (hsub : ∀ cl r ob' sr', BIt.call cl r ob' sr' ∈ items → ∀ k v, sr' k = some v → sr k = some v)
    (hobsr : ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb items = ob)
        (hcalls : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items →
      cl = callSite (argsCode a l u2 v2) scur cap lt ∧ r = tw Litems ∧
      ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb Litems = ob)
(args : Array I3) (scur' cap' : Nat) (Tmp : Nat → Prop) (SC : Nat → Prop) (MC : Nat → W) (hTs : ¬ Tmp scur') (hTc : ¬ Tmp cap') (t : Int) (g : Nat)
    (hargs : ∀ (P : Array I3) (b : Nat), (∀ k z, args[k]? = some z → P[b + k]? = some z) →
      ∀ x : HSt, x.s.pc = b → (∀ k, SC k → x.s.m k = MC k) → ∃ x' : HSt, Steps3 P x x' ∧ x'.s.pc = b + args.size ∧ (∀ j, ¬ Tmp j → x'.s.m j = x.s.m j) ∧
        x'.h = x.h ∧ x'.hb = x.hb ∧ x'.sp = x.sp ∧ x'.s.stk = x.s.stk ∧ x'.s.r 0 = V0 ∧ x'.s.r 1 = V1)
    (hEI : ∀ P b, FnEnv args (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]) (buildCode sh tot scur sdest slim cap items) scur' cap' t g P b →
      EnvBody (FnEnv (argsCode a l u2 v2) (#[bb (I.str 0 La), bb (I.str 1 Ll)] ++ #[bb (I.str 8 Lsdest), bb (I.str 15 Lslim)]) (buildCode sh Ltot Lscur Lsdest Lslim Lcap Litems) scur cap lt lg) P (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]) (buildCode sh tot scur sdest slim cap items) g) :
    CallOkT sh scur' cap' (fun k => IntBuf items k ∨ IntBuf Litems k) Tmp SC MC
      (FnEnv args (#[bb (I.str 0 a), bb (I.str 1 l)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]) (buildCode sh tot scur sdest slim cap items) scur' cap' t g)
      (NestPr sh (IntBuf Litems) (LeafPr sh Litems) items) (BIt.call (callSite args scur' cap' t) (tw items) ob sr) := by
  have hus : scur ≠ u2 ∧ scur ≠ v2 := ⟨fun h => (hTmb u2 (Or.inl rfl)).2.1 h.symm, fun h => (hTmb v2 (Or.inr rfl)).2.1 h.symm⟩
  have huc : cap ≠ u2 ∧ cap ≠ v2 := ⟨fun h => (hTmb u2 (Or.inl rfl)).2.2.2.2.1 h.symm, fun h => (hTmb v2 (Or.inr rfl)).2.2.2.2.1 h.symm⟩
  refine callNestQ_ok sh tot scur sdest slim cap a l V0 V1 (IntBuf Litems) (FnEnv (argsCode a l u2 v2) (#[bb (I.str 0 La), bb (I.str 1 Ll)] ++ #[bb (I.str 8 Lsdest), bb (I.str 15 Lslim)]) (buildCode sh Ltot Lscur Lsdest Lslim Lcap Litems) scur cap lt lg) (LeafPr sh Litems) (fun j => j = u2 ∨ j = v2)
    hsh items hL hSS hTmb hal hcell hcc hcapc hcapcc hcapi ?_ hob hFs hFi hsrI hnd hit his hil hid hen hdj hsb hne ob sr hsub hobsr
    args scur' cap' Tmp SC MC hTs hTc t g hargs hEI
  intro it hit'
  cases it with
  | call cl r ob' sr' =>
    obtain ⟨h1, h2, h3⟩ := hcalls cl r ob' sr' hit'
    subst h1; subst h2
    exact callLeafArgs_ok sh Ltot Lscur Lsdest Lslim Lcap La Ll V0 V1 hsh Litems LhL LhSS Lhal Lhcell Lhcc Lhcapc Lhcapcc Lhcapi Lhnc Lhnd Lhit Lhis Lhil Lhid
      Lhen Lhdj Lhsb Lhne ob' sr' h3 a l u2 v2 hal huv2 scur cap hus huc lt lg
  | _ => trivial

#print axioms callNestLeafArgs_ok


/-- 呼び元 `f` の本体(文字列・文字・数・葉の呼び先 `h` への呼び)から `build_okQ` の結論を、実コードの実引数列 `argsCode p q u v`(`f` の仮引数のセル `p`・`q`)と
葉の呼び先の実コードから導く。呼びの契約 `hCO` は `callLeafArgs_ok` で出す -/
theorem buildLeafArgsCalls_ok (P : Array I3) (sh tot scur sdest slim cap : Nat) (V0 V1 : W) (p q u v : Nat) (hpq : p ≠ q) (huv : u ≠ v)
    (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (lt : Int) (lg : Nat) (Ltot Lscur Lsdest Lslim Lcap : Nat) (La Ll : Nat)
    (Litems : List BIt)
    (LhL : ∀ it ∈ Litems, LdOkQ (fun k => k = La ∨ k = Ll) (fun k => if k = La then V0 else if k = Ll then V1 else 0) it)
    (LhSS : ∀ k, (k = La ∨ k = Ll) → k ≠ Ltot ∧ k ≠ Lscur ∧ k ≠ Lsdest ∧ k ≠ Lslim ∧ k ≠ Lcap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ Litems → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → k ≠ c0 ∧ k ≠ c1))
    (Lhal : La ≠ Ll)
    (Lhcell : Ltot ≠ Lslim ∧ Ltot ≠ Lsdest ∧ Lscur ≠ Lslim ∧ Lscur ≠ Lsdest)
    (Lhcc : ∀ ld cc c, BIt.chr ld cc c ∈ Litems → cc ≠ Ltot ∧ cc ≠ Lscur ∧ cc ≠ Lslim ∧ cc ≠ Lsdest)
    (Lhcapc : Lcap ≠ Ltot ∧ Lcap ≠ Lscur ∧ Lcap ≠ Lslim ∧ Lcap ≠ Lsdest)
    (Lhcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ Litems → cc ≠ Lcap)
    (Lhcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Lcap ∧ c1 ≠ Lcap)
    (Lhnc : ∀ cl r Lob Lsr, BIt.call cl r Lob Lsr ∉ Litems)
    (Lhnd : (ccs Litems).Nodup)
    (Lhit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Ltot ∧ c1 ≠ Ltot)
    (Lhis : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Lscur ∧ c1 ≠ Lscur)
    (Lhil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Lslim ∧ c1 ≠ Lslim)
    (Lhid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Lsdest ∧ c1 ≠ Lsdest)
    (Lhen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → 21 ≤ en ∧ en < 2 ^ 63)
    (Lhdj : IntDisj Litems)
    (Lhsb : ∀ ld s Ll, BIt.str ld s Ll ∈ Litems → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ Litems →
        s.toNat + Ll.toNat * 2 ^ sh ≤ en - 21 ∨ en ≤ s.toNat)
    (Lhne : Lsdest ≠ Lslim)
    
    (items : List BIt) (b : Nat)
    (hcalls : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items →
      cl = callSite (argsCode p q u v) scur cap lt ∧ r = tw Litems ∧
      ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb Litems = ob)
    (hEnv : EnvOn (FnEnv (argsCode p q u v) (#[bb (I.str 0 La), bb (I.str 1 Ll)] ++ #[bb (I.str 8 Lsdest), bb (I.str 15 Lslim)]) (buildCode sh Ltot Lscur Lsdest Lslim Lcap Litems) scur cap lt lg) P b (b + (buildCode sh tot scur sdest slim cap items).size))
    (hP : ∀ k z, (buildCode sh tot scur sdest slim cap items)[k]? = some z → P[b + k]? = some z)
    (hL : ∀ it ∈ items, LdOkQ (fun k => k = p ∨ k = q) (fun k => if k = p then V0 else if k = q then V1 else 0) it)
    (hSS : ∀ k, (k = p ∨ k = q) → k ≠ tot ∧ k ≠ scur ∧ k ≠ sdest ∧ k ≠ slim ∧ k ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k ≠ c0 ∧ k ≠ c1))
    (hTmb : ∀ j, (j = u ∨ j = v) → j ≠ tot ∧ j ≠ scur ∧ j ≠ sdest ∧ j ≠ slim ∧ j ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → j ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, (k = p ∨ k = q) → j ≠ k))
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest)
    (hcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot ∧ cc ≠ scur ∧ cc ≠ slim ∧ cc ≠ sdest)
    (hcapc : cap ≠ tot ∧ cap ≠ scur ∧ cap ≠ slim ∧ cap ≠ sdest)
    (hcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ cap)
    (hcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ cap ∧ c1 ≠ cap)
    (hob : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ob.length = r * 2 ^ sh)
    (hFs : ∀ ld s l, BIt.str ld s l ∈ items → ∀ j, j < l.toNat * (2 ^ sh) → ¬ IntBuf Litems (s.toNat + j))
    (hFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → ∀ k, en - 21 ≤ k → k < en → ¬ IntBuf Litems k)
    (hnd : (ccs items).Nodup)
    (hit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot)
    (his : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ scur ∧ c1 ≠ scur)
    (hil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ slim ∧ c1 ≠ slim)
    (hid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ sdest ∧ c1 ≠ sdest)
    (hen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → 21 ≤ en ∧ en < 2 ^ 63)
    (hdj : IntDisj items)
    (x : HSt) (hpc : x.s.pc = b) (hxS : ∀ k, (k = p ∨ k = q) → x.s.m k = (if k = p then V0 else if k = q then V1 else 0))
    (hrK : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → r ≤ (x.s.m slim).toNat - cnt items)
    (hFd : ∀ j, j < tw items * (2 ^ sh) → ¬ IntBuf Litems ((x.s.m sdest).toNat + j))
    (hFc : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → ¬ IntBuf Litems k ∧ ∀ j, j < tw items * (2 ^ sh) → k ≠ (x.s.m sdest).toNat + j)
    (hsr : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → hbUpd items x.hb k = v)
    (hPr : ∀ D, (x.s.m sdest).toNat ≤ D → D ≤ (x.s.m sdest).toNat + tw items * (2 ^ sh) → LeafPr sh Litems D)
    (hD : (x.s.m sdest).toNat + (tw items + 1) * (2 ^ sh) < 2 ^ 64)
    (hdis : ∀ ld s l, BIt.str ld s l ∈ items → s.toNat + l.toNat * (2 ^ sh) < 2 ^ 64 ∧
        ((x.s.m sdest).toNat + tw items * (2 ^ sh) ≤ s.toNat ∨ s.toNat + l.toNat * (2 ^ sh) ≤ (x.s.m sdest).toNat))
    (hfr : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items →
        (x.s.m sdest).toNat + tw items * (2 ^ sh) ≤ en - 21 ∨ en ≤ (x.s.m sdest).toNat)
    (hsb : ∀ ld s l, BIt.str ld s l ∈ items → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ items →
        s.toNat + l.toNat * (2 ^ sh) ≤ en - 21 ∨ en ≤ s.toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (buildCode sh tot scur sdest slim cap items).size ∧
      (cnt items ≤ (x.s.m slim).toNat → y.s.r 0 = x.s.m sdest ∧ (y.s.r 1).toNat = tw items ∧
        (∀ j, j < tw items * (2 ^ sh) → (outB sh x.hb items)[j]? = some (y.hb ((x.s.m sdest).toNat + j))) ∧
        (∀ k, (∀ j, j < tw items * (2 ^ sh) → k ≠ (x.s.m sdest).toNat + j) → ¬ IntBuf Litems k → y.hb k = hbUpd items x.hb k)) ∧
      ((x.s.m slim).toNat < cnt items → y.s.r 0 = 0 ∧ y.s.r 1 = 0 ∧ y.hb = hbUpd items x.hb) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  have hus : scur ≠ u ∧ scur ≠ v := ⟨fun h => (hTmb u (Or.inl rfl)).2.1 h.symm, fun h => (hTmb v (Or.inr rfl)).2.1 h.symm⟩
  have huc : cap ≠ u ∧ cap ≠ v := ⟨fun h => (hTmb u (Or.inl rfl)).2.2.2.2.1 h.symm, fun h => (hTmb v (Or.inr rfl)).2.2.2.2.1 h.symm⟩
  refine build_okQ (fun k => k = p ∨ k = q) (fun k => if k = p then V0 else if k = q then V1 else 0) P sh (2 ^ sh) tot scur sdest slim cap (IntBuf Litems)
    (FnEnv (argsCode p q u v) (#[bb (I.str 0 La), bb (I.str 1 Ll)] ++ #[bb (I.str 8 Lsdest), bb (I.str 15 Lslim)]) (buildCode sh Ltot Lscur Lsdest Lslim Lcap Litems) scur cap lt lg) (LeafPr sh Litems) (fun j => j = u ∨ j = v) rfl hsh items b hEnv hP hL hSS hTmb hcell hcc hcapc hcapcc hcapi ?_ hob hFs hFi hnd hit his hil hid hen hdj x hpc hxS hrK hFd hFc hsr hPr hD hdis hfr hsb
  intro it hit'
  cases it with
  | call cl r ob' sr' =>
    obtain ⟨h1, h2, h3⟩ := hcalls cl r ob' sr' hit'
    subst h1; subst h2
    exact callLeafArgs_ok sh Ltot Lscur Lsdest Lslim Lcap La Ll V0 V1 hsh Litems LhL LhSS Lhal Lhcell Lhcc Lhcapc Lhcapcc Lhcapi Lhnc Lhnd Lhit Lhis Lhil Lhid
      Lhen Lhdj Lhsb Lhne ob' sr' h3 p q u v hpq huv scur cap hus huc lt lg
  | _ => trivial

#print axioms buildLeafArgsCalls_ok


/-- 呼び元 `f` の本体全体の契約を、呼び先 `g`(本体は葉 `h` への呼びだけ)の 2 段の呼びを通して実コードから導く
(`buildLeafArgsCalls_ok` の呼び先が入れ子の版。呼びの契約は `callNestLeafArgs_ok`、足跡は `IntBuf g ∨ IntBuf h`、入口の条件は `NestPr`) -/
theorem buildNestLeafArgsCalls_ok (P : Array I3) (sh tot scur sdest slim cap : Nat) (V0 V1 : W) (p q u v : Nat) (hpq : p ≠ q) (huv : u ≠ v)
    (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (lt : Int) (lg : Nat)
    (Ltot Lscur Lsdest Lslim Lcap : Nat)
    (La Ll : Nat)
    (Litems : List BIt)
    (LhL : ∀ it ∈ Litems, LdOkQ (fun k => k = La ∨ k = Ll) (fun k => if k = La then V0 else if k = Ll then V1 else 0) it)
    (LhSS : ∀ k, (k = La ∨ k = Ll) → k ≠ Ltot ∧ k ≠ Lscur ∧ k ≠ Lsdest ∧ k ≠ Lslim ∧ k ≠ Lcap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ Litems → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → k ≠ c0 ∧ k ≠ c1))
    (Lhal : La ≠ Ll)
    (Lhcell : Ltot ≠ Lslim ∧ Ltot ≠ Lsdest ∧ Lscur ≠ Lslim ∧ Lscur ≠ Lsdest)
    (Lhcc : ∀ ld cc c, BIt.chr ld cc c ∈ Litems → cc ≠ Ltot ∧ cc ≠ Lscur ∧ cc ≠ Lslim ∧ cc ≠ Lsdest)
    (Lhcapc : Lcap ≠ Ltot ∧ Lcap ≠ Lscur ∧ Lcap ≠ Lslim ∧ Lcap ≠ Lsdest)
    (Lhcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ Litems → cc ≠ Lcap)
    (Lhcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Lcap ∧ c1 ≠ Lcap)
    (Lhnc : ∀ cl r Lob Lsr, BIt.call cl r Lob Lsr ∉ Litems)
    (Lhnd : (ccs Litems).Nodup)
    (Lhit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Ltot ∧ c1 ≠ Ltot)
    (Lhis : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Lscur ∧ c1 ≠ Lscur)
    (Lhil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Lslim ∧ c1 ≠ Lslim)
    (Lhid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → c0 ≠ Lsdest ∧ c1 ≠ Lsdest)
    (Lhen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Litems → 21 ≤ en ∧ en < 2 ^ 63)
    (Lhdj : IntDisj Litems)
    (Lhsb : ∀ ld s Ll, BIt.str ld s Ll ∈ Litems → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ Litems →
        s.toNat + Ll.toNat * 2 ^ sh ≤ en - 21 ∨ en ≤ s.toNat)
    (Lhne : Lsdest ≠ Lslim)
    (Gtot Gscur Gsdest Gslim Gcap : Nat)
    (Ga Gl : Nat)
    (Gu2 Gv2 : Nat)
    (Ghuv2 : Gu2 ≠ Gv2)
    (mt : Int)
    (mg : Nat)
    (Gitems : List BIt)
    (GhL : ∀ it ∈ Gitems, LdOkQ (fun k => k = Ga ∨ k = Gl) (fun k => if k = Ga then V0 else if k = Gl then V1 else 0) it)
    (GhSS : ∀ k, (k = Ga ∨ k = Gl) → k ≠ Gtot ∧ k ≠ Gscur ∧ k ≠ Gsdest ∧ k ≠ Gslim ∧ k ≠ Gcap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ Gitems → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Gitems → k ≠ c0 ∧ k ≠ c1))
    (GhTmb : ∀ j, (j = Gu2 ∨ j = Gv2) → j ≠ Gtot ∧ j ≠ Gscur ∧ j ≠ Gsdest ∧ j ≠ Gslim ∧ j ≠ Gcap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ Gitems → j ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Gitems → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, (k = Ga ∨ k = Gl) → j ≠ k))
    (Ghal : Ga ≠ Gl)
    (Ghcell : Gtot ≠ Gslim ∧ Gtot ≠ Gsdest ∧ Gscur ≠ Gslim ∧ Gscur ≠ Gsdest)
    (Ghcc : ∀ ld cc c, BIt.chr ld cc c ∈ Gitems → cc ≠ Gtot ∧ cc ≠ Gscur ∧ cc ≠ Gslim ∧ cc ≠ Gsdest)
    (Ghcapc : Gcap ≠ Gtot ∧ Gcap ≠ Gscur ∧ Gcap ≠ Gslim ∧ Gcap ≠ Gsdest)
    (Ghcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ Gitems → cc ≠ Gcap)
    (Ghcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Gitems → c0 ≠ Gcap ∧ c1 ≠ Gcap)
    (Ghob : ∀ cl r ob sr, BIt.call cl r ob sr ∈ Gitems → ob.length = r * 2 ^ sh)
    (GhFs : ∀ ld s Gl, BIt.str ld s Gl ∈ Gitems → ∀ j, j < Gl.toNat * 2 ^ sh → ¬ IntBuf Litems (s.toNat + j))
    (GhFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Gitems → ∀ k, en - 21 ≤ k → k < en → ¬ IntBuf Litems k)
    (GhsrI : ∀ cl r ob sr, BIt.call cl r ob sr ∈ Gitems → ∀ k v, sr k = some v → ¬ IntBuf Gitems k)
    (Ghnd : (ccs Gitems).Nodup)
    (Ghit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Gitems → c0 ≠ Gtot ∧ c1 ≠ Gtot)
    (Ghis : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Gitems → c0 ≠ Gscur ∧ c1 ≠ Gscur)
    (Ghil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Gitems → c0 ≠ Gslim ∧ c1 ≠ Gslim)
    (Ghid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Gitems → c0 ≠ Gsdest ∧ c1 ≠ Gsdest)
    (Ghen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ Gitems → 21 ≤ en ∧ en < 2 ^ 63)
    (Ghdj : IntDisj Gitems)
    (Ghsb : ∀ ld s Gl, BIt.str ld s Gl ∈ Gitems → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ Gitems →
        s.toNat + Gl.toNat * 2 ^ sh ≤ en - 21 ∨ en ≤ s.toNat)
    (Ghne : Gsdest ≠ Gslim)
    (Ghcalls : ∀ cl r ob sr, BIt.call cl r ob sr ∈ Gitems →
      cl = callSite (argsCode Ga Gl Gu2 Gv2) Gscur Gcap mt ∧ r = tw Litems ∧
      ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb Litems = ob)
    (hEI : ∀ P' b', FnEnv (argsCode p q u v) (#[bb (I.str 0 Ga), bb (I.str 1 Gl)] ++ #[bb (I.str 8 Gsdest), bb (I.str 15 Gslim)]) (buildCode sh Gtot Gscur Gsdest Gslim Gcap Gitems) scur cap lt lg P' b' →
      EnvBody (FnEnv (argsCode Ga Gl Gu2 Gv2) (#[bb (I.str 0 La), bb (I.str 1 Ll)] ++ #[bb (I.str 8 Lsdest), bb (I.str 15 Lslim)]) (buildCode sh Ltot Lscur Lsdest Lslim Lcap Litems) Gscur Gcap mt mg) P' (#[bb (I.str 0 Ga), bb (I.str 1 Gl)] ++ #[bb (I.str 8 Gsdest), bb (I.str 15 Gslim)]) (buildCode sh Gtot Gscur Gsdest Gslim Gcap Gitems) lg)
    (items : List BIt)
    (b : Nat)
    (hcalls : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items →
      cl = callSite (argsCode p q u v) scur cap lt ∧ r = tw Gitems ∧
      (∀ cl2 r2 ob2 sr2, BIt.call cl2 r2 ob2 sr2 ∈ Gitems → ∀ k v, sr2 k = some v → sr k = some v) ∧
      ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb Gitems = ob)
    (hEnv : EnvOn (FnEnv (argsCode p q u v) (#[bb (I.str 0 Ga), bb (I.str 1 Gl)] ++ #[bb (I.str 8 Gsdest), bb (I.str 15 Gslim)]) (buildCode sh Gtot Gscur Gsdest Gslim Gcap Gitems) scur cap lt lg) P b (b + (buildCode sh tot scur sdest slim cap items).size))
    (hP : ∀ k z, (buildCode sh tot scur sdest slim cap items)[k]? = some z → P[b + k]? = some z)
    (hL : ∀ it ∈ items, LdOkQ (fun k => k = p ∨ k = q) (fun k => if k = p then V0 else if k = q then V1 else 0) it)
    (hSS : ∀ k, (k = p ∨ k = q) → k ≠ tot ∧ k ≠ scur ∧ k ≠ sdest ∧ k ≠ slim ∧ k ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k ≠ c0 ∧ k ≠ c1))
    (hTmb : ∀ j, (j = u ∨ j = v) → j ≠ tot ∧ j ≠ scur ∧ j ≠ sdest ∧ j ≠ slim ∧ j ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → j ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, (k = p ∨ k = q) → j ≠ k))
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest)
    (hcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot ∧ cc ≠ scur ∧ cc ≠ slim ∧ cc ≠ sdest)
    (hcapc : cap ≠ tot ∧ cap ≠ scur ∧ cap ≠ slim ∧ cap ≠ sdest)
    (hcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ cap)
    (hcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ cap ∧ c1 ≠ cap)
    (hob : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ob.length = r * 2 ^ sh)
    (hFs : ∀ ld s l, BIt.str ld s l ∈ items → ∀ j, j < l.toNat * (2 ^ sh) → ¬ (IntBuf Gitems (s.toNat + j) ∨ IntBuf Litems (s.toNat + j)))
    (hFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → ∀ k, en - 21 ≤ k → k < en → ¬ (IntBuf Gitems k ∨ IntBuf Litems k))
    (hnd : (ccs items).Nodup)
    (hit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot)
    (his : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ scur ∧ c1 ≠ scur)
    (hil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ slim ∧ c1 ≠ slim)
    (hid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ sdest ∧ c1 ≠ sdest)
    (hen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → 21 ≤ en ∧ en < 2 ^ 63)
    (hdj : IntDisj items)
    (x : HSt)
    (hpc : x.s.pc = b)
    (hxS : ∀ k, (k = p ∨ k = q) → x.s.m k = (if k = p then V0 else if k = q then V1 else 0))
    (hrK : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → r ≤ (x.s.m slim).toNat - cnt items)
    (hFd : ∀ j, j < tw items * (2 ^ sh) → ¬ (IntBuf Gitems ((x.s.m sdest).toNat + j) ∨ IntBuf Litems ((x.s.m sdest).toNat + j)))
    (hFc : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → ¬ (IntBuf Gitems k ∨ IntBuf Litems k) ∧ ∀ j, j < tw items * (2 ^ sh) → k ≠ (x.s.m sdest).toNat + j)
    (hsr : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → hbUpd items x.hb k = v)
    (hPr : ∀ D, (x.s.m sdest).toNat ≤ D → D ≤ (x.s.m sdest).toNat + tw items * (2 ^ sh) → NestPr sh (IntBuf Litems) (LeafPr sh Litems) Gitems D)
    (hD : (x.s.m sdest).toNat + (tw items + 1) * (2 ^ sh) < 2 ^ 64)
    (hdis : ∀ ld s l, BIt.str ld s l ∈ items → s.toNat + l.toNat * (2 ^ sh) < 2 ^ 64 ∧
        ((x.s.m sdest).toNat + tw items * (2 ^ sh) ≤ s.toNat ∨ s.toNat + l.toNat * (2 ^ sh) ≤ (x.s.m sdest).toNat))
    (hfr : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items →
        (x.s.m sdest).toNat + tw items * (2 ^ sh) ≤ en - 21 ∨ en ≤ (x.s.m sdest).toNat)
    (hsb : ∀ ld s l, BIt.str ld s l ∈ items → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ items →
        s.toNat + l.toNat * (2 ^ sh) ≤ en - 21 ∨ en ≤ s.toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (buildCode sh tot scur sdest slim cap items).size ∧
      (cnt items ≤ (x.s.m slim).toNat → y.s.r 0 = x.s.m sdest ∧ (y.s.r 1).toNat = tw items ∧
        (∀ j, j < tw items * (2 ^ sh) → (outB sh x.hb items)[j]? = some (y.hb ((x.s.m sdest).toNat + j))) ∧
        (∀ k, (∀ j, j < tw items * (2 ^ sh) → k ≠ (x.s.m sdest).toNat + j) → ¬ (IntBuf Gitems k ∨ IntBuf Litems k) → y.hb k = hbUpd items x.hb k)) ∧
      ((x.s.m slim).toNat < cnt items → y.s.r 0 = 0 ∧ y.s.r 1 = 0 ∧ y.hb = hbUpd items x.hb) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk  := by
  have hus : scur ≠ u ∧ scur ≠ v := ⟨fun h => (hTmb u (Or.inl rfl)).2.1 h.symm, fun h => (hTmb v (Or.inr rfl)).2.1 h.symm⟩
  have huc : cap ≠ u ∧ cap ≠ v := ⟨fun h => (hTmb u (Or.inl rfl)).2.2.2.2.1 h.symm, fun h => (hTmb v (Or.inr rfl)).2.2.2.2.1 h.symm⟩
  refine build_okQ (fun k => k = p ∨ k = q) (fun k => if k = p then V0 else if k = q then V1 else 0) P sh (2 ^ sh) tot scur sdest slim cap
    (fun k => IntBuf Gitems k ∨ IntBuf Litems k) (FnEnv (argsCode p q u v) (#[bb (I.str 0 Ga), bb (I.str 1 Gl)] ++ #[bb (I.str 8 Gsdest), bb (I.str 15 Gslim)]) (buildCode sh Gtot Gscur Gsdest Gslim Gcap Gitems) scur cap lt lg)
    (NestPr sh (IntBuf Litems) (LeafPr sh Litems) Gitems) (fun j => j = u ∨ j = v) rfl hsh items b hEnv hP hL hSS hTmb hcell hcc hcapc hcapcc hcapi ?_ hob hFs hFi hnd hit his hil hid hen hdj x hpc hxS hrK hFd hFc hsr hPr hD hdis hfr hsb
  intro it hit'
  cases it with
  | call cl r ob' sr' =>
    obtain ⟨h1, h2, h3, h4⟩ := hcalls cl r ob' sr' hit'
    subst h1; subst h2
    exact callNestLeafArgs_ok sh V0 V1 hsh Ltot Lscur Lsdest Lslim Lcap La Ll Litems LhL LhSS Lhal Lhcell Lhcc Lhcapc Lhcapcc Lhcapi Lhnc Lhnd Lhit Lhis Lhil Lhid Lhen Lhdj Lhsb Lhne Gtot Gscur Gsdest Gslim Gcap Ga Gl Gu2 Gv2 Ghuv2 mt mg Gitems GhL GhSS GhTmb Ghal Ghcell Ghcc Ghcapc Ghcapcc Ghcapi
      Ghob GhFs GhFi GhsrI Ghnd Ghit Ghis Ghil Ghid Ghen Ghdj Ghsb Ghne ob' sr' h3 h4 Ghcalls
      (argsCode p q u v) scur cap (fun j => j = u ∨ j = v) (fun k => k = p ∨ k = q) (fun k => if k = p then V0 else if k = q then V1 else 0)
      (fun h => h.elim (fun h' => hus.1 h') (fun h' => hus.2 h')) (fun h => h.elim (fun h' => huc.1 h') (fun h' => huc.2 h')) lt lg
      (fun P b hP x hpc hS => argsQ_hargs p q u v V0 V1 hpq huv P b hP x hpc hS) hEI
  | _ => trivial

#print axioms buildNestLeafArgsCalls_ok


/-! ### 任意の深さの入れ子の呼び(鎖): `f → g1 → g2 → … → gn`(`gn` は呼びを持たない)。各段 `callNestQ_ok` を 1 段ずつ重ねる -/

/-- 鎖の 1 段(呼ばれる関数 1 つ)の名前と置き場: `tot`~`cap` は本体 `buildCode` のセル、`a`・`l` は仮引数のセル、
`u2`・`v2` は次の段を呼ぶ実引数列 `argsCode a l u2 v2` の一時セル、`mt`・`mg` は次の段への `bl` の相対距離と次の段の置き場 -/
structure NLv where
  tot : Nat
  scur : Nat
  sdest : Nat
  slim : Nat
  cap : Nat
  a : Nat
  l : Nat
  u2 : Nat
  v2 : Nat
  mt : Int
  mg : Nat
  items : List BIt

/-- 鎖の段の前処理(`enter` のあとの仮引数の `str` と `str x8`・`str x15`) -/
def NLv.pre (x : NLv) : Array I3 := #[bb (I.str 0 x.a), bb (I.str 1 x.l)] ++ #[bb (I.str 8 x.sdest), bb (I.str 15 x.slim)]
/-- 鎖の段の本体 -/
def NLv.body (sh : Nat) (x : NLv) : Array I3 := buildCode sh x.tot x.scur x.sdest x.slim x.cap x.items

/-- 鎖(外側が先頭)の足跡: 各段の数の綴りの置き場の和 -/
def FrC : List NLv → Nat → Prop
  | [] => fun _ => False
  | x :: rest => fun k => IntBuf x.items k ∨ FrC rest k

/-- 鎖の入力の条件: 各段の `NestPr` を重ねたもの -/
def PrC (sh : Nat) : List NLv → Nat → Prop
  | [] => fun _ => True
  | x :: rest => NestPr sh (FrC rest) (PrC sh rest) x.items

/-- 段 `x` の本体から次の段 `y` を呼ぶ呼び先の在り処(次の段がなければ何も言わない) -/
def EnvOf (sh : Nat) (x : NLv) : List NLv → Array I3 → Nat → Prop
  | [] => fun _ _ => True
  | y :: _ => FnEnv (argsCode x.a x.l x.u2 x.v2) y.pre (y.body sh) x.scur x.cap x.mt x.mg

/-- 鎖の 1 段の仮定(`callNestQ_ok` の、その段のセル・項・足跡についての仮定。内側の足跡は `Frin`) -/
structure NLvOk (sh : Nat) (V0 V1 : W) (x : NLv) (Frin : Nat → Prop) : Prop where
  hL : ∀ it ∈ x.items, LdOkQ (fun k => k = x.a ∨ k = x.l) (fun k => if k = x.a then V0 else if k = x.l then V1 else 0) it
  hSS : ∀ k, (k = x.a ∨ k = x.l) → k ≠ x.tot ∧ k ≠ x.scur ∧ k ≠ x.sdest ∧ k ≠ x.slim ∧ k ≠ x.cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ x.items → k ≠ cc) ∧
    (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ x.items → k ≠ c0 ∧ k ≠ c1)
  hTmb : ∀ j, (j = x.u2 ∨ j = x.v2) → j ≠ x.tot ∧ j ≠ x.scur ∧ j ≠ x.sdest ∧ j ≠ x.slim ∧ j ≠ x.cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ x.items → j ≠ cc) ∧
    (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ x.items → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, (k = x.a ∨ k = x.l) → j ≠ k)
  hal : x.a ≠ x.l
  huv2 : x.u2 ≠ x.v2
  hcell : x.tot ≠ x.slim ∧ x.tot ≠ x.sdest ∧ x.scur ≠ x.slim ∧ x.scur ≠ x.sdest
  hcc : ∀ ld cc c, BIt.chr ld cc c ∈ x.items → cc ≠ x.tot ∧ cc ≠ x.scur ∧ cc ≠ x.slim ∧ cc ≠ x.sdest
  hcapc : x.cap ≠ x.tot ∧ x.cap ≠ x.scur ∧ x.cap ≠ x.slim ∧ x.cap ≠ x.sdest
  hcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ x.items → cc ≠ x.cap
  hcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ x.items → c0 ≠ x.cap ∧ c1 ≠ x.cap
  hob : ∀ cl r ob sr, BIt.call cl r ob sr ∈ x.items → ob.length = r * 2 ^ sh
  hFs : ∀ ld s l, BIt.str ld s l ∈ x.items → ∀ j, j < l.toNat * 2 ^ sh → ¬ Frin (s.toNat + j)
  hFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ x.items → ∀ k, en - 21 ≤ k → k < en → ¬ Frin k
  hsrI : ∀ cl r ob sr, BIt.call cl r ob sr ∈ x.items → ∀ k v, sr k = some v → ¬ IntBuf x.items k
  hnd : (ccs x.items).Nodup
  hit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ x.items → c0 ≠ x.tot ∧ c1 ≠ x.tot
  his : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ x.items → c0 ≠ x.scur ∧ c1 ≠ x.scur
  hil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ x.items → c0 ≠ x.slim ∧ c1 ≠ x.slim
  hid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ x.items → c0 ≠ x.sdest ∧ c1 ≠ x.sdest
  hen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ x.items → 21 ≤ en ∧ en < 2 ^ 63
  hdj : IntDisj x.items
  hsb : ∀ ld s l, BIt.str ld s l ∈ x.items → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ x.items →
    s.toNat + l.toNat * 2 ^ sh ≤ en - 21 ∨ en ≤ s.toNat
  hne : x.sdest ≠ x.slim

/-- 鎖全体の仮定: 各段の `NLvOk`、段の呼びの項が次の段への実引数列 `argsCode a l u2 v2` の呼びであること、
次の段の結果の大きさ・内容との整合、`FnEnv` の連鎖 -/
def ChainOk (sh : Nat) (V0 V1 : W) : List NLv → Prop
  | [] => True
  | x :: rest => NLvOk sh V0 V1 x (FrC rest) ∧ ChainOk sh V0 V1 rest ∧
      (match rest with
        | [] => ∀ cl r ob sr, BIt.call cl r ob sr ∉ x.items
        | y :: rest' =>
          (∀ cl r ob sr, BIt.call cl r ob sr ∈ x.items →
            cl = callSite (argsCode x.a x.l x.u2 x.v2) x.scur x.cap x.mt ∧ r = tw y.items ∧
            (∀ cl2 r2 ob2 sr2, BIt.call cl2 r2 ob2 sr2 ∈ y.items → ∀ k v, sr2 k = some v → sr k = some v) ∧
            ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb y.items = ob) ∧
          (∀ P b, EnvOf sh x (y :: rest') P b → EnvBody (EnvOf sh y rest') P y.pre (y.body sh) x.mg))

/-- 任意の深さの入れ子の呼びの契約: 鎖 `x :: rest` の先頭 `x` を呼ぶ呼び(呼び元の実引数列 `args` は `V0`・`V1` を `x0`・`x1` に置く)は、
`FrC`・`PrC` のもとで `CallOkT` を満たす。段ごとに `callNestQ_ok` を使う帰納法 -/
theorem callChain_ok (sh : Nat) (V0 V1 : W) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) :
    ∀ (rest : List NLv) (x : NLv), ChainOk sh V0 V1 (x :: rest) →
    ∀ (args : Array I3) (scur' cap' : Nat) (Tmp SC : Nat → Prop) (MC : Nat → W) (hTs : ¬ Tmp scur') (hTc : ¬ Tmp cap') (t : Int) (g : Nat)
      (hargs : ∀ (P : Array I3) (b : Nat), (∀ k z, args[k]? = some z → P[b + k]? = some z) →
        ∀ x' : HSt, x'.s.pc = b → (∀ k, SC k → x'.s.m k = MC k) → ∃ x'' : HSt, Steps3 P x' x'' ∧ x''.s.pc = b + args.size ∧ (∀ j, ¬ Tmp j → x''.s.m j = x'.s.m j) ∧
          x''.h = x'.h ∧ x''.hb = x'.hb ∧ x''.sp = x'.sp ∧ x''.s.stk = x'.s.stk ∧ x''.s.r 0 = V0 ∧ x''.s.r 1 = V1)
      (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))
      (hsub : ∀ cl r ob' sr', BIt.call cl r ob' sr' ∈ x.items → ∀ k v, sr' k = some v → sr k = some v)
      (hobsr : ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb x.items = ob)
      (hEI : ∀ P b, FnEnv args x.pre (x.body sh) scur' cap' t g P b → EnvBody (EnvOf sh x rest) P x.pre (x.body sh) g),
    CallOkT sh scur' cap' (FrC (x :: rest)) Tmp SC MC (FnEnv args x.pre (x.body sh) scur' cap' t g) (PrC sh (x :: rest))
      (BIt.call (callSite args scur' cap' t) (tw x.items) ob sr) := by
  intro rest
  induction rest with
  | nil =>
    intro x hC args scur' cap' Tmp SC MC hTs hTc t g hargs ob sr hsub hobsr hEI
    obtain ⟨hx, -, hnc⟩ := hC
    refine callNestQ_ok sh x.tot x.scur x.sdest x.slim x.cap x.a x.l V0 V1 (FrC []) (EnvOf sh x []) (PrC sh []) (fun j => j = x.u2 ∨ j = x.v2) hsh x.items
      hx.hL hx.hSS hx.hTmb hx.hal hx.hcell hx.hcc hx.hcapc hx.hcapcc hx.hcapi ?_ hx.hob hx.hFs hx.hFi hx.hsrI hx.hnd hx.hit hx.his hx.hil hx.hid hx.hen hx.hdj hx.hsb hx.hne
      ob sr hsub hobsr args scur' cap' Tmp SC MC hTs hTc t g hargs hEI
    intro it hit'
    cases it with
    | call cl r ob' sr' => exact absurd hit' (hnc cl r ob' sr')
    | _ => trivial
  | cons y rest' ih =>
    intro x hC args scur' cap' Tmp SC MC hTs hTc t g hargs ob sr hsub hobsr hEI
    obtain ⟨hx, hrest, hcalls, hlink⟩ := hC
    have hus : x.scur ≠ x.u2 ∧ x.scur ≠ x.v2 := ⟨fun h => (hx.hTmb x.u2 (Or.inl rfl)).2.1 h.symm, fun h => (hx.hTmb x.v2 (Or.inr rfl)).2.1 h.symm⟩
    have huc : x.cap ≠ x.u2 ∧ x.cap ≠ x.v2 := ⟨fun h => (hx.hTmb x.u2 (Or.inl rfl)).2.2.2.2.1 h.symm, fun h => (hx.hTmb x.v2 (Or.inr rfl)).2.2.2.2.1 h.symm⟩
    refine callNestQ_ok sh x.tot x.scur x.sdest x.slim x.cap x.a x.l V0 V1 (FrC (y :: rest')) (EnvOf sh x (y :: rest')) (PrC sh (y :: rest')) (fun j => j = x.u2 ∨ j = x.v2) hsh x.items
      hx.hL hx.hSS hx.hTmb hx.hal hx.hcell hx.hcc hx.hcapc hx.hcapcc hx.hcapi ?_ hx.hob hx.hFs hx.hFi hx.hsrI hx.hnd hx.hit hx.his hx.hil hx.hid hx.hen hx.hdj hx.hsb hx.hne
      ob sr hsub hobsr args scur' cap' Tmp SC MC hTs hTc t g hargs hEI
    intro it hit'
    cases it with
    | call cl r ob' sr' =>
      obtain ⟨h1, h2, h3, h4⟩ := hcalls cl r ob' sr' hit'
      subst h1; subst h2
      exact ih y hrest (argsCode x.a x.l x.u2 x.v2) x.scur x.cap (fun j => j = x.u2 ∨ j = x.v2) (fun k => k = x.a ∨ k = x.l)
        (fun k => if k = x.a then V0 else if k = x.l then V1 else 0)
        (fun h => h.elim (fun h' => hus.1 h') (fun h' => hus.2 h')) (fun h => h.elim (fun h' => huc.1 h') (fun h' => huc.2 h')) x.mt x.mg
        (fun P b hP x0 hpc hS => argsQ_hargs x.a x.l x.u2 x.v2 V0 V1 hx.hal hx.huv2 P b hP x0 hpc hS) ob' sr' h3 h4 hlink
    | _ => trivial

#print axioms callChain_ok


/-- 呼び元 `f` の本体全体の契約(任意の深さの入れ子): 呼び先が鎖 `g :: rest` の先頭のとき、`build_okQ` の結論を `callChain_ok` から導く。`buildNestLeafArgsCalls_ok` の一般化 -/
theorem buildChainCalls_ok (P : Array I3) (sh tot scur sdest slim cap : Nat) (V0 V1 : W) (p q u v : Nat) (hpq : p ≠ q) (huv : u ≠ v)
    (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (lt : Int) (lg : Nat)
    (g : NLv) (rest : List NLv) (hC : ChainOk sh V0 V1 (g :: rest))
    (hEI : ∀ P' b', FnEnv (argsCode p q u v) g.pre (g.body sh) scur cap lt lg P' b' → EnvBody (EnvOf sh g rest) P' g.pre (g.body sh) lg)
    (items : List BIt)
    (b : Nat)
    (hcalls : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items →
      cl = callSite (argsCode p q u v) scur cap lt ∧ r = tw g.items ∧
      (∀ cl2 r2 ob2 sr2, BIt.call cl2 r2 ob2 sr2 ∈ g.items → ∀ k v, sr2 k = some v → sr k = some v) ∧
      ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb g.items = ob)
    (hEnv : EnvOn (FnEnv (argsCode p q u v) g.pre (g.body sh) scur cap lt lg) P b (b + (buildCode sh tot scur sdest slim cap items).size))
    (hP : ∀ k z, (buildCode sh tot scur sdest slim cap items)[k]? = some z → P[b + k]? = some z)
    (hL : ∀ it ∈ items, LdOkQ (fun k => k = p ∨ k = q) (fun k => if k = p then V0 else if k = q then V1 else 0) it)
    (hSS : ∀ k, (k = p ∨ k = q) → k ≠ tot ∧ k ≠ scur ∧ k ≠ sdest ∧ k ≠ slim ∧ k ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k ≠ c0 ∧ k ≠ c1))
    (hTmb : ∀ j, (j = u ∨ j = v) → j ≠ tot ∧ j ≠ scur ∧ j ≠ sdest ∧ j ≠ slim ∧ j ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → j ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, (k = p ∨ k = q) → j ≠ k))
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest)
    (hcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot ∧ cc ≠ scur ∧ cc ≠ slim ∧ cc ≠ sdest)
    (hcapc : cap ≠ tot ∧ cap ≠ scur ∧ cap ≠ slim ∧ cap ≠ sdest)
    (hcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ cap)
    (hcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ cap ∧ c1 ≠ cap)
    (hob : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ob.length = r * 2 ^ sh)
    (hFs : ∀ ld s l, BIt.str ld s l ∈ items → ∀ j, j < l.toNat * (2 ^ sh) → ¬ FrC (g :: rest) (s.toNat + j))
    (hFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → ∀ k, en - 21 ≤ k → k < en → ¬ FrC (g :: rest) k)
    (hnd : (ccs items).Nodup)
    (hit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot)
    (his : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ scur ∧ c1 ≠ scur)
    (hil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ slim ∧ c1 ≠ slim)
    (hid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ sdest ∧ c1 ≠ sdest)
    (hen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → 21 ≤ en ∧ en < 2 ^ 63)
    (hdj : IntDisj items)
    (x : HSt)
    (hpc : x.s.pc = b)
    (hxS : ∀ k, (k = p ∨ k = q) → x.s.m k = (if k = p then V0 else if k = q then V1 else 0))
    (hrK : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → r ≤ (x.s.m slim).toNat - cnt items)
    (hFd : ∀ j, j < tw items * (2 ^ sh) → ¬ FrC (g :: rest) ((x.s.m sdest).toNat + j))
    (hFc : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → ¬ FrC (g :: rest) k ∧ ∀ j, j < tw items * (2 ^ sh) → k ≠ (x.s.m sdest).toNat + j)
    (hsr : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → hbUpd items x.hb k = v)
    (hPr : ∀ D, (x.s.m sdest).toNat ≤ D → D ≤ (x.s.m sdest).toNat + tw items * (2 ^ sh) → PrC sh (g :: rest) D)
    (hD : (x.s.m sdest).toNat + (tw items + 1) * (2 ^ sh) < 2 ^ 64)
    (hdis : ∀ ld s l, BIt.str ld s l ∈ items → s.toNat + l.toNat * (2 ^ sh) < 2 ^ 64 ∧
        ((x.s.m sdest).toNat + tw items * (2 ^ sh) ≤ s.toNat ∨ s.toNat + l.toNat * (2 ^ sh) ≤ (x.s.m sdest).toNat))
    (hfr : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items →
        (x.s.m sdest).toNat + tw items * (2 ^ sh) ≤ en - 21 ∨ en ≤ (x.s.m sdest).toNat)
    (hsb : ∀ ld s l, BIt.str ld s l ∈ items → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ items →
        s.toNat + l.toNat * (2 ^ sh) ≤ en - 21 ∨ en ≤ s.toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (buildCode sh tot scur sdest slim cap items).size ∧
      (cnt items ≤ (x.s.m slim).toNat → y.s.r 0 = x.s.m sdest ∧ (y.s.r 1).toNat = tw items ∧
        (∀ j, j < tw items * (2 ^ sh) → (outB sh x.hb items)[j]? = some (y.hb ((x.s.m sdest).toNat + j))) ∧
        (∀ k, (∀ j, j < tw items * (2 ^ sh) → k ≠ (x.s.m sdest).toNat + j) → ¬ FrC (g :: rest) k → y.hb k = hbUpd items x.hb k)) ∧
      ((x.s.m slim).toNat < cnt items → y.s.r 0 = 0 ∧ y.s.r 1 = 0 ∧ y.hb = hbUpd items x.hb) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk  := by
  have hus : scur ≠ u ∧ scur ≠ v := ⟨fun h => (hTmb u (Or.inl rfl)).2.1 h.symm, fun h => (hTmb v (Or.inr rfl)).2.1 h.symm⟩
  have huc : cap ≠ u ∧ cap ≠ v := ⟨fun h => (hTmb u (Or.inl rfl)).2.2.2.2.1 h.symm, fun h => (hTmb v (Or.inr rfl)).2.2.2.2.1 h.symm⟩
  refine build_okQ (fun k => k = p ∨ k = q) (fun k => if k = p then V0 else if k = q then V1 else 0) P sh (2 ^ sh) tot scur sdest slim cap
    (FrC (g :: rest)) (FnEnv (argsCode p q u v) g.pre (g.body sh) scur cap lt lg)
    (PrC sh (g :: rest)) (fun j => j = u ∨ j = v) rfl hsh items b hEnv hP hL hSS hTmb hcell hcc hcapc hcapcc hcapi ?_ hob hFs hFi hnd hit his hil hid hen hdj x hpc hxS hrK hFd hFc hsr hPr hD hdis hfr hsb
  intro it hit'
  cases it with
  | call cl r ob' sr' =>
    obtain ⟨h1, h2, h3, h4⟩ := hcalls cl r ob' sr' hit'
    subst h1; subst h2
    exact callChain_ok sh V0 V1 hsh rest g hC (argsCode p q u v) scur cap (fun j => j = u ∨ j = v) (fun k => k = p ∨ k = q)
      (fun k => if k = p then V0 else if k = q then V1 else 0)
      (fun h => h.elim (fun h' => hus.1 h') (fun h' => hus.2 h')) (fun h => h.elim (fun h' => huc.1 h') (fun h' => huc.2 h')) lt lg
      (fun P b hP x hpc hS => argsQ_hargs p q u v V0 V1 hpq huv P b hP x hpc hS) ob' sr' h3 h4 hEI
  | _ => trivial

#print axioms buildChainCalls_ok

/-- 呼びの契約の単調性(`Tmp`・`S` つき): 足跡を広げ、在り処・入口の条件を強めても契約は保たれる -/
theorem CallOkT_mono (sh scur cap : Nat) (Fr Fr' : Nat → Prop) (Tmp S : Nat → Prop) (M0 : Nat → W)
    (Env Env' : Array I3 → Nat → Prop) (Pr Pr' : Nat → Prop)
    (hF : ∀ k, Fr k → Fr' k) (hE : ∀ P b, Env' P b → Env P b) (hP : ∀ D, Pr' D → Pr D) :
    ∀ it, CallOkT sh scur cap Fr Tmp S M0 Env Pr it → CallOkT sh scur cap Fr' Tmp S M0 Env' Pr' it
  | .call cl r ob sr, h => by
    intro P b hEn hcl x hpc hPr hsr hr hob hS
    obtain ⟨y, gy, py, r1, ob1, fr1, m1, h1, sp1, k1⟩ := h P b (hE P b hEn) hcl x hpc (hP _ hPr) hsr hr hob hS
    exact ⟨y, gy, py, r1, ob1, fun k hk hnk => fr1 k hk (fun h => hnk (hF k h)), m1, h1, sp1, k1⟩
  | .str .., _ => by simp only [CallOkT]
  | .chr .., _ => by simp only [CallOkT]
  | .int .., _ => by simp only [CallOkT]

/-- 呼び元 `f` の本体全体の契約(呼び先が混ざる): 呼びの項ごとに、添字 `i` の鎖 `G i :: R i` の先頭を呼ぶ(呼び先の鎖・`bl` の距離・置き場は呼びごとに違ってよい)。
足跡は鎖の足跡の和・入口の条件は積・在り処は積で揃える(`CallOkT_mono`)。`buildChainCalls_ok` の一般化 -/
theorem buildMixedCalls_ok {ι : Type} (P : Array I3) (sh tot scur sdest slim cap : Nat) (V0 V1 : W) (p q u v : Nat) (hpq : p ≠ q) (huv : u ≠ v)
    (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (lt : ι → Int) (lg : ι → Nat)
    (G : ι → NLv) (R : ι → List NLv) (hC : ∀ i, ChainOk sh V0 V1 (G i :: R i))
    (hEI : ∀ i P' b', FnEnv (argsCode p q u v) (G i).pre ((G i).body sh) scur cap (lt i) (lg i) P' b' → EnvBody (EnvOf sh (G i) (R i)) P' (G i).pre ((G i).body sh) (lg i))
    (items : List BIt)
    (b : Nat)
    (hcalls : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items →
      ∃ i, cl = callSite (argsCode p q u v) scur cap (lt i) ∧ r = tw (G i).items ∧
      (∀ cl2 r2 ob2 sr2, BIt.call cl2 r2 ob2 sr2 ∈ (G i).items → ∀ k v, sr2 k = some v → sr k = some v) ∧
      ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb (G i).items = ob)
    (hEnv : EnvOn (fun P b => ∀ i, FnEnv (argsCode p q u v) (G i).pre ((G i).body sh) scur cap (lt i) (lg i) P b) P b (b + (buildCode sh tot scur sdest slim cap items).size))
    (hP : ∀ k z, (buildCode sh tot scur sdest slim cap items)[k]? = some z → P[b + k]? = some z)
    (hL : ∀ it ∈ items, LdOkQ (fun k => k = p ∨ k = q) (fun k => if k = p then V0 else if k = q then V1 else 0) it)
    (hSS : ∀ k, (k = p ∨ k = q) → k ≠ tot ∧ k ≠ scur ∧ k ≠ sdest ∧ k ≠ slim ∧ k ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → k ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → k ≠ c0 ∧ k ≠ c1))
    (hTmb : ∀ j, (j = u ∨ j = v) → j ≠ tot ∧ j ≠ scur ∧ j ≠ sdest ∧ j ≠ slim ∧ j ≠ cap ∧ (∀ ld cc c, BIt.chr ld cc c ∈ items → j ≠ cc) ∧
      (∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → j ≠ c0 ∧ j ≠ c1) ∧ (∀ k, (k = p ∨ k = q) → j ≠ k))
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest)
    (hcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ tot ∧ cc ≠ scur ∧ cc ≠ slim ∧ cc ≠ sdest)
    (hcapc : cap ≠ tot ∧ cap ≠ scur ∧ cap ≠ slim ∧ cap ≠ sdest)
    (hcapcc : ∀ ld cc c, BIt.chr ld cc c ∈ items → cc ≠ cap)
    (hcapi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ cap ∧ c1 ≠ cap)
    (hob : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ob.length = r * 2 ^ sh)
    (hFs : ∀ ld s l, BIt.str ld s l ∈ items → ∀ j, j < l.toNat * (2 ^ sh) → ¬ (∃ i, FrC (G i :: R i) (s.toNat + j)))
    (hFi : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → ∀ k, en - 21 ≤ k → k < en → ¬ (∃ i, FrC (G i :: R i) k))
    (hnd : (ccs items).Nodup)
    (hit : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ tot ∧ c1 ≠ tot)
    (his : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ scur ∧ c1 ≠ scur)
    (hil : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ slim ∧ c1 ≠ slim)
    (hid : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → c0 ≠ sdest ∧ c1 ≠ sdest)
    (hen : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items → 21 ≤ en ∧ en < 2 ^ 63)
    (hdj : IntDisj items)
    (x : HSt)
    (hpc : x.s.pc = b)
    (hxS : ∀ k, (k = p ∨ k = q) → x.s.m k = (if k = p then V0 else if k = q then V1 else 0))
    (hrK : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → r ≤ (x.s.m slim).toNat - cnt items)
    (hFd : ∀ j, j < tw items * (2 ^ sh) → ¬ (∃ i, FrC (G i :: R i) ((x.s.m sdest).toNat + j)))
    (hFc : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → ¬ (∃ i, FrC (G i :: R i) k) ∧ ∀ j, j < tw items * (2 ^ sh) → k ≠ (x.s.m sdest).toNat + j)
    (hsr : ∀ cl r ob sr, BIt.call cl r ob sr ∈ items → ∀ k v, sr k = some v → hbUpd items x.hb k = v)
    (hPr : ∀ D, (x.s.m sdest).toNat ≤ D → D ≤ (x.s.m sdest).toNat + tw items * (2 ^ sh) → (∀ i, PrC sh (G i :: R i) D))
    (hD : (x.s.m sdest).toNat + (tw items + 1) * (2 ^ sh) < 2 ^ 64)
    (hdis : ∀ ld s l, BIt.str ld s l ∈ items → s.toNat + l.toNat * (2 ^ sh) < 2 ^ 64 ∧
        ((x.s.m sdest).toNat + tw items * (2 ^ sh) ≤ s.toNat ∨ s.toNat + l.toNat * (2 ^ sh) ≤ (x.s.m sdest).toNat))
    (hfr : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∈ items →
        (x.s.m sdest).toNat + tw items * (2 ^ sh) ≤ en - 21 ∨ en ≤ (x.s.m sdest).toNat)
    (hsb : ∀ ld s l, BIt.str ld s l ∈ items → ∀ ld' c0 c1 en n, BIt.int ld' c0 c1 en n ∈ items →
        s.toNat + l.toNat * (2 ^ sh) ≤ en - 21 ∨ en ≤ s.toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (buildCode sh tot scur sdest slim cap items).size ∧
      (cnt items ≤ (x.s.m slim).toNat → y.s.r 0 = x.s.m sdest ∧ (y.s.r 1).toNat = tw items ∧
        (∀ j, j < tw items * (2 ^ sh) → (outB sh x.hb items)[j]? = some (y.hb ((x.s.m sdest).toNat + j))) ∧
        (∀ k, (∀ j, j < tw items * (2 ^ sh) → k ≠ (x.s.m sdest).toNat + j) → ¬ (∃ i, FrC (G i :: R i) k) → y.hb k = hbUpd items x.hb k)) ∧
      ((x.s.m slim).toNat < cnt items → y.s.r 0 = 0 ∧ y.s.r 1 = 0 ∧ y.hb = hbUpd items x.hb) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk  := by
  have hus : scur ≠ u ∧ scur ≠ v := ⟨fun h => (hTmb u (Or.inl rfl)).2.1 h.symm, fun h => (hTmb v (Or.inr rfl)).2.1 h.symm⟩
  have huc : cap ≠ u ∧ cap ≠ v := ⟨fun h => (hTmb u (Or.inl rfl)).2.2.2.2.1 h.symm, fun h => (hTmb v (Or.inr rfl)).2.2.2.2.1 h.symm⟩
  refine build_okQ (fun k => k = p ∨ k = q) (fun k => if k = p then V0 else if k = q then V1 else 0) P sh (2 ^ sh) tot scur sdest slim cap
    ((fun k => ∃ i, FrC (G i :: R i) k)) (fun P b => ∀ i, FnEnv (argsCode p q u v) (G i).pre ((G i).body sh) scur cap (lt i) (lg i) P b)
    (fun D => ∀ i, PrC sh (G i :: R i) D) (fun j => j = u ∨ j = v) rfl hsh items b hEnv hP hL hSS hTmb hcell hcc hcapc hcapcc hcapi ?_ hob hFs hFi hnd hit his hil hid hen hdj x hpc hxS hrK hFd hFc hsr hPr hD hdis hfr hsb
  intro it hit'
  cases it with
  | call cl r ob' sr' =>
    obtain ⟨i, h1, h2, h3, h4⟩ := hcalls cl r ob' sr' hit'
    subst h1; subst h2
    exact CallOkT_mono sh scur cap _ _ _ _ _ _ _ _ _ (fun k hk => ⟨i, hk⟩) (fun P b h => h i) (fun D h => h i) _
      (callChain_ok sh V0 V1 hsh (R i) (G i) (hC i) (argsCode p q u v) scur cap (fun j => j = u ∨ j = v) (fun k => k = p ∨ k = q)
        (fun k => if k = p then V0 else if k = q then V1 else 0)
        (fun h => h.elim (fun h' => hus.1 h') (fun h' => hus.2 h')) (fun h => h.elim (fun h' => huc.1 h') (fun h' => huc.2 h')) (lt i) (lg i)
        (fun P b hP x hpc hS => argsQ_hargs p q u v V0 V1 hpq huv P b hP x hpc hS) ob' sr' h3 h4 (hEI i))
  | _ => trivial

/-! ### スタックに置き場を取る呼び(2 つ以上の呼びを持つ関数の道)の 1 つの呼びのブロック

実 asm(`sign_asm.py`): 上界 `x11` から返値スロットを `sub sp` で取り、`x8 = sp`・`x15 = 上界` を置いて `bl`、
戻ったら `x0/x1`(結果の先頭と長さ)を `x11/x12` と枠の 2 つの置き場へ写す。
```
mov x9,x11 (utf32: lsl x9,x11,#2) ; add x9,x9,#15 ; and x9,x9,#~15 ; sub sp,sp,x9 ; mov x8,sp ; mov x15,x11
bl g
mov x11,x0 ; mov x12,x1 ; str x11,[x29,#rp] ; str x12,[x29,#rl]
``` -/

def stkPreL (sh : Nat) : List I3 :=
  [(if sh = 0 then bb (I.mov 9 11) else I3.lslI 9 11 sh), I3.addI 9 9 15, I3.alnC 9 9, I3.subSp 9, I3.spAdd 8 0, bb (I.mov 15 11)]

def stkPostL (rp rl : Nat) : List I3 :=
  [bb (I.mov 11 0), bb (I.mov 12 1), bb (I.str 11 rp), bb (I.str 12 rl)]

def runB (L : List I3) (x : HSt) : HSt := L.foldl (fun y i => step3 i y) x

/-- 分岐のない命令の並びは、その長さだけ進む -/
theorem seq_ok (P : Array I3) : ∀ (L : List I3) (b : Nat) (x : HSt),
    (∀ k z, L[k]? = some z → P[b + k]? = some z) → (∀ i ∈ L, ∀ y, (step3 i y).s.pc = y.s.pc + 1) →
    x.s.pc = b → Steps3 P x (runB L x) ∧ (runB L x).s.pc = b + L.length := by
  intro L
  induction L with
  | nil => intro b x _ _ hpc; exact ⟨Steps3.refl _, by simp [runB, hpc]⟩
  | cons i L ih =>
    intro b x hP hL hpc
    have h0 : P[b]? = some i := by simpa using hP 0 i (by simp)
    have hx1 : (step3 i x).s.pc = b + 1 := by rw [hL i (by simp) x, hpc]
    obtain ⟨h1, h2⟩ := ih (b + 1) (step3 i x) (fun k z hk => by
        have := hP (k + 1) z (by simpa using hk); simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
      (fun j hj => hL j (by simp [hj])) hx1
    refine ⟨(go1 i b hpc h0).trans h1, ?_⟩
    simpa [runB, Nat.add_assoc, Nat.add_comm 1] using h2

/-- 分岐を含む並びでも、実際の走りで各命令が `pc + 1` へ進むなら、その長さだけ進む -/
theorem seqD_ok (P : Array I3) : ∀ (L : List I3) (b : Nat) (x : HSt),
    (∀ k (hk : k < L.length), (step3 L[k] (runB (L.take k) x)).s.pc = (runB (L.take k) x).s.pc + 1) →
    (∀ k z, L[k]? = some z → P[b + k]? = some z) → x.s.pc = b →
    Steps3 P x (runB L x) ∧ (runB L x).s.pc = b + L.length := by
  intro L
  induction L with
  | nil => intro b x _ _ hpc; exact ⟨Steps3.refl _, by simp [runB, hpc]⟩
  | cons i L ih =>
    intro b x hl hP hpc
    have h0 : P[b]? = some i := by simpa using hP 0 i (by simp)
    have hx1 : (step3 i x).s.pc = b + 1 := by
      have := hl 0 (by simp); simp [runB] at this; rw [this, hpc]
    obtain ⟨h1, h2⟩ := ih (b + 1) (step3 i x) (fun k hk => by
        have := hl (k + 1) (by simpa using hk)
        simpa [runB] using this)
      (fun k z hk => by
        have := hP (k + 1) z (by simpa using hk); simpa [Nat.add_assoc, Nat.add_comm 1 k] using this) hx1
    refine ⟨(go1 i b hpc h0).trans h1, ?_⟩
    simpa [runB, Nat.add_assoc, Nat.add_comm 1] using h2


theorem stkPreL_lin (sh : Nat) : ∀ i ∈ stkPreL sh, ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
  intro i hi y
  simp only [stkPreL, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h | h | h | h <;> subst h <;>
    first
    | (split <;> simp [bb, step3, step2, step, St.set])
    | simp [bb, step3, step2, step, St.set]

theorem stkPostL_lin (rp rl : Nat) : ∀ i ∈ stkPostL rp rl, ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
  intro i hi y
  simp only [stkPostL, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h | h <;> subst h <;> simp [bb, step3, step2, step, St.set]

/-- 返値スロットの大きさ: 上界 `v`(個数)× 1 文字のバイト数を 16 バイトへ切り上げる -/
def stkBytes (sh : Nat) (v : W) : W := ((v <<< sh) + 15) &&& ~~~(15 : W)

/-- 前半: `sp` を `stkBytes` だけ下げ、`x8 = 新しい sp`・`x15 = 上界`。ほかの語・メモリ・枠は変えない -/
theorem stkPre_ok (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (stkPreL sh)[k]? = some z → P[b + k]? = some z) (hpc : x.s.pc = b) :
    Steps3 P x (runB (stkPreL sh) x) ∧ (runB (stkPreL sh) x).s.pc = b + 6 ∧
    (runB (stkPreL sh) x).sp = x.sp - stkBytes sh (x.s.r 11) ∧
    (runB (stkPreL sh) x).s.r 8 = x.sp - stkBytes sh (x.s.r 11) ∧
    (runB (stkPreL sh) x).s.r 15 = x.s.r 11 ∧ (runB (stkPreL sh) x).s.r 11 = x.s.r 11 ∧
    (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 15 → (runB (stkPreL sh) x).s.r j = x.s.r j) ∧
    (runB (stkPreL sh) x).s.m = x.s.m ∧ (runB (stkPreL sh) x).h = x.h ∧
    (runB (stkPreL sh) x).hb = x.hb ∧ (runB (stkPreL sh) x).s.stk = x.s.stk := by
  obtain ⟨h1, h2⟩ := seq_ok P (stkPreL sh) b x hP (stkPreL_lin sh) hpc
  refine ⟨h1, by simpa [stkPreL] using h2, ?_⟩
  rcases hsh with rfl | rfl | rfl <;>
    (simp [runB, stkPreL, stkBytes, bb, step3, step2, step, St.set]; intro j h8 h9 h15; simp [h8, h9, h15])

/-- 後半: `x0/x1` を `x11/x12` と枠の置き場 `rp/rl` へ写す -/
theorem stkPost_ok (rp rl : Nat) (hrr : rp ≠ rl) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (stkPostL rp rl)[k]? = some z → P[b + k]? = some z) (hpc : x.s.pc = b) :
    Steps3 P x (runB (stkPostL rp rl) x) ∧ (runB (stkPostL rp rl) x).s.pc = b + 4 ∧
    (runB (stkPostL rp rl) x).s.r 11 = x.s.r 0 ∧ (runB (stkPostL rp rl) x).s.r 12 = x.s.r 1 ∧
    (runB (stkPostL rp rl) x).s.m rp = x.s.r 0 ∧ (runB (stkPostL rp rl) x).s.m rl = x.s.r 1 ∧
    (∀ k, k ≠ rp → k ≠ rl → (runB (stkPostL rp rl) x).s.m k = x.s.m k) ∧
    (∀ j, j ≠ 11 → j ≠ 12 → (runB (stkPostL rp rl) x).s.r j = x.s.r j) ∧
    (runB (stkPostL rp rl) x).sp = x.sp ∧ (runB (stkPostL rp rl) x).h = x.h ∧
    (runB (stkPostL rp rl) x).hb = x.hb ∧ (runB (stkPostL rp rl) x).s.stk = x.s.stk := by
  obtain ⟨h1, h2⟩ := seq_ok P (stkPostL rp rl) b x hP (stkPostL_lin rp rl) hpc
  refine ⟨h1, by simpa [stkPostL] using h2, ?_⟩
  simp [runB, stkPostL, bb, step3, step2, step, St.set, hrr]
  constructor <;> (intro k a c; simp [a, c])


/-- 1 つの呼びのブロック全体: 前半 → `bl g` → (呼ばれる側が走って `v` に戻る) → 後半。
呼ばれる側の走りは `v` への `Steps3` として仮定し(その契約は呼ばれる側の関数ごとのもの)、
戻ったあとの `x11/x12`・置き場 `rp/rl` が `v` の `x0/x1` になることを示す -/
theorem stkCall_ok (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (rp rl : Nat) (hrr : rp ≠ rl) (t : Int)
    (P : Array I3) (b : Nat) (x v : HSt)
    (hP : ∀ k z, (stkPreL sh)[k]? = some z → P[b + k]? = some z)
    (hbl : P[b + 6]? = some (I3.base (I2.bl t)))
    (hQ : ∀ k z, (stkPostL rp rl)[k]? = some z → P[b + 7 + k]? = some z)
    (hpc : x.s.pc = b)
    (hv : Steps3 P (step3 (I3.base (I2.bl t)) (runB (stkPreL sh) x)) v) (hvpc : v.s.pc = b + 7) :
    Steps3 P x (runB (stkPostL rp rl) v) ∧ (runB (stkPostL rp rl) v).s.pc = b + 11 ∧
    (runB (stkPostL rp rl) v).s.r 11 = v.s.r 0 ∧ (runB (stkPostL rp rl) v).s.r 12 = v.s.r 1 ∧
    (runB (stkPostL rp rl) v).s.m rp = v.s.r 0 ∧ (runB (stkPostL rp rl) v).s.m rl = v.s.r 1 := by
  obtain ⟨h1, h2, -⟩ := stkPre_ok sh hsh P b x hP hpc
  obtain ⟨q1, q2, q3, q4, q5, q6, -⟩ := stkPost_ok rp rl hrr P (b + 7) v hQ hvpc
  refine ⟨h1.trans ((go1 _ (b + 6) h2 hbl).trans (hv.trans q1)), by simpa using q2, q3, q4, q5, q6⟩

/-! ### スタックに置き場を取る道の関数の骨組み(`gen_build_str` の呼びが 2 つ以上の道)

数える段は呼びごとに「実引数の列 `a` → 上界 → 前半 → `bl` → 後半 → `tot` へ結果の長さを足す」、
書く段は呼びごとに `ldr x11,[rp]; ldr x12,[rl]` → 同じ幅の器の写し `copyBytesCode`(ascii では `int` 項の書く段と同じ)。`capBlk` は無く、置き場は `sub sp` で取る。 -/

def stkCntTail (tot : Nat) : Array I3 := #[bb (I.ldr 9 tot), I3.addR 9 9 12, bb (I.str 9 tot)]

/-- `bl` の後ろの `b done; !_ の置き場(mov x0,#0; mov x1,#0)`。普通に戻ってきたときは `b 3` で 2 命令を飛び越す -/
def stkSkipL : List I3 := [bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)]

def stkCntBlk (sh tot rp rl : Nat) (t : Int) (a : Array I3) : Array I3 :=
  a ++ ((stkPreL sh).toArray ++ (#[I3.base (I2.bl t)] ++ (stkSkipL.toArray ++ ((stkPostL rp rl).toArray ++ stkCntTail tot))))

def stkWrBlk (sh scur rp rl : Nat) : Array I3 := #[bb (I.ldr 11 rp), bb (I.ldr 12 rl)] ++ copyBytesCode sh scur

/-- 整数の項(`ik`)の書く段: 綴り(ascii の `rl` 文字)を `sh = 0` は同じ幅で、`sh = 2` は 1 文字 4 バイトへ広げて写す(`wrBlk` の `int` の場合と同じ) -/
def stkWrBlkI (sh scur rp rl : Nat) : Array I3 :=
  #[bb (I.ldr 11 rp), bb (I.ldr 12 rl)] ++ (if sh = 2 then copyBytesNCode scur else if sh = 3 then copyBytesWCode scur else copyBytesCode sh scur)

theorem stkWrBlkI_size (sh scur rp rl : Nat) : (stkWrBlkI sh scur rp rl).size = 12 := by
  unfold stkWrBlkI; split <;> (try split) <;> simp [copyBytesCode_size, copyBytesNCode_size, copyBytesWCode_size]

theorem stkWrBlkI_zero (scur rp rl : Nat) : stkWrBlkI 0 scur rp rl = stkWrBlk 0 scur rp rl := by
  simp [stkWrBlkI, stkWrBlk]


/-- ascii では、スタックの道の書く段は `int` 項の書く段と同じ(utf32 の `int` は ascii の綴りを 4 バイトへ広げるので違い、呼びの結果は同じ幅の写し) -/
theorem stkWrBlk_int0 (scur rp rl : Nat) : stkWrBlk 0 scur rp rl = wrBlk 0 scur (BIt.int #[] rp rl 0 ⟨0, false⟩) := rfl

def stkBuildCode (sh tot scur sdest slim : Nat) (cnts wrs : Array I3) : Array I3 :=
  #[bb (I.movi 9 0), bb (I.str 9 tot)] ++ (cnts ++
    (#[bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10, I3.bhi (wrs.size + (shiftBlk sh).size + 7)] ++
    (#[bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ (wrs ++
    (#[bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh ++
    #[bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)]))))))

/-- 呼びのない項では、スタックの道の骨組みは `buildCode`(`capBlk` なし)と同じ -/
theorem stkBuildCode_buildCode (sh tot scur sdest slim cap : Nat) (items : List BIt) (h : hasCall items = false) :
    stkBuildCode sh tot scur sdest slim (cntCode tot items) (wrCode sh scur items) = buildCode sh tot scur sdest slim cap items := by
  simp [stkBuildCode, buildCode, capBlk, h]

/-! ### スタックの道の骨組みの意味(`build_okQ` の `stkBuildCode` 版)

数える段 `CN`・書く段 `WR` は抽象の関係として仮定し、その外側(初期化 → 入るかの判定 → 書く位置の設定 → 結果の長さの出し → 失敗時の `0, 0`)の意味を示す。 -/

theorem stkSkel_ok (sh w tot scur sdest slim : Nat) (hw : 2 ^ sh = w) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3)
    (htS : tot ≠ slim) (htD : tot ≠ sdest) (hcS : scur ≠ slim) (hcD : scur ≠ sdest)
    (cnts wrs : Array I3) (P : Array I3) (b : Nat) (x : HSt) (Lf : HSt → HSt → Nat)
    (CN : HSt → HSt → Prop) (hL64 : ∀ u y, CN u y → Lf u y * w < 2 ^ 64) (WR : HSt → HSt → HSt → HSt → Prop)
    (hP : ∀ k z, (stkBuildCode sh tot scur sdest slim cnts wrs)[k]? = some z → P[b + k]? = some z)
    (hpc : x.s.pc = b)
    (hC : ∀ u : HSt, u.s.pc = b + 2 → u.s.m = (fun i => if i = tot then 0 else x.s.m i) →
      u.h = x.h → u.hb = x.hb → u.sp = x.sp → u.s.stk = x.s.stk →
      ∃ y, Steps3 P u y ∧ y.s.pc = b + 2 + cnts.size ∧ CN u y)
    (hCN : ∀ u y, CN u y → y.s.m slim = u.s.m slim ∧ y.s.m sdest = u.s.m sdest)
    (hW : ∀ u y v : HSt, CN u y → (y.s.m tot).toNat ≤ (y.s.m slim).toNat → v.s.pc = b + 2 + cnts.size + 6 →
      v.s.m scur = y.s.m sdest → (∀ j, j ≠ scur → v.s.m j = y.s.m j) → v.h = y.h → v.hb = y.hb → v.sp = y.sp →
      v.s.lr = y.s.lr → v.s.stk = y.s.stk →
      ∃ z, Steps3 P v z ∧ z.s.pc = b + 2 + cnts.size + 6 + wrs.size ∧ WR u y v z)
    (hWR : ∀ u y v z, WR u y v z → z.s.m sdest = v.s.m sdest ∧ z.s.m scur = v.s.m sdest + BitVec.ofNat 64 (Lf u y * w)) :
    ∃ u : HSt, Steps3 P x u ∧ u.s.pc = b + 2 ∧ u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧
      u.h = x.h ∧ u.hb = x.hb ∧ u.sp = x.sp ∧ u.s.stk = x.s.stk ∧
    ∃ y, CN u y ∧ ∃ fin : HSt, Steps3 P u fin ∧ fin.s.pc = b + (stkBuildCode sh tot scur sdest slim cnts wrs).size ∧
      ((y.s.m tot).toNat ≤ (y.s.m slim).toNat → ∃ v z, WR u y v z ∧ fin.s.r 0 = y.s.m sdest ∧ (fin.s.r 1).toNat = Lf u y ∧
        fin.hb = z.hb ∧ fin.h = z.h ∧ fin.sp = z.sp ∧ fin.s.stk = z.s.stk) ∧
      ((y.s.m slim).toNat < (y.s.m tot).toNat → fin.s.r 0 = 0 ∧ fin.s.r 1 = 0 ∧ fin.hb = y.hb ∧ fin.h = y.h ∧ fin.sp = y.sp ∧ fin.s.stk = y.s.stk) := by
  have hw0 : 0 < w := by rw [← hw]; exact Nat.two_pow_pos sh
  have hcsz : (stkBuildCode sh tot scur sdest slim cnts wrs).size = cnts.size + wrs.size + (shiftBlk sh).size + 14 := by
    simp [stkBuildCode]; omega
  unfold stkBuildCode at hP
  obtain ⟨hA, h1⟩ := hP_split hP
  obtain ⟨hC', h2⟩ := hP_split h1
  obtain ⟨hF, h3⟩ := hP_split h2
  obtain ⟨hPre, h4⟩ := hP_split h3
  obtain ⟨hW', h5⟩ := hP_split h4
  obtain ⟨hR, h6⟩ := hP_split h5
  obtain ⟨hS, hT⟩ := hP_split h6
  simp only [List.size_toArray, List.length_cons, List.length_nil] at h1 h2 h3 h4 h5 h6 hT hC' hF hPre hW' hR hS
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = cnts.size := ⟨_, rfl⟩
  obtain ⟨ws, hws⟩ : ∃ ws, ws = wrs.size := ⟨_, rfl⟩
  obtain ⟨ss, hss⟩ : ∃ ss, ss = (shiftBlk sh).size := ⟨_, rfl⟩
  rw [← hcs, ← hws, ← hss] at hcsz
  rw [← hws, ← hss] at hF
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step3 (bb (I.movi 9 0)) x := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = step3 (bb (I.str 9 tot)) u1 := ⟨_, rfl⟩
  have pu1 : u1.s.pc = b + 1 := by simp [hu1, step3, bb, step2, step, hpc]
  have g1 : Steps3 P x u1 := by
    rw [hu1]; exact Steps3.go' (bb (I.movi 9 0)) b hpc (by simpa using hA 0 _ (by simp)) (Steps3.refl _)
  have g2 : Steps3 P u1 u2 := by
    rw [hu2]; exact Steps3.go' (bb (I.str 9 tot)) (b + 1) pu1 (by simpa using hA 1 _ (by simp)) (Steps3.refl _)
  have pu2 : u2.s.pc = b + 2 := by simp [hu2, step3, bb, step2, step, hu1, hpc]
  have u2m : u2.s.m = fun i => if i = tot then 0 else x.s.m i := by
    funext i; simp [hu2, hu1, step3, bb, step2, step, St.set]
  have u2f : u2.h = x.h ∧ u2.hb = x.hb ∧ u2.sp = x.sp ∧ u2.s.lr = x.s.lr ∧ u2.s.stk = x.s.stk := by
    simp [hu2, hu1, step3, bb, step2, step]
  have u2tot : u2.s.m tot = 0 := by rw [u2m]; simp
  obtain ⟨y, gy, py, hCNy⟩ := hC u2 pu2 u2m u2f.1 u2f.2.1 u2f.2.2.1 u2f.2.2.2.2
  rw [← hcs] at py
  obtain ⟨hyl, hyd⟩ := hCN u2 y hCNy
  have hslim : y.s.m slim = x.s.m slim := by rw [hyl, u2m]; simp [Ne.symm htS]
  refine ⟨u2, g1.trans g2, pu2, u2m, u2f.1, u2f.2.1, u2f.2.2.1, u2f.2.2.2.2, y, hCNy, ?_⟩
  obtain ⟨v1, hv1⟩ : ∃ v, v = step3 (bb (I.ldr 9 tot)) y := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v, v = step3 (bb (I.ldr 10 slim)) v1 := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ v, v = step3 (I3.cmpH 9 10) v2 := ⟨_, rfl⟩
  have pv1 : v1.s.pc = b + 2 + cs + 1 := by simp [hv1, step3, bb, step2, step, py]
  have pv2 : v2.s.pc = b + 2 + cs + 2 := by simp [hv2, step3, bb, step2, step, pv1]
  have pv3 : v3.s.pc = b + 2 + cs + 3 := by simp [hv3, step3, bb, step2, step, pv2]
  have gv : Steps3 P y v3 := by
    have a1 : Steps3 P y v1 := by rw [hv1]; exact go1 _ _ py (at_pc (hF 0 _ (by simp)) (by omega))
    have a2 : Steps3 P v1 v2 := by rw [hv2]; exact go1 _ _ pv1 (at_pc (hF 1 _ (by simp)) (by omega))
    have a3 : Steps3 P v2 v3 := by rw [hv3]; exact go1 _ _ pv2 (at_pc (hF 2 _ (by simp)) (by omega))
    exact a1.trans (a2.trans a3)
  have cv3 : v3.c = decide ((y.s.m slim).toNat < (y.s.m tot).toNat) := by
    simp [hv3, hv2, hv1, step3, bb, step2, step, St.set]
  have v3f : v3.s.m = y.s.m ∧ v3.h = y.h ∧ v3.hb = y.hb ∧ v3.sp = y.sp ∧ v3.s.lr = y.s.lr ∧ v3.s.stk = y.s.stk := by
    simp [hv3, hv2, hv1, step3, bb, step2, step]
  by_cases hfit : (y.s.m tot).toNat ≤ (y.s.m slim).toNat
  · have c3 : v3.c = false := by rw [cv3]; simp; omega
    obtain ⟨v4, hv4⟩ : ∃ v, v = step3 (I3.bhi (ws + ss + 7)) v3 := ⟨_, rfl⟩
    have pv4 : v4.s.pc = b + 2 + cs + 4 := by simp [hv4, step3, c3, pv3]
    have v4s : v4.s.m = v3.s.m ∧ v4.h = v3.h ∧ v4.hb = v3.hb ∧ v4.sp = v3.sp ∧ v4.s.lr = v3.s.lr ∧ v4.s.stk = v3.s.stk := by
      simp [hv4, step3, c3]
    obtain ⟨v5, hv5⟩ : ∃ v, v = step3 (bb (I.ldr 9 sdest)) v4 := ⟨_, rfl⟩
    obtain ⟨v6, hv6⟩ : ∃ v, v = step3 (bb (I.str 9 scur)) v5 := ⟨_, rfl⟩
    have pv5 : v5.s.pc = b + 2 + cs + 5 := by simp [hv5, step3, bb, step2, step, pv4]
    have pv6 : v6.s.pc = b + 2 + cs + 6 := by simp [hv6, step3, bb, step2, step, pv5]
    have g4 : Steps3 P v3 v6 := by
      have a1 : Steps3 P v3 v4 := by rw [hv4]; exact go1 _ _ pv3 (at_pc (hF 3 _ (by simp)) (by omega))
      have a2 : Steps3 P v4 v5 := by rw [hv5]; exact go1 _ _ pv4 (at_pc (hPre 0 _ (by simp)) (by omega))
      have a3 : Steps3 P v5 v6 := by rw [hv6]; exact go1 _ _ pv5 (at_pc (hPre 1 _ (by simp)) (by omega))
      exact a1.trans (a2.trans a3)
    have v6m : ∀ j, j ≠ scur → v6.s.m j = y.s.m j := by
      intro j hj
      simp [hv6, hv5, step3, bb, step2, step, St.set, hj, v4s.1, v3f.1]
    have v6s : v6.s.m scur = y.s.m sdest := by
      simp [hv6, hv5, step3, bb, step2, step, St.set, v4s.1, v3f.1]
    have v6f : v6.h = y.h ∧ v6.hb = y.hb ∧ v6.sp = y.sp ∧ v6.s.lr = y.s.lr ∧ v6.s.stk = y.s.stk := by
      simp [hv6, hv5, step3, bb, step2, step, v4s.2.1, v4s.2.2.1, v4s.2.2.2.1, v4s.2.2.2.2.1, v4s.2.2.2.2.2, v3f.2.1, v3f.2.2.1, v3f.2.2.2.1, v3f.2.2.2.2.1, v3f.2.2.2.2.2]
    obtain ⟨z, gz, pz, hWRz⟩ := hW u2 y v6 hCNy hfit (by rw [pv6, hcs]) v6s v6m v6f.1 v6f.2.1 v6f.2.2.1 v6f.2.2.2.1 v6f.2.2.2.2
    rw [← hcs, ← hws] at pz
    obtain ⟨zsd, zsc⟩ := hWR u2 y v6 z hWRz
    have v6sd : v6.s.m sdest = y.s.m sdest := v6m sdest (Ne.symm hcD)
    obtain ⟨w1, hw1⟩ : ∃ v, v = step3 (bb (I.ldr 0 sdest)) z := ⟨_, rfl⟩
    obtain ⟨w2, hw2⟩ : ∃ v, v = step3 (bb (I.ldr 1 scur)) w1 := ⟨_, rfl⟩
    obtain ⟨w3, hw3⟩ : ∃ v, v = step3 (I3.subR 1 1 0) w2 := ⟨_, rfl⟩
    have pw1 : w1.s.pc = b + 2 + cs + 6 + ws + 1 := by simp [hw1, step3, bb, step2, step, pz]
    have pw2 : w2.s.pc = b + 2 + cs + 6 + ws + 2 := by simp [hw2, step3, bb, step2, step, pw1]
    have pw3 : w3.s.pc = b + 2 + cs + 6 + ws + 3 := by simp [hw3, step3, bb, step2, step, pw2]
    have gw : Steps3 P z w3 := by
      have a1 : Steps3 P z w1 := by rw [hw1]; exact go1 _ _ pz (at_pc (hR 0 _ (by simp)) (by omega))
      have a2 : Steps3 P w1 w2 := by rw [hw2]; exact go1 _ _ pw1 (at_pc (hR 1 _ (by simp)) (by omega))
      have a3 : Steps3 P w2 w3 := by rw [hw3]; exact go1 _ _ pw2 (at_pc (hR 2 _ (by simp)) (by omega))
      exact a1.trans (a2.trans a3)
    have w3r0 : w3.s.r 0 = y.s.m sdest := by
      simp [hw3, hw2, hw1, step3, bb, step2, step, St.set, zsd, v6sd]
    have w3r1 : (w3.s.r 1).toNat = Lf u2 y * w := by
      have e : w3.s.r 1 = BitVec.ofNat 64 (Lf u2 y * w) := by
        simp [hw3, hw2, hw1, step3, bb, step2, step, St.set, zsd, zsc, v6sd]
        bv_omega
      rw [e, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hL64 u2 y hCNy)
    have w3f : w3.h = z.h ∧ w3.hb = z.hb ∧ w3.sp = z.sp ∧ w3.s.lr = z.s.lr ∧ w3.s.stk = z.s.stk := by
      simp [hw3, hw2, hw1, step3, bb, step2, step]
    obtain ⟨a', ga, pa, ar0, ar1, ah, ahb, asp, alr, astk⟩ := shift_ok P sh w hw hsh (b + 2 + cs + 6 + ws + 3)
      (fun k q hk => at_pc (hS k q hk) (by omega)) w3 pw3
    rw [← hss] at pa
    obtain ⟨fin, hfin⟩ : ∃ v, v = step3 (bb (I.b 3)) a' := ⟨_, rfl⟩
    have gf : Steps3 P a' fin := by
      rw [hfin]; exact go1 _ _ (by omega) (at_pc (hT 0 _ (by simp)) (by omega))
    have pfin : fin.s.pc = b + (cs + ws + ss + 14) := by
      simp [hfin, step3, bb, step2, step, pa]; omega
    have ffin : fin.s.r = a'.s.r ∧ fin.h = a'.h ∧ fin.hb = a'.hb ∧ fin.sp = a'.sp ∧ fin.s.lr = a'.s.lr ∧ fin.s.stk = a'.s.stk := by
      simp [hfin, step3, bb, step2, step]
    refine ⟨fin, gy.trans (gv.trans (g4.trans (gz.trans (gw.trans (ga.trans gf))))), ?_, ?_, ?_⟩
    · rw [pfin, hcsz]
    · intro _
      refine ⟨v6, z, hWRz, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ffin.1, ar0, w3r0]
      · rw [ffin.1, ar1, w3r1]; exact Nat.mul_div_cancel _ hw0
      · rw [ffin.2.2.1, ahb, w3f.2.1]
      · rw [ffin.2.1, ah, w3f.1]
      · rw [ffin.2.2.2.1, asp, w3f.2.2.1]
      · rw [ffin.2.2.2.2.2, astk, w3f.2.2.2.2]
    · intro h; omega
  · have c3 : v3.c = true := by rw [cv3]; simp; omega
    obtain ⟨v4, hv4⟩ : ∃ v, v = step3 (I3.bhi (ws + ss + 7)) v3 := ⟨_, rfl⟩
    obtain ⟨v5, hv5⟩ : ∃ v, v = step3 (bb (I.movi 0 0)) v4 := ⟨_, rfl⟩
    obtain ⟨v6, hv6⟩ : ∃ v, v = step3 (bb (I.movi 1 0)) v5 := ⟨_, rfl⟩
    have pv4 : v4.s.pc = b + 2 + cs + 3 + (ws + ss + 7) := by simp [hv4, step3, c3, pv3]
    have pv5 : v5.s.pc = b + 2 + cs + 3 + (ws + ss + 7) + 1 := by simp [hv5, step3, bb, step2, step, pv4]
    have pv6 : v6.s.pc = b + 2 + cs + 3 + (ws + ss + 7) + 2 := by simp [hv6, step3, bb, step2, step, pv5]
    have g4 : Steps3 P v3 v6 := by
      have a1 : Steps3 P v3 v4 := by rw [hv4]; exact go1 _ _ pv3 (at_pc (hF 3 _ (by simp)) (by omega))
      have a2 : Steps3 P v4 v5 := by rw [hv5]; exact go1 _ _ pv4 (at_pc (hT 1 _ (by simp)) (by omega))
      have a3 : Steps3 P v5 v6 := by rw [hv6]; exact go1 _ _ pv5 (at_pc (hT 2 _ (by simp)) (by omega))
      exact a1.trans (a2.trans a3)
    have v6r : v6.s.r 0 = 0 ∧ v6.s.r 1 = 0 := by
      simp [hv6, hv5, hv4, step3, bb, step2, step, St.set, c3]
    have v6f : v6.h = y.h ∧ v6.hb = y.hb ∧ v6.sp = y.sp ∧ v6.s.stk = y.s.stk := by
      simp [hv6, hv5, hv4, step3, bb, step2, step, c3, v3f.2.1, v3f.2.2.1, v3f.2.2.2.1, v3f.2.2.2.2.2]
    refine ⟨v6, gy.trans (gv.trans g4), ?_, ?_, ?_⟩
    · rw [pv6, hcsz]; omega
    · intro h; omega
    · intro _; exact ⟨v6r.1, v6r.2, v6f.2.1, v6f.1, v6f.2.2.1, v6f.2.2.2⟩

/-- 数える段の末尾(`tot` へ結果の長さ `x12` を足す) -/
theorem stkCntTail_ok (tot : Nat) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (stkCntTail tot)[k]? = some z → P[b + k]? = some z) (hpc : x.s.pc = b) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 3 ∧ y.s.m tot = x.s.m tot + x.s.r 12 ∧
      (∀ j, j ≠ tot → y.s.m j = x.s.m j) ∧ y.s.r 12 = x.s.r 12 ∧ y.s.r 11 = x.s.r 11 ∧
      y.h = x.h ∧ y.hb = x.hb ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.ldr 9 tot)) x := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (I3.addR 9 9 12) u1 := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ v, v = step3 (bb (I.str 9 tot)) u2 := ⟨_, rfl⟩
  have p1 : u1.s.pc = b + 1 := by simp [hu1, step3, bb, step2, step, hpc]
  have p2 : u2.s.pc = b + 2 := by simp [hu2, step3, p1]
  have p3 : u3.s.pc = b + 3 := by simp [hu3, step3, bb, step2, step, p2]
  have g : Steps3 P x u3 := by
    have a1 : Steps3 P x u1 := by rw [hu1]; exact go1 _ _ hpc (by simpa [stkCntTail] using hP 0 _ (by simp [stkCntTail]))
    have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ p1 (by simpa [stkCntTail] using hP 1 _ (by simp [stkCntTail]))
    have a3 : Steps3 P u2 u3 := by rw [hu3]; exact go1 _ _ p2 (by simpa [stkCntTail] using hP 2 _ (by simp [stkCntTail]))
    exact a1.trans (a2.trans a3)
  refine ⟨u3, g, p3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hu3, hu2, hu1, step3, bb, step2, step, St.set]
  · intro j hj; simp [hu3, hu2, hu1, step3, bb, step2, step, St.set, hj]
  · simp [hu3, hu2, hu1, step3, bb, step2, step, St.set]
  · simp [hu3, hu2, hu1, step3, bb, step2, step, St.set]
  all_goals simp [hu3, hu2, hu1, step3, bb, step2, step]

set_option maxHeartbeats 1000000 in
theorem stkWrBlk_ok (P : Array I3) (b sh w scur rp rl : Nat) (hw : 2 ^ sh = w) (hw0 : 0 < w) (hrd : w ≤ 8)
    (hP : ∀ k z, (stkWrBlk sh scur rp rl)[k]? = some z → P[b + k]? = some z) (x : HSt) (hpc : x.s.pc = b)
    (hs : (x.s.m rp).toNat + (x.s.m rl).toNat * w < 2 ^ 64) (hd : (x.s.m scur).toNat + (x.s.m rl).toNat * w < 2 ^ 64)
    (hdis : (x.s.m scur).toNat + (x.s.m rl).toNat * w ≤ (x.s.m rp).toNat ∨
      (x.s.m rp).toNat + (x.s.m rl).toNat * w ≤ (x.s.m scur).toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 12 ∧ (y.s.m scur).toNat = (x.s.m scur).toNat + (x.s.m rl).toNat * w ∧
      (∀ j, j ≠ scur → y.s.m j = x.s.m j) ∧
      (∀ j, j < (x.s.m rl).toNat * w → y.hb ((x.s.m scur).toNat + j) = x.hb ((x.s.m rp).toNat + j)) ∧
      (∀ k, (∀ j, j < (x.s.m rl).toNat * w → k ≠ (x.s.m scur).toNat + j) → y.hb k = x.hb k) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  unfold stkWrBlk at hP
  obtain ⟨hA, hB⟩ := hP_split hP
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hB
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.ldr 11 rp)) x := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (bb (I.ldr 12 rl)) u1 := ⟨_, rfl⟩
  have p1 : u1.s.pc = b + 1 := by simp [hu1, step3, bb, step2, step, hpc]
  have p2 : u2.s.pc = b + 2 := by simp [hu2, step3, bb, step2, step, p1]
  have g : Steps3 P x u2 := by
    have a1 : Steps3 P x u1 := by rw [hu1]; exact go1 _ _ hpc (by simpa using hA 0 _ (by simp))
    have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ p1 (by simpa using hA 1 _ (by simp))
    exact a1.trans a2
  have r11 : u2.s.r 11 = x.s.m rp := by simp [hu2, hu1, step3, bb, step2, step, St.set]
  have r12 : u2.s.r 12 = x.s.m rl := by simp [hu2, hu1, step3, bb, step2, step, St.set]
  have m2 : u2.s.m = x.s.m := by simp [hu2, hu1, step3, bb, step2, step, St.set]
  have f2 : u2.h = x.h ∧ u2.hb = x.hb ∧ u2.sp = x.sp ∧ u2.s.stk = x.s.stk := by
    simp [hu2, hu1, step3, bb, step2, step]
  obtain ⟨y, gy, py, ym, ymo, yb1, yb2, yh, ysp, ylr, ystk⟩ := copyBytes_ok P (b + 2) sh w scur hw hw0 hrd
    (fun k z hk => hB k z hk) u2 p2 (by rw [r11, r12]; exact hs) (by rw [m2, r12]; exact hd) (by rw [m2, r11, r12]; exact hdis)
  refine ⟨y, g.trans gy, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ym, m2, r12]
  · intro j hj; rw [ymo j hj, m2]
  · intro j hj
    have := yb1 j (by rw [r12]; exact hj)
    rw [m2, r11, f2.2.1] at this
    exact this
  · intro k hk
    have := yb2 k (by intro j hj; rw [r12] at hj; rw [m2]; exact hk j hj)
    rw [f2.2.1] at this
    exact this
  · rw [yh, f2.1]
  · rw [ysp, f2.2.2.1]
  · rw [ystk, f2.2.2.2]

#print axioms stkSkel_ok
#print axioms stkCntTail_ok

theorem stkWrLit_ok (P : Array I3) (b sh w scur : Nat) (a l : Int) (hw : 2 ^ sh = w) (hw0 : 0 < w) (hrd : w ≤ 8)
    (hP : ∀ k z, (#[bb (I.movi 11 a), I3.addI 11 11 0, bb (I.movi 12 l)] ++ copyBytesCode sh scur)[k]? = some z → P[b + k]? = some z) (x : HSt) (hpc : x.s.pc = b)
    (hs : (BitVec.ofInt 64 a).toNat + (BitVec.ofInt 64 l).toNat * w < 2 ^ 64) (hd : (x.s.m scur).toNat + (BitVec.ofInt 64 l).toNat * w < 2 ^ 64)
    (hdis : (x.s.m scur).toNat + (BitVec.ofInt 64 l).toNat * w ≤ (BitVec.ofInt 64 a).toNat ∨
      (BitVec.ofInt 64 a).toNat + (BitVec.ofInt 64 l).toNat * w ≤ (x.s.m scur).toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 13 ∧ (y.s.m scur).toNat = (x.s.m scur).toNat + (BitVec.ofInt 64 l).toNat * w ∧
      (∀ j, j ≠ scur → y.s.m j = x.s.m j) ∧
      (∀ j, j < (BitVec.ofInt 64 l).toNat * w → y.hb ((x.s.m scur).toNat + j) = x.hb ((BitVec.ofInt 64 a).toNat + j)) ∧
      (∀ k, (∀ j, j < (BitVec.ofInt 64 l).toNat * w → k ≠ (x.s.m scur).toNat + j) → y.hb k = x.hb k) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  obtain ⟨hA, hB⟩ := hP_split hP
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hB
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.movi 11 a)) x := ⟨_, rfl⟩
  obtain ⟨u1', hu1'⟩ : ∃ v, v = step3 (I3.addI 11 11 0) u1 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (bb (I.movi 12 l)) u1' := ⟨_, rfl⟩
  have p1 : u1.s.pc = b + 1 := by simp [hu1, step3, bb, step2, step, hpc]
  have p1' : u1'.s.pc = b + 2 := by simp [hu1', step3, p1]
  have p2 : u2.s.pc = b + 3 := by simp [hu2, step3, bb, step2, step, p1']
  have g : Steps3 P x u2 := by
    have a1 : Steps3 P x u1 := by rw [hu1]; exact go1 _ _ hpc (by simpa using hA 0 _ (by simp))
    have a1' : Steps3 P u1 u1' := by rw [hu1']; exact go1 _ _ p1 (by simpa using hA 1 _ (by simp))
    have a2 : Steps3 P u1' u2 := by rw [hu2]; exact go1 _ _ p1' (by simpa using hA 2 _ (by simp))
    exact a1.trans (a1'.trans a2)
  have r11 : u2.s.r 11 = BitVec.ofInt 64 a := by simp [hu2, hu1', hu1, step3, bb, step2, step, St.set]
  have r12 : u2.s.r 12 = BitVec.ofInt 64 l := by simp [hu2, hu1', hu1, step3, bb, step2, step, St.set]
  have m2 : u2.s.m = x.s.m := by simp [hu2, hu1', hu1, step3, bb, step2, step, St.set]
  have f2 : u2.h = x.h ∧ u2.hb = x.hb ∧ u2.sp = x.sp ∧ u2.s.stk = x.s.stk := by
    simp [hu2, hu1', hu1, step3, bb, step2, step]
  obtain ⟨y, gy, py, ym, ymo, yb1, yb2, yh, ysp, ylr, ystk⟩ := copyBytes_ok P (b + 3) sh w scur hw hw0 hrd
    (fun k z hk => hB k z hk) u2 p2 (by rw [r11, r12]; exact hs) (by rw [m2, r12]; exact hd) (by rw [m2, r11, r12]; exact hdis)
  refine ⟨y, g.trans gy, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ym, m2, r12]
  · intro j hj; rw [ymo j hj, m2]
  · intro j hj
    have := yb1 j (by rw [r12]; exact hj)
    rw [m2, r11, f2.2.1] at this
    exact this
  · intro k hk
    have := yb2 k (by intro j hj; rw [r12] at hj; rw [m2]; exact hk j hj)
    rw [f2.2.1] at this
    exact this
  · rw [yh, f2.1]
  · rw [ysp, f2.2.2.1]
  · rw [ystk, f2.2.2.2]

#print axioms stkSkel_ok
#print axioms stkCntTail_ok
#print axioms stkWrLit_ok
/-- utf32 の整数の項の書く段: `ldr x11,[rp]; ldr x12,[rl]` + `copyBytesNCode`。元(`rl` 文字・1 文字 1 バイトの綴り)を 1 文字 4 バイト(元の 1 バイト,0,0,0)へ広げて写す -/
theorem stkWrBlkN_ok (P : Array I3) (b scur rp rl : Nat)
    (hP : ∀ k z, (stkWrBlkI 2 scur rp rl)[k]? = some z → P[b + k]? = some z) (x : HSt) (hpc : x.s.pc = b)
    (hs : (x.s.m rp).toNat + (x.s.m rl).toNat < 2 ^ 64) (hd : (x.s.m scur).toNat + (x.s.m rl).toNat * 4 < 2 ^ 64)
    (hdis : (x.s.m scur).toNat + (x.s.m rl).toNat * 4 ≤ (x.s.m rp).toNat ∨
      (x.s.m rp).toNat + (x.s.m rl).toNat ≤ (x.s.m scur).toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 12 ∧ (y.s.m scur).toNat = (x.s.m scur).toNat + (x.s.m rl).toNat * 4 ∧
      (∀ j, j ≠ scur → y.s.m j = x.s.m j) ∧
      (∀ j, j < (x.s.m rl).toNat * 4 → y.hb ((x.s.m scur).toNat + j) =
        if j % 4 = 0 then x.hb ((x.s.m rp).toNat + j / 4) else 0) ∧
      (∀ k, (∀ j, j < (x.s.m rl).toNat * 4 → k ≠ (x.s.m scur).toNat + j) → y.hb k = x.hb k) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  have hP2 : ∀ k z, (#[bb (I.ldr 11 rp), bb (I.ldr 12 rl)] ++ copyBytesNCode scur)[k]? = some z → P[b + k]? = some z := by
    intro k z hk; apply hP k z; simpa [stkWrBlkI] using hk
  obtain ⟨hA, hB⟩ := hP_split hP2
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hB
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.ldr 11 rp)) x := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (bb (I.ldr 12 rl)) u1 := ⟨_, rfl⟩
  have p1 : u1.s.pc = b + 1 := by simp [hu1, step3, bb, step2, step, hpc]
  have p2 : u2.s.pc = b + 2 := by simp [hu2, step3, bb, step2, step, p1]
  have g : Steps3 P x u2 := by
    have a1 : Steps3 P x u1 := by rw [hu1]; exact go1 _ _ hpc (by simpa using hA 0 _ (by simp))
    have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ p1 (by simpa using hA 1 _ (by simp))
    exact a1.trans a2
  have r11 : u2.s.r 11 = x.s.m rp := by simp [hu2, hu1, step3, bb, step2, step, St.set]
  have r12 : u2.s.r 12 = x.s.m rl := by simp [hu2, hu1, step3, bb, step2, step, St.set]
  have m2 : u2.s.m = x.s.m := by simp [hu2, hu1, step3, bb, step2, step, St.set]
  have f2 : u2.h = x.h ∧ u2.hb = x.hb ∧ u2.sp = x.sp ∧ u2.s.stk = x.s.stk := by
    simp [hu2, hu1, step3, bb, step2, step]
  obtain ⟨y, gy, py, ym, ymo, yb1, yb2, yh, ysp, ylr, ystk⟩ := copyBytesN_ok P (b + 2) scur
    (fun k z hk => hB k z hk) u2 p2 (by rw [r11, r12]; exact hs) (by rw [m2, r12]; exact hd) (by rw [m2, r11, r12]; exact hdis)
  refine ⟨y, g.trans gy, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ym, m2, r12]
  · intro j hj; rw [ymo j hj, m2]
  · intro j hj
    have := yb1 j (by rw [r12]; exact hj)
    rw [m2, r11, f2.2.1] at this
    exact this
  · intro k hk
    have := yb2 k (by intro j hj; rw [r12] at hj; rw [m2]; exact hk j hj)
    rw [f2.2.1] at this
    exact this
  · rw [yh, f2.1]
  · rw [ysp, f2.2.2.1]
  · rw [ystk, f2.2.2.2]

/-- 8バイト幅 の整数の項の書く段: `ldr x11,[rp]; ldr x12,[rl]` + `copyBytesWCode`。元(`rl` 文字・1 文字 1 バイトの綴り)を 1 文字 8 バイト(元の 1 バイト,0×7)へ広げて写す -/
theorem stkWrBlkW_ok (P : Array I3) (b scur rp rl : Nat)
    (hP : ∀ k z, (stkWrBlkI 3 scur rp rl)[k]? = some z → P[b + k]? = some z) (x : HSt) (hpc : x.s.pc = b)
    (hs : (x.s.m rp).toNat + (x.s.m rl).toNat < 2 ^ 64) (hd : (x.s.m scur).toNat + (x.s.m rl).toNat * 8 < 2 ^ 64)
    (hdis : (x.s.m scur).toNat + (x.s.m rl).toNat * 8 ≤ (x.s.m rp).toNat ∨
      (x.s.m rp).toNat + (x.s.m rl).toNat ≤ (x.s.m scur).toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 12 ∧ (y.s.m scur).toNat = (x.s.m scur).toNat + (x.s.m rl).toNat * 8 ∧
      (∀ j, j ≠ scur → y.s.m j = x.s.m j) ∧
      (∀ j, j < (x.s.m rl).toNat * 8 → y.hb ((x.s.m scur).toNat + j) =
        if j % 8 = 0 then x.hb ((x.s.m rp).toNat + j / 8) else 0) ∧
      (∀ k, (∀ j, j < (x.s.m rl).toNat * 8 → k ≠ (x.s.m scur).toNat + j) → y.hb k = x.hb k) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  have hP2 : ∀ k z, (#[bb (I.ldr 11 rp), bb (I.ldr 12 rl)] ++ copyBytesWCode scur)[k]? = some z → P[b + k]? = some z := by
    intro k z hk; apply hP k z; simpa [stkWrBlkI] using hk
  obtain ⟨hA, hB⟩ := hP_split hP2
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hB
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.ldr 11 rp)) x := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (bb (I.ldr 12 rl)) u1 := ⟨_, rfl⟩
  have p1 : u1.s.pc = b + 1 := by simp [hu1, step3, bb, step2, step, hpc]
  have p2 : u2.s.pc = b + 2 := by simp [hu2, step3, bb, step2, step, p1]
  have g : Steps3 P x u2 := by
    have a1 : Steps3 P x u1 := by rw [hu1]; exact go1 _ _ hpc (by simpa using hA 0 _ (by simp))
    have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ p1 (by simpa using hA 1 _ (by simp))
    exact a1.trans a2
  have r11 : u2.s.r 11 = x.s.m rp := by simp [hu2, hu1, step3, bb, step2, step, St.set]
  have r12 : u2.s.r 12 = x.s.m rl := by simp [hu2, hu1, step3, bb, step2, step, St.set]
  have m2 : u2.s.m = x.s.m := by simp [hu2, hu1, step3, bb, step2, step, St.set]
  have f2 : u2.h = x.h ∧ u2.hb = x.hb ∧ u2.sp = x.sp ∧ u2.s.stk = x.s.stk := by
    simp [hu2, hu1, step3, bb, step2, step]
  obtain ⟨y, gy, py, ym, ymo, yb1, yb2, yh, ysp, ylr, ystk⟩ := copyBytesW_ok P (b + 2) scur
    (fun k z hk => hB k z hk) u2 p2 (by rw [r11, r12]; exact hs) (by rw [m2, r12]; exact hd) (by rw [m2, r11, r12]; exact hdis)
  refine ⟨y, g.trans gy, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ym, m2, r12]
  · intro j hj; rw [ymo j hj, m2]
  · intro j hj
    have := yb1 j (by rw [r12]; exact hj)
    rw [m2, r11, f2.2.1] at this
    exact this
  · intro k hk
    have := yb2 k (by intro j hj; rw [r12] at hj; rw [m2]; exact hk j hj)
    rw [f2.2.1] at this
    exact this
  · rw [yh, f2.1]
  · rw [ysp, f2.2.2.1]
  · rw [ystk, f2.2.2.2]

#print axioms stkWrBlk_ok

/-- スタックの道の 1 つの呼びの数える段のブロック全体(実引数の列 `a` → 前半 → `bl` → 後半 → `tot` へ足す)の意味。
実引数の列の走り・呼ばれる側の走りは契約として仮定する(`AF`・`CE`)。 -/
theorem stkItem_ok (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (tot rp rl : Nat) (t : Int) (a : Array I3)
    (Wa : Nat → Prop) (htW : ¬ Wa tot) (hrr : rp ≠ rl) (hpt : rp ≠ tot) (hlt : rl ≠ tot)
    (AF : HSt → HSt → Prop) (CE : HSt → HSt → Prop)
    (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (stkCntBlk sh tot rp rl t a)[k]? = some z → P[b + k]? = some z) (hpc : x.s.pc = b)
    (hArgs : ∃ u1, Steps3 P x u1 ∧ u1.s.pc = b + a.size ∧ AF x u1)
    (hAF : ∀ x u1, AF x u1 → (∀ j, ¬ Wa j → u1.s.m j = x.s.m j) ∧ u1.h = x.h ∧ u1.hb = x.hb ∧ u1.sp = x.sp ∧ u1.s.stk = x.s.stk)
    (hCall : ∀ u1, AF x u1 → ∀ u : HSt, u = runB (stkPreL sh) u1 → u.s.pc = b + a.size + 6 →
      u.s.r 8 = x.sp - stkBytes sh (u1.s.r 11) → u.s.r 15 = u1.s.r 11 → u.s.r 0 = u1.s.r 0 → u.s.r 1 = u1.s.r 1 → u.hb = u1.hb →
      ∃ v, Steps3 P (step3 (I3.base (I2.bl t)) u) v ∧ v.s.pc = b + a.size + 7 ∧ CE u v)
    (hCE : ∀ u v, CE u v → v.s.m = u.s.m ∧ v.sp = u.sp ∧ v.s.stk = u.s.stk ∧ v.h = u.h ∧ (v.s.r 1).toNat ≤ (u.s.r 15).toNat) :
    ∃ u1 u v y, Steps3 P x y ∧ y.s.pc = b + (stkCntBlk sh tot rp rl t a).size ∧ AF x u1 ∧
      u = runB (stkPreL sh) u1 ∧ CE u v ∧
      y.s.m rp = v.s.r 0 ∧ y.s.m rl = v.s.r 1 ∧ y.s.m tot = x.s.m tot + v.s.r 1 ∧
      (∀ j, ¬ Wa j → j ≠ rp → j ≠ rl → j ≠ tot → y.s.m j = x.s.m j) ∧
      (v.s.r 1).toNat ≤ (u1.s.r 11).toNat ∧
      y.h = x.h ∧ y.hb = v.hb ∧ y.sp = x.sp - stkBytes sh (u1.s.r 11) ∧ y.s.stk = x.s.stk ∧
      u.s.r 8 = x.sp - stkBytes sh (u1.s.r 11) ∧ u.hb = x.hb := by
  obtain ⟨u1, g1, p1, haf⟩ := hArgs
  obtain ⟨hAm, hAh, hAhb, hAsp, hAstk⟩ := hAF x u1 haf
  unfold stkCntBlk at hP
  obtain ⟨hPa, h1⟩ := hP_split hP
  obtain ⟨hPpre, h2⟩ := hP_split h1
  obtain ⟨hPbl, h3⟩ := hP_split h2
  obtain ⟨hPskip, h3'⟩ := hP_split h3
  obtain ⟨hPpost, hPtail⟩ := hP_split h3'
  simp only [List.size_toArray, List.length_cons, List.length_nil, stkPreL, stkPostL, stkSkipL] at h1 h2 h3 h3' hPpre hPbl hPskip hPpost hPtail
  -- 前半
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := stkPre_ok sh hsh P (b + a.size) u1 (fun k z hk => by
      have := hPpre k z (by simpa [stkPreL] using hk); simpa using this) (by rw [p1])
  obtain ⟨u, hu⟩ : ∃ u, u = runB (stkPreL sh) u1 := ⟨_, rfl⟩
  rw [← hu] at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11
  have pu : u.s.pc = b + a.size + 6 := q2
  obtain ⟨v, gv, pv, hce⟩ := hCall u1 haf u hu pu (by rw [q4, hAsp]) q5 (by rw [q7 0 (by omega) (by omega) (by omega)]) (by rw [q7 1 (by omega) (by omega) (by omega)]) q10
  obtain ⟨cm, csp, cstk, ch, cle⟩ := hCE u v hce
  have bl_at : P[b + a.size + 6]? = some (I3.base (I2.bl t)) := by
    have := hPbl 0 (I3.base (I2.bl t)) (by simp)
    simpa [Nat.add_assoc, stkPreL] using this
  have g_u : Steps3 P u (step3 (I3.base (I2.bl t)) u) := go1 _ _ pu bl_at
  -- `bl` の後ろの `b 3`(`!_` の置き場を飛び越す)
  have sk_at : P[b + a.size + 7]? = some (bb (I.b 3)) := by
    have := hPskip 0 (bb (I.b 3)) (by simp [stkSkipL])
    simpa [Nat.add_assoc, stkPreL] using this
  obtain ⟨v', hv'⟩ : ∃ v', v' = step3 (bb (I.b 3)) v := ⟨_, rfl⟩
  have g_sk : Steps3 P v v' := by rw [hv']; exact go1 _ _ pv sk_at
  have pv' : v'.s.pc = b + a.size + 10 := by rw [hv']; simp [bb, step3, step2, step, pv]
  have vr : v'.s.r = v.s.r := by rw [hv']; simp [bb, step3, step2, step]
  have vm : v'.s.m = v.s.m := by rw [hv']; simp [bb, step3, step2, step]
  have vsp : v'.sp = v.sp := by rw [hv']; simp [bb, step3, step2, step]
  have vh : v'.h = v.h := by rw [hv']; simp [bb, step3, step2, step]
  have vhb : v'.hb = v.hb := by rw [hv']; simp [bb, step3, step2, step]
  have vstk : v'.s.stk = v.s.stk := by rw [hv']; simp [bb, step3, step2, step]
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := stkPost_ok rp rl hrr P (b + a.size + 10) v' (fun k z hk => by
      have := hPpost k z (by simpa [stkPostL] using hk); simpa [stkPreL, stkSkipL, Nat.add_assoc] using this) pv'
  obtain ⟨w, hw⟩ : ∃ w, w = runB (stkPostL rp rl) v' := ⟨_, rfl⟩
  rw [← hw] at w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
  try simp only [vr, vm, vsp, vh, vhb, vstk] at w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
  obtain ⟨y, gy, py, ym, ymo, yr12, yr11, yh, yhb, ysp, ystk⟩ := stkCntTail_ok tot P (b + a.size + 14) w (fun k z hk => by
      have := hPtail k z hk; simpa [stkPreL, stkSkipL, stkPostL, Nat.add_assoc] using this) (by rw [w2])
  have hum : u.s.m = u1.s.m := q8
  refine ⟨u1, u, v, y, g1.trans (q1.trans (g_u.trans (gv.trans (g_sk.trans (w1.trans gy))))), ?_, haf, hu, hce, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [py]; simp [stkCntBlk, stkPreL, stkSkipL, stkPostL, stkCntTail]; omega
  · rw [ymo rp hpt, w5]
  · rw [ymo rl hlt, w6]
  · rw [ym, w7 tot (Ne.symm hpt) (Ne.symm hlt), w4, cm, hum, hAm tot htW]
  · intro j hj hjp hjl hjt
    rw [ymo j hjt, w7 j hjp hjl, cm, hum, hAm j hj]
  · have := cle; rw [q5] at this; exact this
  · rw [yh, w10, ch, q9, hAh]
  · rw [yhb, w11]
  · exact ⟨by rw [ysp, w9, csp, q3, hAsp], by rw [ystk, w12, cstk, q11, hAstk], by rw [q4, hAsp], by rw [q10, hAhb]⟩


/-- 変数の文字列(`s` の仮引数など)の項の数える段: `ldr x11,[rp]; ldr x12,[rl]` のあと `tot` に長さを足す。`rp`・`rl` は仮引数のセルそのもの -/
def varBlk (tot rp rl : Nat) : Array I3 := #[bb (I.ldr 11 rp), bb (I.ldr 12 rl)] ++ stkCntTail tot

theorem varBlk_ok (tot rp rl : Nat) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (varBlk tot rp rl)[k]? = some z → P[b + k]? = some z) (hpc : x.s.pc = b) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 5 ∧ y.s.m tot = x.s.m tot + x.s.m rl ∧
      (∀ j, j ≠ tot → y.s.m j = x.s.m j) ∧ y.h = x.h ∧ y.hb = x.hb ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  unfold varBlk at hP
  obtain ⟨hA, hB⟩ := hP_split hP
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hB
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.ldr 11 rp)) x := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (bb (I.ldr 12 rl)) u1 := ⟨_, rfl⟩
  have p1 : u1.s.pc = b + 1 := by simp [hu1, step3, bb, step2, step, hpc]
  have p2 : u2.s.pc = b + 2 := by simp [hu2, step3, bb, step2, step, p1]
  have g : Steps3 P x u2 := by
    have a1 : Steps3 P x u1 := by rw [hu1]; exact go1 _ _ hpc (by simpa using hA 0 _ (by simp))
    have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ p1 (by simpa using hA 1 _ (by simp))
    exact a1.trans a2
  have r12 : u2.s.r 12 = x.s.m rl := by simp [hu2, hu1, step3, bb, step2, step, St.set]
  have m2 : u2.s.m = x.s.m := by simp [hu2, hu1, step3, bb, step2, step, St.set]
  have f2 : u2.h = x.h ∧ u2.hb = x.hb ∧ u2.sp = x.sp ∧ u2.s.stk = x.s.stk := by
    simp [hu2, hu1, step3, bb, step2, step]
  obtain ⟨y, gy, py, ym, ymo, -, -, yh, yhb, ysp, ystk⟩ := stkCntTail_ok tot P (b + 2) u2 (fun k z hk => hB k z hk) p2
  refine ⟨y, g.trans gy, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ym, m2, r12]
  · intro j hj; rw [ymo j hj, m2]
  · rw [yh, f2.1]
  · rw [yhb, f2.2.1]
  · rw [ysp, f2.2.2.1]
  · rw [ystk, f2.2.2.2]

/-- 定数の文字列の項の数える段: `adrp x11, sym; add x11, x11, :lo12:sym; mov x12, #l` のあと `tot` に長さを足す(セルを読まない)。
`adrp`・`add :lo12` の 2 命令は、番地 `a`(リンクで決まる値。2 命令の和)を置く `movi x11, #a; add x11, x11, #0` で写す -/
def litBlk (tot : Nat) (a l : Int) : Array I3 := #[bb (I.movi 11 a), I3.addI 11 11 0, bb (I.movi 12 l)] ++ stkCntTail tot

/-- スタックの道の 1 つの項: 実引数の列(上界まで)`a`・結果の置き場 `rp/rl`・`bl` の距離 `t`・変数の文字列の項か `var` -/
structure SItem where
  a : Array I3
  rp : Nat
  rl : Nat
  t : Int
  var : Bool
  lit : Bool
  la : Int
  ll : Int
  ik : Bool
  /-- 文字の項(`(t ' i)`)の欄。数える段は `a`(文字を `x0` へ出す命令列)の後に `cc` のセルへ預けて `tot` を 0/1 進め(`SItem.cblk`)、書く段は `cc` の文字を書く(`SItem.cwblk`)。0 なら何も書かない -/
  ck : Bool := false
  cc : Nat := 0
  ch : W := 0

/-- 定数の文字列の項(`var` の項のうち、`rp`・`rl` のセルでなく定数 `la`・`ll` を使うもの) -/
def SItem.isLit (it : SItem) : Bool := it.var && it.lit
/-- 項の文字列の先頭・長さ(定数の項は定数、そのほかは `rp`・`rl` のセルの値) -/
def SItem.vp (m : Nat → W) (it : SItem) : W := if it.isLit then BitVec.ofInt 64 it.la else m it.rp
def SItem.vl (m : Nat → W) (it : SItem) : W := if it.isLit then BitVec.ofInt 64 it.ll else m it.rl
theorem SItem.vp_cong (m1 m2 : Nat → W) (it : SItem) (h : m1 it.rp = m2 it.rp) : it.vp m1 = it.vp m2 := by
  unfold SItem.vp; split <;> simp [h]
theorem SItem.vl_cong (m1 m2 : Nat → W) (it : SItem) (h : m1 it.rl = m2 it.rl) : it.vl m1 = it.vl m2 := by
  unfold SItem.vl; split <;> simp [h]
theorem SItem.vp_cell (m : Nat → W) (it : SItem) (h : it.var = false) : it.vp m = m it.rp := by
  simp [SItem.vp, SItem.isLit, h]
theorem SItem.vl_cell (m : Nat → W) (it : SItem) (h : it.var = false) : it.vl m = m it.rl := by
  simp [SItem.vl, SItem.isLit, h]

def SItem.blk (sh tot : Nat) (it : SItem) : Array I3 :=
  if it.ck then cntBlk tot (BIt.chr it.a it.cc it.ch) else
  if it.ik then cntBlk tot (BIt.int it.a it.rp it.rl (it.la + it.ll).toNat ⟨BitVec.ofInt 64 it.t, false⟩)
  else if it.isLit then litBlk tot it.la it.ll else cond it.var (varBlk tot it.rp it.rl) (stkCntBlk sh tot it.rp it.rl it.t it.a)

/-- 整数の項の綴りの置き場 `[en - 長さ, en)`(`en = la + ll`、長さは `t` の綴りの長さ)。整数の項でなければ空 -/
def SItem.en (it : SItem) : Nat := (it.la + it.ll).toNat
def SItem.dl (it : SItem) : Nat := (spl ⟨BitVec.ofInt 64 it.t, false⟩).length
def SItem.dr (it : SItem) (k : Nat) : Prop := it.ik = true ∧ it.en - it.dl ≤ k ∧ k < it.en
/-- 数える段で `rp`・`rl` のセルを書き換える項(呼びの項と整数の項。変数・定数の項は書き換えない) -/
def SItem.cw (it : SItem) : Prop := it.var = false ∨ it.ik = true ∨ it.ck = true

/-- 2 つの項の綴りの範囲が重ならないことを判定する(`hdD` の例を `decide +kernel` で出すため。整数の項でないほうは範囲が空) -/
def SItem.drB (a b : SItem) : Bool := !a.ik || !b.ik || decide (a.en ≤ b.en - b.dl ∨ b.en ≤ a.en - a.dl)

theorem SItem.drB_sound (a b : SItem) (h : SItem.drB a b = true) : ∀ k, a.dr k → ¬ b.dr k := by
  intro k ha hb
  obtain ⟨hai, ha1, ha2⟩ := ha
  obtain ⟨hbi, hb1, hb2⟩ := hb
  simp [SItem.drB, hai, hbi] at h
  omega

theorem SItem.cw_var (it : SItem) (hk : it.ik = false) (hck : it.ck = false) (h : it.cw) : it.var = false := by
  rcases h with h | h
  · exact h
  · exact absurd h (by simp [hk, hck])

theorem litBlk_ok (tot : Nat) (a l : Int) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (litBlk tot a l)[k]? = some z → P[b + k]? = some z) (hpc : x.s.pc = b) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + 6 ∧ y.s.m tot = x.s.m tot + BitVec.ofInt 64 l ∧
      (∀ j, j ≠ tot → y.s.m j = x.s.m j) ∧ y.h = x.h ∧ y.hb = x.hb ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  unfold litBlk at hP
  obtain ⟨hA, hB⟩ := hP_split hP
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hB
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.movi 11 a)) x := ⟨_, rfl⟩
  obtain ⟨u1', hu1'⟩ : ∃ v, v = step3 (I3.addI 11 11 0) u1 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (bb (I.movi 12 l)) u1' := ⟨_, rfl⟩
  have p1 : u1.s.pc = b + 1 := by simp [hu1, step3, bb, step2, step, hpc]
  have p1' : u1'.s.pc = b + 2 := by simp [hu1', step3, p1]
  have p2 : u2.s.pc = b + 3 := by simp [hu2, step3, bb, step2, step, p1']
  have g : Steps3 P x u2 := by
    have a1 : Steps3 P x u1 := by rw [hu1]; exact go1 _ _ hpc (by simpa using hA 0 _ (by simp))
    have a1' : Steps3 P u1 u1' := by rw [hu1']; exact go1 _ _ p1 (by simpa using hA 1 _ (by simp))
    have a2 : Steps3 P u1' u2 := by rw [hu2]; exact go1 _ _ p1' (by simpa using hA 2 _ (by simp))
    exact a1.trans (a1'.trans a2)
  have r12 : u2.s.r 12 = BitVec.ofInt 64 l := by simp [hu2, hu1', hu1, step3, bb, step2, step, St.set]
  have m2 : u2.s.m = x.s.m := by simp [hu2, hu1', hu1, step3, bb, step2, step, St.set]
  have f2 : u2.h = x.h ∧ u2.hb = x.hb ∧ u2.sp = x.sp ∧ u2.s.stk = x.s.stk := by
    simp [hu2, hu1', hu1, step3, bb, step2, step]
  obtain ⟨y, gy, py, ym, ymo, -, -, yh, yhb, ysp, ystk⟩ := stkCntTail_ok tot P (b + 3) u2 (fun k z hk => hB k z hk) p2
  refine ⟨y, g.trans gy, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ym, m2, r12]
  · intro j hj; rw [ymo j hj, m2]
  · rw [yh, f2.1]
  · rw [yhb, f2.2.1]
  · rw [ysp, f2.2.2.1]
  · rw [ystk, f2.2.2.2]

theorem SItem.blk_size_var (sh tot : Nat) (it : SItem) (hv : it.var = true) (hk : it.ik = false) (hck : it.ck = false) : (it.blk sh tot).size = if it.isLit then 6 else 5 := by
  unfold SItem.blk; simp only [hck, hk, Bool.false_eq_true, if_false]; split <;> simp_all [litBlk, varBlk, stkCntTail]

/-- 変数・定数の文字列の項の数える段(`varBlk`・`litBlk` をまとめたもの): `tot` に項の長さ `it.vl` を足し、セルは `tot` のほか変わらない -/
theorem varItem_ok (sh tot : Nat) (it : SItem) (hv : it.var = true) (hk : it.ik = false) (hck : it.ck = false) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (it.blk sh tot)[k]? = some z → P[b + k]? = some z) (hpc : x.s.pc = b) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (it.blk sh tot).size ∧ y.s.m tot = x.s.m tot + it.vl x.s.m ∧
      (∀ j, j ≠ tot → y.s.m j = x.s.m j) ∧ y.h = x.h ∧ y.hb = x.hb ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  have hsz := SItem.blk_size_var sh tot it hv hk hck
  by_cases hl : it.isLit = true
  · have hP' : ∀ k z, (litBlk tot it.la it.ll)[k]? = some z → P[b + k]? = some z := by
      intro k z hk'; apply hP k z; simpa [SItem.blk, hl, hk, hck] using hk'
    obtain ⟨y, g, p, ym, rest⟩ := litBlk_ok tot it.la it.ll P b x hP' hpc
    simp only [hl, if_true] at hsz
    refine ⟨y, g, by rw [hsz]; exact p, ?_, rest⟩
    rw [ym]; simp [SItem.vl, hl]
  · have hl' : it.isLit = false := by simpa using hl
    have hP' : ∀ k z, (varBlk tot it.rp it.rl)[k]? = some z → P[b + k]? = some z := by
      intro k z hk'; apply hP k z; simpa [SItem.blk, hl', hv, hk, hck] using hk'
    obtain ⟨y, g, p, ym, rest⟩ := varBlk_ok tot it.rp it.rl P b x hP' hpc
    simp only [hl', Bool.false_eq_true, if_false] at hsz
    refine ⟨y, g, by rw [hsz]; exact p, ?_, rest⟩
    rw [ym]; simp [SItem.vl, hl']

def stkCntCode (sh tot : Nat) : List SItem → Array I3
  | [] => #[]
  | it :: r => it.blk sh tot ++ stkCntCode sh tot r

def sumL (y : HSt) : List SItem → W
  | [] => 0
  | it :: r => it.vl y.s.m + sumL y r

/-- 1 つの呼びのブロックを走らせた結果の形(`stkItem_ok` の結論の枠・`tot`・置き場の部分) -/
def ItemOut (tot : Nat) (Wa : Nat → Prop) (it : SItem) (x y : HSt) : Prop :=
  y.s.m tot = x.s.m tot + it.vl y.s.m ∧
  (∀ j, ¬ Wa j → j ≠ it.rp → j ≠ it.rl → j ≠ tot → y.s.m j = x.s.m j) ∧ y.h = x.h ∧ y.s.stk = x.s.stk ∧
  (it.ck = true → y.s.m it.rp = it.ch)

theorem stkCnt_ok (sh tot : Nat) (Wa : Nat → Prop) (Inv : HSt → Prop) (P : Array I3)
    (its : List SItem)
    (hcell : ∀ it ∈ its, it.rp ≠ it.rl ∧ it.rp ≠ tot ∧ it.rl ≠ tot ∧ ¬ Wa it.rp ∧ ¬ Wa it.rl ∧ ¬ Wa tot)
    (hnd : its.Pairwise (fun a b => a.rp ≠ b.rp ∧ a.rp ≠ b.rl ∧ a.rl ≠ b.rp ∧ a.rl ≠ b.rl))
    (hI : ∀ it ∈ its, ∀ (b : Nat) (x : HSt), x.s.pc = b → Inv x →
      (∀ k z, (it.blk sh tot)[k]? = some z → P[b + k]? = some z) →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + (it.blk sh tot).size ∧ ItemOut tot Wa it x y ∧ Inv y) :
    ∀ (b : Nat) (x : HSt), x.s.pc = b → Inv x →
      (∀ k z, (stkCntCode sh tot its)[k]? = some z → P[b + k]? = some z) →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + (stkCntCode sh tot its).size ∧
        y.s.m tot = x.s.m tot + sumL y its ∧
        (∀ j, ¬ Wa j → j ∉ its.map SItem.rp → j ∉ its.map SItem.rl → j ≠ tot → y.s.m j = x.s.m j) ∧
        y.h = x.h ∧ y.s.stk = x.s.stk ∧ Inv y := by
  induction its with
  | nil =>
    intro b x hpc hinv _
    exact ⟨x, Steps3.refl _, by simp [stkCntCode, hpc], by simp [sumL], fun _ _ _ _ _ => rfl, rfl, rfl, hinv⟩
  | cons it r ih =>
    intro b x hpc hinv hP
    have hit : it ∈ it :: r := List.mem_cons_self
    simp only [stkCntCode] at hP
    obtain ⟨hP1, hP2⟩ := hP_split hP
    obtain ⟨y1, g1, p1, ho, hinv1⟩ := hI it hit b x hpc hinv hP1
    have hnd' := (List.pairwise_cons.mp hnd).2
    have hd := (List.pairwise_cons.mp hnd).1
    obtain ⟨y, g2, p2, ht, hoth, hh, hstk, hinv2⟩ := ih (fun it' h => hcell it' (List.mem_cons_of_mem _ h)) hnd'
      (fun it' h => hI it' (List.mem_cons_of_mem _ h)) (b + (it.blk sh tot).size) y1 p1 hinv1 (fun k z hk => hP2 k z hk)
    obtain ⟨hrp, hrl, hnt1, hW1, hW2, hWt⟩ := hcell it hit
    have hrl_c : y.s.m it.rl = y1.s.m it.rl := by
      apply hoth it.rl hW2
      · simp only [List.mem_map]; rintro ⟨c, hc, he⟩; exact (hd c hc).2.2.1 he.symm
      · simp only [List.mem_map]; rintro ⟨c, hc, he⟩; exact (hd c hc).2.2.2 he.symm
      · exact hnt1
    have hrl_y : it.vl y.s.m = it.vl y1.s.m := SItem.vl_cong _ _ it hrl_c
    refine ⟨y, g1.trans g2, ?_, ?_, ?_, ?_, ?_, hinv2⟩
    · rw [p2]; simp [stkCntCode]; omega
    · rw [ht, ho.1, sumL, hrl_y, BitVec.add_assoc]
    · intro j hj hjp hjl hjt
      simp only [List.map_cons, List.mem_cons, not_or] at hjp hjl
      rw [hoth j hj (by simpa using hjp.2) (by simpa using hjl.2) hjt, ho.2.1 j hj hjp.1 hjl.1 hjt]
    · rw [hh, ho.2.2.1]
    · rw [hstk, ho.2.2.2.1]

/-- 項の書く段: 定数の項は `movi x11, #a; movi x12, #l` のあと同じ幅の器の写し -/
def SItem.wblk (sh scur : Nat) (it : SItem) : Array I3 :=
  if it.ck then (blockS sh scur it.cc).toArray else
  if it.ik then stkWrBlkI sh scur it.rp it.rl else if it.isLit then #[bb (I.movi 11 it.la), I3.addI 11 11 0, bb (I.movi 12 it.ll)] ++ copyBytesCode sh scur else stkWrBlk sh scur it.rp it.rl

theorem SItem.wblk_nolit (sh scur : Nat) (it : SItem) (hl : it.isLit = false) (hk : it.ik = false) (hck : it.ck = false) : it.wblk sh scur = stkWrBlk sh scur it.rp it.rl := by
  unfold SItem.wblk; simp [hl, hk, hck]

theorem SItem.wblk_ik (sh scur : Nat) (it : SItem) (hk : it.ik = true) (hck : it.ck = false) : it.wblk sh scur = stkWrBlkI sh scur it.rp it.rl := by
  unfold SItem.wblk; simp [hk, hck]

theorem SItem.wblk_size (sh scur : Nat) (it : SItem) (hck : it.ck = false) (hk : it.isLit = true → it.ik = false) : (it.wblk sh scur).size = if it.isLit then 13 else 12 := by
  by_cases hl : it.isLit = true
  · have hk' := hk hl
    unfold SItem.wblk; simp only [hck, hk', Bool.false_eq_true, if_false]; split <;> simp_all [copyBytesCode_size, stkWrBlk]
  · have hl' : it.isLit = false := by simpa using hl
    by_cases hki : it.ik = true
    · rw [SItem.wblk_ik sh scur it hki hck, stkWrBlkI_size]; simp [hl']
    · have hki' : it.ik = false := by simpa using hki
      rw [SItem.wblk_nolit sh scur it hl' hki' hck]; simp [hl', stkWrBlk, copyBytesCode_size]

def stkWrCode (sh scur : Nat) : List SItem → Array I3
  | [] => #[]
  | it :: r => it.wblk sh scur ++ stkWrCode sh scur r

/-- 各呼びの結果の長さ(文字数)の和 -/
def sumN (m : Nat → W) : List SItem → Nat
  | [] => 0
  | it :: r => (it.vl m).toNat + sumN m r

/-- 項の元の領域の長さの単位: 整数の項は綴りが 1 文字 1 バイトなので 1、他は `w` -/
def SItem.sw (w : Nat) (it : SItem) : Nat := if it.ck then 0 else if it.ik then 1 else w

theorem SItem.sw_ck (w : Nat) (it : SItem) (h : it.ck = true) : it.sw w = 0 := by simp [SItem.sw, h]

/-- 項が書き出す(幅 `w` の)バイト列。整数の項は 1 バイトを `w` バイトへ広げる(元の 1 バイト,0,…) -/
def SItem.outL (hb : Nat → BitVec 8) (w : Nat) (m : Nat → W) (it : SItem) : List (BitVec 8) :=
  (List.range ((it.vl m).toNat * w)).map (fun j =>
    if it.ck then BitVec.ofNat 8 (it.ch.toNat / 256 ^ j) else
    if it.ik then (if j % w = 0 then hb ((it.vp m).toNat + j / w) else 0) else hb ((it.vp m).toNat + j))

/-- 各呼びの結果(元の領域の文字)を左から並べたもの -/
def rdSrc (hb : Nat → BitVec 8) (w : Nat) (m : Nat → W) : List SItem → List (BitVec 8)
  | [] => []
  | it :: r => it.outL hb w m ++ rdSrc hb w m r

theorem sumN_congr (m1 m2 : Nat → W) : ∀ r : List SItem, (∀ it ∈ r, it.vl m1 = it.vl m2) → sumN m1 r = sumN m2 r := by
  intro r; induction r with
  | nil => intro _; rfl
  | cons it r ih => intro h; simp only [sumN]; rw [h it List.mem_cons_self, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem rdSrc_length (hb : Nat → BitVec 8) (w : Nat) (m : Nat → W) : ∀ r : List SItem, (rdSrc hb w m r).length = sumN m r * w := by
  intro r; induction r with
  | nil => simp [rdSrc, sumN]
  | cons it r ih => simp [rdSrc, SItem.outL, sumN, ih, Nat.add_mul]

theorem rdSrc_congr (hb1 hb2 : Nat → BitVec 8) (w : Nat) (hw0 : 0 < w) (m1 m2 : Nat → W) : ∀ r : List SItem,
    (∀ it ∈ r, it.vl m1 = it.vl m2 ∧ it.vp m1 = it.vp m2) →
    (∀ it ∈ r, ∀ j, j < (it.vl m2).toNat * it.sw w → hb1 ((it.vp m2).toNat + j) = hb2 ((it.vp m2).toNat + j)) →
    rdSrc hb1 w m1 r = rdSrc hb2 w m2 r := by
  intro r; induction r with
  | nil => intro _ _; rfl
  | cons it r ih =>
    intro hm hb
    simp only [rdSrc]
    have h0 := hm it List.mem_cons_self
    rw [ih (fun i hi => hm i (List.mem_cons_of_mem _ hi)) (fun i hi => hb i (List.mem_cons_of_mem _ hi))]
    congr 1
    unfold SItem.outL
    rw [h0.1, h0.2]
    apply List.map_congr_left
    intro j hj
    have hj' : j < (it.vl m2).toNat * w := by simpa using hj
    by_cases hc : it.ck = true
    · simp [hc]
    by_cases hk : it.ik = true
    · have : j / w < (it.vl m2).toNat := by
        rw [Nat.div_lt_iff_lt_mul hw0]; exact hj'
      have := hb it List.mem_cons_self (j / w) (by simpa [SItem.sw, hk, hc] using this)
      simp [hk, hc, this]
    · simp only [hk, hc]; exact hb it List.mem_cons_self j (by simpa [SItem.sw, hk, hc] using hj')


/-- 文字の項の数える段(置き場を取る道): 文字を出す命令列 `ld` の後に、文字を `cc` のセルへ預け、0 でなければ `tot` を 1 進める(レジスタの道の `cntBlk (BIt.chr …)` と同じ)。
`ld` が `x0` に文字 `c` を出す(`LdOk`)なら、`cc` に `c` が入り、`tot` は `c ≠ 0` のとき 1 だけ増え、ほかのセルは変わらない -/
theorem stkChrCnt_ok (tot cc : Nat) (ld : Array I3) (c : W) (hld : LdOk (BIt.chr ld cc c)) (hcc : cc ≠ tot) (P : Array I3) (b : Nat)
    (hP : ∀ k z, (cntBlk tot (BIt.chr ld cc c))[k]? = some z → P[b + k]? = some z) (x : HSt) (hpc : x.s.pc = b)
    (hT : (x.s.m tot).toNat + 1 < 2 ^ 64) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (cntBlk tot (BIt.chr ld cc c)).size ∧ y.s.m cc = c ∧
      (y.s.m tot).toNat = (x.s.m tot).toNat + (if c = 0 then 0 else 1) ∧
      (∀ j, j ≠ tot → j ≠ cc → y.s.m j = x.s.m j) ∧ y.h = x.h ∧ y.hb = x.hb ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  have hc : cnt [BIt.chr ld cc c] = if c = 0 then 0 else 1 := by simp [cnt]
  obtain ⟨y, g, p, yt, ym, yh, yhb, ysp, ylr, ystk⟩ := cnt_ok tot P [BIt.chr ld cc c] b
    (by intro k z hk; apply hP k z; simpa [cntCode] using hk)
    (by intro it hit; simp at hit; subst hit; exact hld)
    (by intro ld' cc' c' hm; simp at hm; obtain ⟨-, rfl, -⟩ := hm; exact hcc)
    (by intro ld' c0 c1 en n hm; simp at hm)
    x hpc (by rw [hc]; split <;> omega)
  refine ⟨y, g, by simpa [cntCode] using p, ?_, by rw [yt, hc], ?_, yh, ?_, ysp, ystk⟩
  · have := ym cc hcc
    rw [this]; simp [ccUpd]
  · intro j hj hj2; rw [ym j hj]; simp [ccUpd, hj2]
  · rw [yhb]; simp [hbUpd]

/-- 文字の項の書く段(`blockS`): `cc` の文字が 0 なら何も書かず、0 でなければ `scur` の位置へ幅 `w` で書いて `scur` を `w` 進める -/
theorem stkChrWr_ok (sh w scur cc : Nat) (hw : 2 ^ sh = w) (P : Array I3) (b : Nat)
    (hP : ∀ k z, ((blockS sh scur cc).toArray)[k]? = some z → P[b + k]? = some z) (x : HSt) (hpc : x.s.pc = b)
    (hdc : cc ≠ scur) (hq : (x.s.m scur).toNat + w < 2 ^ 64) :
    ∃ y, Steps3 P x y ∧ y.s.pc = b + ((blockS sh scur cc).toArray).size ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk ∧
      (∀ i, i ≠ scur → y.s.m i = x.s.m i) ∧
      ((x.s.m cc).toNat = 0 → y.hb = x.hb ∧ y.s.m scur = x.s.m scur) ∧
      ((x.s.m cc).toNat ≠ 0 → y.hb = wrb x.hb (x.s.m scur).toNat w (x.s.m cc).toNat ∧ (y.s.m scur).toNat = (x.s.m scur).toNat + w) := by
  obtain ⟨y, g, p, rest⟩ := blk_ok P b sh w scur cc hw
    (fun k hk => hP k _ (by simp [List.getElem?_eq_getElem (show k < (blockS sh scur cc).length by simp [blockS]; omega)]; rfl)) x hpc hdc hq
  exact ⟨y, g, by simpa [blockS] using p, rest⟩

theorem wrItem_ok (sh w scur : Nat) (hw : 2 ^ sh = w) (hw0 : 0 < w) (hrd : w ≤ 8) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (P : Array I3) (b : Nat) (it : SItem) (hk : it.isLit = true → it.ik = false)
    (hchr : it.ck = true → it.var = true ∧ it.lit = true ∧ it.ll = (if it.ch = 0 then 0 else 1))
    (hP : ∀ k z, (it.wblk sh scur)[k]? = some z → P[b + k]? = some z) (x : HSt) (hpc : x.s.pc = b)
    (hcc : it.ck = true → it.cc ≠ scur ∧ x.s.m it.cc = it.ch) (hq : it.ck = true → (x.s.m scur).toNat + w < 2 ^ 64)
    (hs : (it.vp x.s.m).toNat + (it.vl x.s.m).toNat * it.sw w < 2 ^ 64) (hd : (x.s.m scur).toNat + (it.vl x.s.m).toNat * w < 2 ^ 64)
    (hdis : it.ck = false → (x.s.m scur).toNat + (it.vl x.s.m).toNat * w ≤ (it.vp x.s.m).toNat ∨
      (it.vp x.s.m).toNat + (it.vl x.s.m).toNat * it.sw w ≤ (x.s.m scur).toNat) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (it.wblk sh scur).size ∧ (y.s.m scur).toNat = (x.s.m scur).toNat + (it.vl x.s.m).toNat * w ∧
      (∀ j, j ≠ scur → y.s.m j = x.s.m j) ∧
      (∀ j, j < (it.vl x.s.m).toNat * w → (it.outL x.hb w x.s.m)[j]? = some (y.hb ((x.s.m scur).toNat + j))) ∧
      (∀ k, (∀ j, j < (it.vl x.s.m).toNat * w → k ≠ (x.s.m scur).toNat + j) → y.hb k = x.hb k) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  by_cases hc : it.ck = true
  · obtain ⟨hv', hl', hll⟩ := hchr hc
    obtain ⟨hdc, hxc⟩ := hcc hc
    have hq' := hq hc
    have hP' : ∀ k z, ((blockS sh scur it.cc).toArray)[k]? = some z → P[b + k]? = some z := by
      intro k z hk'; apply hP k z; simpa [SItem.wblk, hc] using hk'
    have hsz : (it.wblk sh scur).size = 6 := by simp [SItem.wblk, hc, blockS]
    have hsz2 : (blockS sh scur it.cc).toArray.size = 6 := by simp [blockS]
    have hvl : it.vl x.s.m = BitVec.ofInt 64 it.ll := by simp [SItem.vl, SItem.isLit, hv', hl']
    obtain ⟨y, g, p, yh, ysp, ylr, ystk, ym, hz, hnz⟩ := stkChrWr_ok sh w scur it.cc hw P b hP' x hpc hdc hq'
    by_cases h0 : it.ch = 0
    · have hvl0 : (it.vl x.s.m).toNat = 0 := by rw [hvl, hll, if_pos h0]; rfl
      have hx0 : (x.s.m it.cc).toNat = 0 := by rw [hxc, h0]; rfl
      obtain ⟨yhb, yscur⟩ := hz hx0
      refine ⟨y, g, by rw [p, hsz, hsz2], ?_, ym, ?_, ?_, yh, ysp, ystk⟩
      · rw [yscur, hvl0]; simp
      · intro j hj; rw [hvl0] at hj; omega
      · intro k _; rw [yhb]
    · have hvl1 : (it.vl x.s.m).toNat = 1 := by rw [hvl, hll, if_neg h0]; rfl
      have hx1 : (x.s.m it.cc).toNat ≠ 0 := by
        rw [hxc]; intro h; apply h0; exact BitVec.eq_of_toNat_eq (by simpa using h)
      obtain ⟨yhb, yscur⟩ := hnz hx1
      rw [hxc] at yhb
      refine ⟨y, g, by rw [p, hsz, hsz2], ?_, ym, ?_, ?_, yh, ysp, ystk⟩
      · rw [yscur, hvl1]; simp
      · intro j hj
        rw [hvl1] at hj
        have hj' : j < w := by omega
        have ho : (it.outL x.hb w x.s.m)[j]? = some (BitVec.ofNat 8 (it.ch.toNat / 256 ^ j)) := by
          simp only [SItem.outL, hc, if_true, hvl1, Nat.one_mul]
          simp [hj']
        rw [ho, yhb]; unfold wrb; rw [if_pos ⟨by omega, by omega⟩]; simp
      · intro k hk; rw [yhb]; unfold wrb; rw [if_neg]
        intro hh; rw [hvl1] at hk
        exact hk (k - (x.s.m scur).toNat) (by omega) (by omega)
  have hck : it.ck = false := by simpa using hc
  have hdis := hdis hck
  by_cases hl : it.isLit = true
  · have hki := hk hl
    have hP' : ∀ k z, (#[bb (I.movi 11 it.la), I3.addI 11 11 0, bb (I.movi 12 it.ll)] ++ copyBytesCode sh scur)[k]? = some z → P[b + k]? = some z := by
      intro k z hk'; apply hP k z; simpa [SItem.wblk, hl, hki, hck] using hk'
    have e1 : it.vp x.s.m = BitVec.ofInt 64 it.la := by simp [SItem.vp, hl]
    have e2 : it.vl x.s.m = BitVec.ofInt 64 it.ll := by simp [SItem.vl, hl]
    have hsw : it.sw w = w := by simp [SItem.sw, hki, hck]
    rw [hsw] at hs hdis
    rw [e1, e2] at hs
    rw [e2] at hd
    rw [e1, e2] at hdis
    obtain ⟨y, g, p, m1, m2, m3, m4, rest⟩ := stkWrLit_ok P b sh w scur it.la it.ll hw hw0 hrd hP' x hpc hs hd hdis
    have hsz := SItem.wblk_size sh scur it hck hk
    simp only [hl, hki, Bool.false_eq_true, if_true, if_false] at hsz
    refine ⟨y, g, by rw [hsz]; exact p, by rw [e2]; exact m1, m2, ?_, by rw [e2]; exact m4, rest⟩
    intro j hj
    rw [e2] at hj
    have := m3 j hj
    simp only [SItem.outL, hck, hki, Bool.false_eq_true, if_false, e1, e2, List.getElem?_map, List.getElem?_range hj, Option.map_some]
    rw [this]
  · have hl' : it.isLit = false := by simpa using hl
    by_cases hki : it.ik = true
    · have hP' : ∀ k z, (stkWrBlkI sh scur it.rp it.rl)[k]? = some z → P[b + k]? = some z := by
        intro k z hk'; apply hP k z
        rw [SItem.wblk_ik sh scur it hki hck]; exact hk'
      have e1 : it.vp x.s.m = x.s.m it.rp := by simp [SItem.vp, hl']
      have e2 : it.vl x.s.m = x.s.m it.rl := by simp [SItem.vl, hl']
      have hsz := SItem.wblk_size sh scur it hck hk
      simp only [hl', hki, Bool.false_eq_true, if_true, if_false] at hsz
      have hsw : it.sw w = 1 := by simp [SItem.sw, hki, hck]
      rw [hsw] at hs hdis
      rw [e1, e2] at hs
      rw [e2] at hd
      rw [e1, e2] at hdis
      rcases hsh with h0 | h2 | h3
      · have hw1 : w = 1 := by rw [← hw, h0]
        subst hw1
        subst h0
        have hP'' : ∀ k z, (stkWrBlk 0 scur it.rp it.rl)[k]? = some z → P[b + k]? = some z := by
          intro k z hk'; exact hP' k z (by rw [stkWrBlkI_zero]; exact hk')
        obtain ⟨y, g, p, m1, m2, m3, m4, rest⟩ := stkWrBlk_ok P b 0 1 scur it.rp it.rl rfl hw0 hrd hP'' x hpc
          (by simpa using hs) (by simpa using hd) (by simpa using hdis)
        refine ⟨y, g, by rw [hsz]; exact p, by rw [e2]; simpa using m1, by simpa using m2, ?_, by rw [e2]; exact m4, rest⟩
        intro j hj
        rw [e2] at hj
        have := m3 j (by simpa using hj)
        simp only [SItem.outL, hck, hki, if_true, Nat.mod_one, e1, e2, Nat.div_one, List.getElem?_map, List.getElem?_range hj, Option.map_some]
        simp [this]
      · have hw4 : w = 4 := by rw [← hw, h2]
        subst hw4
        subst h2
        obtain ⟨y, g, p, m1, m2, m3, m4, rest⟩ := stkWrBlkN_ok P b scur it.rp it.rl hP' x hpc (by simpa using hs) (by simpa using hd) (by simpa using hdis)
        refine ⟨y, g, by rw [hsz]; exact p, by rw [e2]; exact m1, m2, ?_, by rw [e2]; exact m4, rest⟩
        intro j hj
        rw [e2] at hj
        have := m3 j hj
        simp only [SItem.outL, hck, Bool.false_eq_true, if_false, hki, if_true, e1, e2, List.getElem?_map, List.getElem?_range hj, Option.map_some]
        rw [this]
      · have hw8 : w = 8 := by rw [← hw, h3]
        subst hw8
        subst h3
        obtain ⟨y, g, p, m1, m2, m3, m4, rest⟩ := stkWrBlkW_ok P b scur it.rp it.rl hP' x hpc (by simpa using hs) (by simpa using hd) (by simpa using hdis)
        refine ⟨y, g, by rw [hsz]; exact p, by rw [e2]; exact m1, m2, ?_, by rw [e2]; exact m4, rest⟩
        intro j hj
        rw [e2] at hj
        have := m3 j hj
        simp only [SItem.outL, hck, Bool.false_eq_true, if_false, hki, if_true, e1, e2, List.getElem?_map, List.getElem?_range hj, Option.map_some]
        rw [this]
    · have hki' : it.ik = false := by simpa using hki
      have hP' : ∀ k z, (stkWrBlk sh scur it.rp it.rl)[k]? = some z → P[b + k]? = some z := by
        intro k z hk'; apply hP k z
        rw [SItem.wblk_nolit sh scur it hl' hki' hck]; exact hk'
      have e1 : it.vp x.s.m = x.s.m it.rp := by simp [SItem.vp, hl']
      have e2 : it.vl x.s.m = x.s.m it.rl := by simp [SItem.vl, hl']
      have hsw : it.sw w = w := by simp [SItem.sw, hki', hck]
      rw [hsw] at hs hdis
      rw [e1, e2] at hs
      rw [e2] at hd
      rw [e1, e2] at hdis
      obtain ⟨y, g, p, m1, m2, m3, m4, rest⟩ := stkWrBlk_ok P b sh w scur it.rp it.rl hw hw0 hrd hP' x hpc hs hd hdis
      have hsz := SItem.wblk_size sh scur it hck hk
      simp only [hl', hki', Bool.false_eq_true, if_false] at hsz
      refine ⟨y, g, by rw [hsz]; exact p, by rw [e2]; exact m1, m2, ?_, by rw [e2]; exact m4, rest⟩
      intro j hj
      rw [e2] at hj
      have := m3 j hj
      simp only [SItem.outL, hck, hki', Bool.false_eq_true, if_false, e1, e2, List.getElem?_map, List.getElem?_range hj, Option.map_some]
      rw [this]

theorem stkWr_ok (sh w scur : Nat) (hw : 2 ^ sh = w) (hw0 : 0 < w) (hrd : w ≤ 8) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (P : Array I3) (its : List SItem)
    (hcell : ∀ it ∈ its, it.rp ≠ scur ∧ it.rl ≠ scur) (hik : ∀ it ∈ its, it.isLit = true → it.ik = false)
    (hchr : ∀ it ∈ its, it.ck = true → it.var = true ∧ it.lit = true ∧ it.ll = (if it.ch = 0 then 0 else 1))
    (hccn : ∀ it ∈ its, it.ck = true → it.cc ≠ scur) :
    ∀ (b : Nat) (v : HSt), v.s.pc = b → (∀ k z, (stkWrCode sh scur its)[k]? = some z → P[b + k]? = some z) →
      (∀ it ∈ its, it.ck = true → v.s.m it.cc = it.ch) →
      (∀ it ∈ its, it.ck = true → (v.s.m scur).toNat + sumN v.s.m its * w + w < 2 ^ 64) →
      (∀ it ∈ its, (it.vp v.s.m).toNat + (it.vl v.s.m).toNat * it.sw w < 2 ^ 64) →
      (v.s.m scur).toNat + sumN v.s.m its * w < 2 ^ 64 →
      (∀ it ∈ its, it.ck = false → (v.s.m scur).toNat + sumN v.s.m its * w ≤ (it.vp v.s.m).toNat ∨
        (it.vp v.s.m).toNat + (it.vl v.s.m).toNat * it.sw w ≤ (v.s.m scur).toNat) →
      ∃ z, Steps3 P v z ∧ z.s.pc = b + (stkWrCode sh scur its).size ∧
        (z.s.m scur).toNat = (v.s.m scur).toNat + sumN v.s.m its * w ∧ (∀ j, j ≠ scur → z.s.m j = v.s.m j) ∧
        (∀ j, j < sumN v.s.m its * w → (rdSrc v.hb w v.s.m its)[j]? = some (z.hb ((v.s.m scur).toNat + j))) ∧
        (∀ k, (∀ j, j < sumN v.s.m its * w → k ≠ (v.s.m scur).toNat + j) → z.hb k = v.hb k) ∧
        z.h = v.h ∧ z.sp = v.sp ∧ z.s.stk = v.s.stk := by
  induction its with
  | nil =>
    intro b v hpc _ _ _ _ _ _
    exact ⟨v, Steps3.refl _, by simp [stkWrCode, hpc], by simp [sumN], fun _ _ => rfl, fun j hj => by simp [sumN] at hj,
      fun _ _ => rfl, rfl, rfl, rfl⟩
  | cons it r ih =>
    intro b v hpc hP hCc hQ hB hD hdis
    have hit : it ∈ it :: r := List.mem_cons_self
    simp only [stkWrCode] at hP
    obtain ⟨hP1, hP2⟩ := hP_split hP
    have hsum : sumN v.s.m (it :: r) = (it.vl v.s.m).toNat + sumN v.s.m r := rfl
    have hcw : (it.vl v.s.m).toNat * w ≤ sumN v.s.m (it :: r) * w := by rw [hsum]; exact Nat.mul_le_mul_right _ (by omega)
    have hdis1 : it.ck = false → (v.s.m scur).toNat + (it.vl v.s.m).toNat * w ≤ (it.vp v.s.m).toNat ∨
        (it.vp v.s.m).toNat + (it.vl v.s.m).toNat * it.sw w ≤ (v.s.m scur).toNat := by
      intro hc
      rcases hdis it hit hc with h | h
      · left; omega
      · right; exact h
    obtain ⟨z1, g1, p1, s1, o1, c1, k1, h1, sp1, stk1⟩ := wrItem_ok sh w scur hw hw0 hrd hsh P b it (hik it hit) (hchr it hit) hP1 v hpc
      (fun hc => ⟨hccn it hit hc, hCc it hit hc⟩) (fun hc => by have := hQ it hit hc; omega)
      (hB it hit) (by omega) hdis1
    have hcr : ∀ it' ∈ r, it'.rp ≠ scur ∧ it'.rl ≠ scur := fun i hi => hcell i (List.mem_cons_of_mem _ hi)
    have hmr : ∀ it' ∈ r, it'.vl z1.s.m = it'.vl v.s.m ∧ it'.vp z1.s.m = it'.vp v.s.m := fun i hi =>
      ⟨SItem.vl_cong _ _ i (o1 _ (hcr i hi).2), SItem.vp_cong _ _ i (o1 _ (hcr i hi).1)⟩
    have hsr : sumN z1.s.m r = sumN v.s.m r := sumN_congr _ _ r (fun i hi => (hmr i hi).1)
    have hsumr : sumN v.s.m (it :: r) * w = (it.vl v.s.m).toNat * w + sumN v.s.m r * w := by rw [hsum, Nat.add_mul]
    obtain ⟨z, g2, p2, s2, o2, c2, k2, h2, sp2, stk2⟩ := ih hcr (fun i hi => hik i (List.mem_cons_of_mem _ hi)) (fun i hi => hchr i (List.mem_cons_of_mem _ hi)) (fun i hi => hccn i (List.mem_cons_of_mem _ hi)) (b + (it.wblk sh scur).size) z1 (by rw [p1]) (fun k q hk => by
        exact hP2 k q hk)
      (fun i hi hc => by rw [o1 _ (hccn i (List.mem_cons_of_mem _ hi) hc)]; exact hCc i (List.mem_cons_of_mem _ hi) hc)
      (fun i hi hc => by have := hQ i (List.mem_cons_of_mem _ hi) hc; rw [s1, hsr]; rw [hsumr] at this; omega)
      (fun i hi => by rw [(hmr i hi).1, (hmr i hi).2]; exact hB i (List.mem_cons_of_mem _ hi))
      (by rw [s1, hsr]; omega)
      (fun i hi hc => by
        rw [(hmr i hi).1, (hmr i hi).2, s1, hsr]
        rcases hdis i (List.mem_cons_of_mem _ hi) hc with h | h
        · left; omega
        · right; omega)
    rw [s1, hsr] at s2 c2 k2
    have hsrcz : ∀ it' ∈ r, ∀ j, j < (it'.vl v.s.m).toNat * it'.sw w → z1.hb ((it'.vp v.s.m).toNat + j) = v.hb ((it'.vp v.s.m).toNat + j) := by
      intro i hi j hj
      apply k1
      intro j' hj' he
      by_cases hci : i.ck = true
      · rw [SItem.sw_ck _ _ hci] at hj; simp at hj
      · rcases hdis i (List.mem_cons_of_mem _ hi) (by simpa using hci) with h | h
        · omega
        · omega
    have hcong : rdSrc z1.hb w z1.s.m r = rdSrc v.hb w v.s.m r :=
      rdSrc_congr _ _ w hw0 _ _ r (fun i hi => hmr i hi) (fun i hi j hj => hsrcz i hi j hj)
    rw [hcong] at c2
    refine ⟨z, g1.trans g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [p2]; simp [stkWrCode]; omega
    · rw [s2, hsumr]; omega
    · intro j hj; rw [o2 j hj, o1 j hj]
    · intro j hj
      rw [hsumr] at hj
      simp only [rdSrc]
      by_cases hj1 : j < (it.vl v.s.m).toNat * w
      · rw [List.getElem?_append_left (by simpa [SItem.outL] using hj1)]
        have e1 : z.hb ((v.s.m scur).toNat + j) = z1.hb ((v.s.m scur).toNat + j) :=
          k2 _ (fun j' hj' => by omega)
        rw [e1]; exact c1 j hj1
      · have hlen : (it.outL v.hb w v.s.m).length = (it.vl v.s.m).toNat * w := by simp [SItem.outL]
        rw [List.getElem?_append_right (by rw [hlen]; omega)]
        have := c2 (j - (it.vl v.s.m).toNat * w) (by omega)
        rw [hlen]
        rw [this]
        congr 2
        omega
    · intro k hk
      rw [k2 k (fun j' hj' => by have := hk ((it.vl v.s.m).toNat * w + j') (by omega); omega),
        k1 k (fun j hj => hk j (by omega))]
    · rw [h2, h1]
    · exact ⟨by rw [sp2, sp1], by rw [stk2, stk1]⟩



theorem sumL_ofNat (y : HSt) : ∀ its : List SItem, sumL y its = BitVec.ofNat 64 (sumN y.s.m its) := by
  intro its; induction its with
  | nil => simp [sumL, sumN]
  | cons it r ih => simp [sumL, sumN, ih, BitVec.ofNat_add]

/-- 数える段の結果(`stkCnt_ok` の結論)-/
def CNs (tot : Nat) (Wa : Nat → Prop) (Inv : HSt → Prop) (its : List SItem) (u y : HSt) : Prop :=
  y.s.m tot = u.s.m tot + sumL y its ∧
  (∀ j, ¬ Wa j → j ∉ its.map SItem.rp → j ∉ its.map SItem.rl → j ≠ tot → y.s.m j = u.s.m j) ∧
  y.h = u.h ∧ y.s.stk = u.s.stk ∧ Inv y

/-- 数える段の結果(変数・定数の項と呼びの混在: 枠の保存は呼びの項の `rp`・`rl` を除く)-/
def CNv (tot : Nat) (Wa : Nat → Prop) (Inv : HSt → Prop) (its : List SItem) (u y : HSt) : Prop :=
  y.s.m tot = u.s.m tot + sumL y its ∧
  (∀ j, ¬ Wa j → (∀ it ∈ its, it.cw → j ≠ it.rp ∧ j ≠ it.rl) → j ≠ tot → y.s.m j = u.s.m j) ∧
  y.h = u.h ∧ y.s.stk = u.s.stk ∧ Inv y

/-- 書く段の結果(`stkWr_ok` の結論)-/
def WRs (w scur : Nat) (its : List SItem) (v z : HSt) : Prop :=
  (z.s.m scur).toNat = (v.s.m scur).toNat + sumN v.s.m its * w ∧ (∀ j, j ≠ scur → z.s.m j = v.s.m j) ∧
  (∀ j, j < sumN v.s.m its * w → (rdSrc v.hb w v.s.m its)[j]? = some (z.hb ((v.s.m scur).toNat + j))) ∧
  (∀ k, (∀ j, j < sumN v.s.m its * w → k ≠ (v.s.m scur).toNat + j) → z.hb k = v.hb k) ∧
  z.h = v.h ∧ z.sp = v.sp ∧ z.s.stk = v.s.stk

theorem stkBuild_ok (sh w tot scur sdest slim : Nat) (hw : 2 ^ sh = w) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3)
    (htS : tot ≠ slim) (htD : tot ≠ sdest) (hcS : scur ≠ slim) (hcD : scur ≠ sdest)
    (Wa : Nat → Prop) (Inv : HSt → Prop) (P : Array I3) (its : List SItem) (b : Nat) (x : HSt)
    (hcell : ∀ it ∈ its, it.rp ≠ it.rl ∧ it.rp ≠ tot ∧ it.rl ≠ tot ∧ ¬ Wa it.rp ∧ ¬ Wa it.rl ∧ ¬ Wa tot)
    (hcell2 : ∀ it ∈ its, it.rp ≠ scur ∧ it.rl ≠ scur ∧ it.rp ≠ slim ∧ it.rl ≠ slim ∧ it.rp ≠ sdest ∧ it.rl ≠ sdest)
    (hWa : ¬ Wa slim ∧ ¬ Wa sdest) (hik : ∀ it ∈ its, it.isLit = true → it.ik = false) (hck : ∀ it ∈ its, it.ck = false)
    (hnd : its.Pairwise (fun a b => a.rp ≠ b.rp ∧ a.rp ≠ b.rl ∧ a.rl ≠ b.rp ∧ a.rl ≠ b.rl))
    (hI : ∀ it ∈ its, ∀ (b : Nat) (x : HSt), x.s.pc = b → Inv x →
      (∀ k z, (it.blk sh tot)[k]? = some z → P[b + k]? = some z) →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + (it.blk sh tot).size ∧ ItemOut tot Wa it x y ∧ Inv y)
    (hInv0 : ∀ u : HSt, u.s.m = (fun i => if i = tot then 0 else x.s.m i) → Inv u)
    (hov : ∀ u y, CNs tot Wa Inv its u y → sumN y.s.m its * w < 2 ^ 64)
    (hwr : ∀ u y, CNs tot Wa Inv its u y →
      (∀ it ∈ its, (it.vp y.s.m).toNat + (it.vl y.s.m).toNat * it.sw w < 2 ^ 64) ∧
      (y.s.m sdest).toNat + sumN y.s.m its * w < 2 ^ 64 ∧
      (∀ it ∈ its, it.ck = false → (y.s.m sdest).toNat + sumN y.s.m its * w ≤ (it.vp y.s.m).toNat ∨
        (it.vp y.s.m).toNat + (it.vl y.s.m).toNat * it.sw w ≤ (y.s.m sdest).toNat))
    (hP : ∀ k z, (stkBuildCode sh tot scur sdest slim (stkCntCode sh tot its) (stkWrCode sh scur its))[k]? = some z → P[b + k]? = some z)
    (hpc : x.s.pc = b) :
    ∃ y fin : HSt, Steps3 P x fin ∧ fin.s.pc = b + (stkBuildCode sh tot scur sdest slim (stkCntCode sh tot its) (stkWrCode sh scur its)).size ∧
      Inv y ∧
      (sumN y.s.m its ≤ (y.s.m slim).toNat → fin.s.r 0 = x.s.m sdest ∧ (fin.s.r 1).toNat = sumN y.s.m its ∧
        (∀ j, j < sumN y.s.m its * w → (rdSrc y.hb w y.s.m its)[j]? = some (fin.hb ((x.s.m sdest).toNat + j)))) ∧
      ((y.s.m slim).toNat < sumN y.s.m its → fin.s.r 0 = 0 ∧ fin.s.r 1 = 0) := by
  have hw0 : 0 < w := by rw [← hw]; exact Nat.two_pow_pos sh
  have hP' := hP
  unfold stkBuildCode at hP'
  obtain ⟨hA, h1⟩ := hP_split hP'
  obtain ⟨hCc, h2⟩ := hP_split h1
  obtain ⟨hF, h3⟩ := hP_split h2
  obtain ⟨hPre, h4⟩ := hP_split h3
  obtain ⟨hWw, h5⟩ := hP_split h4
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hCc hWw h1 h2 h3 h4
  have hov' : ∀ u y, CNs tot Wa Inv its u y → sumN y.s.m its < 2 ^ 64 := fun u y h => by
    have := hov u y h; have : sumN y.s.m its ≤ sumN y.s.m its * w := Nat.le_mul_of_pos_right _ hw0
    omega
  have hrd : w ≤ 8 := by rcases hsh with h | h | h <;> subst h <;> omega
  have hCn : ∀ u : HSt, u.s.pc = b + 2 → u.s.m = (fun i => if i = tot then 0 else x.s.m i) →
      u.h = x.h → u.hb = x.hb → u.sp = x.sp → u.s.stk = x.s.stk →
      ∃ y, Steps3 P u y ∧ y.s.pc = b + 2 + (stkCntCode sh tot its).size ∧ CNs tot Wa Inv its u y := by
    intro u pu um uh uhb usp ustk
    obtain ⟨y, g, p, ht, ho, hh, hs, hi⟩ := stkCnt_ok sh tot Wa Inv P its hcell hnd hI (b + 2) u pu (hInv0 u um)
      (fun k z hk => by have := hCc k z hk; simpa [Nat.add_assoc] using this)
    exact ⟨y, g, p, ht, ho, hh, hs, hi⟩
  have hCNs : ∀ u y, CNs tot Wa Inv its u y → y.s.m slim = u.s.m slim ∧ y.s.m sdest = u.s.m sdest := by
    intro u y hc
    refine ⟨hc.2.1 slim hWa.1 ?_ ?_ (Ne.symm htS), hc.2.1 sdest hWa.2 ?_ ?_ (Ne.symm htD)⟩
    · simp only [List.mem_map]; rintro ⟨c, hc', he⟩; exact (hcell2 c hc').2.2.1 he
    · simp only [List.mem_map]; rintro ⟨c, hc', he⟩; exact (hcell2 c hc').2.2.2.1 he
    · simp only [List.mem_map]; rintro ⟨c, hc', he⟩; exact (hcell2 c hc').2.2.2.2.1 he
    · simp only [List.mem_map]; rintro ⟨c, hc', he⟩; exact (hcell2 c hc').2.2.2.2.2 he
  have hWw' : ∀ u y v : HSt, CNs tot Wa Inv its u y → (y.s.m tot).toNat ≤ (y.s.m slim).toNat →
      v.s.pc = b + 2 + (stkCntCode sh tot its).size + 6 → v.s.m scur = y.s.m sdest →
      (∀ j, j ≠ scur → v.s.m j = y.s.m j) → v.h = y.h → v.hb = y.hb → v.sp = y.sp → v.s.lr = y.s.lr → v.s.stk = y.s.stk →
      ∃ z, Steps3 P v z ∧ z.s.pc = b + 2 + (stkCntCode sh tot its).size + 6 + (stkWrCode sh scur its).size ∧
        (CNs tot Wa Inv its u y ∧ WRs w scur its v z ∧ v.s.m scur = y.s.m sdest ∧ (∀ j, j ≠ scur → v.s.m j = y.s.m j) ∧ v.hb = y.hb) := by
    intro u y v hc hfit pv hvs hvo hvh hvhb hvsp hvlr hvstk
    obtain ⟨hB0, hD0, hdis0⟩ := hwr u y hc
    have hsv : sumN v.s.m its = sumN y.s.m its := sumN_congr _ _ its (fun it hi => SItem.vl_cong _ _ it (hvo _ (hcell2 it hi).2.1))
    obtain ⟨z, g, p, s2, o2, c2, k2, h2, sp2, stk2⟩ := stkWr_ok sh w scur hw hw0 hrd hsh P its
      (fun it hi => ⟨(hcell2 it hi).1, (hcell2 it hi).2.1⟩) hik (fun it hi h => absurd h (by simp [hck it hi])) (fun it hi h => absurd h (by simp [hck it hi])) (b + 2 + (stkCntCode sh tot its).size + 6) v pv
      (fun k z hk => by have := hWw k z hk; simpa [Nat.add_assoc] using this)
      (fun it hi h => absurd h (by simp [hck it hi])) (fun it hi h => absurd h (by simp [hck it hi]))
      (fun it hi => by rw [SItem.vp_cong v.s.m y.s.m it (hvo _ (hcell2 it hi).1), SItem.vl_cong v.s.m y.s.m it (hvo _ (hcell2 it hi).2.1)]; exact hB0 it hi)
      (by rw [hvs, hsv]; exact hD0)
      (fun it hi hc => by
        rw [SItem.vp_cong v.s.m y.s.m it (hvo _ (hcell2 it hi).1), SItem.vl_cong v.s.m y.s.m it (hvo _ (hcell2 it hi).2.1), hvs, hsv]; exact hdis0 it hi hc)
    exact ⟨z, g, p, hc, ⟨s2, o2, c2, k2, h2, sp2, stk2⟩, hvs, hvo, hvhb⟩
  have hWR' : ∀ u y v z, (CNs tot Wa Inv its u y ∧ WRs w scur its v z ∧ v.s.m scur = y.s.m sdest ∧ (∀ j, j ≠ scur → v.s.m j = y.s.m j) ∧ v.hb = y.hb) →
      z.s.m sdest = v.s.m sdest ∧ z.s.m scur = v.s.m sdest + BitVec.ofNat 64 (sumN y.s.m its * w) := by
    intro u y v z ⟨hc, hwr', hvs, hvo, hvhb⟩
    obtain ⟨hB0, hD0, hdis0⟩ := hwr u y hc
    have hsv : sumN v.s.m its = sumN y.s.m its := sumN_congr _ _ its (fun it hi => SItem.vl_cong _ _ it (hvo _ (hcell2 it hi).2.1))
    refine ⟨hwr'.2.1 sdest (Ne.symm hcD), ?_⟩
    apply BitVec.eq_of_toNat_eq
    have e1 : (BitVec.ofNat 64 (sumN y.s.m its * w)).toNat = sumN y.s.m its * w := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hov u y hc)
    rw [BitVec.toNat_add, e1, hwr'.1, hsv, hvs]
    rw [hvo sdest (Ne.symm hcD)]
    exact (Nat.mod_eq_of_lt hD0).symm
  obtain ⟨u, g, pu, um, uh, uhb, usp, ustk, y, hcn, fin, gf, pf, hfit, hno⟩ := stkSkel_ok sh w tot scur sdest slim hw hsh htS htD hcS hcD
    (stkCntCode sh tot its) (stkWrCode sh scur its) P b x (fun _ y => sumN y.s.m its) (CNs tot Wa Inv its) (fun u y h => hov u y h)
    (fun u y v z => CNs tot Wa Inv its u y ∧ WRs w scur its v z ∧ v.s.m scur = y.s.m sdest ∧ (∀ j, j ≠ scur → v.s.m j = y.s.m j) ∧ v.hb = y.hb)
    hP hpc hCn hCNs hWw' hWR'
  have ytot : (y.s.m tot).toNat = sumN y.s.m its := by
    rw [hcn.1, um, sumL_ofNat]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hov' u y hcn)]
  have ysd : y.s.m sdest = x.s.m sdest := by rw [(hCNs u y hcn).2, um]; simp [Ne.symm htD]
  refine ⟨y, fin, g.trans gf, pf, hcn.2.2.2.2, ?_, ?_⟩
  · intro hle
    obtain ⟨v, z, ⟨hc2, wr, hvs, hvo, hvhb⟩, r0, r1, fhb, -⟩ := hfit (by rw [ytot]; exact hle)
    refine ⟨by rw [r0, ysd], r1, ?_⟩
    intro j hj
    have hcong : rdSrc y.hb w y.s.m its = rdSrc v.hb w v.s.m its :=
      rdSrc_congr _ _ w hw0 _ _ its (fun it hi => ⟨SItem.vl_cong _ _ it (hvo _ (hcell2 it hi).2.1).symm, SItem.vp_cong _ _ it (hvo _ (hcell2 it hi).1).symm⟩)
        (fun it hi j _ => by rw [hvhb])
    have hsv : sumN v.s.m its = sumN y.s.m its := sumN_congr _ _ its (fun it hi => SItem.vl_cong _ _ it (hvo _ (hcell2 it hi).2.1))
    have := wr.2.2.1 j (by rw [hsv]; exact hj)
    rw [hcong, fhb, ← ysd, ← hvs]
    exact this
  · intro hlt
    obtain ⟨h0, h1, -⟩ := hno (by rw [ytot]; exact hlt)
    exact ⟨h0, h1⟩

/-- 数えたあとの範囲: 呼びの項は出力の範囲 `[rp, rp + rl × w)` が `[y.sp, u.sp)` の中、変数の文字列の項は `rp`・`rl` のセルが元のまま、
整数の項は `rp`・`rl` のセルが定数(`en - 長さ`・`長さ`) -/
def RgOK (w : Nat) (its : List SItem) (u y : HSt) : Prop :=
  ∀ it ∈ its, (it.var = false → y.sp.toNat ≤ (y.s.m it.rp).toNat ∧ (y.s.m it.rp).toNat + (y.s.m it.rl).toNat * w ≤ u.sp.toNat) ∧
    (it.var = true → it.ik = false → it.ck = false → y.s.m it.rp = u.s.m it.rp ∧ y.s.m it.rl = u.s.m it.rl) ∧
    (it.ik = true → y.s.m it.rp = BitVec.ofNat 64 (it.en - it.dl) ∧ y.s.m it.rl = BitVec.ofNat 64 it.dl) ∧
    (it.ck = true → y.s.m it.rp = it.ch)

/-- 1 つの呼びのブロックを走らせた結果に、呼びの結果の中身(`ob`)と置き場の場所の情報を足したもの:
結果のポインタは新しい `sp`(置き場は積んだ所のいちばん下)、置き場は元の `sp` の下に収まり、元の `sp` 以上の `hb` は変わらない -/
def ItemOutH (w tot : Nat) (Wa : Nat → Prop) (it : SItem) (ob : List (BitVec 8)) (x y : HSt) : Prop :=
  ItemOut tot Wa it x y ∧ y.s.m it.rp = y.sp ∧ ob.length = (y.s.m it.rl).toNat * w ∧
  (∀ j, j < ob.length → ob[j]? = some (y.hb (y.sp.toNat + j))) ∧
  y.sp.toNat + ob.length ≤ x.sp.toNat ∧ (∀ k, x.sp.toNat ≤ k → y.hb k = x.hb k)

/-- 項 1 つのブロックを走らせた結果(呼びの項・変数の文字列の項・整数の項): 結果の文字 `ob` が `rp` から `y.hb` に並び、あとの項が壊さない
(守る `hb` の集合 `Pf` の中、呼びの項の置き場 `[y.sp, x.sp)` の中、整数の項の綴りの範囲の中のどれか)。
呼びの項は結果が新しい `sp` の置き場、変数の文字列の項は `sp` も `rp`・`rl` も変わらない。
整数の項は `sp` も変わらず、`rp`・`rl` のセルに定数(`en - 長さ`・`長さ`)を書き、`hb` は綴りの範囲だけ書く -/
def ItemOutM (w tot : Nat) (Wa Pf : Nat → Prop) (it : SItem) (ob : List (BitVec 8)) (x y : HSt) : Prop :=
  ItemOut tot Wa it x y ∧ ob.length = (it.vl y.s.m).toNat * w ∧
  ob = it.outL y.hb w y.s.m ∧ y.sp.toNat ≤ x.sp.toNat ∧
  (∀ j, j < (it.vl y.s.m).toNat * it.sw w → Pf ((it.vp y.s.m).toNat + j) ∨
    (y.sp.toNat ≤ (it.vp y.s.m).toNat + j ∧ (it.vp y.s.m).toNat + j < x.sp.toNat) ∨ it.dr ((it.vp y.s.m).toNat + j)) ∧
  (∀ k, x.sp.toNat ≤ k → ¬ it.dr k → y.hb k = x.hb k) ∧ (∀ k, Pf k → ¬ it.dr k → y.hb k = x.hb k) ∧
  (it.var = false → y.s.m it.rp = y.sp ∧ y.sp.toNat + ob.length ≤ x.sp.toNat) ∧
  (it.var = true → it.ik = false → it.ck = false → (∀ j, j ≠ tot → y.s.m j = x.s.m j) ∧ y.sp = x.sp) ∧
  (it.ik = true → (∀ j, j ≠ tot → j ≠ it.rp → j ≠ it.rl → y.s.m j = x.s.m j) ∧
    y.s.m it.rp = BitVec.ofNat 64 (it.en - it.dl) ∧ y.s.m it.rl = BitVec.ofNat 64 it.dl ∧ y.sp = x.sp) ∧
  (it.ck = true → (∀ j, j ≠ tot → j ≠ it.rp → y.s.m j = x.s.m j) ∧ y.sp = x.sp ∧ y.hb = x.hb)

theorem ItemOutM_of_H (w tot : Nat) (Wa Pf : Nat → Prop) (it : SItem) (ob : List (BitVec 8)) (x y : HSt)
    (hv : it.var = false) (hk : it.ik = false) (hck : it.ck = false) (h : ItemOutH w tot Wa it ob x y) (hPf : ∀ k, Pf k → y.hb k = x.hb k) : ItemOutM w tot Wa Pf it ob x y := by
  obtain ⟨hio, hrp, hlen, hcont, hroom, hkeep⟩ := h
  have hrp' : (it.vp y.s.m).toNat = y.sp.toNat := by rw [SItem.vp_cell _ _ hv, hrp]
  have hsw : it.sw w = w := by simp [SItem.sw, hk, hck]
  have hl : (it.vl y.s.m).toNat * w = ob.length := by rw [SItem.vl_cell _ _ hv]; exact hlen.symm
  refine ⟨hio, by rw [SItem.vl_cell _ _ hv]; exact hlen, ?_, by omega, ?_, fun k hk' _ => hkeep k hk', fun k hk' _ => hPf k hk', fun _ => ⟨hrp, hroom⟩, fun h => absurd h (by simp [hv]), fun h => absurd h (by simp [hk]), fun h => absurd h (by simp [hck])⟩
  · apply List.ext_getElem?
    intro j
    by_cases hj : j < ob.length
    · have hjr : j < (it.vl y.s.m).toNat * w := by omega
      rw [hcont j hj]
      simp [SItem.outL, hk, hck, List.getElem?_range hjr, hrp']
    · rw [List.getElem?_eq_none (by omega)]
      symm
      apply List.getElem?_eq_none
      simp [SItem.outL, hck]; omega
  · intro j hj; right; left; rw [hrp']; rw [hsw] at hj; omega

theorem stkCntH_ok (sh w tot : Nat) (hw0 : 0 < w) (Wa Pf : Nat → Prop) (Inv : Nat → HSt → Prop) (P : Array I3)
    (its : List SItem) (obs : SItem → List (BitVec 8))
    (hcell : ∀ it ∈ its, it.rp ≠ it.rl ∧ it.rp ≠ tot ∧ it.rl ≠ tot ∧ ¬ Wa it.rp ∧ ¬ Wa it.rl ∧ ¬ Wa tot)
    (hnd : its.Pairwise (fun a b : SItem => (a.cw ∨ b.cw) → a.rp ≠ b.rp ∧ a.rp ≠ b.rl ∧ a.rl ≠ b.rp ∧ a.rl ≠ b.rl))
    (hP4 : ∀ it ∈ its, ∀ k, it.dr k → ¬ Pf k)
    (hDsp : ∀ n x, Inv n x → ∀ it ∈ its, ∀ k, it.dr k → x.sp.toNat ≤ k)
    (hdD : its.Pairwise (fun a b : SItem => ∀ k, a.dr k → ¬ b.dr k))
    (hI : ∀ it ∈ its, ∀ (n b : Nat) (x : HSt), x.s.pc = b → Inv (n + 1) x →
      (∀ k z, (it.blk sh tot)[k]? = some z → P[b + k]? = some z) →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + (it.blk sh tot).size ∧ ItemOutM w tot Wa Pf it (obs it) x y ∧ Inv n y) :
    ∀ (b : Nat) (x : HSt), x.s.pc = b → Inv its.length x →
      (∀ k z, (stkCntCode sh tot its)[k]? = some z → P[b + k]? = some z) →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + (stkCntCode sh tot its).size ∧
        y.s.m tot = x.s.m tot + sumL y its ∧
        (∀ j, ¬ Wa j → (∀ it ∈ its, it.cw → j ≠ it.rp ∧ j ≠ it.rl) → j ≠ tot → y.s.m j = x.s.m j) ∧
        y.h = x.h ∧ y.s.stk = x.s.stk ∧ Inv 0 y ∧
        y.sp.toNat ≤ x.sp.toNat ∧ (∀ k, x.sp.toNat ≤ k → (∀ it ∈ its, ¬ it.dr k) → y.hb k = x.hb k) ∧
        (∀ k, Pf k → (∀ it ∈ its, ¬ it.dr k) → y.hb k = x.hb k) ∧
        rdSrc y.hb w y.s.m its = (its.map obs).flatten ∧ RgOK w its x y := by
  induction its with
  | nil =>
    intro b x hpc hinv _
    exact ⟨x, Steps3.refl _, by simp [stkCntCode, hpc], by simp [sumL], fun _ _ _ _ => rfl, rfl, rfl, hinv, Nat.le_refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, by simp [rdSrc], by simp [RgOK]⟩
  | cons it r ih =>
    intro b x hpc hinv hP
    have hit : it ∈ it :: r := List.mem_cons_self
    simp only [stkCntCode] at hP
    obtain ⟨hP1, hP2⟩ := hP_split hP
    obtain ⟨y1, g1, p1, ho, hinv1⟩ := hI it hit r.length b x hpc hinv hP1
    obtain ⟨hio, hlen, hcont, hsp1x, hreg, hkeep, hPf1, hcall, hvar, hint, hchrc⟩ := ho
    have hnd' := (List.pairwise_cons.mp hnd).2
    have hd := (List.pairwise_cons.mp hnd).1
    have hdD' := (List.pairwise_cons.mp hdD).2
    have hdd0 := (List.pairwise_cons.mp hdD).1
    obtain ⟨y, g2, p2, ht, hoth, hh, hstk, hinv2, hsp2, hk2, hPf2, hrd2, hR2⟩ := ih (fun it' h => hcell it' (List.mem_cons_of_mem _ h)) hnd'
      (fun it' h => hP4 it' (List.mem_cons_of_mem _ h))
      (fun n x' hx it' h => hDsp n x' hx it' (List.mem_cons_of_mem _ h)) hdD'
      (fun it' h => hI it' (List.mem_cons_of_mem _ h)) (b + (it.blk sh tot).size) y1 p1 hinv1 (fun k z hk => hP2 k z hk)
    obtain ⟨hrr, hpt, hlt, hW1, hW2, hWt⟩ := hcell it hit
    have hrl_c : y.s.m it.rl = y1.s.m it.rl := by
      apply hoth it.rl hW2 _ hlt
      intro c hc hcv
      have := hd c hc (Or.inr hcv)
      exact ⟨this.2.2.1, this.2.2.2⟩
    have hrp_c : y.s.m it.rp = y1.s.m it.rp := by
      apply hoth it.rp hW1 _ hpt
      intro c hc hcv
      have := hd c hc (Or.inr hcv)
      exact ⟨this.1, this.2.1⟩
    have hrl_y : it.vl y.s.m = it.vl y1.s.m := SItem.vl_cong _ _ it hrl_c
    have hrp_y : it.vp y.s.m = it.vp y1.s.m := SItem.vp_cong _ _ it hrp_c
    refine ⟨y, g1.trans g2, ?_, ?_, ?_, ?_, ?_, hinv2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [p2]; simp [stkCntCode]; omega
    · rw [ht, hio.1, sumL, hrl_y, BitVec.add_assoc]
    · intro j hj hjn hjt
      rw [hoth j hj (fun c hc hcv => hjn c (List.mem_cons_of_mem _ hc) hcv) hjt]
      by_cases hc : it.cw
      · have hjr := hjn it hit hc
        rcases hc with hv | hk | hck'
        · exact hio.2.1 j hj hjr.1 hjr.2 hjt
        · exact (hint hk).1 j hjt hjr.1 hjr.2
        · exact (hchrc hck').1 j hjt hjr.1
      · have hv : ¬ it.var = false := fun h => hc (Or.inl h)
        have hk : ¬ it.ik = true := fun h => hc (Or.inr (Or.inl h))
        have hk3 : ¬ it.ck = true := fun h => hc (Or.inr (Or.inr h))
        have hv' : it.var = true := by simpa using hv
        have hk' : it.ik = false := by simpa using hk
        have hk3' : it.ck = false := by simpa using hk3
        exact (hvar hv' hk' hk3').1 j hjt
    · rw [hh, hio.2.2.1]
    · rw [hstk, hio.2.2.2.1]
    · omega
    · intro k hk hdr
      rw [hk2 k (by omega) (fun c hc => hdr c (List.mem_cons_of_mem _ hc))]; exact hkeep k hk (hdr it hit)
    · intro k hk hdr
      rw [hPf2 k hk (fun c hc => hdr c (List.mem_cons_of_mem _ hc))]; exact hPf1 k hk (hdr it hit)
    · simp only [rdSrc, List.map_cons, List.flatten_cons]
      rw [hrd2]
      congr 1
      have hy2 : ∀ i, i < (it.vl y1.s.m).toNat * it.sw w → y.hb ((it.vp y1.s.m).toNat + i) = y1.hb ((it.vp y1.s.m).toNat + i) := by
        intro i hi
        rcases hreg i hi with h | h | h
        · exact hPf2 _ h (fun c hc hdc => hP4 c (List.mem_cons_of_mem _ hc) _ hdc h)
        · obtain ⟨h1, h2⟩ := h
          exact hk2 _ h1 (fun c hc hdc => by
            have := hDsp _ x hinv c (List.mem_cons_of_mem _ hc) _ hdc
            omega)
        · exact hk2 _ (by have := hDsp _ x hinv it hit _ h; omega) (fun c hc hdc => hdd0 c hc _ h hdc)
      rw [hcont]
      unfold SItem.outL
      rw [hrl_y, hrp_y]
      apply List.map_congr_left
      intro j hj
      have hj' : j < (it.vl y1.s.m).toNat * w := by simpa using hj
      by_cases hcc : it.ck = true
      · simp only [hcc, if_true]
      have hcc' : it.ck = false := by simpa using hcc
      by_cases hk : it.ik = true
      · simp only [hcc', Bool.false_eq_true, if_false, hk, if_true]
        split
        · have : j / w < (it.vl y1.s.m).toNat := by rw [Nat.div_lt_iff_lt_mul hw0]; exact hj'
          rw [hy2 (j / w) (by simpa [SItem.sw, hk, hcc'] using this)]
        · rfl
      · simp only [hcc', Bool.false_eq_true, if_false, hk]
        simpa using hy2 j (by simpa [SItem.sw, hk, hcc'] using hj')
    · intro it' hit'
      rcases List.mem_cons.mp hit' with h | h
      · rw [h]
        refine ⟨fun hv => ?_, fun hv hk hc3 => ?_, fun hk => ?_, fun hc3 => ?_⟩
        · obtain ⟨hrp1, hle1⟩ := hcall hv
          rw [hrp_c, hrl_c, hrp1]
          have := hlen
          rw [SItem.vl_cell _ _ hv] at this
          generalize (y1.s.m it.rl).toNat * w = A at *
          omega
        · obtain ⟨a1, a2⟩ := hvar hv hk hc3
          rw [hrp_c, hrl_c]; exact ⟨a1 it.rp hpt, a1 it.rl hlt⟩
        · obtain ⟨-, a2, a3, -⟩ := hint hk
          rw [hrp_c, hrl_c]; exact ⟨a2, a3⟩
        · rw [hrp_c]; exact hio.2.2.2.2 hc3
      · obtain ⟨a, bq, cq, dq⟩ := hR2 it' h
        obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := hcell it' (List.mem_cons_of_mem _ h)
        have e12 : y1.s.m it'.rp = x.s.m it'.rp ∧ y1.s.m it'.rl = x.s.m it'.rl := by
          by_cases hc : it.cw
          · have hdd := hd it' h (Or.inl hc)
            rcases hc with hv | hk | hck'
            · exact ⟨hio.2.1 it'.rp hr4 (Ne.symm hdd.1) (Ne.symm hdd.2.2.1) hr2, hio.2.1 it'.rl hr5 (Ne.symm hdd.2.1) (Ne.symm hdd.2.2.2) hr3⟩
            · exact ⟨(hint hk).1 it'.rp hr2 (Ne.symm hdd.1) (Ne.symm hdd.2.2.1), (hint hk).1 it'.rl hr3 (Ne.symm hdd.2.1) (Ne.symm hdd.2.2.2)⟩
            · exact ⟨(hchrc hck').1 it'.rp hr2 (Ne.symm hdd.1), (hchrc hck').1 it'.rl hr3 (Ne.symm hdd.2.1)⟩
          · have hv : ¬ it.var = false := fun h => hc (Or.inl h)
            have hk : ¬ it.ik = true := fun h => hc (Or.inr (Or.inl h))
            have hk3 : ¬ it.ck = true := fun h => hc (Or.inr (Or.inr h))
            have hv' : it.var = true := by simpa using hv
            have hk' : it.ik = false := by simpa using hk
            have hk3' : it.ck = false := by simpa using hk3
            exact ⟨(hvar hv' hk' hk3').1 _ hr2, (hvar hv' hk' hk3').1 _ hr3⟩
        have e1 := e12.1
        have e2 := e12.2
        refine ⟨fun hv => ?_, fun hv hk hc3 => ?_, fun hk => cq hk, fun hc3 => dq hc3⟩
        · obtain ⟨c1, c2⟩ := a hv
          exact ⟨c1, by omega⟩
        · obtain ⟨c1, c2⟩ := bq hv hk hc3
          exact ⟨by rw [c1, e1], by rw [c2, e2]⟩

theorem and15_ge (a : BitVec 64) : a.toNat ≤ (a &&& ~~~15#64).toNat + 15 := by
  have e : a = (a &&& ~~~15#64) ||| (a &&& 15#64) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases ha : a.getLsbD i <;> simp
  have h1 : (a &&& 15#64).toNat ≤ 15 := by
    rw [BitVec.toNat_and]
    exact Nat.le_trans Nat.and_le_right (by decide)
  have h2 := Nat.or_le_add (a := (a &&& ~~~15#64).toNat) (b := (a &&& 15#64).toNat)
  have h3 : a.toNat = ((a &&& ~~~15#64) ||| (a &&& 15#64)).toNat := by rw [← e]
  rw [BitVec.toNat_or] at h3
  omega

theorem stkBytes_ge (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (v : W) (h : v.toNat * 2 ^ sh + 15 < 2 ^ 64) :
    v.toNat * 2 ^ sh ≤ (stkBytes sh v).toNat := by
  unfold stkBytes
  have e : ((v <<< sh) + 15#64).toNat = v.toNat * 2 ^ sh + 15 := by
    rcases hsh with rfl | rfl | rfl
    · simp at h ⊢; bv_omega
    · simp at h ⊢; bv_omega
    · simp at h ⊢; bv_omega
  have := and15_ge ((v <<< sh) + 15#64)
  have e2 : ((v <<< sh + 15#64) &&& ~~~15#64) = ((v <<< sh + 15) &&& ~~~15) := rfl
  rw [e2] at this
  omega

/-- `stkBuild_ok` に、呼びの結果の中身を足したもの: 各呼びの `ItemOutH`(結果のポインタは新しい `sp`・置き場は元の `sp` の下に収まり・元の `sp` 以上の `hb` は変わらない)から、数える段の終わりで `rdSrc`(置き場の文字を左から並べたもの)が各呼びの結果 `obs it` を並べたものになる。
書く段の結論の `rdSrc` をこれで置き換えれば、出力の文字は各呼びの結果を左から並べたもの -/
theorem stkBuildH_ok (sh w tot scur sdest slim : Nat) (hw : 2 ^ sh = w) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3)
    (htS : tot ≠ slim) (htD : tot ≠ sdest) (hcS : scur ≠ slim) (hcD : scur ≠ sdest)
    (Wa Pf : Nat → Prop) (Inv : Nat → HSt → Prop) (P : Array I3) (its : List SItem) (obs : SItem → List (BitVec 8)) (b : Nat) (x : HSt)
    (hcell : ∀ it ∈ its, it.rp ≠ it.rl ∧ it.rp ≠ tot ∧ it.rl ≠ tot ∧ ¬ Wa it.rp ∧ ¬ Wa it.rl ∧ ¬ Wa tot)
    (hcell2 : ∀ it ∈ its, it.rp ≠ scur ∧ it.rl ≠ scur ∧ it.rp ≠ slim ∧ it.rl ≠ slim ∧ it.rp ≠ sdest ∧ it.rl ≠ sdest)
    (hWa : ¬ Wa slim ∧ ¬ Wa sdest) (hik : ∀ it ∈ its, it.isLit = true → it.ik = false) (hchr : ∀ it ∈ its, it.ck = true → it.var = true ∧ it.lit = true ∧ it.ll = (if it.ch = 0 then 0 else 1))
    (hccr : ∀ it ∈ its, it.ck = true → it.cc = it.rp)
    (hnd : its.Pairwise (fun a b : SItem => (a.cw ∨ b.cw) → a.rp ≠ b.rp ∧ a.rp ≠ b.rl ∧ a.rl ≠ b.rp ∧ a.rl ≠ b.rl))
    (hP4 : ∀ it ∈ its, ∀ k, it.dr k → ¬ Pf k)
    (hDsp : ∀ n x, Inv n x → ∀ it ∈ its, ∀ k, it.dr k → x.sp.toNat ≤ k)
    (hdD : its.Pairwise (fun a b : SItem => ∀ k, a.dr k → ¬ b.dr k))
    (hI : ∀ it ∈ its, ∀ (n b : Nat) (x : HSt), x.s.pc = b → Inv (n + 1) x →
      (∀ k z, (it.blk sh tot)[k]? = some z → P[b + k]? = some z) →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + (it.blk sh tot).size ∧ ItemOutM w tot Wa Pf it (obs it) x y ∧ Inv n y)
    (hInv0 : ∀ u : HSt, u.s.m = (fun i => if i = tot then 0 else x.s.m i) → u.h = x.h → u.hb = x.hb → u.sp = x.sp → u.s.stk = x.s.stk → Inv its.length u)
    (hov : ∀ u y, (((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) → sumN y.s.m its * w < 2 ^ 64)
    (hwr : ∀ u y, (((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) →
      (∀ it ∈ its, (it.vp y.s.m).toNat + (it.vl y.s.m).toNat * it.sw w < 2 ^ 64) ∧
      (y.s.m sdest).toNat + sumN y.s.m its * w < 2 ^ 64 ∧
      (∀ it ∈ its, it.ck = false → (y.s.m sdest).toNat + sumN y.s.m its * w ≤ (it.vp y.s.m).toNat ∨
        (it.vp y.s.m).toNat + (it.vl y.s.m).toNat * it.sw w ≤ (y.s.m sdest).toNat))
    (hwq : ∀ u y, (((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) → ∀ it ∈ its, it.ck = true → (y.s.m sdest).toNat + sumN y.s.m its * w + w < 2 ^ 64)
    (hP : ∀ k z, (stkBuildCode sh tot scur sdest slim (stkCntCode sh tot its) (stkWrCode sh scur its))[k]? = some z → P[b + k]? = some z)
    (hpc : x.s.pc = b) :
    ∃ y fin : HSt, Steps3 P x fin ∧ fin.s.pc = b + (stkBuildCode sh tot scur sdest slim (stkCntCode sh tot its) (stkWrCode sh scur its)).size ∧
      Inv 0 y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten ∧
      (sumN y.s.m its ≤ (y.s.m slim).toNat → fin.s.r 0 = x.s.m sdest ∧ (fin.s.r 1).toNat = sumN y.s.m its ∧
        (∀ j, j < sumN y.s.m its * w → (rdSrc y.hb w y.s.m its)[j]? = some (fin.hb ((x.s.m sdest).toNat + j)))) ∧
      ((y.s.m slim).toNat < sumN y.s.m its → fin.s.r 0 = 0 ∧ fin.s.r 1 = 0) := by
  have hw0 : 0 < w := by rw [← hw]; exact Nat.two_pow_pos sh
  have hP' := hP
  unfold stkBuildCode at hP'
  obtain ⟨hA, h1⟩ := hP_split hP'
  obtain ⟨hCc, h2⟩ := hP_split h1
  obtain ⟨hF, h3⟩ := hP_split h2
  obtain ⟨hPre, h4⟩ := hP_split h3
  obtain ⟨hWw, h5⟩ := hP_split h4
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hCc hWw h1 h2 h3 h4
  have hov' : ∀ u y, (((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) → sumN y.s.m its < 2 ^ 64 := fun u y h => by
    have := hov u y h; have : sumN y.s.m its ≤ sumN y.s.m its * w := Nat.le_mul_of_pos_right _ hw0
    omega
  have hrd : w ≤ 8 := by rcases hsh with h | h | h <;> subst h <;> omega
  have hCn : ∀ u : HSt, u.s.pc = b + 2 → u.s.m = (fun i => if i = tot then 0 else x.s.m i) →
      u.h = x.h → u.hb = x.hb → u.sp = x.sp → u.s.stk = x.s.stk →
      ∃ y, Steps3 P u y ∧ y.s.pc = b + 2 + (stkCntCode sh tot its).size ∧ (((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) := by
    intro u pu um uh uhb usp ustk
    obtain ⟨y, g, p, ht, ho, hh, hs, hi, -, -, -, hrd, hrg⟩ := stkCntH_ok sh w tot hw0 Wa Pf Inv P its obs hcell hnd hP4 hDsp hdD hI (b + 2) u pu (hInv0 u um uh uhb usp ustk)
      (fun k z hk => by have := hCc k z hk; simpa [Nat.add_assoc] using this)
    exact ⟨y, g, p, ⟨⟨⟨ht, ho, hh, hs, hi⟩, hrd⟩, hrg⟩, um, usp⟩
  have hCNs : ∀ u y, (((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) → y.s.m slim = u.s.m slim ∧ y.s.m sdest = u.s.m sdest := by
    intro u y hc
    refine ⟨hc.1.1.1.2.1 slim hWa.1 ?_ (Ne.symm htS), hc.1.1.1.2.1 sdest hWa.2 ?_ (Ne.symm htD)⟩
    · intro c hc' _; exact ⟨fun he => (hcell2 c hc').2.2.1 he.symm, fun he => (hcell2 c hc').2.2.2.1 he.symm⟩
    · intro c hc' _; exact ⟨fun he => (hcell2 c hc').2.2.2.2.1 he.symm, fun he => (hcell2 c hc').2.2.2.2.2 he.symm⟩
  have hWw' : ∀ u y v : HSt, (((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) → (y.s.m tot).toNat ≤ (y.s.m slim).toNat →
      v.s.pc = b + 2 + (stkCntCode sh tot its).size + 6 → v.s.m scur = y.s.m sdest →
      (∀ j, j ≠ scur → v.s.m j = y.s.m j) → v.h = y.h → v.hb = y.hb → v.sp = y.sp → v.s.lr = y.s.lr → v.s.stk = y.s.stk →
      ∃ z, Steps3 P v z ∧ z.s.pc = b + 2 + (stkCntCode sh tot its).size + 6 + (stkWrCode sh scur its).size ∧
        ((((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) ∧ WRs w scur its v z ∧ v.s.m scur = y.s.m sdest ∧ (∀ j, j ≠ scur → v.s.m j = y.s.m j) ∧ v.hb = y.hb) := by
    intro u y v hc hfit pv hvs hvo hvh hvhb hvsp hvlr hvstk
    obtain ⟨hB0, hD0, hdis0⟩ := hwr u y hc
    have hsv : sumN v.s.m its = sumN y.s.m its := sumN_congr _ _ its (fun it hi => SItem.vl_cong _ _ it (hvo _ (hcell2 it hi).2.1))
    obtain ⟨z, g, p, s2, o2, c2, k2, h2, sp2, stk2⟩ := stkWr_ok sh w scur hw hw0 hrd hsh P its
      (fun it hi => ⟨(hcell2 it hi).1, (hcell2 it hi).2.1⟩) hik hchr (fun it hi h => by rw [hccr it hi h]; exact (hcell2 it hi).1) (b + 2 + (stkCntCode sh tot its).size + 6) v pv
      (fun k z hk => by have := hWw k z hk; simpa [Nat.add_assoc] using this)
      (fun it hi h => by rw [hccr it hi h, hvo _ (hcell2 it hi).1]; exact (hc.1.2 it hi).2.2.2 h)
      (fun it hi h => by rw [hvs, hsv]; exact hwq u y hc it hi h)
      (fun it hi => by rw [SItem.vp_cong v.s.m y.s.m it (hvo _ (hcell2 it hi).1), SItem.vl_cong v.s.m y.s.m it (hvo _ (hcell2 it hi).2.1)]; exact hB0 it hi)
      (by rw [hvs, hsv]; exact hD0)
      (fun it hi hc => by
        rw [SItem.vp_cong v.s.m y.s.m it (hvo _ (hcell2 it hi).1), SItem.vl_cong v.s.m y.s.m it (hvo _ (hcell2 it hi).2.1), hvs, hsv]; exact hdis0 it hi hc)
    exact ⟨z, g, p, hc, ⟨s2, o2, c2, k2, h2, sp2, stk2⟩, hvs, hvo, hvhb⟩
  have hWR' : ∀ u y v z, ((((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) ∧ WRs w scur its v z ∧ v.s.m scur = y.s.m sdest ∧ (∀ j, j ≠ scur → v.s.m j = y.s.m j) ∧ v.hb = y.hb) →
      z.s.m sdest = v.s.m sdest ∧ z.s.m scur = v.s.m sdest + BitVec.ofNat 64 (sumN y.s.m its * w) := by
    intro u y v z ⟨hc, hwr', hvs, hvo, hvhb⟩
    obtain ⟨hB0, hD0, hdis0⟩ := hwr u y hc
    have hsv : sumN v.s.m its = sumN y.s.m its := sumN_congr _ _ its (fun it hi => SItem.vl_cong _ _ it (hvo _ (hcell2 it hi).2.1))
    refine ⟨hwr'.2.1 sdest (Ne.symm hcD), ?_⟩
    apply BitVec.eq_of_toNat_eq
    have e1 : (BitVec.ofNat 64 (sumN y.s.m its * w)).toNat = sumN y.s.m its * w := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hov u y hc)
    rw [BitVec.toNat_add, e1, hwr'.1, hsv, hvs]
    rw [hvo sdest (Ne.symm hcD)]
    exact (Nat.mod_eq_of_lt hD0).symm
  obtain ⟨u, g, pu, um, uh, uhb, usp, ustk, y, hcn, fin, gf, pf, hfit, hno⟩ := stkSkel_ok sh w tot scur sdest slim hw hsh htS htD hcS hcD
    (stkCntCode sh tot its) (stkWrCode sh scur its) P b x (fun _ y => sumN y.s.m its) (fun u y => (((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp))) (fun u y h => hov u y h)
    (fun u y v z => (((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) ∧ WRs w scur its v z ∧ v.s.m scur = y.s.m sdest ∧ (∀ j, j ≠ scur → v.s.m j = y.s.m j) ∧ v.hb = y.hb)
    hP hpc hCn hCNs hWw' hWR'
  have ytot : (y.s.m tot).toNat = sumN y.s.m its := by
    rw [hcn.1.1.1.1, um, sumL_ofNat]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hov' u y hcn)]
  have ysd : y.s.m sdest = x.s.m sdest := by rw [(hCNs u y hcn).2, um]; simp [Ne.symm htD]
  refine ⟨y, fin, g.trans gf, pf, hcn.1.1.1.2.2.2.2, hcn.1.1.2, ?_, ?_⟩
  · intro hle
    obtain ⟨v, z, ⟨hc2, wr, hvs, hvo, hvhb⟩, r0, r1, fhb, -⟩ := hfit (by rw [ytot]; exact hle)
    refine ⟨by rw [r0, ysd], r1, ?_⟩
    intro j hj
    have hcong : rdSrc y.hb w y.s.m its = rdSrc v.hb w v.s.m its :=
      rdSrc_congr _ _ w hw0 _ _ its (fun it hi => ⟨SItem.vl_cong _ _ it (hvo _ (hcell2 it hi).2.1).symm, SItem.vp_cong _ _ it (hvo _ (hcell2 it hi).1).symm⟩)
        (fun it hi j _ => by rw [hvhb])
    have hsv : sumN v.s.m its = sumN y.s.m its := sumN_congr _ _ its (fun it hi => SItem.vl_cong _ _ it (hvo _ (hcell2 it hi).2.1))
    have := wr.2.2.1 j (by rw [hsv]; exact hj)
    rw [hcong, fhb, ← ysd, ← hvs]
    exact this
  · intro hlt
    obtain ⟨h0, h1, -⟩ := hno (by rw [ytot]; exact hlt)
    exact ⟨h0, h1⟩

/-- 置き場を取る道の組み立て(`stkBuildH_ok`)のあとに `mov sp, x29` を続けた全体: 置き場(`sub sp`)を取ったあとでも、
`sp` は `x29` の値へ戻る(`x29` を本体が書き換えない前提のもとで、枠の底 = 入ったときの `sp`)。`r 0`・`r 1`・出力の領域 `hb` は組み立ての結果のまま -/
theorem stkBuildEpi_ok (sh w tot scur sdest slim : Nat) (hw : 2 ^ sh = w) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3)
    (htS : tot ≠ slim) (htD : tot ≠ sdest) (hcS : scur ≠ slim) (hcD : scur ≠ sdest)
    (Wa Pf : Nat → Prop) (Inv : Nat → HSt → Prop) (P : Array I3) (its : List SItem) (obs : SItem → List (BitVec 8)) (b : Nat) (x : HSt)
    (hcell : ∀ it ∈ its, it.rp ≠ it.rl ∧ it.rp ≠ tot ∧ it.rl ≠ tot ∧ ¬ Wa it.rp ∧ ¬ Wa it.rl ∧ ¬ Wa tot)
    (hcell2 : ∀ it ∈ its, it.rp ≠ scur ∧ it.rl ≠ scur ∧ it.rp ≠ slim ∧ it.rl ≠ slim ∧ it.rp ≠ sdest ∧ it.rl ≠ sdest)
    (hWa : ¬ Wa slim ∧ ¬ Wa sdest) (hik : ∀ it ∈ its, it.isLit = true → it.ik = false) (hchr : ∀ it ∈ its, it.ck = true → it.var = true ∧ it.lit = true ∧ it.ll = (if it.ch = 0 then 0 else 1))
    (hccr : ∀ it ∈ its, it.ck = true → it.cc = it.rp)
    (hnd : its.Pairwise (fun a b : SItem => (a.cw ∨ b.cw) → a.rp ≠ b.rp ∧ a.rp ≠ b.rl ∧ a.rl ≠ b.rp ∧ a.rl ≠ b.rl))
    (hP4 : ∀ it ∈ its, ∀ k, it.dr k → ¬ Pf k)
    (hDsp : ∀ n x, Inv n x → ∀ it ∈ its, ∀ k, it.dr k → x.sp.toNat ≤ k)
    (hdD : its.Pairwise (fun a b : SItem => ∀ k, a.dr k → ¬ b.dr k))
    (hI : ∀ it ∈ its, ∀ (n b : Nat) (x : HSt), x.s.pc = b → Inv (n + 1) x →
      (∀ k z, (it.blk sh tot)[k]? = some z → P[b + k]? = some z) →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + (it.blk sh tot).size ∧ ItemOutM w tot Wa Pf it (obs it) x y ∧ Inv n y)
    (hInv0 : ∀ u : HSt, u.s.m = (fun i => if i = tot then 0 else x.s.m i) → u.h = x.h → u.hb = x.hb → u.sp = x.sp → u.s.stk = x.s.stk → Inv its.length u)
    (hov : ∀ u y, (((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) → sumN y.s.m its * w < 2 ^ 64)
    (hwr : ∀ u y, (((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) →
      (∀ it ∈ its, (it.vp y.s.m).toNat + (it.vl y.s.m).toNat * it.sw w < 2 ^ 64) ∧
      (y.s.m sdest).toNat + sumN y.s.m its * w < 2 ^ 64 ∧
      (∀ it ∈ its, it.ck = false → (y.s.m sdest).toNat + sumN y.s.m its * w ≤ (it.vp y.s.m).toNat ∨
        (it.vp y.s.m).toNat + (it.vl y.s.m).toNat * it.sw w ≤ (y.s.m sdest).toNat))
    (hwq : ∀ u y, (((CNv tot Wa (Inv 0) its u y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten) ∧ RgOK w its u y) ∧ (u.s.m = (fun i => if i = tot then 0 else x.s.m i) ∧ u.sp = x.sp)) → ∀ it ∈ its, it.ck = true → (y.s.m sdest).toNat + sumN y.s.m its * w + w < 2 ^ 64)
    (hP : ∀ k z, (stkBuildCode sh tot scur sdest slim (stkCntCode sh tot its) (stkWrCode sh scur its))[k]? = some z → P[b + k]? = some z)
    (hE : P[b + (stkBuildCode sh tot scur sdest slim (stkCntCode sh tot its) (stkWrCode sh scur its)).size]? = some (I3.spMov 29))
    (hpc : x.s.pc = b) :
    ∃ y fin z : HSt, Steps3 P x z ∧ z.s.pc = b + (stkBuildCode sh tot scur sdest slim (stkCntCode sh tot its) (stkWrCode sh scur its)).size + 1 ∧
      z.sp = fin.s.r 29 ∧ z.s.r = fin.s.r ∧ z.hb = fin.hb ∧
      Inv 0 y ∧ rdSrc y.hb w y.s.m its = (its.map obs).flatten ∧
      (sumN y.s.m its ≤ (y.s.m slim).toNat → z.s.r 0 = x.s.m sdest ∧ (z.s.r 1).toNat = sumN y.s.m its ∧
        (∀ j, j < sumN y.s.m its * w → (rdSrc y.hb w y.s.m its)[j]? = some (z.hb ((x.s.m sdest).toNat + j)))) ∧
      ((y.s.m slim).toNat < sumN y.s.m its → z.s.r 0 = 0 ∧ z.s.r 1 = 0) := by
  obtain ⟨y, fin, hs, hpf, hy, hrd, h1, h2⟩ := stkBuildH_ok sh w tot scur sdest slim hw hsh htS htD hcS hcD Wa Pf Inv P its obs b x
    hcell hcell2 hWa hik hchr hccr hnd hP4 hDsp hdD hI hInv0 hov hwr hwq hP hpc
  obtain ⟨z, hz, hpz, hzs, hzr, -, -, hzb, -, -⟩ := epi_ok P fin _ hpf hE
  have hs' : Steps3 P x z := hs.trans hz
  refine ⟨y, fin, z, hs', hpz, hzs, hzr, hzb, hy, hrd, ?_, ?_⟩
  · intro hle
    obtain ⟨a1, a2, a3⟩ := h1 hle
    refine ⟨by rw [hzr]; exact a1, by rw [hzr]; exact a2, fun j hj => by rw [hzb]; exact a3 j hj⟩
  · intro hlt
    obtain ⟨a1, a2⟩ := h2 hlt
    exact ⟨by rw [hzr]; exact a1, by rw [hzr]; exact a2⟩

#print axioms stkBuildH_ok
#print axioms epi_ok
#print axioms stkBuildEpi_ok
#print axioms stkCntH_ok
#print axioms stkBytes_ge
/-- 呼ばれる側の走り(`callFnQ_ok` の呼ばれる側の部分): `bl` で飛んだ直後の状態 `x4`(`pc = g`)から、`enter`・前処理・本体・`leave`・`ret` を走って
戻り先 `x4.lr` に戻る。呼ぶ側の枠・`h`・`sp`・積んだフレームはそのまま、`x1 = r`・出力は `x4.x8` から -/
theorem callFn_run (sh : Nat) (Fr Pr : Nat → Prop) (EnvIn : Array I3 → Nat → Prop) (RQ : W → W → Prop) (pre body : Array I3) (g r : Nat)
    (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8)) (sdest slim : Nat) (Good : HSt → Prop)
    (hpre : ∀ (P : Array I3), (∀ k z, pre[k]? = some z → P[g + 1 + k]? = some z) →
      ∀ x1 : HSt, x1.s.pc = g + 1 → x1.s.m = (fun _ => 0) → RQ (x1.s.r 0) (x1.s.r 1) → Pr (x1.s.r 8).toNat → r ≤ (x1.s.r 15).toNat → ∃ x2 : HSt, Steps3 P x1 x2 ∧ x2.s.pc = g + 1 + pre.size ∧
        x2.s.m sdest = x1.s.r 8 ∧ x2.s.m slim = x1.s.r 15 ∧ x2.hb = x1.hb ∧ x2.h = x1.h ∧ x2.sp = x1.sp ∧
        x2.s.stk = x1.s.stk ∧ Good x2)
    (hbody : ∀ (P : Array I3), EnvOn EnvIn P (g + 1 + pre.size) (g + 1 + pre.size + body.size) → (∀ k z, body[k]? = some z → P[g + 1 + pre.size + k]? = some z) →
      ∀ x2 : HSt, x2.s.pc = g + 1 + pre.size → Good x2 → (∀ k v, sr k = some v → x2.hb k = v) →
        r ≤ (x2.s.m slim).toNat → ob.length = r * 2 ^ sh →
        ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + pre.size + body.size ∧ (y.s.r 1).toNat = r ∧ y.s.r 0 = x2.s.m sdest ∧
          (∀ j, j < r * 2 ^ sh → ob[j]? = some (y.hb ((x2.s.m sdest).toNat + j))) ∧
          (∀ k, (∀ j, j < r * 2 ^ sh → k ≠ (x2.s.m sdest).toNat + j) → ¬ Fr k → y.hb k = x2.hb k) ∧
          y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk)
    (P : Array I3) (hEnvB : EnvOn EnvIn P (g + 1 + pre.size) (g + 1 + pre.size + body.size))
    (hG : ∀ k z, (fnFrame pre body)[k]? = some z → P[g + k]? = some z)
    (x4 : HSt) (hpc : x4.s.pc = g) (hq : RQ (x4.s.r 0) (x4.s.r 1)) (hPr : Pr (x4.s.r 8).toNat) (hr : r ≤ (x4.s.r 15).toNat)
    (hsr : ∀ k v, sr k = some v → x4.hb k = v) (hob : ob.length = r * 2 ^ sh) :
    ∃ x8 : HSt, Steps3 P x4 x8 ∧ x8.s.pc = x4.s.lr ∧ (x8.s.r 1).toNat = r ∧
      (∀ j, j < r * 2 ^ sh → ob[j]? = some (x8.hb ((x4.s.r 8).toNat + j))) ∧
      (∀ k, (∀ j, j < r * 2 ^ sh → k ≠ (x4.s.r 8).toNat + j) → ¬ Fr k → x8.hb k = x4.hb k) ∧
      x8.s.m = x4.s.m ∧ x8.h = x4.h ∧ x8.sp = x4.sp ∧ x8.s.stk = x4.s.stk ∧ x8.s.r 0 = x4.s.r 8 := by
  obtain ⟨hE, hG2⟩ := hP_split hG
  obtain ⟨hPre, hG3⟩ := hP_split hG2
  obtain ⟨hBody, hG4⟩ := hP_split hG3
  obtain ⟨x5, hx5⟩ : ∃ v, v = step3 (I3.base I2.enter) x4 := ⟨_, rfl⟩
  have p5 : x5.s.pc = g + 1 := by simp [hx5, step3, step2, hpc]
  have g45 : Steps3 P x4 x5 := by rw [hx5]; exact go1 _ _ hpc (at_pc (hE 0 _ (by simp)) (by omega))
  have f5 : x5.s.m = (fun _ => 0) ∧ x5.h = x4.h ∧ x5.hb = x4.hb ∧ x5.sp = x4.sp ∧ x5.s.stk = (x4.s.m, x4.s.lr) :: x4.s.stk ∧
      x5.s.r 8 = x4.s.r 8 ∧ x5.s.r 15 = x4.s.r 15 ∧ x5.s.r 0 = x4.s.r 0 ∧ x5.s.r 1 = x4.s.r 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx5, step3, step2]
  obtain ⟨x6, g56, p6, d6, s6, hb6, h6, sp6, k6, good⟩ := hpre P (fun k z hk => at_pc (hPre k z hk) (by simp <;> omega)) x5 p5 f5.1
    (by rw [f5.2.2.2.2.2.2.2.1, f5.2.2.2.2.2.2.2.2]; exact hq)
    (by rw [f5.2.2.2.2.2.1]; exact hPr) (by rw [f5.2.2.2.2.2.2.1]; exact hr)
  have hsr' : ∀ k v, sr k = some v → x6.hb k = v := fun k v hv => by rw [hb6, f5.2.2.1]; exact hsr k v hv
  have hr' : r ≤ (x6.s.m slim).toNat := by rw [s6, f5.2.2.2.2.2.2.1]; exact hr
  obtain ⟨y, gy, py, r1, r0y, ob1, fr1, h7, sp7, k7⟩ := hbody P hEnvB (fun k z hk => at_pc (hBody k z hk) (by simp <;> omega)) x6 p6 good hsr' hr' hob
  obtain ⟨x7, hx7⟩ : ∃ v, v = step3 (I3.base I2.leave) y := ⟨_, rfl⟩
  obtain ⟨x8, hx8⟩ : ∃ v, v = step3 (I3.base I2.ret) x7 := ⟨_, rfl⟩
  have hk7 : y.s.stk = (x4.s.m, x4.s.lr) :: x4.s.stk := by rw [k7, k6, f5.2.2.2.2.1]
  have p7 : x7.s.pc = g + 1 + pre.size + body.size + 1 := by simp [hx7, step3, step2, hk7, py]
  have f7 : x7.s.lr = x4.s.lr ∧ x7.s.m = x4.s.m ∧ x7.s.stk = x4.s.stk ∧ x7.h = y.h ∧ x7.hb = y.hb ∧ x7.sp = y.sp ∧
      x7.s.r = y.s.r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx7, step3, step2, hk7]
  have gz : Steps3 P y x8 := by
    have a1 : Steps3 P y x7 := by rw [hx7]; exact go1 _ _ py (at_pc (hG4 0 _ (by simp)) (by simp <;> omega))
    have a2 : Steps3 P x7 x8 := by rw [hx8]; exact go1 _ _ p7 (at_pc (hG4 1 _ (by simp)) (by simp <;> omega))
    exact a1.trans a2
  refine ⟨x8, g45.trans (g56.trans (gy.trans gz)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hx8, step3, step2, f7.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.2.2, r1]
  · intro j hj
    have := ob1 j hj
    rw [d6, f5.2.2.2.2.2.1] at this
    simpa [hx8, step3, step2, f7.2.2.2.2.1] using this
  · intro k hk hFk
    have := fr1 k (by intro j hj; rw [d6, f5.2.2.2.2.2.1]; exact hk j hj) hFk
    simp [hx8, step3, step2, f7.2.2.2.2.1, this, hb6, f5.2.2.1]
  · simp [hx8, step3, step2, f7.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.1, h7, h6, f5.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.2.1, sp7, sp6, f5.2.2.2.1]
  · simp [hx8, step3, step2, f7.2.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.2.2, r0y, d6, f5.2.2.2.2.2.1]




/-- 呼ばれる側が走って戻ったときの形(スタックの道の呼びの `CE`) -/
def CEfn (sh : Nat) (Fr : Nat → Prop) (r : Nat) (ob : List (BitVec 8)) (u v : HSt) : Prop :=
  v.s.m = u.s.m ∧ v.sp = u.sp ∧ v.s.stk = u.s.stk ∧ v.h = u.h ∧ (v.s.r 1).toNat = r ∧ r ≤ (u.s.r 15).toNat ∧
  (∀ j, j < r * 2 ^ sh → ob[j]? = some (v.hb ((u.s.r 8).toNat + j))) ∧
  (∀ k, (∀ j, j < r * 2 ^ sh → k ≠ (u.s.r 8).toNat + j) → ¬ Fr k → v.hb k = u.hb k) ∧ v.s.r 0 = u.s.r 8

theorem stkItemFn_ok (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (tot rp rl : Nat) (t : Int) (a : Array I3)
    (Wa : Nat → Prop) (htW : ¬ Wa tot) (hrr : rp ≠ rl) (hpt : rp ≠ tot) (hlt : rl ≠ tot)
    (AF : HSt → HSt → Prop) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (stkCntBlk sh tot rp rl t a)[k]? = some z → P[b + k]? = some z) (hpc : x.s.pc = b)
    (hArgs : ∃ u1, Steps3 P x u1 ∧ u1.s.pc = b + a.size ∧ AF x u1)
    (hAF : ∀ x u1, AF x u1 → (∀ j, ¬ Wa j → u1.s.m j = x.s.m j) ∧ u1.h = x.h ∧ u1.hb = x.hb ∧ u1.sp = x.sp ∧ u1.s.stk = x.s.stk)
    (Fr Pr : Nat → Prop) (EnvIn : Array I3 → Nat → Prop) (RQ : W → W → Prop) (pre body : Array I3) (g r : Nat)
    (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8)) (sdest slim : Nat) (Good : HSt → Prop)
    (hpre : ∀ (P : Array I3), (∀ k z, pre[k]? = some z → P[g + 1 + k]? = some z) →
      ∀ x1 : HSt, x1.s.pc = g + 1 → x1.s.m = (fun _ => 0) → RQ (x1.s.r 0) (x1.s.r 1) → Pr (x1.s.r 8).toNat → r ≤ (x1.s.r 15).toNat → ∃ x2 : HSt, Steps3 P x1 x2 ∧ x2.s.pc = g + 1 + pre.size ∧
        x2.s.m sdest = x1.s.r 8 ∧ x2.s.m slim = x1.s.r 15 ∧ x2.hb = x1.hb ∧ x2.h = x1.h ∧ x2.sp = x1.sp ∧
        x2.s.stk = x1.s.stk ∧ Good x2)
    (hbody : ∀ (P : Array I3), EnvOn EnvIn P (g + 1 + pre.size) (g + 1 + pre.size + body.size) → (∀ k z, body[k]? = some z → P[g + 1 + pre.size + k]? = some z) →
      ∀ x2 : HSt, x2.s.pc = g + 1 + pre.size → Good x2 → (∀ k v, sr k = some v → x2.hb k = v) →
        r ≤ (x2.s.m slim).toNat → ob.length = r * 2 ^ sh →
        ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + pre.size + body.size ∧ (y.s.r 1).toNat = r ∧ y.s.r 0 = x2.s.m sdest ∧
          (∀ j, j < r * 2 ^ sh → ob[j]? = some (y.hb ((x2.s.m sdest).toNat + j))) ∧
          (∀ k, (∀ j, j < r * 2 ^ sh → k ≠ (x2.s.m sdest).toNat + j) → ¬ Fr k → y.hb k = x2.hb k) ∧
          y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk)
    (hEnvB : EnvOn EnvIn P (g + 1 + pre.size) (g + 1 + pre.size + body.size))
    (hG : ∀ k z, (fnFrame pre body)[k]? = some z → P[g + k]? = some z)
    (hg : (Int.ofNat (b + a.size + 6) + t).toNat = g) (hob : ob.length = r * 2 ^ sh)
    (hAFq : ∀ u1, AF x u1 → RQ (u1.s.r 0) (u1.s.r 1) ∧ r ≤ (u1.s.r 11).toNat ∧
      Pr (x.sp - stkBytes sh (u1.s.r 11)).toNat ∧ (∀ k v, sr k = some v → u1.hb k = v)) :
    ∃ u1 u v y, Steps3 P x y ∧ y.s.pc = b + (stkCntBlk sh tot rp rl t a).size ∧ AF x u1 ∧
      u = runB (stkPreL sh) u1 ∧ CEfn sh Fr r ob u v ∧
      y.s.m rp = v.s.r 0 ∧ y.s.m rl = v.s.r 1 ∧ y.s.m tot = x.s.m tot + v.s.r 1 ∧
      (∀ j, ¬ Wa j → j ≠ rp → j ≠ rl → j ≠ tot → y.s.m j = x.s.m j) ∧
      (v.s.r 1).toNat ≤ (u1.s.r 11).toNat ∧
      y.h = x.h ∧ y.hb = v.hb ∧ (y.sp = x.sp - stkBytes sh (u1.s.r 11) ∧ y.s.stk = x.s.stk ∧
        u.s.r 8 = x.sp - stkBytes sh (u1.s.r 11) ∧ u.hb = x.hb) := by
  refine stkItem_ok sh hsh tot rp rl t a Wa htW hrr hpt hlt AF (CEfn sh Fr r ob) P b x hP hpc hArgs hAF ?_ ?_
  · intro u1 haf u hu pu h8 h15 h0 h1 hhb
    obtain ⟨hq, hr, hPr, hsr⟩ := hAFq u1 haf
    obtain ⟨x4, hx4⟩ : ∃ v, v = step3 (I3.base (I2.bl t)) u := ⟨_, rfl⟩
    have p4 : x4.s.pc = g := by rw [← hg, ← pu]; simp [hx4, step3, step2]
    have f4 : (∀ j, x4.s.r j = u.s.r j) ∧ x4.hb = u.hb ∧ x4.s.lr = b + a.size + 7 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [hx4, step3, step2, pu]
    obtain ⟨x8, g8, p8, r1, ob1, fr1, m8, h8', sp8, stk8, r0'⟩ := callFn_run sh Fr Pr EnvIn RQ pre body g r ob sr sdest slim Good hpre hbody P hEnvB hG x4 p4
      (by rw [f4.1, f4.1, h0, h1]; exact hq) (by rw [f4.1, h8]; exact hPr) (by rw [f4.1, h15]; exact hr)
      (fun k v hv => by rw [f4.2.1, hhb]; exact hsr k v hv) hob
    have fm : x4.s.m = u.s.m ∧ x4.sp = u.sp ∧ x4.s.stk = u.s.stk ∧ x4.h = u.h := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hx4, step3, step2]
    refine ⟨x8, by rw [← hx4]; exact g8, by rw [p8, f4.2.2], ?_⟩
    refine ⟨by rw [m8, fm.1], by rw [sp8, fm.2.1], by rw [stk8, fm.2.2.1], by rw [h8', fm.2.2.2], r1, by rw [h15]; exact hr, ?_, ?_, by rw [r0', f4.1]⟩
    · intro j hj; have := ob1 j hj; rw [f4.1] at this; exact this
    · intro k hk hF; have := fr1 k (by intro j hj; rw [f4.1]; exact hk j hj) hF; rw [this, f4.2.1]
  · intro u v hce
    obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := hce
    exact ⟨c1, c2, c3, c4, by rw [c5]; exact c6⟩


/-- 呼びのブロックのあとの置き場と `hb` の枠: 新しい `sp` は元の `sp` から `B` バイト下で、足跡 `Fr` の外・出力の置き場の外の `hb` は変わらない -/
def ItemFr (Fr : Nat → Prop) (ob : List (BitVec 8)) (B : Nat) (x y : HSt) : Prop :=
  y.sp.toNat + B = x.sp.toNat ∧ (∀ k, ¬ Fr k → (k < y.sp.toNat ∨ y.sp.toNat + ob.length ≤ k) → y.hb k = x.hb k)

/-- `stkBuild_ok` の `hI`(呼びごとのブロックの契約)を、呼ばれる側の契約(`callFn_run` の仮定)と実引数の列の契約から与える。
呼びの位置 `b` ごとの `bl` の行き先は、配置の仮定 `hg'`(ブロックがある所では `bl` は `g` へ飛ぶ)で言う -/
theorem stkItemFn_hI (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (tot rp rl : Nat) (t : Int) (a : Array I3)
    (Wa : Nat → Prop) (htW : ¬ Wa tot) (hrr : rp ≠ rl) (hpt : rp ≠ tot) (hlt : rl ≠ tot)
    (Inv Inv2 : HSt → Prop) (AF : HSt → HSt → HSt → Prop) (P : Array I3)
    (hArgs : ∀ (b : Nat) (x : HSt), x.s.pc = b → Inv x → (∀ k z, (stkCntBlk sh tot rp rl t a)[k]? = some z → P[b + k]? = some z) →
      ∃ u1, Steps3 P x u1 ∧ u1.s.pc = b + a.size ∧ AF x x u1)
    (hAF : ∀ x u1, AF x x u1 → (∀ j, ¬ Wa j → u1.s.m j = x.s.m j) ∧ u1.h = x.h ∧ u1.hb = x.hb ∧ u1.sp = x.sp ∧ u1.s.stk = x.s.stk)
    (Fr Pr : Nat → Prop) (EnvIn : Array I3 → Nat → Prop) (RQ : W → W → Prop) (pre body : Array I3) (g r : Nat)
    (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8)) (sdest slim : Nat) (Good : HSt → Prop)
    (hpre : ∀ (P : Array I3), (∀ k z, pre[k]? = some z → P[g + 1 + k]? = some z) →
      ∀ x1 : HSt, x1.s.pc = g + 1 → x1.s.m = (fun _ => 0) → RQ (x1.s.r 0) (x1.s.r 1) → Pr (x1.s.r 8).toNat → r ≤ (x1.s.r 15).toNat → ∃ x2 : HSt, Steps3 P x1 x2 ∧ x2.s.pc = g + 1 + pre.size ∧
        x2.s.m sdest = x1.s.r 8 ∧ x2.s.m slim = x1.s.r 15 ∧ x2.hb = x1.hb ∧ x2.h = x1.h ∧ x2.sp = x1.sp ∧
        x2.s.stk = x1.s.stk ∧ Good x2)
    (hbody : ∀ (P : Array I3), EnvOn EnvIn P (g + 1 + pre.size) (g + 1 + pre.size + body.size) → (∀ k z, body[k]? = some z → P[g + 1 + pre.size + k]? = some z) →
      ∀ x2 : HSt, x2.s.pc = g + 1 + pre.size → Good x2 → (∀ k v, sr k = some v → x2.hb k = v) →
        r ≤ (x2.s.m slim).toNat → ob.length = r * 2 ^ sh →
        ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + pre.size + body.size ∧ (y.s.r 1).toNat = r ∧ y.s.r 0 = x2.s.m sdest ∧
          (∀ j, j < r * 2 ^ sh → ob[j]? = some (y.hb ((x2.s.m sdest).toNat + j))) ∧
          (∀ k, (∀ j, j < r * 2 ^ sh → k ≠ (x2.s.m sdest).toNat + j) → ¬ Fr k → y.hb k = x2.hb k) ∧
          y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk)
    (hEnvB : EnvOn EnvIn P (g + 1 + pre.size) (g + 1 + pre.size + body.size))
    (hG : ∀ k z, (fnFrame pre body)[k]? = some z → P[g + k]? = some z)
    (hg' : ∀ b, (∀ k z, (stkCntBlk sh tot rp rl t a)[k]? = some z → P[b + k]? = some z) → (Int.ofNat (b + a.size + 6) + t).toNat = g)
    (hob : ob.length = r * 2 ^ sh) (w : Nat) (hw : 2 ^ sh = w) (hFrB : ∀ p, Pr p → ∀ k, Fr k → k < p)
    (hovf : ∀ x u1, Inv x → AF x x u1 → (u1.s.r 11).toNat * 2 ^ sh + 15 < 2 ^ 64)
    (hroom : ∀ x u1, Inv x → AF x x u1 → (stkBytes sh (u1.s.r 11)).toNat ≤ x.sp.toNat)
    (hAFq : ∀ x u1, Inv x → AF x x u1 → RQ (u1.s.r 0) (u1.s.r 1) ∧ r ≤ (u1.s.r 11).toNat ∧
      Pr (x.sp - stkBytes sh (u1.s.r 11)).toNat ∧ (∀ k v, sr k = some v → u1.hb k = v))
    (hInvP : ∀ x y u1, Inv x → AF x x u1 → ItemOutH w tot Wa ⟨a, rp, rl, t, false, false, 0, 0, false, false, 0, 0⟩ ob x y →
      ItemFr Fr ob (stkBytes sh (u1.s.r 11)).toNat x y → Inv2 y) :
    ∀ (b : Nat) (x : HSt), x.s.pc = b → Inv x →
      (∀ k z, (SItem.blk sh tot ⟨a, rp, rl, t, false, false, 0, 0, false, false, 0, 0⟩)[k]? = some z → P[b + k]? = some z) →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + (SItem.blk sh tot ⟨a, rp, rl, t, false, false, 0, 0, false, false, 0, 0⟩).size ∧ ItemOutH w tot Wa ⟨a, rp, rl, t, false, false, 0, 0, false, false, 0, 0⟩ ob x y ∧ Inv2 y := by
  intro b x hpc hinv hP
  obtain ⟨u1, g1, p1, haf⟩ := hArgs b x hpc hinv hP
  obtain ⟨u1', u, v, y, gy, py, haf', hu, hce, hrp, hrl, htt, hoth, hle, hh, hhb, hsp, hstk, hu8, hub⟩ := stkItemFn_ok sh hsh tot rp rl t a Wa htW hrr hpt hlt
    (fun x' u1' => AF x' x' u1') P b x hP hpc ⟨u1, g1, p1, haf⟩ hAF Fr Pr EnvIn RQ pre body g r ob sr sdest slim Good hpre hbody hEnvB hG (hg' b hP) hob
    (fun u1'' h => hAFq x u1'' hinv h)
  have hio : ItemOut tot Wa ⟨a, rp, rl, t, false, false, 0, 0, false, false, 0, 0⟩ x y := ⟨by rw [htt, SItem.vl_cell y.s.m ⟨a, rp, rl, t, false, false, 0, 0, false, false, 0, 0⟩ rfl, hrl], hoth, hh, hstk, fun h => absurd h (by simp)⟩
  obtain ⟨cm, csp, cstk, ch, c5, c6, cob, cfr, cr0⟩ := hce
  obtain ⟨-, hr', hPr', -⟩ := hAFq x u1' hinv haf'
  have hbyt := stkBytes_ge sh hsh (u1'.s.r 11) (hovf x u1' hinv haf')
  have hlenb : r * 2 ^ sh ≤ (stkBytes sh (u1'.s.r 11)).toNat := Nat.le_trans (Nat.mul_le_mul_right _ hr') hbyt
  have hroom' := hroom x u1' hinv haf'
  have ysp : y.sp.toNat = x.sp.toNat - (stkBytes sh (u1'.s.r 11)).toNat := by
    rw [hsp, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hroom')]
  have hu8y : u.s.r 8 = y.sp := hu8.trans hsp.symm
  have hioH : ItemOutH w tot Wa ⟨a, rp, rl, t, false, false, 0, 0, false, false, 0, 0⟩ ob x y := by
    refine ⟨hio, ?_, ?_, ?_, ?_, ?_⟩
    · show y.s.m rp = y.sp
      rw [hrp, cr0, hu8y]
    · show ob.length = (y.s.m rl).toNat * w
      rw [hrl, c5, hob, hw]
    · intro j hj
      have hj' : j < r * 2 ^ sh := by rw [← hob]; exact hj
      rw [hhb, ← hu8y]; exact cob j hj'
    · show y.sp.toNat + ob.length ≤ x.sp.toNat
      omega
    · intro k hk
      rw [hhb]
      have := cfr k (fun j hj => by rw [hu8y]; omega) (fun hF => by
        have := hFrB _ hPr' k hF
        rw [← hsp] at this
        omega)
      rw [this, hub]
  have hfr : ItemFr Fr ob (stkBytes sh (u1'.s.r 11)).toNat x y := by
    refine ⟨by omega, ?_⟩
    intro k hF hk
    have := cfr k (fun j hj => by rw [hu8y]; omega) hF
    rw [hhb, this, hub]
  exact ⟨y, gy, py, hioH, hInvP x y u1' hinv haf' hioH hfr⟩

/-! ### 検査入りの上界の計算(`emit_slot`)

実 asm: `mov x11,#0; mov x16,#0` のあと、器ごとに `ldr x9,[e]; mov x10,#d; umulh x12,x9,x10; cbnz x12,F; mul x9,x9,x10; adds x11,x11,x9; b.cs F`、
最後に `lsr x9,x11,#40; cbnz x9,F`。`F` は `bl` の後ろの `!_` の置き場(`mov x0,#0; mov x1,#0`)。
検査が通る(積も和も溢れず、上界が 2^40 未満)間は、検査なしの `x11 = ringW ...` と同じ走りになる(`bndG_run`・`bndL_ok`・`boundL_ok`)。
溢れて `F` へ飛ぶ側の意味はここでは扱わない(仮定で除く)。 -/

def bndG (e d f1 f2 : Nat) : List I3 :=
  [bb (I.ldr 9 e), bb (I.movi 10 d), I3.umulh 12 9 10, I3.cbnzF 12 f1, bb (I.mul 9 9 10), I3.addsC 11 11 9, I3.bhs f2]

theorem umulh_zero (a b : W) (h : a.toNat * b.toNat < 2 ^ 64) : BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) = (0 : W) := by
  rw [Nat.div_eq_of_lt h]; rfl

theorem bndG_run (e d f1 f2 : Nat) (y : HSt) (hd : d < 2 ^ 63)
    (h1 : (y.s.m e).toNat * d < 2 ^ 64) (h2 : (y.s.r 11).toNat + (y.s.m e).toNat * d < 2 ^ 64) :
    (runB (bndG e d f1 f2) y).s.pc = y.s.pc + 7 ∧ (runB (bndG e d f1 f2) y).s.r 11 = y.s.r 11 + y.s.m e * BitVec.ofInt 64 d ∧
    (runB (bndG e d f1 f2) y).s.m = y.s.m ∧ (runB (bndG e d f1 f2) y).sp = y.sp ∧ (runB (bndG e d f1 f2) y).h = y.h ∧
    (runB (bndG e d f1 f2) y).hb = y.hb ∧ (runB (bndG e d f1 f2) y).s.lr = y.s.lr ∧ (runB (bndG e d f1 f2) y).s.stk = y.s.stk ∧
    (runB (bndG e d f1 f2) y).s.r 0 = y.s.r 0 ∧ (runB (bndG e d f1 f2) y).s.r 1 = y.s.r 1 ∧
    (∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → (runB (bndG e d f1 f2) y).s.r j = y.s.r j) := by
  have hdo : (BitVec.ofInt 64 (d : Int)).toNat = d := by
    simp [BitVec.toNat_ofInt]; omega
  have hu : BitVec.ofNat 64 ((y.s.m e).toNat * (BitVec.ofInt 64 (d : Int)).toNat / 2 ^ 64) = (0 : W) := umulh_zero _ _ (by rw [hdo]; exact h1)
  have hmul : (y.s.m e * BitVec.ofInt 64 (d : Int)).toNat = (y.s.m e).toNat * d := by
    rw [BitVec.toNat_mul, hdo]; exact Nat.mod_eq_of_lt h1
  have hc : ¬ (2 ^ 64 ≤ (y.s.m e * BitVec.ofInt 64 (d : Int)).toNat + (y.s.r 11).toNat) := by
    rw [hmul]; omega
  have hdm : d % 18446744073709551616 = d := Nat.mod_eq_of_lt (by omega)
  have hu2 : BitVec.ofNat 64 ((y.s.m e).toNat * d / 18446744073709551616) = (0 : W) := by
    have := hu; rw [hdo] at this; simpa using this
  have hm2 : (y.s.m e).toNat * d % 18446744073709551616 = (y.s.m e).toNat * d := Nat.mod_eq_of_lt h1
  have hc3 : ¬ (18446744073709551616 ≤ (y.s.r 11).toNat + (y.s.m e).toNat * d) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro j h9 h10 h11 h12; simp [runB, bndG, bb, step3, step2, step, St.set, hdm, hu2, hm2, hc3, h9, h10, h11, h12])
    | simp [runB, bndG, bb, step3, step2, step, St.set, hdm, hu2, hm2, hc3]

theorem bndG_steps (e d f1 f2 : Nat) (P : Array I3) (b : Nat) (y : HSt) (hd : d < 2 ^ 63)
    (h1 : (y.s.m e).toNat * d < 2 ^ 64) (h2 : (y.s.r 11).toNat + (y.s.m e).toNat * d < 2 ^ 64)
    (hP : ∀ k z, (bndG e d f1 f2)[k]? = some z → P[b + k]? = some z) (hpc : y.s.pc = b) :
    Steps3 P y (runB (bndG e d f1 f2) y) := by
  have hdo : (BitVec.ofInt 64 (d : Int)).toNat = d := by
    simp [BitVec.toNat_ofInt]; omega
  have hdm : d % 18446744073709551616 = d := Nat.mod_eq_of_lt (by omega)
  have hu2 : BitVec.ofNat 64 ((y.s.m e).toNat * d / 18446744073709551616) = (0 : W) := by
    have := umulh_zero (y.s.m e) (BitVec.ofInt 64 (d : Int)) (by rw [hdo]; exact h1); rw [hdo] at this; simpa using this
  have hm2 : (y.s.m e).toNat * d % 18446744073709551616 = (y.s.m e).toNat * d := Nat.mod_eq_of_lt h1
  have hc3 : ¬ (18446744073709551616 ≤ (y.s.r 11).toNat + (y.s.m e).toNat * d) := by omega
  refine (seqD_ok P (bndG e d f1 f2) b y ?_ hP hpc).1
  intro k hk
  have : k < 7 := by simpa [bndG] using hk
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  all_goals simp [runB, bndG, bb, step3, step2, step, St.set, hdm, hu2, hm2, hc3, hpc]


/-- 検査入りの上界の計算の本体: 器ごとの 7 命令 + 最後の `lsr x9,x11,#40; cbnz x9,F`(`F` は `bl` の後の `!_` の置き場) -/
def bndL (d : Nat) : List Nat → List I3
  | [] => [I3.lsrI 9 11 40, I3.cbnzF 9 9]
  | e :: es => bndG e d (4 + (7 * es.length + 10)) (1 + (7 * es.length + 10)) ++ bndL d es

def boundL (d : Nat) (els : List Nat) : List I3 := bb (I.movi 11 0) :: bb (I.movi 16 0) :: bndL d els

theorem bndL_len (d : Nat) : ∀ els : List Nat, (bndL d els).length = 7 * els.length + 2 := by
  intro els; induction els with
  | nil => rfl
  | cons e es ih => simp [bndL, bndG, ih]; omega

theorem bndL_ok (d : Nat) (hd : d < 2 ^ 40) : ∀ (els : List Nat) (P : Array I3) (b : Nat) (y : HSt),
    (∀ k z, (bndL d els)[k]? = some z → P[b + k]? = some z) → y.s.pc = b →
    (y.s.r 11).toNat + d * (els.map (fun e => (y.s.m e).toNat)).sum < 2 ^ 40 →
    ∃ z, Steps3 P y z ∧ z.s.pc = b + (7 * els.length + 2) ∧ z.s.r 11 = ringW y.s.m d els (y.s.r 11) ∧
      z.s.m = y.s.m ∧ z.sp = y.sp ∧ z.h = y.h ∧ z.hb = y.hb ∧ z.s.lr = y.s.lr ∧ z.s.stk = y.s.stk ∧
      z.s.r 0 = y.s.r 0 ∧ z.s.r 1 = y.s.r 1 ∧ (∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → z.s.r j = y.s.r j) := by
  intro els
  induction els with
  | nil =>
    intro P b y hP hpc hg
    have hr : (y.s.r 11).toNat < 2 ^ 40 := by simpa using hg
    have h9 : (y.s.r 11 >>> 40) = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp; omega
    refine ⟨runB (bndL d []) y, ?_, ?_⟩
    · refine (seqD_ok P (bndL d []) b y ?_ hP hpc).1
      intro k hk
      have : k < 2 := by simpa [bndL] using hk
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      all_goals simp [runB, bndL, bb, step3, step2, step, St.set, h9, hpc]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (intro j hj9 hj10 hj11 hj12; simp [runB, bndL, bb, step3, step2, step, St.set, h9, hpc, ringW, hj9])
        | simp [runB, bndL, bb, step3, step2, step, St.set, h9, hpc, ringW]
  | cons e es ih =>
    intro P b y hP hpc hg
    have hsum : ((e :: es).map (fun e => (y.s.m e).toNat)).sum = (y.s.m e).toNat + (es.map (fun e => (y.s.m e).toNat)).sum := by simp
    rw [hsum] at hg
    have hd63 : d < 2 ^ 63 := by
      have : (2:Nat) ^ 40 < 2 ^ 63 := by decide
      omega
    have hx : d * ((y.s.m e).toNat + (es.map (fun e => (y.s.m e).toNat)).sum) = (y.s.m e).toNat * d + d * (es.map (fun e => (y.s.m e).toNat)).sum := by
      rw [Nat.mul_add, Nat.mul_comm d (y.s.m e).toNat]
    have h40 : (2:Nat) ^ 40 < 2 ^ 64 := by decide
    rw [hx] at hg
    have h1 : (y.s.m e).toNat * d < 2 ^ 64 := by omega
    have h2 : (y.s.r 11).toNat + (y.s.m e).toNat * d < 2 ^ 64 := by omega
    have hPb : ∀ k z, (bndG e d (4 + (7 * es.length + 10)) (1 + (7 * es.length + 10)))[k]? = some z → P[b + k]? = some z := by
      intro k z hk
      apply hP k z
      simp only [bndL]
      rw [List.getElem?_append_left (by obtain ⟨hk', _⟩ := List.getElem?_eq_some_iff.mp hk; exact hk')]; exact hk
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11g⟩ := bndG_run e d (4 + (7 * es.length + 10)) (1 + (7 * es.length + 10)) y hd63 h1 h2
    have gb := bndG_steps e d (4 + (7 * es.length + 10)) (1 + (7 * es.length + 10)) P b y hd63 h1 h2 hPb hpc
    obtain ⟨y1, hy1⟩ : ∃ y1, y1 = runB (bndG e d (4 + (7 * es.length + 10)) (1 + (7 * es.length + 10))) y := ⟨_, rfl⟩
    rw [← hy1] at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11g gb
    have hmul : (y.s.m e * BitVec.ofInt 64 (d : Int)).toNat = (y.s.m e).toNat * d := by
      have hdo : (BitVec.ofInt 64 (d : Int)).toNat = d := by simp [BitVec.toNat_ofInt]; omega
      rw [BitVec.toNat_mul, hdo]; exact Nat.mod_eq_of_lt h1
    have hr11 : (y1.s.r 11).toNat = (y.s.r 11).toNat + (y.s.m e).toNat * d := by
      rw [r2, BitVec.toNat_add, hmul]; exact Nat.mod_eq_of_lt h2
    obtain ⟨z, gz, pz, z11, zm, zsp, zh, zhb, zlr, zstk, z0, z1, zrj⟩ := ih P (b + 7) y1
      (fun k z hk => by
        have := hP (7 + k) z (by
          simp only [bndL]
          rw [List.getElem?_append_right (by simp [bndG])]; simpa [bndG] using hk)
        simpa [Nat.add_assoc, Nat.add_comm 7 k, Nat.add_left_comm] using this)
      (by rw [r1, hpc])
      (by rw [hr11, r3]; omega)
    refine ⟨z, gb.trans gz, by rw [pz]; simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [z11, r3]; simp only [ringW]; rw [r2]
    · rw [zm, r3]
    · rw [zsp, r4]
    · rw [zh, r5]
    · rw [zhb, r6]
    · rw [zlr, r7]
    · rw [zstk, r8]
    · rw [z0, r9]
    · rw [z1, r10]
    · intro j h9 h10 h11 h12; rw [zrj j h9 h10 h11 h12, r11g j h9 h10 h11 h12]

theorem boundL_len (d : Nat) (els : List Nat) : (boundL d els).length = 7 * els.length + 4 := by
  simp [boundL, bndL_len]

theorem boundL_ok (P : Array I3) (b : Nat) (d : Nat) (els : List Nat) (hd : d < 2 ^ 40)
    (hP : ∀ k z, (boundL d els)[k]? = some z → P[b + k]? = some z)
    (x : HSt) (hpc : x.s.pc = b) (hg : d * (els.map (fun e => (x.s.m e).toNat)).sum < 2 ^ 40) :
    ∃ z, Steps3 P x z ∧ z.s.pc = b + (7 * els.length + 4) ∧
      z.s.r 11 = ringW x.s.m d els 0 ∧
      z.s.m = x.s.m ∧ z.sp = x.sp ∧ z.h = x.h ∧ z.hb = x.hb ∧ z.s.lr = x.s.lr ∧ z.s.stk = x.s.stk ∧
      z.s.r 0 = x.s.r 0 ∧ z.s.r 1 = x.s.r 1 := by
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = runB [bb (I.movi 11 0), bb (I.movi 16 0)] x := ⟨_, rfl⟩
  have hl : ∀ i ∈ [bb (I.movi 11 0), bb (I.movi 16 0)], ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
    intro i hi y; simp at hi; rcases hi with rfl | rfl <;> simp [bb, step3, step2, step, St.set]
  obtain ⟨g1, p1⟩ := seq_ok P [bb (I.movi 11 0), bb (I.movi 16 0)] b x (fun k z hk => by
      apply hP k z; simp only [boundL]
      match k, hk with
      | 0, hk => simpa using hk
      | 1, hk => simpa using hk
      | k + 2, hk => simp at hk) hl hpc
  rw [← hx2] at g1 p1
  have e11 : x2.s.r 11 = 0 := by rw [hx2]; simp [runB, bb, step3, step2, step, St.set]
  have em : x2.s.m = x.s.m := by rw [hx2]; simp [runB, bb, step3, step2, step, St.set]
  have e0 : x2.s.r 0 = x.s.r 0 := by rw [hx2]; simp [runB, bb, step3, step2, step, St.set]
  have e1 : x2.s.r 1 = x.s.r 1 := by rw [hx2]; simp [runB, bb, step3, step2, step, St.set]
  have esp : x2.sp = x.sp := by rw [hx2]; simp [runB, bb, step3, step2, step, St.set]
  have eh : x2.h = x.h := by rw [hx2]; simp [runB, bb, step3, step2, step, St.set]
  have ehb : x2.hb = x.hb := by rw [hx2]; simp [runB, bb, step3, step2, step, St.set]
  have elr : x2.s.lr = x.s.lr := by rw [hx2]; simp [runB, bb, step3, step2, step, St.set]
  have estk : x2.s.stk = x.s.stk := by rw [hx2]; simp [runB, bb, step3, step2, step, St.set]
  obtain ⟨z, g2, p2, z11, zm, zsp, zh, zhb, zlr, zstk, z0, z1, -⟩ := bndL_ok d hd els P (b + 2) x2
    (fun k z hk => by
      have := hP (2 + k) z (by simp only [boundL]; rw [show 2 + k = k + 1 + 1 by omega]; simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 2 k] using this)
    (by simpa using p1)
    (by rw [e11, em]; simpa using hg)
  refine ⟨z, g1.trans g2, by rw [p2]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [z11, e11, em]
  · rw [zm, em]
  · rw [zsp, esp]
  · rw [zh, eh]
  · rw [zhb, ehb]
  · rw [zlr, elr]
  · rw [zstk, estk]
  · rw [z0, e0]
  · rw [z1, e1]

theorem ringW_congr (m m' : Nat → W) (d : Nat) : ∀ (els : List Nat) (a : W), (∀ e ∈ els, m' e = m e) → ringW m' d els a = ringW m d els a := by
  intro els
  induction els with
  | nil => intro a _; rfl
  | cons e es ih =>
      intro a h
      simp only [ringW]
      rw [h e List.mem_cons_self]
      exact ih _ (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- スタックの道の 1 つの呼びの「実引数の列 + 上界」(`argsCode` ++ `boundL`)を走らせた結果の形(`stkItem_ok` の `AF`)。
上界は、実引数の列が書いた一時セル(`u = x の p`・`v = x の q`)を含む走り終わりのメモリで数える -/
def ArgsAF (u v d : Nat) (els : List Nat) (p q : Nat) (x u1 : HSt) : Prop :=
  u1.s.r 0 = x.s.m p ∧ u1.s.r 1 = x.s.m q ∧ u1.s.m u = x.s.m p ∧ u1.s.m v = x.s.m q ∧
  u1.s.r 11 = ringW u1.s.m d els 0 ∧
  (∀ j, ¬ (j = u ∨ j = v) → u1.s.m j = x.s.m j) ∧ u1.h = x.h ∧ u1.hb = x.hb ∧ u1.sp = x.sp ∧ u1.s.stk = x.s.stk

/-- `ArgsAF` の走り終わりのメモリを、`x` のメモリと一時セルの値で書いたもの(`u`・`v` に `x の p`・`x の q`) -/
def mEff (p q u v : Nat) (x : HSt) (j : Nat) : W := if j = u then x.s.m p else if j = v then x.s.m q else x.s.m j

theorem stkArgs_ok (p q u v d : Nat) (els : List Nat) (huv : u ≠ v) (P : Array I3) (b : Nat)
    (hP : ∀ k z, (argsCode p q u v ++ (boundL d els).toArray)[k]? = some z → P[b + k]? = some z)
    (x : HSt) (hpc : x.s.pc = b) (hd : d < 2 ^ 40)
    (hg : d * (els.map (fun e => (mEff p q u v x e).toNat)).sum < 2 ^ 40) :
    ∃ u1, Steps3 P x u1 ∧ u1.s.pc = b + (argsCode p q u v ++ (boundL d els).toArray).size ∧ ArgsAF u v d els p q x u1 := by
  obtain ⟨hP1, hP2⟩ := hP_split hP
  obtain ⟨x', g1, p1, m1, h1, hb1, sp1, stk1, r0, r1, mu, mv⟩ := argsMem_ok p q u v huv P b hP1 x hpc
  have hmx : ∀ j, x'.s.m j = mEff p q u v x j := by
    intro j; unfold mEff
    by_cases h1' : j = u
    · subst h1'; simp [mu]
    · by_cases h2 : j = v
      · subst h2; simp [h1', mv]
      · simp [h1', h2]; exact m1 j h1' h2
  obtain ⟨z, g2, p2, r11, zm, zsp, zh, zhb, -, zstk, zr0, zr1⟩ := boundL_ok P (b + (argsCode p q u v).size) d els hd
    (fun k z hk => by
      exact hP2 k z (by simpa using hk)) x' p1 (by simpa [hmx] using hg)
  refine ⟨z, g1.trans g2, ?_, ?_⟩
  · rw [p2]; simp [boundL_len]; omega
  · refine ⟨by rw [zr0, r0], by rw [zr1, r1], by rw [zm, mu], by rw [zm, mv], by rw [r11, zm], ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; rw [zm]; exact m1 j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))
    · rw [zh, h1]
    · rw [zhb, hb1]
    · rw [zsp, sp1]
    · rw [zstk, stk1]

theorem ArgsAF_mem (u v d p q : Nat) (els : List Nat) (huv : u ≠ v) (x u1 : HSt) (h : ArgsAF u v d els p q x u1) :
    ∀ j, u1.s.m j = mEff p q u v x j := by
  obtain ⟨-, -, mu, mv, -, mo, -⟩ := h
  intro j
  unfold mEff
  by_cases h1 : j = u
  · subst h1; simp [mu]
  · by_cases h2 : j = v
    · subst h2; simp [h1, mv]
    · simp [h1, h2]; exact mo j (by simp [h1, h2])

theorem ArgsAF_r11 (u v d p q : Nat) (els : List Nat) (huv : u ≠ v) (x u1 : HSt) (h : ArgsAF u v d els p q x u1) :
    u1.s.r 11 = ringW (mEff p q u v x) d els 0 := by
  have hm := ArgsAF_mem u v d p q els huv x u1 h
  obtain ⟨-, -, -, -, a11, -⟩ := h
  rw [a11]; exact ringW_congr (mEff p q u v x) u1.s.m d els 0 (fun e _ => hm e)

/-- `stkItemFn_hI` の `hAFq`(`RQ`・`r ≤ x11`・置き場のアドレスの条件・`hb` の条件)を、`ArgsAF`(実引数の列 + 上界の走り終わり)から与える。
`x11 = ringW(走り終わりのメモリ) d els 0 = d × Σ 長さ` は、64 bit で溢れない仮定 `d × Σ < 2^50` のもとで自然数の和と等しく、`r` 以上であることを仮定 `hlen` で言う -/
theorem argsAF_hAFq (u v d p q : Nat) (els : List Nat) (huv : u ≠ v) (RQ : W → W → Prop) (Pr : Nat → Prop)
    (sr : Nat → Option (BitVec 8)) (sh r : Nat) (Inv : HSt → Prop) (hd : d < 2 ^ 50)
    (hRQ : ∀ x, Inv x → RQ (x.s.m p) (x.s.m q))
    (hlen : ∀ x, Inv x → r ≤ d * (els.map (fun e => (mEff p q u v x e).toNat)).sum ∧
      d * (els.map (fun e => (mEff p q u v x e).toNat)).sum < 2 ^ 50)
    (hPr : ∀ x, Inv x → Pr (x.sp - stkBytes sh (ringW (mEff p q u v x) d els 0)).toNat)
    (hsr : ∀ x, Inv x → ∀ k v', sr k = some v' → x.hb k = v') :
    ∀ x u1, Inv x → ArgsAF u v d els p q x u1 →
      RQ (u1.s.r 0) (u1.s.r 1) ∧ r ≤ (u1.s.r 11).toNat ∧
      Pr (x.sp - stkBytes sh (u1.s.r 11)).toNat ∧ (∀ k v', sr k = some v' → u1.hb k = v') := by
  intro x u1 hinv haf
  have hm := ArgsAF_mem u v d p q els huv x u1 haf
  obtain ⟨a0, a1, -, -, a11, -, -, hb, -, -⟩ := haf
  have e11 : u1.s.r 11 = ringW (mEff p q u v x) d els 0 := by
    rw [a11]; exact ringW_congr (mEff p q u v x) u1.s.m d els 0 (fun e _ => hm e)
  obtain ⟨hr, hb2⟩ := hlen x hinv
  refine ⟨by rw [a0, a1]; exact hRQ x hinv, ?_, by rw [e11]; exact hPr x hinv, ?_⟩
  · rw [e11, ringW_nat (mEff p q u v x) d hd els 0 (by simpa using hb2)]; simpa using hr
  · intro k v' hk; rw [hb]; exact hsr x hinv k v' hk

/-- 具体の命令(`argsCode` ++ `boundL`)から `stkBuild_ok` の `hI` を与える: `stkItemFn_hI` の `AF` を `ArgsAF` にし、`hArgs`(`stkArgs_ok`)・`hAF`・`hAFq`(`argsAF_hAFq`)を埋めたもの -/
theorem stkItemArgs_hI (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (tot rp rl : Nat) (t : Int) (p q u v d : Nat) (els : List Nat) (huv : u ≠ v) (htu : tot ≠ u) (htv : tot ≠ v)
    (hrr : rp ≠ rl) (hpt : rp ≠ tot) (hlt : rl ≠ tot)
    (Inv Inv2 : HSt → Prop) (P : Array I3)
    (Fr Pr : Nat → Prop) (EnvIn : Array I3 → Nat → Prop) (RQ : W → W → Prop) (pre body : Array I3) (g r : Nat)
    (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8)) (sdest slim : Nat) (Good : HSt → Prop)
    (hpre : ∀ (P : Array I3), (∀ k z, pre[k]? = some z → P[g + 1 + k]? = some z) →
      ∀ x1 : HSt, x1.s.pc = g + 1 → x1.s.m = (fun _ => 0) → RQ (x1.s.r 0) (x1.s.r 1) → Pr (x1.s.r 8).toNat → r ≤ (x1.s.r 15).toNat → ∃ x2 : HSt, Steps3 P x1 x2 ∧ x2.s.pc = g + 1 + pre.size ∧
        x2.s.m sdest = x1.s.r 8 ∧ x2.s.m slim = x1.s.r 15 ∧ x2.hb = x1.hb ∧ x2.h = x1.h ∧ x2.sp = x1.sp ∧
        x2.s.stk = x1.s.stk ∧ Good x2)
    (hbody : ∀ (P : Array I3), EnvOn EnvIn P (g + 1 + pre.size) (g + 1 + pre.size + body.size) → (∀ k z, body[k]? = some z → P[g + 1 + pre.size + k]? = some z) →
      ∀ x2 : HSt, x2.s.pc = g + 1 + pre.size → Good x2 → (∀ k v, sr k = some v → x2.hb k = v) →
        r ≤ (x2.s.m slim).toNat → ob.length = r * 2 ^ sh →
        ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + pre.size + body.size ∧ (y.s.r 1).toNat = r ∧ y.s.r 0 = x2.s.m sdest ∧
          (∀ j, j < r * 2 ^ sh → ob[j]? = some (y.hb ((x2.s.m sdest).toNat + j))) ∧
          (∀ k, (∀ j, j < r * 2 ^ sh → k ≠ (x2.s.m sdest).toNat + j) → ¬ Fr k → y.hb k = x2.hb k) ∧
          y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk)
    (hEnvB : EnvOn EnvIn P (g + 1 + pre.size) (g + 1 + pre.size + body.size))
    (hG : ∀ k z, (fnFrame pre body)[k]? = some z → P[g + k]? = some z)
    (hg' : ∀ b, (∀ k z, (stkCntBlk sh tot rp rl t (argsCode p q u v ++ (boundL d els).toArray))[k]? = some z → P[b + k]? = some z) → (Int.ofNat (b + (argsCode p q u v ++ (boundL d els).toArray).size + 6) + t).toNat = g)
    (hob : ob.length = r * 2 ^ sh) (w : Nat) (hw : 2 ^ sh = w) (hFrB : ∀ p, Pr p → ∀ k, Fr k → k < p)
    (hovf : ∀ x, Inv x → (ringW (mEff p q u v x) d els 0).toNat * 2 ^ sh + 15 < 2 ^ 64)
    (hroom : ∀ x, Inv x → (stkBytes sh (ringW (mEff p q u v x) d els 0)).toNat ≤ x.sp.toNat)
    (hd : d < 2 ^ 40)
    (hRQ : ∀ x, Inv x → RQ (x.s.m p) (x.s.m q))
    (hlen : ∀ x, Inv x → r ≤ d * (els.map (fun e => (mEff p q u v x e).toNat)).sum ∧
      d * (els.map (fun e => (mEff p q u v x e).toNat)).sum < 2 ^ 40)
    (hPr : ∀ x, Inv x → Pr (x.sp - stkBytes sh (ringW (mEff p q u v x) d els 0)).toNat)
    (hsr : ∀ x, Inv x → ∀ k v', sr k = some v' → x.hb k = v')
    (hInvP : ∀ x y, Inv x → ItemOutH w tot (fun j => j = u ∨ j = v) ⟨argsCode p q u v ++ (boundL d els).toArray, rp, rl, t, false, false, 0, 0, false, false, 0, 0⟩ ob x y →
      ItemFr Fr ob (stkBytes sh (ringW (mEff p q u v x) d els 0)).toNat x y → Inv2 y) :
    ∀ (b : Nat) (x : HSt), x.s.pc = b → Inv x →
      (∀ k z, (SItem.blk sh tot ⟨argsCode p q u v ++ (boundL d els).toArray, rp, rl, t, false, false, 0, 0, false, false, 0, 0⟩)[k]? = some z → P[b + k]? = some z) →
      ∃ y, Steps3 P x y ∧ y.s.pc = b + (SItem.blk sh tot ⟨argsCode p q u v ++ (boundL d els).toArray, rp, rl, t, false, false, 0, 0, false, false, 0, 0⟩).size ∧ ItemOutH w tot (fun j => j = u ∨ j = v) ⟨argsCode p q u v ++ (boundL d els).toArray, rp, rl, t, false, false, 0, 0, false, false, 0, 0⟩ ob x y ∧ Inv2 y := by
  have hP0 := stkItemFn_hI sh hsh tot rp rl t (argsCode p q u v ++ (boundL d els).toArray) (fun j => j = u ∨ j = v)
    (by rintro (h | h); exact htu h; exact htv h) hrr hpt hlt Inv Inv2 (fun x _ u1 => ArgsAF u v d els p q x u1) P
    (fun b x hpc hinv hP => by
      obtain ⟨hPa, -⟩ := hP_split hP
      exact stkArgs_ok p q u v d els huv P b hPa x hpc hd (hlen x hinv).2)
    (fun x u1 h => by
      obtain ⟨-, -, -, -, -, mo, hh, hhb, hsp, hstk⟩ := h
      exact ⟨fun j hj => mo j hj, hh, hhb, hsp, hstk⟩)
    Fr Pr EnvIn RQ pre body g r ob sr sdest slim Good hpre hbody hEnvB hG hg' hob w hw hFrB
    (fun x u1 hinv h => by rw [ArgsAF_r11 u v d p q els huv x u1 h]; exact hovf x hinv)
    (fun x u1 hinv h => by rw [ArgsAF_r11 u v d p q els huv x u1 h]; exact hroom x hinv)
    (fun x u1 hinv h => argsAF_hAFq u v d p q els huv RQ Pr sr sh r Inv (by omega) hRQ (fun x hx => ⟨(hlen x hx).1, Nat.lt_trans (hlen x hx).2 (by decide)⟩) hPr hsr x u1 hinv h)
    (fun x y u1 hinv h hout hfr => hInvP x y hinv hout (by rw [ArgsAF_r11 u v d p q els huv x u1 h] at hfr; exact hfr))
  exact hP0

#print axioms argsAF_hAFq

/-- 鎖の先頭の段 `x` の本体の呼びの契約(`callChain_ok` の途中の形): 呼びは次の段を呼ぶ `CallOkT`(次の段がなければ呼びは無い) -/
theorem chain_hCO (sh : Nat) (V0 V1 : W) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (rest : List NLv) (x : NLv) (hC : ChainOk sh V0 V1 (x :: rest)) :
    ∀ it ∈ x.items, CallOkT sh x.scur x.cap (FrC rest) (fun j => j = x.u2 ∨ j = x.v2) (fun k => k = x.a ∨ k = x.l)
      (fun k => if k = x.a then V0 else if k = x.l then V1 else 0) (EnvOf sh x rest) (PrC sh rest) it := by
  intro it hit'
  cases rest with
  | nil =>
    obtain ⟨hx, -, hnc⟩ := hC
    cases it with
    | call cl r ob' sr' => exact absurd hit' (hnc cl r ob' sr')
    | _ => trivial
  | cons y rest' =>
    obtain ⟨hx, hrest, hcalls, hlink⟩ := hC
    have hus : x.scur ≠ x.u2 ∧ x.scur ≠ x.v2 := ⟨fun h => (hx.hTmb x.u2 (Or.inl rfl)).2.1 h.symm, fun h => (hx.hTmb x.v2 (Or.inr rfl)).2.1 h.symm⟩
    have huc : x.cap ≠ x.u2 ∧ x.cap ≠ x.v2 := ⟨fun h => (hx.hTmb x.u2 (Or.inl rfl)).2.2.2.2.1 h.symm, fun h => (hx.hTmb x.v2 (Or.inr rfl)).2.2.2.2.1 h.symm⟩
    cases it with
    | call cl r ob' sr' =>
      obtain ⟨h1, h2, h3, h4⟩ := hcalls cl r ob' sr' hit'
      subst h1; subst h2
      exact callChain_ok sh V0 V1 hsh rest' y hrest (argsCode x.a x.l x.u2 x.v2) x.scur x.cap (fun j => j = x.u2 ∨ j = x.v2) (fun k => k = x.a ∨ k = x.l)
        (fun k => if k = x.a then V0 else if k = x.l then V1 else 0)
        (fun h => h.elim (fun h' => hus.1 h') (fun h' => hus.2 h')) (fun h => h.elim (fun h' => huc.1 h') (fun h' => huc.2 h')) x.mt x.mg
        (fun P b hP x0 hpc hS => argsQ_hargs x.a x.l x.u2 x.v2 V0 V1 hx.hal hx.huv2 P b hP x0 hpc hS) ob' sr' h3 h4 hlink
    | _ => trivial


/-- 鎖の段の呼ばれた直後の良い状態(`callNestQ_ok` の `Good`) -/
def NGood (sh : Nat) (V0 V1 : W) (x : NLv) (Frin Prin : Nat → Prop) : HSt → Prop :=
  fun x2 => (NestPr sh Frin Prin x.items (x2.s.m x.sdest).toNat ∧ tw x.items ≤ (x2.s.m x.slim).toNat) ∧
    ∀ k, (k = x.a ∨ k = x.l) → x2.s.m k = (if k = x.a then V0 else if k = x.l then V1 else 0)

/-- 置き場を取る道の呼ばれる側の契約(`stkItemFn_hI`・`stkItemArgs_hI` の `hpre`・`hbody`)を、鎖の 1 段 `x` から導く。
`callNestQ_ok` の本体の契約を、`x0 = x8`(出力の置き場)つきで言い直したもの -/
theorem nlvStk_ok (sh : Nat) (V0 V1 : W) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (x : NLv)
    (Frin : Nat → Prop) (Envin : Array I3 → Nat → Prop) (Prin : Nat → Prop)
    (hx : NLvOk sh V0 V1 x Frin)
    (hCO : ∀ it ∈ x.items, CallOkT sh x.scur x.cap Frin (fun j => j = x.u2 ∨ j = x.v2) (fun k => k = x.a ∨ k = x.l)
      (fun k => if k = x.a then V0 else if k = x.l then V1 else 0) Envin Prin it)
    (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))
    (hsub : ∀ cl r ob' sr', BIt.call cl r ob' sr' ∈ x.items → ∀ k v, sr' k = some v → sr k = some v)
    (hobsr : ∀ hb : Nat → BitVec 8, (∀ k v, sr k = some v → hb k = v) → outB sh hb x.items = ob) (g : Nat) :
    (∀ (P : Array I3), (∀ k z, x.pre[k]? = some z → P[g + 1 + k]? = some z) →
      ∀ x1 : HSt, x1.s.pc = g + 1 → x1.s.m = (fun _ => 0) → (x1.s.r 0 = V0 ∧ x1.s.r 1 = V1) →
      NestPr sh Frin Prin x.items (x1.s.r 8).toNat → tw x.items ≤ (x1.s.r 15).toNat →
      ∃ x2 : HSt, Steps3 P x1 x2 ∧ x2.s.pc = g + 1 + x.pre.size ∧
        x2.s.m x.sdest = x1.s.r 8 ∧ x2.s.m x.slim = x1.s.r 15 ∧ x2.hb = x1.hb ∧ x2.h = x1.h ∧ x2.sp = x1.sp ∧
        x2.s.stk = x1.s.stk ∧ NGood sh V0 V1 x Frin Prin x2) ∧
    (∀ (P : Array I3), EnvOn Envin P (g + 1 + x.pre.size) (g + 1 + x.pre.size + (x.body sh).size) →
      (∀ k z, (x.body sh)[k]? = some z → P[g + 1 + x.pre.size + k]? = some z) →
      ∀ x2 : HSt, x2.s.pc = g + 1 + x.pre.size → NGood sh V0 V1 x Frin Prin x2 → (∀ k v, sr k = some v → x2.hb k = v) →
        tw x.items ≤ (x2.s.m x.slim).toNat → ob.length = tw x.items * 2 ^ sh →
        ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + x.pre.size + (x.body sh).size ∧ (y.s.r 1).toNat = tw x.items ∧
          y.s.r 0 = x2.s.m x.sdest ∧
          (∀ j, j < tw x.items * 2 ^ sh → ob[j]? = some (y.hb ((x2.s.m x.sdest).toNat + j))) ∧
          (∀ k, (∀ j, j < tw x.items * 2 ^ sh → k ≠ (x2.s.m x.sdest).toNat + j) → ¬ (IntBuf x.items k ∨ Frin k) → y.hb k = x2.hb k) ∧
          y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk) := by
  constructor
  · exact preMem_ok x.a x.l x.sdest x.slim V0 V1 hx.hal (fun h => (hx.hSS x.a (Or.inl rfl)).2.2.1 h) (fun h => (hx.hSS x.a (Or.inl rfl)).2.2.2.1 h)
      (fun h => (hx.hSS x.l (Or.inr rfl)).2.2.1 h) (fun h => (hx.hSS x.l (Or.inr rfl)).2.2.2.1 h) hx.hne (NestPr sh Frin Prin x.items) (tw x.items)
      (NGood sh V0 V1 x Frin Prin) (by
        intro x2 hP hr hA hB
        refine ⟨⟨hP, hr⟩, ?_⟩
        intro k hk; rcases hk with rfl | rfl
        · simp [hA]
        · simp [hx.hal.symm, hB]) g
  · intro P hEn hB x2 hpc hgood hsr hr hobl
    obtain ⟨⟨⟨n2, n3, n5, d6, d7, d8⟩, -⟩, hstab⟩ := hgood
    have g4 : ∀ cl r ob sr', BIt.call cl r ob sr' ∈ x.items → ∀ k v, sr' k = some v → hbUpd x.items x2.hb k = v := by
      intro cl r ob' sr' hm k v hv
      rw [hbUpd_other]
      · exact hsr k v (hsub cl r ob' sr' hm k v hv)
      · intro ld c0 c1 en n hmi
        refine Classical.byContradiction fun hcon => ?_
        exact hx.hsrI cl r ob' sr' hm k v hv ⟨ld, c0, c1, en, n, hmi, by omega, by omega⟩
    have g1 : ∀ cl r ob sr, BIt.call cl r ob sr ∈ x.items → r ≤ (x2.s.m x.slim).toNat - cnt x.items := by
      intro cl r ob' sr' hm
      have := call_r_le x.items cl r ob' sr' hm
      omega
    have hB' : ∀ k z, (buildCode sh x.tot x.scur x.sdest x.slim x.cap x.items)[k]? = some z →
        P[g + 1 + (#[bb (I.str 0 x.a), bb (I.str 1 x.l)] ++ #[bb (I.str 8 x.sdest), bb (I.str 15 x.slim)]).size + k]? = some z := by
      intro k z hk; have := hB k z hk; simpa [NLv.pre, NLv.body, Nat.add_assoc] using this
    have hEn' : EnvOn Envin P (g + 1 + (#[bb (I.str 0 x.a), bb (I.str 1 x.l)] ++ #[bb (I.str 8 x.sdest), bb (I.str 15 x.slim)]).size)
        (g + 1 + (#[bb (I.str 0 x.a), bb (I.str 1 x.l)] ++ #[bb (I.str 8 x.sdest), bb (I.str 15 x.slim)]).size + (buildCode sh x.tot x.scur x.sdest x.slim x.cap x.items).size) := by
      simpa [NLv.pre, NLv.body] using hEn
    obtain ⟨y, gy, py, hr1, hob', hoT, hh, hsp, hstk, hr0⟩ :=
      buildBody_okQ (fun k => k = x.a ∨ k = x.l) (fun k => if k = x.a then V0 else if k = x.l then V1 else 0) sh x.tot x.scur x.sdest x.slim x.cap Frin Envin Prin
        (fun j => j = x.u2 ∨ j = x.v2) hsh x.items hx.hL hx.hSS hx.hTmb hx.hcell hx.hcc hx.hcapc hx.hcapcc hx.hcapi
        hCO hx.hob hx.hFs hx.hFi hx.hnd hx.hit hx.his hx.hil hx.hid hx.hen hx.hdj hx.hsb ob sr hobsr P _ hEn' hB' x2 hpc hstab ⟨g1, n2, n3, g4, n5, d6, d7, d8⟩ hsr hr hobl
    exact ⟨y, gy, by simpa [NLv.pre, NLv.body, Nat.add_assoc] using py, hr1, hr0, hob', hoT, hh, hsp, hstk⟩


theorem ItemOutH_mono (w tot : Nat) (Wa1 Wa2 : Nat → Prop) (hW : ∀ j, Wa1 j → Wa2 j) (it : SItem) (ob : List (BitVec 8)) (x y : HSt)
    (h : ItemOutH w tot Wa1 it ob x y) : ItemOutH w tot Wa2 it ob x y := by
  obtain ⟨⟨a1, a2, a3, a4⟩, r⟩ := h
  exact ⟨⟨a1, fun j hj => a2 j (fun h' => hj (hW j h')), a3, a4⟩, r⟩

theorem ItemOutH_item (w tot : Nat) (Wa : Nat → Prop) (it it' : SItem) (h1 : it.rp = it'.rp) (h2 : it.rl = it'.rl)
    (hv : it.var = false) (hv' : it'.var = false) (hck' : it'.ck = false) (ob : List (BitVec 8)) (x y : HSt) (h : ItemOutH w tot Wa it ob x y) :
    ItemOutH w tot Wa it' ob x y := by
  obtain ⟨⟨a1, a2, a3, a4, -⟩, r⟩ := h
  have hvl : it'.vl y.s.m = it.vl y.s.m := by rw [SItem.vl_cell _ _ hv, SItem.vl_cell _ _ hv', h2]
  refine ⟨⟨by rw [hvl]; exact a1, fun j hj e1 e2 => a2 j hj (by rw [h1]; exact e1) (by rw [h2]; exact e2), a3, a4, fun h => absurd h (by simp [hck'])⟩, ?_⟩
  rw [← h1, ← h2]; exact r

theorem pw_forall {α : Type} (R : α → α → Prop) (hs : ∀ a b, R a b → R b a) : ∀ l : List α, l.Pairwise R →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x r ih =>
    intro h a ha b hb hab
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact h1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hs _ _ (h1 a ha')
      · exact ih h2 a ha' b hb' hab

theorem varBlk_size (tot rp rl : Nat) : (varBlk tot rp rl).size = 5 := by
  simp [varBlk, stkCntTail]

/-- 置き場を取る道の 1 つの呼び(2 つ以上の呼びを持つ関数の呼び 1 つぶん): 実引数のセル `p q u v`・上界 `d`・`els`・結果のセル `rp rl`・`bl` の距離 `t`・
呼び先の置き場 `g`・呼び先の鎖 `G :: R`・結果 `ob`・読む `hb` の事実 `sr` -/
structure SCall where
  isVar : Bool
  lit : Bool
  isInt : Bool
  la : Int
  ll : Int
  p : Nat
  q : Nat
  u : Nat
  v : Nat
  d : Nat
  els : List Nat
  rp : Nat
  rl : Nat
  t : Int
  g : Nat
  G : NLv
  R : List NLv
  ob : List (BitVec 8)
  sr : Nat → Option (BitVec 8)
  /-- 呼び先の本体が呼ぶ先の足跡(鎖なら `FrC R`。再帰なら自分自身の足跡) -/
  Frin : Nat → Prop := FrC R
  /-- 呼び先の本体が呼ぶ先の入口の条件(鎖なら `PrC sh R`) -/
  Prin : Nat → Nat → Prop := fun sh => PrC sh R
  /-- 呼び先の本体が呼ぶ先の在り処(鎖なら `EnvOf sh G R`) -/
  Env : Nat → Array I3 → Nat → Prop := fun sh => EnvOf sh G R
  /-- 文字の項(`(t ' i)`)か。そうなら `ch` が文字(`rp` のセルに置かれる) -/
  isChr : Bool := false
  ch : SirZT.W := 0
  /-- 文字の項の読み込み列(添字を範囲検査して `x0` に文字を出す命令。`BIt.chr` の `ld`) -/
  ld : Array I3 := #[]

def SCall.args (c : SCall) : Array I3 := argsCode c.p c.q c.u c.v ++ (boundL c.d c.els).toArray
def SCall.item (c : SCall) : SItem := ⟨if c.isInt then #[bb (I.movi 0 c.t)] else if c.isChr then c.ld else c.args, c.rp, c.rl, c.t, c.isVar, c.lit, c.la, c.ll, c.isInt, c.isChr, c.rp, c.ch⟩
/-- どれかの呼びが書く実引数の一時セル -/
def SCall.W (cs : List SCall) (j : Nat) : Prop := ∃ c ∈ cs, j = c.u ∨ j = c.v
/-- 呼び `c` が読んで、ほかの呼びが書き換えないセル(`p`・`q`・`els` のうち一時セルでないもの) -/
def SCall.S (c : SCall) (k : Nat) : Prop := c.isVar = false ∧ (k = c.p ∨ k = c.q ∨ (k ∈ c.els ∧ k ≠ c.u ∧ k ≠ c.v))
/-- 呼び先全体の足跡(自分の綴りの枠 + 本体が呼ぶ先の足跡) -/
def SCall.Fr (c : SCall) (k : Nat) : Prop := IntBuf c.G.items k ∨ c.Frin k

/-- 呼び先全体の入口の条件 -/
def SCall.PrT (sh : Nat) (c : SCall) : Nat → Prop := NestPr sh c.Frin (c.Prin sh) c.G.items

/-- 呼び先の契約: 鎖の 1 段の仮定と、本体の呼びごとの契約(鎖なら `chain_hCO`、再帰なら `callSelfRec_ok` から出す) -/
def SCall.Callee (sh : Nat) (V0 V1 : SirZT.W) (c : SCall) : Prop :=
  NLvOk sh V0 V1 c.G c.Frin ∧ ∀ it ∈ c.G.items, CallOkT sh c.G.scur c.G.cap c.Frin (fun j => j = c.G.u2 ∨ j = c.G.v2)
    (fun k => k = c.G.a ∨ k = c.G.l) (fun k => if k = c.G.a then V0 else if k = c.G.l then V1 else 0) (c.Env sh) (c.Prin sh) it

/-- 鎖(`ChainOk`)なら、呼び先の契約が出る(足跡・入口の条件・在り処が鎖の既定のとき) -/
theorem SCall.callee_of_chain (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (V0 V1 : SirZT.W) (c : SCall)
    (hF : c.Frin = FrC c.R) (hP : c.Prin sh = PrC sh c.R) (hE : c.Env sh = EnvOf sh c.G c.R)
    (hC : ChainOk sh V0 V1 (c.G :: c.R)) : c.Callee sh V0 V1 := by
  unfold SCall.Callee
  rw [hF, hP, hE]
  exact ⟨hC.1, chain_hCO sh V0 V1 hsh c.R c.G hC⟩

/-- 自己再帰する呼び先(本体の呼びが全部 `condCall k0 inner`)の、本体の呼びごとの契約(`SCall.Callee` の後半)。
`callSelfStep_ok` の `hCO` を取り出したもの -/
theorem callSelf_callee (sh : Nat) (V0 V1 : W) (G : NLv) (Frin Prin : Nat → Prop) (Envin Env' : Array I3 → Nat → Prop)
    (k0 : Nat) (hk0 : k0 = G.a ∨ k0 = G.l) (inner : Array I3)
    (hshape : ∀ cl r ob sr, BIt.call cl r ob sr ∈ G.items → cl = condCall k0 inner)
    (hEnv3 : ∀ P b, Envin P b → (∀ k z, (condCall k0 inner)[k]? = some z → P[b + k]? = some z) → Env' P (b + 3))
    (hskip : ∀ r ob sr, BIt.call (condCall k0 inner) r ob sr ∈ G.items →
      ((if k0 = G.a then V0 else if k0 = G.l then V1 else 0) = 0 → r = 0))
    (hK : ∀ r ob sr, BIt.call (condCall k0 inner) r ob sr ∈ G.items → (if k0 = G.a then V0 else if k0 = G.l then V1 else 0) ≠ 0 →
      CallOkT sh G.scur G.cap Frin (fun j => j = G.u2 ∨ j = G.v2) (fun k => k = G.a ∨ k = G.l)
        (fun k => if k = G.a then V0 else if k = G.l then V1 else 0) Env' Prin (BIt.call inner r ob sr)) :
    ∀ it ∈ G.items, CallOkT sh G.scur G.cap Frin (fun j => j = G.u2 ∨ j = G.v2) (fun k => k = G.a ∨ k = G.l)
      (fun k => if k = G.a then V0 else if k = G.l then V1 else 0) Envin Prin it := by
  intro it hit
  cases it with
  | call cl r ob sr =>
    have hc := hshape cl r ob sr hit
    subst hc
    exact condCall_ok sh G.scur G.cap Frin _ _ _ Envin Env' Prin k0 hk0 inner r ob sr hEnv3 (hskip r ob sr hit) (hK r ob sr hit)
  | str ld s l' => simp only [CallOkT]
  | chr ld cc c => simp only [CallOkT]
  | int ld c0 c1 en n => simp only [CallOkT]



def exG (g n : Nat) : NLv := ⟨exTot, exScur, exSd, exSl, exCap, exA, exL, 9, 10, exT, g, exIt n⟩

theorem exG_nlvOk (g n : Nat) : NLvOk 0 0 (BitVec.ofNat 64 n) (exG g n) (exFr n) := by
  have hI : (exG g n).items = exIt n := rfl
  refine ⟨?hL, ?hSS, ?hTmb, ?hal, ?huv2, ?hcell, ?hcc, ?hcapc, ?hcapcc, ?hcapi, ?hob, ?hFs, ?hFi, ?hsrI, ?hnd, ?hit, ?his, ?hil, ?hid, ?hen, ?hdj, ?hsb, ?hne⟩
  case hL =>
    intro it hit
    rw [hI] at hit
    simp only [exIt, exItems, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · intro P b hP x hpc hS
      have hp : P[b]? = some (bb (I.movi 0 65)) := by simpa [exLd] using hP 0 (bb (I.movi 0 65)) (by simp [exLd])
      refine ⟨step3 (bb (I.movi 0 65)) x, Steps3.go' _ b hpc hp (Steps3.refl _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [bb, step3, step2, step, hpc, exLd, exC, St.set]
    · trivial
  case hSS =>
    intro k hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hk with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
    · rcases hk with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
    · rcases hk with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
    · rcases hk with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
    · rcases hk with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
    · intro ld cc c h; rw [hI] at h; rw [exIt_chr n ld cc c h]; rcases hk with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
    · intro ld c0 c1 en m h; rw [hI] at h; exact (exIt_int n ld c0 c1 en m h).elim
  case hTmb =>
    intro j hj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hj with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
    · rcases hj with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
    · rcases hj with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
    · rcases hj with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
    · rcases hj with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
    · intro ld cc c h; rw [hI] at h; rw [exIt_chr n ld cc c h]; rcases hj with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
    · intro ld c0 c1 en m h; rw [hI] at h; exact (exIt_int n ld c0 c1 en m h).elim
    · intro k hk; rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
  case hal => simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
  case huv2 => simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
  case hcell => simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
  case hcc => intro ld cc c h; rw [hI] at h; rw [exIt_chr n ld cc c h]; simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
  case hcapc => simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
  case hcapcc => intro ld cc c h; rw [hI] at h; rw [exIt_chr n ld cc c h]; simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]
  case hcapi => intro ld c0 c1 en m h; rw [hI] at h; exact (exIt_int n ld c0 c1 en m h).elim
  case hob =>
    intro cl r ob sr h
    rw [hI] at h
    obtain ⟨-, h2, h3, -⟩ := exIt_call n cl r ob sr h
    subst h2; subst h3
    exact exRO_len n
  case hFs => intro ld s l h; rw [hI] at h; exact (exIt_str n ld s l h).elim
  case hFi => intro ld c0 c1 en m h; rw [hI] at h; exact (exIt_int n ld c0 c1 en m h).elim
  case hsrI => intro cl r ob sr h k v hv; rw [hI] at h; rw [(exIt_call n cl r ob sr h).2.2.2] at hv; simp [exSr] at hv
  case hnd => rw [hI]; simp [exIt, exItems, ccs]
  case hit => intro ld c0 c1 en m h; rw [hI] at h; exact (exIt_int n ld c0 c1 en m h).elim
  case his => intro ld c0 c1 en m h; rw [hI] at h; exact (exIt_int n ld c0 c1 en m h).elim
  case hil => intro ld c0 c1 en m h; rw [hI] at h; exact (exIt_int n ld c0 c1 en m h).elim
  case hid => intro ld c0 c1 en m h; rw [hI] at h; exact (exIt_int n ld c0 c1 en m h).elim
  case hen => intro ld c0 c1 en m h; rw [hI] at h; exact (exIt_int n ld c0 c1 en m h).elim
  case hdj => rw [hI]; simp [exIt, exItems, IntDisj]
  case hsb => intro ld s l h; rw [hI] at h; exact (exIt_str n ld s l h).elim
  case hne => simp [exG, exA, exL, exTot, exScur, exSd, exSl, exCap, exCc]


/-- 自己再帰する呼び先 `g`(深さ `n`: 本体は `l = n` で動く)の呼び元側の記述。呼び先の足跡・入口の条件・在り処は再帰のもの -/
def exSC (g n : Nat) : SCall :=
  { isVar := false, lit := false, isInt := false, la := 0, ll := 0, p := 0, q := 0, u := 0, v := 0, d := 0, els := [],
    rp := 0, rl := 0, t := 0, g := g, G := exG g n, R := [], ob := (exRO (n + 1)).2, sr := exSr,
    Frin := exFr n, Prin := fun _ => exPr n, Env := fun _ => exEnvW g }

/-- 自己再帰する関数(`g(a, l)` = `A` を `l + 1` 個)の呼び先の契約 `SCall.Callee` が、任意の深さ `n`(`n + 1 < 2^64`)で成り立つ。
`stkFn_ok` の `hC` は鎖(`ChainOk`)でなく、`callSelfRec_ok`(`exSelf_ok`)から出した契約でも満たせる -/
theorem exCallee (g n : Nat) (hlt : n + 1 < 2 ^ 64) : (exSC g n).Callee 0 0 (BitVec.ofNat 64 n) := by
  refine ⟨exG_nlvOk g n, ?_⟩
  have hI : (exG g n).items = exIt n := rfl
  refine callSelf_callee 0 0 (BitVec.ofNat 64 n) (exG g n) (exFr n) (exPr n) (exEnvW g) (exEnvF g) exL (Or.inr rfl) exInner ?_ ?_ ?_ ?_
  · intro cl r ob sr h; rw [hI] at h; exact (exIt_call n cl r ob sr h).1
  · intro P b hW hP; exact ⟨hW.1, fun _ => hW.2 hP⟩
  · intro r ob sr h h0
    rw [hI] at h
    obtain ⟨-, h2, -, -⟩ := exIt_call n _ r ob sr h
    subst h2
    simp [exG, exL, exA] at h0
    have h1 := congrArg BitVec.toNat h0
    simp at h1
    have : n = 0 := by omega
    subst this
    simp [exRO]
  · intro r ob sr h hne
    rw [hI] at h
    obtain ⟨-, h2, h3, h4⟩ := exIt_call n _ r ob sr h
    subst h2; subst h3; subst h4
    cases n with
    | zero => simp [exG, exL, exA] at hne
    | succ m =>
      exact CallOkT_tmp 0 _ _ _ _ _ _ _ _ _ (fun j hj => hj.elim) _ (exSelf_ok g m (by omega))


#print axioms exCallee

def SCall.B (sh : Nat) (x0 : HSt) (c : SCall) : Nat := (stkBytes sh (ringW (mEff c.p c.q c.u c.v x0) c.d c.els 0)).toNat

/-- `ringW` は、総和が `2^64` に収まるなら桁あふれせず `a + d × 総和` -/
theorem ringW_toNat (m : Nat → W) (d : Nat) (hd : d < 2 ^ 64) :
    ∀ (els : List Nat) (a : W), a.toNat + d * (els.map (fun e => (m e).toNat)).sum < 2 ^ 64 →
      (ringW m d els a).toNat = a.toNat + d * (els.map (fun e => (m e).toNat)).sum := by
  intro els
  induction els with
  | nil => intro a _; simp [ringW]
  | cons e es ih =>
    intro a h
    simp only [List.map_cons, List.sum_cons] at h ⊢
    have hod : (BitVec.ofInt 64 (d : Int)).toNat = d := by
      rw [BitVec.toNat_ofInt]; omega
    have hP : d * ((m e).toNat + (es.map (fun e => (m e).toNat)).sum) = (m e).toNat * d + d * (es.map (fun e => (m e).toNat)).sum := by
      rw [Nat.mul_add, Nat.mul_comm d]
    have hb1 : a.toNat + (m e).toNat * d < 2 ^ 64 := by omega
    have hb2 : (m e).toNat * d < 2 ^ 64 := by omega
    have hlt : (a + m e * BitVec.ofInt 64 (d : Int)).toNat = a.toNat + (m e).toNat * d := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hod, Nat.mod_eq_of_lt hb2]; exact Nat.mod_eq_of_lt hb1
    simp only [ringW]
    rw [ih _ (by rw [hlt]; omega), hlt]; omega

/-- `hlen0` の上の条件 `d × 総和 < 2^50` から `hovf0`(`ringW` の値 `× 2^sh + 15 < 2^64`)が出る(`sh ≤ 2`) -/
theorem hovf0_of (m : Nat → W) (d sh : Nat) (els : List Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hd : d < 2 ^ 50)
    (h : d * (els.map (fun e => (m e).toNat)).sum < 2 ^ 50) : (ringW m d els 0).toNat * 2 ^ sh + 15 < 2 ^ 64 := by
  have z : BitVec.toNat (0 : W) = 0 := rfl
  have e := ringW_toNat m d (by omega) els 0 (by omega)
  rw [e, z]
  rcases hsh with rfl | rfl | rfl <;> omega

theorem stkBytes_le (v : W) (sh : Nat) (hv : v.toNat * 2 ^ sh + 15 < 2 ^ 64) : (stkBytes sh v).toNat ≤ v.toNat * 2 ^ sh + 15 := by
  unfold stkBytes
  have h1 : (v <<< sh).toNat = v.toNat * 2 ^ sh := by
    rw [BitVec.toNat_shiftLeft]; rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((v <<< sh) + 15).toNat = v.toNat * 2 ^ sh + 15 := by
    have h15 : BitVec.toNat (15 : BitVec 64) = 15 := rfl
    rw [BitVec.toNat_add, h1, h15]; exact Nat.mod_eq_of_lt hv
  rw [BitVec.toNat_and]
  exact Nat.le_trans (Nat.and_le_left) (by omega)

/-- 呼びの置き場の大きさ `B` は、入力の長さの総和 `d × 総和` から `d × 総和 × 2^sh + 15` で抑えられる(`hBmax` の数の条件) -/
theorem B_le_of (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (x0 : HSt) (c : SCall) (hd : c.d < 2 ^ 50)
    (h : c.d * (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum < 2 ^ 50) :
    c.B sh x0 ≤ c.d * (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum * 2 ^ sh + 15 := by
  have hov := hovf0_of (mEff c.p c.q c.u c.v x0) c.d sh c.els hsh hd h
  have e := ringW_toNat (mEff c.p c.q c.u c.v x0) c.d (by omega) c.els 0 (by
    have z : BitVec.toNat (0 : W) = 0 := rfl
    omega)
  have z : BitVec.toNat (0 : W) = 0 := rfl
  have := stkBytes_le (ringW (mEff c.p c.q c.u c.v x0) c.d c.els 0) sh hov
  unfold SCall.B
  rw [e, z, Nat.zero_add] at this
  exact this

/-- 呼びを 1 つ走らせるたびに保たれる不変条件(残りの呼びの数 `n`): 読むセルが元のまま・残りの置き場の余地・読む `hb` が元のまま -/
def SInv (tot : Nat) (cs : List SCall) (x0 : HSt) (K Bmax : Nat) (n : Nat) (x : HSt) : Prop :=
  (∀ c ∈ cs, ∀ k, c.S k → x.s.m k = x0.s.m k) ∧ K + n * Bmax ≤ x.sp.toNat ∧
  (∀ c ∈ cs, ∀ k v, c.sr k = some v → x.hb k = v) ∧
  (∀ c ∈ cs, c.isVar = true → c.isInt = false →
    (c.isChr = false → x.s.m c.rp = x0.s.m c.rp ∧ x.s.m c.rl = x0.s.m c.rl) ∧
    (c.isChr = true → x.s.m c.rl = x0.s.m c.rl ∧ (x.s.m c.rp = x0.s.m c.rp ∨ x.s.m c.rp = c.ch))) ∧ x.sp.toNat ≤ x0.sp.toNat ∧
  (x.s.m tot).toNat + n * 2 ^ 50 < 2 ^ 64

theorem mEff_stable (cs : List SCall) (x0 x : HSt) (c : SCall) (hc : c ∈ cs) (hv : c.isVar = false) (huv : c.u ≠ c.v)
    (h : ∀ c ∈ cs, ∀ k, c.S k → x.s.m k = x0.s.m k) : ∀ e ∈ c.els, mEff c.p c.q c.u c.v x e = mEff c.p c.q c.u c.v x0 e := by
  intro e he
  unfold mEff
  by_cases h1 : e = c.u
  · simp [h1, h c hc c.p ⟨hv, Or.inl rfl⟩]
  · by_cases h2 : e = c.v
    · simp [h2, Ne.symm huv, h c hc c.q ⟨hv, Or.inr (Or.inl rfl)⟩]
    · simp [h1, h2, h c hc e ⟨hv, Or.inr (Or.inr ⟨he, h1, h2⟩)⟩]

theorem ringW_stable (cs : List SCall) (x0 x : HSt) (c : SCall) (hc : c ∈ cs) (hv : c.isVar = false) (huv : c.u ≠ c.v)
    (h : ∀ c ∈ cs, ∀ k, c.S k → x.s.m k = x0.s.m k) :
    ringW (mEff c.p c.q c.u c.v x) c.d c.els 0 = ringW (mEff c.p c.q c.u c.v x0) c.d c.els 0 :=
  ringW_congr _ _ c.d c.els 0 (fun e he => mEff_stable cs x0 x c hc hv huv h e he)

theorem sumM_stable (cs : List SCall) (x0 x : HSt) (c : SCall) (hc : c ∈ cs) (hv : c.isVar = false) (huv : c.u ≠ c.v)
    (h : ∀ c ∈ cs, ∀ k, c.S k → x.s.m k = x0.s.m k) :
    (c.els.map (fun e => (mEff c.p c.q c.u c.v x e).toNat)).sum = (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum := by
  congr 1
  apply List.map_congr_left
  intro e he
  rw [mEff_stable cs x0 x c hc hv huv h e he]


theorem map_obs_eq (cs : List SCall) (obs : SItem → List (BitVec 8)) (hobs : ∀ c ∈ cs, obs c.item = c.ob) :
    (cs.map SCall.item).map obs = cs.map SCall.ob := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c hc
  exact hobs c hc

theorem flat_len (cs : List SCall) (obs : SItem → List (BitVec 8)) (hobs : ∀ c ∈ cs, obs c.item = c.ob) :
    (((cs.map SCall.item).map obs).flatten).length = (cs.map (fun c => c.ob.length)).sum := by
  rw [map_obs_eq cs obs hobs, List.length_flatten, List.map_map]
  rfl

/-- スタックの道の定数の整数の項の数える段(ascii): `mov x0,#n` + 綴り + `str x9,[c0]; str x12,[c1]` + 長さを足す 3 命令 = `cntBlk tot (BIt.int …)`。
走らせると、`tot` に綴りの長さを足し、`c0`(綴りの先頭 `en - 長さ`)・`c1`(長さ)のセルを書き、綴りのバイトを `hb` の `[en - 長さ, en)` に書く。
そのほかのセル・`h`・`sp`・`lr`・`stk` は変わらない -/
theorem stkIntCnt_ok (tot c0 c1 en : Nat) (v : Int) (mu : Bool) (P : Array I3) (b : Nat)
    (hP : ∀ k z, (cntBlk tot (BIt.int #[bb (I.movi 0 v)] c0 c1 en ⟨BitVec.ofInt 64 v, mu⟩))[k]? = some z → P[b + k]? = some z)
    (hc0 : c0 ≠ tot) (hc1 : c1 ≠ tot) (hen1 : 21 ≤ en) (hen2 : en < 2 ^ 63)
    (x : HSt) (hpc : x.s.pc = b)
    (hT : (x.s.m tot).toNat + (spl ⟨BitVec.ofInt 64 v, mu⟩).length < 2 ^ 64) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (cntBlk tot (BIt.int #[bb (I.movi 0 v)] c0 c1 en ⟨BitVec.ofInt 64 v, mu⟩)).size ∧
      (y.s.m tot).toNat = (x.s.m tot).toNat + (spl ⟨BitVec.ofInt 64 v, mu⟩).length ∧
      (∀ j, j ≠ tot → y.s.m j = if j = c1 then BitVec.ofNat 64 (spl ⟨BitVec.ofInt 64 v, mu⟩).length else
        if j = c0 then BitVec.ofNat 64 (en - (spl ⟨BitVec.ofInt 64 v, mu⟩).length) else x.s.m j) ∧
      y.h = x.h ∧
      y.hb = (fun k => if en - (spl ⟨BitVec.ofInt 64 v, mu⟩).length ≤ k ∧ k < en then
        BitVec.ofNat 8 ((spl ⟨BitVec.ofInt 64 v, mu⟩).getD (k - (en - (spl ⟨BitVec.ofInt 64 v, mu⟩).length)) 0) else x.hb k) ∧
      y.sp = x.sp ∧ y.s.lr = x.s.lr ∧ y.s.stk = x.s.stk := by
  have h := cnt_okQ (fun _ => False) (fun _ => 0) tot P [BIt.int #[bb (I.movi 0 v)] c0 c1 en ⟨BitVec.ofInt 64 v, mu⟩] b
    (by intro k z hz; apply hP k z; simpa [cntCode] using hz)
    (by intro it hit; simp only [List.mem_singleton] at hit; subst hit; exact LdOk_Q _ _ _ (ldIntConst_ok c0 c1 en mu v))
    (by intro k hk; exact absurd hk id)
    (by intro ld cc c h; simp at h)
    (by intro ld c0' c1' en' n h; simp only [List.mem_singleton, BIt.int.injEq] at h; obtain ⟨-, rfl, rfl, rfl, -⟩ := h; exact ⟨hc0, hc1, hen1, hen2⟩)
    x hpc (by intro k hk; exact absurd hk id) (by simpa [cnt] using hT)
  obtain ⟨y, g, ypc, ytot, ym, yh, yb, ysp, ylr, ystk⟩ := h
  refine ⟨y, g, by simpa [cntCode] using ypc, by simpa [cnt] using ytot, ?_, yh, ?_, ysp, ylr, ystk⟩
  · intro j hj; rw [ym j hj]; simp [ccUpd]
  · rw [yb]; simp [hbUpd]

/-- 1 バイトずつの列を 1 文字 `w` バイトへ広げる(元の 1 バイト,0,…,0)。`w = 1` では元のまま -/
def widenL (w : Nat) (l : List (BitVec 8)) : List (BitVec 8) :=
  (List.range (l.length * w)).map (fun j => if j % w = 0 then l.getD (j / w) 0 else 0)

theorem widenL_one (l : List (BitVec 8)) : widenL 1 l = l := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < l.length
  · have e : l.length * 1 = l.length := Nat.mul_one _
    simp only [widenL, e, Nat.mod_one, if_true, Nat.div_one, List.getElem?_map, List.getElem?_range hj, Option.map_some]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · have h1 : l[j]? = none := List.getElem?_eq_none (by omega)
    rw [h1]
    simp [widenL]
    omega

/-- 定数の整数の項の数える段(`SItem.blk` で `ik = true`)を走らせると `ItemOutM` になる(ascii、`w = 1`)。
結果の文字 `ob` は綴りの文字、`rp`・`rl` のセルは定数(`en - 長さ`・`長さ`)、`hb` は綴りの範囲 `it.dr` だけが変わる -/
theorem stkIntItem_ok (sh w tot : Nat) (Wa Pf : Nat → Prop) (it : SItem) (hik : it.ik = true) (hvar : it.var = true) (hlit : it.lit = false) (hck : it.ck = false)
    (ha : it.a = #[bb (I.movi 0 it.t)]) (hw : w = 1 ∨ w = 4 ∨ w = 8) (P : Array I3) (b : Nat)
    (hP : ∀ k z, (it.blk sh tot)[k]? = some z → P[b + k]? = some z)
    (hc0 : it.rp ≠ tot) (hc1 : it.rl ≠ tot) (hrr : it.rp ≠ it.rl) (hen1 : 21 ≤ it.en) (hen2 : it.en < 2 ^ 63) (hdl : it.dl ≤ it.en)
    (x : HSt) (hpc : x.s.pc = b) (hT : (x.s.m tot).toNat + it.dl < 2 ^ 64) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (it.blk sh tot).size ∧
      ItemOutM w tot Wa Pf it (widenL w ((spl ⟨BitVec.ofInt 64 it.t, false⟩).map (fun n => BitVec.ofNat 8 n))) x y := by
  have hw0 : 0 < w := by omega
  have hb : it.blk sh tot = cntBlk tot (BIt.int #[bb (I.movi 0 it.t)] it.rp it.rl it.en ⟨BitVec.ofInt 64 it.t, false⟩) := by
    simp [SItem.blk, hik, hck, ha, SItem.en]
  rw [hb] at hP ⊢
  obtain ⟨y, g, ypc, ytot, ym, yh, yhb, ysp, ylr, ystk⟩ := stkIntCnt_ok tot it.rp it.rl it.en it.t false P b hP hc0 hc1 hen1 hen2 x hpc hT
  have yhb' : y.hb = fun k => if it.en - it.dl ≤ k ∧ k < it.en then
      BitVec.ofNat 8 ((spl ⟨BitVec.ofInt 64 it.t, false⟩).getD (k - (it.en - it.dl)) 0) else x.hb k := yhb
  have hrp : y.s.m it.rp = BitVec.ofNat 64 (it.en - it.dl) := by
    rw [ym _ hc0]; simp [hrr, SItem.dl]
  have hrl : y.s.m it.rl = BitVec.ofNat 64 it.dl := by
    rw [ym _ hc1]; simp [SItem.dl]
  have hvp : it.vp y.s.m = BitVec.ofNat 64 (it.en - it.dl) := by simp [SItem.vp, SItem.isLit, hvar, hlit, hrp]
  have hvl : it.vl y.s.m = BitVec.ofNat 64 it.dl := by simp [SItem.vl, SItem.isLit, hvar, hlit, hrl]
  have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  have hvpN : (it.vp y.s.m).toNat = it.en - it.dl := by
    rw [hvp, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hvlN : (it.vl y.s.m).toNat = it.dl := by
    rw [hvl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hdlE : (spl ⟨BitVec.ofInt 64 it.t, false⟩).length = it.dl := rfl
  have hobl : ((spl ⟨BitVec.ofInt 64 it.t, false⟩).map (fun n => BitVec.ofNat 8 n)).length = it.dl := by simp [hdlE]
  refine ⟨y, g, ypc, ⟨?_, ?_, yh, ystk, fun h => absurd h (by simp [hck])⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hvlN, ytot, hdlE, Nat.mod_eq_of_lt hT]
  · intro j _ hrp' hrl' htot'
    rw [ym j htot']; simp [hrp', hrl']
  · simp [widenL, hobl, hvlN]
  · unfold SItem.outL
    rw [hvlN, hvpN]
    simp only [widenL, hobl]
    apply List.map_congr_left
    intro j hj
    have hj' : j < it.dl * w := by simpa using hj
    simp only [hck, Bool.false_eq_true, if_false, hik, if_true]
    split
    · have hq : j / w < it.dl := by rw [Nat.div_lt_iff_lt_mul hw0]; exact hj'
      rw [yhb']
      have hin : it.en - it.dl ≤ it.en - it.dl + j / w ∧ it.en - it.dl + j / w < it.en := by
        generalize j / w = q at hq ⊢; omega
      simp only [hin, and_self, if_true]
      have hq' : j / w < (spl ⟨BitVec.ofInt 64 it.t, false⟩).length := by omega
      simp [List.getElem?_map, List.getElem?_eq_getElem hq', List.getD_eq_getElem?_getD, Nat.add_sub_cancel_left]
    · rfl
  · rw [ysp]; exact Nat.le_refl _
  · intro j hj
    rw [hvlN] at hj
    right; right
    rw [hvpN]
    have hsw : it.sw w = 1 := by simp [SItem.sw, hik, hck]
    rw [hsw] at hj
    exact ⟨hik, by omega, by omega⟩
  · intro k _ hn
    have : ¬ (it.en - it.dl ≤ k ∧ k < it.en) := fun h => hn ⟨hik, h.1, h.2⟩
    rw [yhb']; exact if_neg this
  · intro k _ hn
    have : ¬ (it.en - it.dl ≤ k ∧ k < it.en) := fun h => hn ⟨hik, h.1, h.2⟩
    rw [yhb']; exact if_neg this
  · intro h; rw [hvar] at h; exact absurd h (by simp)
  · intro _ h _; rw [hik] at h; exact absurd h (by simp)
  · intro _
    exact ⟨fun j hj hrp' hrl' => by rw [ym j hj]; simp [hrp', hrl'], hrp, hrl, ysp⟩
  · intro h; rw [hck] at h; exact absurd h (by simp)

/-- 呼び先の枠 `B` が、全体の命令列 `A ++ B ++ C` の中で `A.size` から置かれているなら、`B` の命令は `A.size + k` の位置にある(`hG`) -/
theorem frame_in_prog (A B C : Array I3) (k : Nat) (z : I3) (h : B[k]? = some z) : (A ++ B ++ C)[A.size + k]? = some z := by
  have hk : k < B.size := by
    refine Classical.byContradiction fun hn => ?_
    rw [Array.getElem?_eq_none (by omega)] at h; simp at h
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by omega)]
  rw [show A.size + k - A.size = k by omega]; exact h

/-- 呼び先の本体が、同じ文字列(先頭 `V0`・長さ `V1`)を並べるだけのとき(`g : s ? s s` など)の結果の列。
`hb0` はその文字列が置かれた `hb`、`n` は項の数 -/
def strOb (sh : Nat) (hb0 : Nat → BitVec 8) (V0 V1 : W) (n : Nat) : List (BitVec 8) :=
  (List.replicate n ((List.range (V1.toNat * 2 ^ sh)).map (fun j => hb0 (V0.toNat + j)))).flatten

/-- その結果が頼る `hb` の番地(文字列の範囲)と値 -/
def strSr (sh : Nat) (hb0 : Nat → BitVec 8) (V0 V1 : W) : Nat → Option (BitVec 8) :=
  fun k => if V0.toNat ≤ k ∧ k < V0.toNat + V1.toNat * 2 ^ sh then some (hb0 k) else none

theorem strOb_length (sh : Nat) (hb0 : Nat → BitVec 8) (V0 V1 : W) (items : List BIt)
    (hit : ∀ it ∈ items, ∃ ld, it = BIt.str ld V0 V1) :
    (strOb sh hb0 V0 V1 items.length).length = tw items * 2 ^ sh := by
  induction items with
  | nil => simp [strOb, tw]
  | cons it r ih =>
    obtain ⟨ld, rfl⟩ := hit it List.mem_cons_self
    have ih' := ih (fun i hi => hit i (List.mem_cons_of_mem _ hi))
    simp only [strOb, List.length_cons, List.replicate_succ, List.flatten_cons, List.length_append, List.length_map, List.length_range] at ih' ⊢
    rw [ih']; simp only [tw]; rw [Nat.add_mul]

theorem strOb_outB (sh : Nat) (hb0 : Nat → BitVec 8) (V0 V1 : W) (items : List BIt)
    (hit : ∀ it ∈ items, ∃ ld, it = BIt.str ld V0 V1) (hb : Nat → BitVec 8)
    (hhb : ∀ k v, strSr sh hb0 V0 V1 k = some v → hb k = v) :
    outB sh hb items = strOb sh hb0 V0 V1 items.length := by
  induction items with
  | nil => simp [outB, strOb]
  | cons it r ih =>
    obtain ⟨ld, rfl⟩ := hit it List.mem_cons_self
    have ih' := ih (fun i hi => hit i (List.mem_cons_of_mem _ hi))
    simp only [outB, unitBytes, List.length_cons, strOb, List.replicate_succ, List.flatten_cons] at ih' ⊢
    rw [ih']
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    apply hhb
    simp only [strSr]
    rw [if_pos ⟨by omega, by omega⟩]

/-- 同じ文字列(先頭 `V0`・長さ `V1`)だけを並べる呼び先の `tw` は、項の数 × 長さ -/
theorem tw_str_const (V0 V1 : W) : ∀ items : List BIt, (∀ it ∈ items, ∃ ld, it = BIt.str ld V0 V1) →
    tw items = items.length * V1.toNat := by
  intro items; induction items with
  | nil => intro _; simp [tw]
  | cons it r ih =>
    intro h
    obtain ⟨ld, rfl⟩ := h it List.mem_cons_self
    have := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [tw, List.length_cons, this]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- 実行時の前提の算術: 呼び先が「同じ文字列を `n` 個並べる」(`g : s ? s s` など)で、呼びの上界が `n × 長さ`(`d = n`・食う器は長さのセル 1 つ)のとき、
`stkFn_ok` の `hd`・`hlen0`・`hBmax0`(`Bmax = 2^52 + 15`)は、入力の長さ `V1` に対する 1 つの条件 `V1 × n < 2^50`(と `n < 2^50`)だけから出る -/
theorem strCall_arith (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (x0 : HSt) (c : SCall) (n : Nat) (V0 V1 : W) (e : Nat)
    (hit : ∀ it ∈ c.G.items, ∃ ld, it = BIt.str ld V0 V1) (hn : c.G.items.length = n) (hd : c.d = n) (hel : c.els = [e])
    (hV : mEff c.p c.q c.u c.v x0 e = V1) (hn50 : n < 2 ^ 40) (hb : V1.toNat * n < 2 ^ 40) :
    c.d < 2 ^ 40 ∧
    (tw c.G.items ≤ c.d * (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum ∧
      c.d * (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum < 2 ^ 40) ∧
    c.d * (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum * 2 ^ sh + 15 ≤ 2 ^ 52 + 15 := by
  have hs : (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum = V1.toNat := by
    simp [hel, hV]
  have ht := tw_str_const V0 V1 c.G.items hit
  rw [hs, hd]
  have hm : n * V1.toNat = V1.toNat * n := Nat.mul_comm _ _
  refine ⟨by omega, ⟨by rw [ht, hn, hm]; exact Nat.le_refl _, by omega⟩, ?_⟩
  have h2 : 2 ^ sh ≤ 8 := by rcases hsh with h | h | h <;> subst h <;> decide
  have h3 : n * V1.toNat * 2 ^ sh ≤ 2 ^ 40 * 8 := Nat.mul_le_mul (by omega) h2
  have : (2 : Nat) ^ 40 * 8 ≤ 2 ^ 52 := by decide
  omega

/-- 置き場を取る道の関数全体(呼びの列 `cs`): 実引数・上界・`bl`・結果の読み取りを `stkBuildCode` で組み立て、`mov sp, x29` で置き場を捨てるまで。
各呼びの呼び先の鎖(`ChainOk`)の契約から、呼びごとの `ItemOutH`(`stkItemArgs_hI`・`nlvStk_ok`)を出し、
数える段・書く段(`stkBuildEpi_ok`)に組み立てる。置き場の余地・桁あふれ・呼び先の足跡と入口の条件は、明示した前提として置く。 -/
theorem stkFn_ok (sh w tot scur sdest slim : Nat) (hw : 2 ^ sh = w) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3)
    (htS : tot ≠ slim) (htD : tot ≠ sdest) (hcS : scur ≠ slim) (hcD : scur ≠ sdest)
    (cs : List SCall) (obs : SItem → List (BitVec 8)) (hobs : ∀ c ∈ cs, obs c.item = c.ob)
    (P : Array I3) (b : Nat) (x0 : HSt) (K Bmax Tcap : Nat)
    (hcellI : ∀ c ∈ cs, c.rp ≠ c.rl ∧ c.rp ≠ tot ∧ c.rl ≠ tot ∧ ¬ SCall.W cs c.rp ∧ ¬ SCall.W cs c.rl ∧ ¬ SCall.W cs tot)
    (hcell2 : ∀ c ∈ cs, c.rp ≠ scur ∧ c.rl ≠ scur ∧ c.rp ≠ slim ∧ c.rl ≠ slim ∧ c.rp ≠ sdest ∧ c.rl ≠ sdest)
    (hWa : ¬ SCall.W cs slim ∧ ¬ SCall.W cs sdest)
    (hnd : (cs.map SCall.item).Pairwise (fun a b : SItem => (a.cw ∨ b.cw) → a.rp ≠ b.rp ∧ a.rp ≠ b.rl ∧ a.rl ≠ b.rp ∧ a.rl ≠ b.rl))
    (hIc : ∀ c ∈ cs, c.isInt = true → c.isChr = false)
    (hchrV : ∀ c ∈ cs, c.isChr = true → c.isVar = true ∧ c.lit = true ∧ c.isInt = false ∧ c.ll = (if c.ch = 0 then 0 else 1))
    (hldC : ∀ c ∈ cs, c.isChr = true → LdOk (BIt.chr c.ld c.rp c.ch))
    (hobC : ∀ c ∈ cs, c.isChr = true → c.ob = (List.range ((if c.ch = 0 then 0 else 1) * w)).map (fun j => BitVec.ofNat 8 (c.ch.toNat / 256 ^ j)))
    (hchrD : ∀ c ∈ cs, c.isChr = true → ∀ c' ∈ cs, c' ≠ c → c.rp ≠ c'.rp ∧ c.rp ≠ c'.rl ∧ c.rl ≠ c'.rp ∧ c.rl ≠ c'.rl)
    (hKw : ∀ c ∈ cs, c.isChr = true → K + w < 2 ^ 64)
    (hvI : ∀ c ∈ cs, c.isInt = true → c.isVar = true ∧ c.lit = false)
    (hobI : ∀ c ∈ cs, c.isInt = true → c.ob = widenL w ((spl ⟨BitVec.ofInt 64 c.t, false⟩).map (fun n => BitVec.ofNat 8 n)))
    (henI : ∀ c ∈ cs, c.isInt = true → 21 ≤ c.item.en ∧ c.item.en < 2 ^ 63 ∧ c.item.dl ≤ c.item.en ∧ c.item.dl < 2 ^ 50)
    (hsrI : ∀ c ∈ cs, c.isInt = true → ∀ k, c.sr k = none)
    (hdrI : ∀ c ∈ cs, c.isInt = true → ∀ k, c.item.dr k → x0.sp.toNat ≤ k ∧ ∀ c' ∈ cs, c'.sr k = none)
    (hdD : (cs.map SCall.item).Pairwise (fun a b : SItem => ∀ k, a.dr k → ¬ b.dr k))
    (hSI : ∀ c ∈ cs, ∀ k, c.S k → ∀ c' ∈ cs, (c'.isInt = true ∨ c'.isChr = true) → k ≠ c'.rp ∧ k ≠ c'.rl)
    (hvlV : ∀ c ∈ cs, c.isVar = true → c.isInt = false → (c.item.vl x0.s.m).toNat < 2 ^ 50)
    (hvdI : ∀ c ∈ cs, c.isInt = true → (x0.s.m sdest).toNat + Tcap ≤ c.item.en - c.item.dl ∨ c.item.en ≤ (x0.s.m sdest).toNat)
    (hLn : cs.length * 2 ^ 50 < 2 ^ 64)
    (huv : ∀ c ∈ cs, c.isVar = false → c.u ≠ c.v) (htu : ∀ c ∈ cs, c.isVar = false → tot ≠ c.u ∧ tot ≠ c.v)
    (hS : ∀ c ∈ cs, ∀ k, c.S k → ¬ SCall.W cs k ∧ k ≠ tot ∧ ∀ c' ∈ cs, c'.isVar = false → k ≠ c'.rp ∧ k ≠ c'.rl)
    (hC : ∀ c ∈ cs, c.isVar = false → c.Callee sh (x0.s.m c.p) (x0.s.m c.q))
    (hsub : ∀ c ∈ cs, c.isVar = false → ∀ cl r ob' sr', BIt.call cl r ob' sr' ∈ c.G.items → ∀ k v, sr' k = some v → c.sr k = some v)
    (hobsr : ∀ c ∈ cs, c.isVar = false → ∀ hb : Nat → BitVec 8, (∀ k v, c.sr k = some v → hb k = v) → outB sh hb c.G.items = c.ob)
    (hob : ∀ c ∈ cs, c.isVar = false → c.ob.length = tw c.G.items * 2 ^ sh)
    (hEnvB : ∀ c ∈ cs, c.isVar = false → EnvOn (c.Env sh) P (c.g + 1 + c.G.pre.size) (c.g + 1 + c.G.pre.size + (c.G.body sh).size))
    (hG : ∀ c ∈ cs, c.isVar = false → ∀ k z, (fnFrame c.G.pre (c.G.body sh))[k]? = some z → P[c.g + k]? = some z)
    (hg' : ∀ c ∈ cs, c.isVar = false → ∀ b, (∀ k z, (stkCntBlk sh tot c.rp c.rl c.t c.args)[k]? = some z → P[b + k]? = some z) →
      (Int.ofNat (b + c.args.size + 6) + c.t).toNat = c.g)
    (hd : ∀ c ∈ cs, c.isVar = false → c.d < 2 ^ 40)
    (hlen0 : ∀ c ∈ cs, c.isVar = false → tw c.G.items ≤ c.d * (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum ∧
      c.d * (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum < 2 ^ 40)
    (hBmax0 : ∀ c ∈ cs, c.isVar = false → c.d * (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum * 2 ^ sh + 15 ≤ Bmax)
    (hroom0 : K + cs.length * Bmax ≤ x0.sp.toNat)
    (hFrK : ∀ c ∈ cs, c.isVar = false → ∀ k, c.Fr k → k < K)
    (hPrK : ∀ c ∈ cs, c.isVar = false → ∀ D, K ≤ D → D ≤ x0.sp.toNat → SCall.PrT sh c D)
    (hsrK : ∀ c ∈ cs, ∀ k v, c.sr k = some v → k < K)
    (hsrFr : ∀ c ∈ cs, c.isVar = false → ∀ c' ∈ cs, ∀ k v, c'.sr k = some v → ¬ c.Fr k)
    (hobV : ∀ c ∈ cs, c.isVar = true → c.isInt = false → c.isChr = false → c.ob.length = (c.item.vl x0.s.m).toNat * w)
    (hsrV : ∀ c ∈ cs, c.isVar = true → c.isInt = false → c.isChr = false → ∀ (j : Nat) (hj : j < c.ob.length), c.sr ((c.item.vp x0.s.m).toNat + j) = some c.ob[j])
    (hvd : ∀ c ∈ cs, c.isVar = true → c.isInt = false → c.isChr = false → (x0.s.m sdest).toNat + Tcap ≤ (c.item.vp x0.s.m).toNat ∨ (c.item.vp x0.s.m).toNat + (c.item.vl x0.s.m).toNat * w ≤ (x0.s.m sdest).toNat)
    (hvov : ∀ c ∈ cs, c.isVar = true → c.isInt = false → c.isChr = false → (c.item.vp x0.s.m).toNat + (c.item.vl x0.s.m).toNat * w < 2 ^ 64)
    (hsr0 : ∀ c ∈ cs, ∀ k v, c.sr k = some v → x0.hb k = v)
    (hdest : (x0.s.m sdest).toNat + Tcap ≤ K) (hTcap : (cs.map (fun c => c.ob.length)).sum ≤ Tcap)
    (hP : ∀ k z, (stkBuildCode sh tot scur sdest slim (stkCntCode sh tot (cs.map SCall.item)) (stkWrCode sh scur (cs.map SCall.item)))[k]? = some z → P[b + k]? = some z)
    (hE : P[b + (stkBuildCode sh tot scur sdest slim (stkCntCode sh tot (cs.map SCall.item)) (stkWrCode sh scur (cs.map SCall.item))).size]? = some (I3.spMov 29))
    (hpc : x0.s.pc = b) :
    ∃ y fin z : HSt, Steps3 P x0 z ∧ z.s.pc = b + (stkBuildCode sh tot scur sdest slim (stkCntCode sh tot (cs.map SCall.item)) (stkWrCode sh scur (cs.map SCall.item))).size + 1 ∧
      z.sp = fin.s.r 29 ∧ z.s.r = fin.s.r ∧ z.hb = fin.hb ∧
      SInv tot cs x0 K Bmax 0 y ∧ rdSrc y.hb w y.s.m (cs.map SCall.item) = (cs.map SCall.ob).flatten ∧
      (sumN y.s.m (cs.map SCall.item) ≤ (y.s.m slim).toNat → z.s.r 0 = x0.s.m sdest ∧ (z.s.r 1).toNat = sumN y.s.m (cs.map SCall.item) ∧
        (∀ j, j < sumN y.s.m (cs.map SCall.item) * w → ((cs.map SCall.ob).flatten)[j]? = some (z.hb ((x0.s.m sdest).toNat + j)))) ∧
      ((y.s.m slim).toNat < sumN y.s.m (cs.map SCall.item) → z.s.r 0 = 0 ∧ z.s.r 1 = 0) := by
  have hncV : ∀ c ∈ cs, c.isVar = false → c.isChr = false := fun c hc hv => by
    cases h : c.isChr
    · rfl
    · have := (hchrV c hc h).1; rw [hv] at this; exact absurd this (by simp)
  have hBmax : ∀ c ∈ cs, c.isVar = false → c.B sh x0 ≤ Bmax := fun c hc hv =>
    Nat.le_trans (B_le_of sh hsh x0 c (Nat.lt_trans (hd c hc hv) (by decide)) (Nat.lt_trans (hlen0 c hc hv).2 (by decide))) (hBmax0 c hc hv)
  have hovf0 : ∀ c ∈ cs, c.isVar = false → (ringW (mEff c.p c.q c.u c.v x0) c.d c.els 0).toNat * 2 ^ sh + 15 < 2 ^ 64 :=
    fun c hc hv => hovf0_of _ _ _ _ hsh (Nat.lt_trans (hd c hc hv) (by decide)) (Nat.lt_trans (hlen0 c hc hv).2 (by decide))
  have hndG : ∀ c ∈ cs, ∀ c' ∈ cs, c.item ≠ c'.item → (c.item.cw ∨ c'.item.cw) →
      c.rp ≠ c'.rp ∧ c.rp ≠ c'.rl ∧ c.rl ≠ c'.rp ∧ c.rl ≠ c'.rl := by
    intro c hc c' hc' hne hcw
    have hsym : ∀ a b : SItem, ((a.cw ∨ b.cw) → a.rp ≠ b.rp ∧ a.rp ≠ b.rl ∧ a.rl ≠ b.rp ∧ a.rl ≠ b.rl) →
        ((b.cw ∨ a.cw) → b.rp ≠ a.rp ∧ b.rp ≠ a.rl ∧ b.rl ≠ a.rp ∧ b.rl ≠ a.rl) :=
      fun a b h hv => let ⟨h1, h2, h3, h4⟩ := h hv.symm; ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩
    exact pw_forall _ hsym _ hnd _ (List.mem_map_of_mem hc) _ (List.mem_map_of_mem hc') hne hcw
  have hndC : ∀ c ∈ cs, ∀ c' ∈ cs, c.isVar = false → c'.isVar = true →
      c'.rp ≠ c.rp ∧ c'.rp ≠ c.rl ∧ c'.rl ≠ c.rp ∧ c'.rl ≠ c.rl := by
    intro c hc c' hc' hv hv'
    refine hndG c' hc' c hc ?_ (Or.inr (Or.inl hv))
    intro h
    have : c'.isVar = c.isVar := congrArg SItem.var h
    rw [hv, hv'] at this
    exact absurd this (by simp)
  have hndC2 : ∀ c ∈ cs, ∀ c' ∈ cs, c.isInt = true → c'.isInt = false →
      c'.rp ≠ c.rp ∧ c'.rp ≠ c.rl ∧ c'.rl ≠ c.rp ∧ c'.rl ≠ c.rl := by
    intro c hc c' hc' hi hi'
    refine hndG c' hc' c hc ?_ (Or.inr (Or.inr (Or.inl hi)))
    intro h
    have : c'.isInt = c.isInt := congrArg SItem.ik h
    rw [hi, hi'] at this
    exact absurd this (by simp)
  have hintVV : ∀ c ∈ cs, c.isInt = true → ∀ y : HSt, y.s.m c.rp = BitVec.ofNat 64 (c.item.en - c.item.dl) →
      y.s.m c.rl = BitVec.ofNat 64 c.item.dl →
      (c.item.vp y.s.m).toNat = c.item.en - c.item.dl ∧ (c.item.vl y.s.m).toNat = c.item.dl := by
    intro c hc h y hrp hrl
    obtain ⟨hv, hl⟩ := hvI c hc h
    obtain ⟨hen1, hen2, hdl, hdl50⟩ := henI c hc h
    have hil : c.item.isLit = false := by simp [SItem.isLit, SCall.item, hl]
    have e1 : c.item.vp y.s.m = y.s.m c.rp := by
      unfold SItem.vp; rw [if_neg (by simp [hil])]; rfl
    have e2 : c.item.vl y.s.m = y.s.m c.rl := by
      unfold SItem.vl; rw [if_neg (by simp [hil])]; rfl
    constructor
    · rw [e1, hrp, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    · rw [e2, hrl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hIint : ∀ c ∈ cs, c.isInt = true → ∀ (n b' : Nat) (x : HSt), x.s.pc = b' → SInv tot cs x0 K Bmax (n + 1) x →
      (∀ k z, (c.item.blk sh tot)[k]? = some z → P[b' + k]? = some z) →
      ∃ y, Steps3 P x y ∧ y.s.pc = b' + (c.item.blk sh tot).size ∧
        ItemOutM w tot (SCall.W cs) (fun k => ∃ c' ∈ cs, ∃ v, c'.sr k = some v) c.item (obs c.item) x y ∧ SInv tot cs x0 K Bmax n y := by
    intro c hc hI0 n b' x hpc' hinv hP'
    obtain ⟨hv, hl⟩ := hvI c hc hI0
    have hw1 : w = 1 ∨ w = 4 ∨ w = 8 := by
      rcases hsh with h | h | h
      · left; rw [← hw, h]
      · right; left; rw [← hw, h]
      · right; right; rw [← hw, h]
    obtain ⟨hen1, hen2, hdl, hdl50⟩ := henI c hc hI0
    have hF := hinv.2.2.2.2.2
    have hs : (n + 1) * 2 ^ 50 = n * 2 ^ 50 + 2 ^ 50 := Nat.succ_mul n _
    have hT : (x.s.m tot).toNat + c.item.dl < 2 ^ 64 := by omega
    have hik' : c.item.ik = true := hI0
    have hv' : c.item.var = true := hv
    have hl' : c.item.lit = false := hl
    obtain ⟨y, g1, p1, ho⟩ := stkIntItem_ok sh w tot (SCall.W cs) (fun k => ∃ c' ∈ cs, ∃ v, c'.sr k = some v) c.item hik' hv' hl' (by simp [SCall.item, hIc c hc hI0])
      (by simp [SCall.item, hI0]) hw1 P b' hP' (hcellI c hc).2.1 (hcellI c hc).2.2.1 (hcellI c hc).1 hen1 hen2 hdl x hpc' hT
    refine ⟨y, g1, p1, ?_, ?_⟩
    · rw [hobs c hc, hobI c hc hI0]; exact ho
    · obtain ⟨hio, -, -, hsp1, -, -, hkP, -, -, hintc, -⟩ := ho
      obtain ⟨hcells, hrp, hrl, hysp⟩ := hintc hik'
      have hrl' : y.s.m c.rl = BitVec.ofNat 64 c.item.dl := hrl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c' hc' k hk
        have hSk := hS c' hc' k hk
        have hSi := hSI c' hc' k hk c hc (Or.inl hI0)
        rw [hcells k hSk.2.1 hSi.1 hSi.2]
        exact hinv.1 c' hc' k hk
      · rw [hysp]
        have : (n + 1) * Bmax = n * Bmax + Bmax := Nat.succ_mul n Bmax
        have := hinv.2.1
        omega
      · intro c' hc' k v' hk
        have hnd' : ¬ c.item.dr k := fun hd => by
          have := (hdrI c hc hI0 k hd).2 c' hc'
          rw [this] at hk
          exact absurd hk (by simp)
        rw [hkP k ⟨c', hc', v', hk⟩ hnd']
        exact hinv.2.2.1 c' hc' k v' hk
      · intro c' hc' hvc' hnc'
        obtain ⟨d1, d2, d3, d4⟩ := hndC2 c hc c' hc' hI0 hnc'
        rw [hcells c'.rp (hcellI c' hc').2.1 d1 d2, hcells c'.rl (hcellI c' hc').2.2.1 d3 d4]
        exact hinv.2.2.2.1 c' hc' hvc' hnc'
      · rw [hysp]; exact hinv.2.2.2.2.1
      · have hil : c.item.isLit = false := by simp [SItem.isLit, SCall.item, hl]
        have e1 : c.item.vl y.s.m = y.s.m c.rl := by
          unfold SItem.vl; rw [if_neg (by simp [hil])]; rfl
        have hvlN : (c.item.vl y.s.m).toNat = c.item.dl := by
          rw [e1, hrl', BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have e : (y.s.m tot).toNat = (x.s.m tot).toNat + c.item.dl := by
          rw [hio.1, BitVec.toNat_add, hvlN]; exact Nat.mod_eq_of_lt (by omega)
        omega
  have hI : ∀ it ∈ cs.map SCall.item, ∀ (n b' : Nat) (x : HSt), x.s.pc = b' → SInv tot cs x0 K Bmax (n + 1) x →
      (∀ k z, (it.blk sh tot)[k]? = some z → P[b' + k]? = some z) →
      ∃ y, Steps3 P x y ∧ y.s.pc = b' + (it.blk sh tot).size ∧
        ItemOutM w tot (SCall.W cs) (fun k => ∃ c' ∈ cs, ∃ v, c'.sr k = some v) it (obs it) x y ∧ SInv tot cs x0 K Bmax n y := by
    intro it hit n b' x hpc' hinv hP'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
    by_cases hI0 : c.isInt = true
    · exact hIint c hc hI0 n b' x hpc' hinv hP'
    have hnI : c.isInt = false := by simpa using hI0
    by_cases hv : c.isVar = true
    · by_cases hchr : c.isChr = true
      · -- 文字の項 `(t ' i)`
        obtain ⟨hv1, hl1, hi1, hll⟩ := hchrV c hc hchr
        have hck' : c.item.ck = true := hchr
        have hblkc : c.item.blk sh tot = cntBlk tot (BIt.chr c.ld c.rp c.ch) := by
          simp [SItem.blk, SCall.item, hchr, hi1]
        rw [hblkc] at hP' ⊢
        have hF := hinv.2.2.2.2.2
        have hs : (n + 1) * 2 ^ 50 = n * 2 ^ 50 + 2 ^ 50 := Nat.succ_mul n _
        have hT : (x.s.m tot).toNat + 1 < 2 ^ 64 := by omega
        obtain ⟨y, g, ypc, ycc, ytot, ym, yh, yhb, ysp, ystk⟩ := stkChrCnt_ok tot c.rp c.ld c.ch (hldC c hc hchr) (hcellI c hc).2.1 P b' hP' x hpc' hT
        have hvlv : c.item.vl y.s.m = BitVec.ofInt 64 c.ll := by simp [SItem.vl, SItem.isLit, SCall.item, hv, hl1]
        have hvl : (c.item.vl y.s.m).toNat = (if c.ch = 0 then 0 else 1) := by
          rw [hvlv, hll]; split <;> rfl
        have hle1 : (if c.ch = 0 then 0 else 1) ≤ 1 := by split <;> omega
        have hobc := hobC c hc hchr
        have hytb : y.s.m tot = x.s.m tot + c.item.vl y.s.m := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hvl, ytot]
          exact (Nat.mod_eq_of_lt (by omega)).symm
        refine ⟨y, g, ypc, ?_, ?_⟩
        · refine ⟨⟨hytb, fun j _ h1 _ h3 => ym j h3 h1, yh, ystk, fun _ => ycc⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hobs c hc, hobc, List.length_map, List.length_range, hvl]
          · rw [hobs c hc, hobc]
            unfold SItem.outL
            rw [hvl]
            apply List.map_congr_left
            intro j _
            simp [SCall.item, hchr]
          · rw [ysp]; exact Nat.le_refl _
          · intro j hj
            rw [SItem.sw_ck _ _ hck'] at hj; simp at hj
          · intro k _ _; rw [yhb]
          · intro k _ _; rw [yhb]
          · intro h; exact absurd h (by simp [SCall.item, hv])
          · intro _ _ h; rw [hck'] at h; exact absurd h (by simp)
          · intro h; exact absurd h (by simp [SCall.item, hi1])
          · intro _; exact ⟨fun j hj1 hj2 => ym j hj1 hj2, ysp, yhb⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro c' hc' k hk
            have hSk := hS c' hc' k hk
            have hSi := hSI c' hc' k hk c hc (Or.inr hchr)
            rw [ym k hSk.2.1 hSi.1]
            exact hinv.1 c' hc' k hk
          · rw [ysp]
            have : (n + 1) * Bmax = n * Bmax + Bmax := Nat.succ_mul n Bmax
            have := hinv.2.1
            omega
          · intro c' hc' k v' hk
            rw [yhb]; exact hinv.2.2.1 c' hc' k v' hk
          · intro c' hc' hvc' hnc'
            by_cases hcc : c' = c
            · subst hcc
              refine ⟨fun h => absurd h (by simp [hchr]), fun _ => ⟨?_, Or.inr ycc⟩⟩
              rw [ym c'.rl (hcellI c' hc').2.2.1 (hcellI c' hc').1.symm]
              exact ((hinv.2.2.2.1 c' hc' hv hnI).2 hchr).1
            · have hD := hchrD c hc hchr c' hc' hcc
              rw [ym c'.rp (hcellI c' hc').2.1 (fun e => hD.1 e.symm), ym c'.rl (hcellI c' hc').2.2.1 (fun e => hD.2.1 e.symm)]
              exact hinv.2.2.2.1 c' hc' hvc' hnc'
          · rw [ysp]; exact hinv.2.2.2.2.1
          · rw [ytot]
            omega
      have hckc : c.isChr = false := by simpa using hchr
      -- 変数の文字列の項
      have hv' : c.item.var = true := hv
      obtain ⟨y, g1, p1, ym, ymo, yh, yhb, ysp, ystk⟩ := varItem_ok sh tot c.item hv' hnI (by simp [SCall.item, hckc]) P b' x hP' hpc'
      have hrpt := (hcellI c hc).2.1
      have hrlt := (hcellI c hc).2.2.1
      have hx4 := (hinv.2.2.2.1 c hc hv hnI).1 hckc
      have hyrp : y.s.m c.rp = x0.s.m c.rp := by rw [ymo c.rp hrpt]; exact hx4.1
      have hyrl : y.s.m c.rl = x0.s.m c.rl := by rw [ymo c.rl hrlt]; exact hx4.2
      have hyvp : c.item.vp y.s.m = c.item.vp x0.s.m := SItem.vp_cong _ _ _ hyrp
      have hyvl : c.item.vl y.s.m = c.item.vl x0.s.m := SItem.vl_cong _ _ _ hyrl
      have hxvl : c.item.vl x.s.m = c.item.vl x0.s.m := SItem.vl_cong _ _ _ hx4.2
      refine ⟨y, g1, p1, ?_, ?_⟩
      · have hlen := hobV c hc hv hnI hckc
        refine ⟨⟨?_, fun j _ _ _ hj => ymo j hj, yh, ystk, fun h => absurd h (by simp [SCall.item, hckc])⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ym, hyvl, hxvl]
        · rw [hobs c hc, hyvl]; exact hlen
        · have hik : c.item.ik = false := hnI
          rw [hobs c hc]
          apply List.ext_getElem?
          intro j
          unfold SItem.outL
          by_cases hj : j < c.ob.length
          · have hjr : j < (c.item.vl y.s.m).toNat * w := by rw [hyvl, ← hlen]; exact hj
            rw [List.getElem?_map, List.getElem?_range hjr]
            have hckc' : c.item.ck = false := by simp [SCall.item, hckc]
            simp only [Option.map_some, hckc', hik, Bool.false_eq_true, if_false]
            have h1 := hinv.2.2.1 c hc _ _ (hsrV c hc hv hnI hckc j hj)
            rw [hyvp, yhb, h1]
            simp [List.getElem?_eq_getElem hj]
          · rw [List.getElem?_eq_none (by omega), List.getElem?_map,
              List.getElem?_eq_none (by simp; rw [hyvl, ← hlen]; omega)]
            rfl
        · rw [ysp]; exact Nat.le_refl _
        · intro j hj
          left
          have hsw : c.item.sw w = w := by
            simp [SItem.sw, SCall.item, hckc, hnI]
          rw [hsw, hyvl, ← hlen] at hj
          rw [hyvp]
          exact ⟨c, hc, _, hsrV c hc hv hnI hckc j hj⟩
        · intro k _ _; rw [yhb]
        · intro k _ _; rw [yhb]
        · intro h; exact absurd h (by simp [SCall.item, hv])
        · intro _ _ _; exact ⟨ymo, ysp⟩
        · intro h; exact absurd h (by simp [SCall.item, hnI])
        · intro h; exact absurd h (by simp [SCall.item, hckc])
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro c' hc' k hk
          rw [ymo k (hS c' hc' k hk).2.1]
          exact hinv.1 c' hc' k hk
        · rw [ysp]
          have : (n + 1) * Bmax = n * Bmax + Bmax := Nat.succ_mul n Bmax
          have := hinv.2.1
          omega
        · intro c' hc' k v' hk
          rw [yhb]; exact hinv.2.2.1 c' hc' k v' hk
        · intro c' hc' hvc' hnc'
          have h1 := (hcellI c' hc').2.1
          have h2 := (hcellI c' hc').2.2.1
          rw [ymo c'.rp h1, ymo c'.rl h2]
          exact hinv.2.2.2.1 c' hc' hvc' hnc'
        · rw [ysp]; exact hinv.2.2.2.2.1
        · have hF := hinv.2.2.2.2.2
          have hs : (n + 1) * 2 ^ 50 = n * 2 ^ 50 + 2 ^ 50 := Nat.succ_mul n _
          have hvl50 : (c.item.vl x.s.m).toNat < 2 ^ 50 := by rw [hxvl]; exact hvlV c hc hv hnI
          have e : (y.s.m tot).toNat = (x.s.m tot).toNat + (c.item.vl x.s.m).toNat := by
            rw [ym, BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
          omega
    · have hv : c.isVar = false := by simpa using hv
      have hn := nlvStk_ok sh (x0.s.m c.p) (x0.s.m c.q) hsh c.G c.Frin (c.Env sh) (c.Prin sh) (hC c hc hv).1
        (hC c hc hv).2 c.ob c.sr (hsub c hc hv) (hobsr c hc hv) c.g
      have key := stkItemArgs_hI sh hsh tot c.rp c.rl c.t c.p c.q c.u c.v c.d c.els (huv c hc hv) (htu c hc hv).1 (htu c hc hv).2
        (hcellI c hc).1 (hcellI c hc).2.1 (hcellI c hc).2.2.1
        (SInv tot cs x0 K Bmax (n + 1)) (SInv tot cs x0 K Bmax n) P c.Fr (fun D => SCall.PrT sh c D ∧ ∀ k, c.Fr k → k < D)
        (c.Env sh) (fun a b => a = x0.s.m c.p ∧ b = x0.s.m c.q) c.G.pre (c.G.body sh) c.g (tw c.G.items) c.ob c.sr c.G.sdest c.G.slim
        (NGood sh (x0.s.m c.p) (x0.s.m c.q) c.G c.Frin (c.Prin sh))
        (fun P' hP'' x1 h1 h2 h3 h4 h5 => hn.1 P' hP'' x1 h1 h2 h3 h4.1 h5) hn.2 (hEnvB c hc hv) (hG c hc hv) (hg' c hc hv) (hob c hc hv) w hw
        (fun p hp k hk => hp.2 k hk)
        (fun x hx => by rw [ringW_stable cs x0 x c hc hv (huv c hc hv) hx.1]; exact hovf0 c hc hv)
        (fun x hx => by
          rw [ringW_stable cs x0 x c hc hv (huv c hc hv) hx.1]
          have h1 := hBmax c hc hv
          have h2 := hx.2.1
          have h3 : Bmax ≤ (n + 1) * Bmax := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
          unfold SCall.B at h1
          omega)
        (hd c hc hv)
        (fun x hx => ⟨hx.1 c hc c.p ⟨hv, Or.inl rfl⟩, hx.1 c hc c.q ⟨hv, Or.inr (Or.inl rfl)⟩⟩)
        (fun x hx => by
          rw [sumM_stable cs x0 x c hc hv (huv c hc hv) hx.1]; exact hlen0 c hc hv)
        (fun x hx => by
          rw [ringW_stable cs x0 x c hc hv (huv c hc hv) hx.1]
          have h1 := hBmax c hc hv
          have h2 := hx.2.1
          have h3 : Bmax ≤ (n + 1) * Bmax := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
          unfold SCall.B at h1
          have hle : (stkBytes sh (ringW (mEff c.p c.q c.u c.v x0) c.d c.els 0)).toNat ≤ x.sp.toNat := by omega
          have hsub' : (x.sp - stkBytes sh (ringW (mEff c.p c.q c.u c.v x0) c.d c.els 0)).toNat =
              x.sp.toNat - (stkBytes sh (ringW (mEff c.p c.q c.u c.v x0) c.d c.els 0)).toNat :=
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)
          have hK : K ≤ (x.sp - stkBytes sh (ringW (mEff c.p c.q c.u c.v x0) c.d c.els 0)).toNat := by
            rw [hsub']
            have : (n + 1) * Bmax = n * Bmax + Bmax := Nat.succ_mul n Bmax
            omega
          have hxs := hx.2.2.2.2.1
          exact ⟨hPrK c hc hv _ hK (by omega), fun k hk => Nat.lt_of_lt_of_le (hFrK c hc hv k hk) hK⟩)
        (fun x hx k v' hk => hx.2.2.1 c hc k v' hk)
        (fun x y hx hout hfr => by
          rw [ringW_stable cs x0 x c hc hv (huv c hc hv) hx.1] at hfr
          have h1 := hBmax c hc hv
          have h2 := hx.2.1
          unfold SCall.B at h1
          have hsp := hfr.1
          have hxs := hx.2.2.2.2.1
          have hK : K ≤ y.sp.toNat := by
            have : (n + 1) * Bmax = n * Bmax + Bmax := Nat.succ_mul n Bmax
            have : 0 ≤ n * Bmax := Nat.zero_le _
            omega
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro c' hc' k hk
            obtain ⟨hnW, hnt, hnr⟩ := hS c' hc' k hk
            have hnn : ¬ (k = c.u ∨ k = c.v) := fun h => hnW ⟨c, hc, h⟩
            rw [hout.1.2.1 k hnn (hnr c hc hv).1 (hnr c hc hv).2 hnt]
            exact hx.1 c' hc' k hk
          · have : (n + 1) * Bmax = n * Bmax + Bmax := Nat.succ_mul n Bmax
            omega
          · intro c' hc' k v' hk
            have hkK := hsrK c' hc' k v' hk
            rw [hfr.2 k (hsrFr c hc hv c' hc' k v' hk) (Or.inl (by omega))]
            exact hx.2.2.1 c' hc' k v' hk
          · intro c' hc' hvc' hnc'
            obtain ⟨d1, d2, d3, d4⟩ := hndC c hc c' hc' hv hvc'
            have e1 := (hcellI c' hc').2.1
            have e2 := (hcellI c' hc').2.2.1
            have e3 := (hcellI c' hc').2.2.2.1
            have e4 := (hcellI c' hc').2.2.2.2.1
            have n1 : ¬ (c'.rp = c.u ∨ c'.rp = c.v) := fun h => e3 ⟨c, hc, h⟩
            have n2 : ¬ (c'.rl = c.u ∨ c'.rl = c.v) := fun h => e4 ⟨c, hc, h⟩
            rw [hout.1.2.1 c'.rp n1 d1 d2 e1, hout.1.2.1 c'.rl n2 d3 d4 e2]
            exact hx.2.2.2.1 c' hc' hvc' hnc'
          · omega
          · have hF := hx.2.2.2.2.2
            have hs : (n + 1) * 2 ^ 50 = n * 2 ^ 50 + 2 ^ 50 := Nat.succ_mul n _
            have hw0 : 0 < 2 ^ sh := Nat.two_pow_pos sh
            have hrl50 : (y.s.m c.rl).toNat < 2 ^ 50 := by
              have h1 := hout.2.2.1
              have h2 := hob c hc hv
              rw [← hw] at h1
              have h3 : (y.s.m c.rl).toNat = tw c.G.items := Nat.eq_of_mul_eq_mul_right hw0 (h1.symm.trans h2)
              have h4 := hlen0 c hc hv
              omega
            have ht : y.s.m tot = x.s.m tot + y.s.m c.rl := by
              have := hout.1.1
              simpa [SItem.vl, SItem.isLit] using this
            have e : (y.s.m tot).toNat = (x.s.m tot).toNat + (y.s.m c.rl).toNat := by
              rw [ht, BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
            omega)
      have hblk : c.item.blk sh tot = SItem.blk sh tot ⟨argsCode c.p c.q c.u c.v ++ (boundL c.d c.els).toArray, c.rp, c.rl, c.t, false, false, 0, 0, false, false, 0, 0⟩ := by
        simp [SCall.item, SCall.args, SItem.blk, SItem.isLit, hv, hnI, hncV c hc hv]
      obtain ⟨y, g1, p1, ho, hy⟩ := key b' x hpc' hinv (by rw [← hblk]; exact hP')
      refine ⟨y, g1, by rw [hblk]; exact p1, ?_, hy⟩
      have ho0 : ItemOutH w tot (SCall.W cs) ⟨argsCode c.p c.q c.u c.v ++ (boundL c.d c.els).toArray, c.rp, c.rl, c.t, false, false, 0, 0, false, false, 0, 0⟩ c.ob x y :=
        ItemOutH_mono w tot (fun j => j = c.u ∨ j = c.v) (SCall.W cs) (fun j hj => by rcases hj with rfl | rfl <;> exact ⟨c, hc, by simp⟩) _ c.ob x y ho
      have ho' : ItemOutH w tot (SCall.W cs) c.item (obs c.item) x y := by
        rw [hobs c hc]
        exact ItemOutH_item w tot (SCall.W cs) ⟨argsCode c.p c.q c.u c.v ++ (boundL c.d c.els).toArray, c.rp, c.rl, c.t, false, false, 0, 0, false, false, 0, 0⟩ c.item rfl rfl rfl hv (by simp [SCall.item, hncV c hc hv]) c.ob x y ho0
      refine ItemOutM_of_H w tot _ _ c.item (obs c.item) x y hv hnI (by simp [SCall.item, hncV c hc hv]) ho' ?_
      intro k hk
      obtain ⟨c', hc', v, hkv⟩ := hk
      rw [hy.2.2.1 c' hc' k v hkv, hinv.2.2.1 c' hc' k v hkv]
  have hlenIts : (cs.map SCall.item).length = cs.length := List.length_map _
  have hsp64 := x0.sp.isLt
  have hcellIt : ∀ it ∈ cs.map SCall.item, it.rp ≠ it.rl ∧ it.rp ≠ tot ∧ it.rl ≠ tot ∧ ¬ SCall.W cs it.rp ∧ ¬ SCall.W cs it.rl ∧ ¬ SCall.W cs tot := by
    intro it hit
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
    exact hcellI c hc
  have hcell2It : ∀ it ∈ cs.map SCall.item, it.rp ≠ scur ∧ it.rl ≠ scur ∧ it.rp ≠ slim ∧ it.rl ≠ slim ∧ it.rp ≠ sdest ∧ it.rl ≠ sdest := by
    intro it hit
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
    exact hcell2 c hc
  have hsdestOut : ∀ y : HSt, ∀ u : HSt, (∀ j, ¬ SCall.W cs j → (∀ it ∈ cs.map SCall.item, it.cw → j ≠ it.rp ∧ j ≠ it.rl) → j ≠ tot → y.s.m j = u.s.m j) →
      y.s.m sdest = u.s.m sdest := by
    intro y u hfr
    apply hfr sdest hWa.2 _ (Ne.symm htD)
    intro it hit _
    exact ⟨fun he => (hcell2It it hit).2.2.2.2.1 he.symm, fun he => (hcell2It it hit).2.2.2.2.2 he.symm⟩
  have hsumTc : ∀ y : HSt, rdSrc y.hb w y.s.m (cs.map SCall.item) = ((cs.map SCall.item).map obs).flatten →
      sumN y.s.m (cs.map SCall.item) * w ≤ Tcap := by
    intro y hrd'
    have hl := congrArg List.length hrd'
    rw [rdSrc_length, flat_len cs obs hobs] at hl
    omega
  have hKx : K ≤ x0.sp.toNat := by
    have : 0 ≤ cs.length * Bmax := Nat.zero_le _
    omega
  have hKx' := x0.sp.isLt
  obtain ⟨y, fin, z, hs, hpz, hzs, hzr, hzb, hy, hrd, h1, h2⟩ := stkBuildEpi_ok sh w tot scur sdest slim hw hsh htS htD hcS hcD (SCall.W cs)
    (fun k => ∃ c' ∈ cs, ∃ v, c'.sr k = some v)
    (fun n => SInv tot cs x0 K Bmax n) P (cs.map SCall.item) obs b x0 hcellIt hcell2It hWa (fun it hi hl => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
      by_cases h : c.isInt = true
      · have := (hvI c hc h).2
        simp [SCall.item, SItem.isLit, this] at hl
      · simpa [SCall.item] using h)
    (fun it hi h => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi; exact ⟨(hchrV c hc h).1, (hchrV c hc h).2.1, (hchrV c hc h).2.2.2⟩)
    (fun it hi h => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi; rfl)
    hnd
    (fun it hi k hdr => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
      have hI0 : c.isInt = true := hdr.1
      rintro ⟨c', hc', v, hv⟩
      rw [(hdrI c hc hI0 k hdr).2 c' hc'] at hv
      exact absurd hv (by simp))
    (fun n x hx it hi k hdr => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
      have hI0 : c.isInt = true := hdr.1
      have := (hdrI c hc hI0 k hdr).1
      have := hx.2.2.2.2.1
      omega)
    hdD hI
    (fun u um uh uhb usp ustk => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc k hk
        rw [congrFun um k]
        simp [(hS c hc k hk).2.1]
      · rw [usp, hlenIts]; exact hroom0
      · intro c hc k v hk
        rw [uhb]; exact hsr0 c hc k v hk
      · intro c hc _ _
        have e1 := (hcellI c hc).2.1
        have e2 := (hcellI c hc).2.2.1
        have h1 : u.s.m c.rp = x0.s.m c.rp := by rw [congrFun um c.rp]; simp [e1]
        have h2 : u.s.m c.rl = x0.s.m c.rl := by rw [congrFun um c.rl]; simp [e2]
        exact ⟨fun _ => ⟨h1, h2⟩, fun _ => ⟨h2, Or.inl h1⟩⟩
      · rw [usp]; exact Nat.le_refl _
      · have h0 : u.s.m tot = 0 := by rw [congrFun um tot]; simp
        rw [h0, hlenIts]; simpa using hLn)
    (fun u y h => by
      obtain ⟨⟨⟨hcn, hrd'⟩, hrg⟩, hum, husp⟩ := h
      have hTc := hsumTc y hrd'
      omega)
    (fun u y h => by
      obtain ⟨⟨⟨hcn, hrd'⟩, hrg⟩, hum, husp⟩ := h
      have hu64 := u.sp.isLt
      have hTc := hsumTc y hrd'
      have ysd := hsdestOut y u hcn.2.1
      have usd : u.s.m sdest = x0.s.m sdest := by rw [congrFun hum sdest]; simp [Ne.symm htD]
      have h4 : SInv tot cs x0 K Bmax 0 y := hcn.2.2.2.2
      have hKy : K ≤ y.sp.toNat := by have := h4.2.1; omega
      refine ⟨fun it hit => ?_, ?_, fun it hit hckg => ?_⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
        by_cases hint : c.isInt = true
        · have hsw : c.item.sw w = 1 := by
            simp [SItem.sw, SCall.item, hIc c hc hint, hint]
          obtain ⟨hr1, hr2⟩ := hintVV c hc hint y ((hrg _ hit).2.2.1 hint).1 ((hrg _ hit).2.2.1 hint).2
          have := henI c hc hint
          rw [hr1, hr2, hsw]; omega
        have hnI : c.isInt = false := by simpa using hint
        by_cases hchr : c.isChr = true
        · rw [SItem.sw_ck _ _ (show c.item.ck = true from hchr), Nat.mul_zero, Nat.add_zero]; exact BitVec.isLt _
        have hckc : c.isChr = false := by simpa using hchr
        have hsw : c.item.sw w = w := by
          simp [SItem.sw, SCall.item, hckc, hnI]
        by_cases hv : c.isVar = true
        · obtain ⟨g1, g2⟩ : y.s.m c.rp = u.s.m c.rp ∧ y.s.m c.rl = u.s.m c.rl := (hrg _ hit).2.1 hv hnI hckc
          have e1 : u.s.m c.rp = x0.s.m c.rp := by rw [congrFun hum c.rp]; simp [(hcellI c hc).2.1]
          have e2 : u.s.m c.rl = x0.s.m c.rl := by rw [congrFun hum c.rl]; simp [(hcellI c hc).2.2.1]
          rw [hsw, SItem.vp_cong y.s.m x0.s.m c.item (g1.trans e1), SItem.vl_cong y.s.m x0.s.m c.item (g2.trans e2)]
          exact hvov c hc hv hnI hckc
        · have hv' : c.isVar = false := by simpa using hv
          have := ((hrg _ hit).1 hv').2
          have hv'' : c.item.var = false := hv'
          rw [hsw, SItem.vp_cell _ _ hv'', SItem.vl_cell _ _ hv'']
          omega
      · rw [ysd, usd]; omega
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
        by_cases hint : c.isInt = true
        · have hsw : c.item.sw w = 1 := by
            simp [SItem.sw, SCall.item, hIc c hc hint, hint]
          obtain ⟨hr1, hr2⟩ := hintVV c hc hint y ((hrg _ hit).2.2.1 hint).1 ((hrg _ hit).2.2.1 hint).2
          have := henI c hc hint
          rw [ysd, usd, hr1, hr2, hsw]
          rcases hvdI c hc hint with h | h
          · left; omega
          · right; omega
        have hnI : c.isInt = false := by simpa using hint
        by_cases hchr : c.isChr = true
        · exact absurd (hckg.symm.trans (show c.item.ck = true from hchr)) (by simp)
        have hckc : c.isChr = false := by simpa using hchr
        have hsw : c.item.sw w = w := by
          simp [SItem.sw, SCall.item, hckc, hnI]
        by_cases hv : c.isVar = true
        · obtain ⟨g1, g2⟩ : y.s.m c.rp = u.s.m c.rp ∧ y.s.m c.rl = u.s.m c.rl := (hrg _ hit).2.1 hv hnI hckc
          have e1 : u.s.m c.rp = x0.s.m c.rp := by rw [congrFun hum c.rp]; simp [(hcellI c hc).2.1]
          have e2 : u.s.m c.rl = x0.s.m c.rl := by rw [congrFun hum c.rl]; simp [(hcellI c hc).2.2.1]
          rw [hsw, ysd, usd, SItem.vp_cong y.s.m x0.s.m c.item (g1.trans e1), SItem.vl_cong y.s.m x0.s.m c.item (g2.trans e2)]
          rcases hvd c hc hv hnI hckc with h | h
          · left; omega
          · right; exact h
        · have hv' : c.isVar = false := by simpa using hv
          have := ((hrg _ hit).1 hv').1
          have hv'' : c.item.var = false := hv'
          left
          rw [ysd, usd, SItem.vp_cell _ _ hv'']
          omega)
    (fun u y h it hi hck0 => by
      obtain ⟨⟨⟨hcn, hrd'⟩, hrg⟩, hum, husp⟩ := h
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
      have hTc := hsumTc y hrd'
      have ysd := hsdestOut y u hcn.2.1
      have usd : u.s.m sdest = x0.s.m sdest := by rw [congrFun hum sdest]; simp [Ne.symm htD]
      have := hKw c hc hck0
      rw [ysd, usd]; omega)
    hP hE hpc
  have hrd' := hrd
  rw [map_obs_eq cs obs hobs] at hrd'
  refine ⟨y, fin, z, hs, hpz, hzs, hzr, hzb, hy, hrd', ?_, ?_⟩
  · intro hle
    obtain ⟨a1, a2, a3⟩ := h1 hle
    refine ⟨a1, a2, fun j hj => ?_⟩
    rw [← hrd']
    exact a3 j hj
  · exact h2

#print axioms stkFn_ok
#print axioms chain_hCO
#print axioms nlvStk_ok
#print axioms stkItemArgs_hI
#print axioms boundL_ok
#print axioms stkArgs_ok
#print axioms callFn_run
#print axioms stkItemFn_ok
#print axioms stkItemFn_hI
#print axioms stkItem_ok
#print axioms stkCnt_ok
#print axioms stkWr_ok
#print axioms stkBuild_ok

#print axioms stkPre_ok
#print axioms stkPost_ok
#print axioms stkCall_ok

#print axioms buildMixedCalls_ok

/-! ### 呼び元側の閉じ込み: 自己再帰する呼び先 `exSC` を呼ぶ関数全体 -/

theorem exC_ne : exC ≠ 0 := by decide

theorem exRO_fst : ∀ n, (exRO n).1 = n
  | 0 => rfl
  | n + 1 => by
    have h := exRO_fst n
    simp [exRO, exItems, tw, h]
    split <;> first | omega | exact absurd ‹_› exC_ne

theorem tw_exIt (n : Nat) : tw (exIt n) = n + 1 := by
  simp [exIt, exItems, tw, exRO_fst]
  split <;> first | omega | exact absurd ‹_› exC_ne

theorem exFr_false : ∀ n k, ¬ exFr n k
  | 0, k => fun h => h
  | n + 1, k => fun h => by
    rcases h with ⟨ld, c0, c1, en, m, h, -⟩ | h
    · exact exIt_int n ld c0 c1 en m h
    · exact exFr_false n k h

theorem exPr_of : ∀ n D, D + (n + 1) * (n + 1) < 2 ^ 64 → exPr n D
  | 0, D, _ => trivial
  | n + 1, D, h => by
    have e : (n + 1 + 1) * (n + 1 + 1) = (n + 1) * (n + 1) + 2 * n + 3 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have hs : (n + 1) * (n + 1) ≥ n + 1 := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨fun j _ => exFr_false n _, ?_, ?_, ?_, ?_, ?_⟩
    · intro cl r ob sr hm k v hv
      rw [(exIt_call n cl r ob sr hm).2.2.2] at hv
      simp [exSr] at hv
    · intro D' h1 h2
      rw [tw_exIt] at h2
      exact exPr_of n D' (by omega)
    · rw [tw_exIt]; omega
    · intro ld s l hm; exact (exIt_str n ld s l hm).elim
    · intro ld c0 c1 en m hm; exact (exIt_int n ld c0 c1 en m hm).elim

theorem exEnvW_on (g b0 lo hi : Nat) (P : Array I3)
    (hF : ∀ k z, (fnFrame exPre exBody)[k]? = some z → P[g + k]? = some z)
    (ht : exT = (g : Int) - ((b0 + 3 + exArgs.size + 2 : Nat) : Int))
    (huniq : ∀ b, lo ≤ b → b < hi → (∀ k z, (condCall exL exInner)[k]? = some z → P[b + k]? = some z) → b = b0) :
    EnvOn (exEnvW g) P lo hi := by
  intro b h1 h2
  refine ⟨hF, fun hb => ?_⟩
  have e := huniq b h1 h2 hb
  subst e
  have : Int.ofNat (b + 3 + exArgs.size + 2) = ((b + 3 + exArgs.size + 2 : Nat) : Int) := rfl
  rw [this, ht]
  omega

def exCall (g n p q u v e rp rl : Nat) (t : Int) : SCall :=
  { exSC g n with p := p, q := q, u := u, v := v, d := n + 1, els := [e], rp := rp, rl := rl, t := t }

theorem exCall_callee (g n p q u v e rp rl : Nat) (t : Int) (hlt : n + 1 < 2 ^ 64) :
    (exCall g n p q u v e rp rl t).Callee 0 0 (BitVec.ofNat 64 n) := exCallee g n hlt

/-- 呼び元側の閉じ込み: 自己再帰する関数 `g(a, l)`(`exSC`)を呼ぶ 1 つの呼びだけの関数全体に `stkFn_ok` を当てる。
呼び先の側(`hC`・`hsub`・`hobsr`・`hob`・`hG`・`hFrK`・`hPrK`・`hsrK`・`hsrFr`・`hsr0`・`hd`・`hlen0`・`hBmax0`)は再帰の値(`exRO`・`exFr`・`exPr`・`exEnvW`)から全部出す。
残る仮定は呼び元の配置とメモリの値だけ: セルの素(`hUV`・`hRS`・`hPQ`)、入力のセルの値(`hp0`・`hq0`・`he1`)、
置き場の余地(`hroom`・`hsp`・`hdest`)、呼び先の枠の置き場所と `bl` の位置(`hF`・`ht1`・`huniq1`・`ht2`・`huniq2`・`hP`・`hE`・`hpc`)。 -/
theorem exCaller_ok (g n : Nat) (hn : n + 1 < 2 ^ 40)
    (tot scur sdest slim p q u v e rp rl : Nat) (t : Int) (cs : List SCall) (hcs : cs = [exCall g n p q u v e rp rl t])
    (htS : tot ≠ slim) (htD : tot ≠ sdest) (hcS : scur ≠ slim) (hcD : scur ≠ sdest)
    (huv : u ≠ v) (hrr : rp ≠ rl) (hrt : rp ≠ tot) (hlt' : rl ≠ tot)
    (hUV : ∀ j, (j = rp ∨ j = rl ∨ j = tot ∨ j = slim ∨ j = sdest ∨ j = p ∨ j = q ∨ j = e) → j ≠ u ∧ j ≠ v)
    (hRS : rp ≠ scur ∧ rl ≠ scur ∧ rp ≠ slim ∧ rl ≠ slim ∧ rp ≠ sdest ∧ rl ≠ sdest)
    (hPQ : ∀ k, (k = p ∨ k = q ∨ k = e) → k ≠ tot ∧ k ≠ rp ∧ k ≠ rl)
    (P : Array I3) (b : Nat) (x0 : HSt) (K : Nat)
    (hp0 : x0.s.m p = 0) (hq0 : x0.s.m q = BitVec.ofNat 64 n) (he1 : x0.s.m e = 1)
    (hroom : K + (n + 16) ≤ x0.sp.toNat) (hsp : x0.sp.toNat + (n + 2) * (n + 2) < 2 ^ 64)
    (hdest : (x0.s.m sdest).toNat + (n + 1) ≤ K)
    (hF : ∀ k z, (fnFrame exPre exBody)[k]? = some z → P[g + k]? = some z)
    (b1 : Nat) (ht1 : exT = (g : Int) - ((b1 + 3 + exArgs.size + 2 : Nat) : Int))
    (huniq1 : ∀ b', g + 1 + exPre.size ≤ b' → b' < g + 1 + exPre.size + exBody.size →
      (∀ k z, (condCall exL exInner)[k]? = some z → P[b' + k]? = some z) → b' = b1)
    (b2 : Nat) (ht2 : t = (g : Int) - ((b2 + (exCall g n p q u v e rp rl t).args.size + 6 : Nat) : Int))
    (huniq2 : ∀ b', (∀ k z, (stkCntBlk 0 tot rp rl t (exCall g n p q u v e rp rl t).args)[k]? = some z → P[b' + k]? = some z) → b' = b2)
    (hP : ∀ k z, (stkBuildCode 0 tot scur sdest slim (stkCntCode 0 tot (cs.map SCall.item)) (stkWrCode 0 scur (cs.map SCall.item)))[k]? = some z → P[b + k]? = some z)
    (hE : P[b + (stkBuildCode 0 tot scur sdest slim (stkCntCode 0 tot (cs.map SCall.item)) (stkWrCode 0 scur (cs.map SCall.item))).size]? = some (I3.spMov 29))
    (hpc : x0.s.pc = b) :
    ∃ y fin z : HSt, Steps3 P x0 z ∧ z.s.pc = b + (stkBuildCode 0 tot scur sdest slim (stkCntCode 0 tot (cs.map SCall.item)) (stkWrCode 0 scur (cs.map SCall.item))).size + 1 ∧
      z.sp = fin.s.r 29 ∧ z.s.r = fin.s.r ∧ z.hb = fin.hb ∧
      SInv tot cs x0 K (n + 16) 0 y ∧ rdSrc y.hb 1 y.s.m (cs.map SCall.item) = (cs.map SCall.ob).flatten ∧
      (sumN y.s.m (cs.map SCall.item) ≤ (y.s.m slim).toNat → z.s.r 0 = x0.s.m sdest ∧ (z.s.r 1).toNat = sumN y.s.m (cs.map SCall.item) ∧
        (∀ j, j < sumN y.s.m (cs.map SCall.item) * 1 → ((cs.map SCall.ob).flatten)[j]? = some (z.hb ((x0.s.m sdest).toNat + j)))) ∧
      ((y.s.m slim).toNat < sumN y.s.m (cs.map SCall.item) → z.s.r 0 = 0 ∧ z.s.r 1 = 0) := by
  have hlt64 : n + 1 < 2 ^ 64 := by
    have : (2 : Nat) ^ 50 < 2 ^ 64 := by decide
    omega
  have hmem : ∀ c ∈ cs, c = exCall g n p q u v e rp rl t := by
    intro c hc; rw [hcs] at hc; simpa using hc
  have hvF : ∀ c ∈ cs, c.isVar = false := fun c hc => by rw [hmem c hc]; rfl
  have hiF : ∀ c ∈ cs, c.isInt = false := fun c hc => by rw [hmem c hc]; rfl
  have hnc' : ∀ c ∈ cs, c.isChr = false := fun c hc => by rw [hmem c hc]; rfl
  have hWn : ∀ j, j ≠ u → j ≠ v → ¬ SCall.W cs j := by
    intro j h1 h2 ⟨c, hc, h⟩
    rw [hmem c hc] at h
    rcases h with h | h
    · exact h1 h
    · exact h2 h
  have hWj : ∀ j, (j = rp ∨ j = rl ∨ j = tot ∨ j = slim ∨ j = sdest ∨ j = p ∨ j = q ∨ j = e) → ¬ SCall.W cs j :=
    fun j hj => hWn j (hUV j hj).1 (hUV j hj).2
  have hm1 : mEff p q u v x0 e = 1 := by
    unfold mEff
    rw [if_neg (hUV e (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).1,
      if_neg (hUV e (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).2]
    exact he1
  have hsum : ∀ c ∈ cs, (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum = 1 := by
    intro c hc; rw [hmem c hc]; simp [exCall, hm1]
  have hbody : (exG g n).body 0 = exBody := exBody_eq (exRO n).1 (exRO n).2
  have hG : ∀ k z, (fnFrame (exG g n).pre ((exG g n).body 0))[k]? = some z → P[g + k]? = some z := by
    rw [hbody]; exact hF
  have hEnv : EnvOn (exEnvW g) P (g + 1 + exPre.size) (g + 1 + exPre.size + exBody.size) :=
    exEnvW_on g b1 _ _ P hF ht1 huniq1
  have key := stkFn_ok 0 1 tot scur sdest slim rfl (Or.inl rfl) htS htD hcS hcD cs (fun _ => (exRO (n + 1)).2)
    (fun c hc => by rw [hmem c hc]; rfl) P b x0 K (n + 16) (n + 1)
    (fun c hc => by
      rw [hmem c hc]
      exact ⟨hrr, hrt, hlt', hWj _ (Or.inl rfl), hWj _ (Or.inr (Or.inl rfl)), hWj _ (Or.inr (Or.inr (Or.inl rfl)))⟩)
    (fun c hc => by rw [hmem c hc]; exact hRS)
    ⟨hWj _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hWj _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
    (by rw [hcs]; exact List.pairwise_singleton _ _)
    (fun c hc _ => hnc' c hc)
    (fun c hc h => by rw [hnc' c hc] at h; exact absurd h (by simp))
    (fun c hc h => by rw [hnc' c hc] at h; exact absurd h (by simp))
    (fun c hc h => by rw [hnc' c hc] at h; exact absurd h (by simp))
    (fun c hc h => by rw [hnc' c hc] at h; exact absurd h (by simp))
    (fun c hc h => by rw [hnc' c hc] at h; exact absurd h (by simp))
    (fun c hc h => by rw [hiF c hc] at h; exact absurd h (by simp))
    (fun c hc h => by rw [hiF c hc] at h; exact absurd h (by simp))
    (fun c hc h => by rw [hiF c hc] at h; exact absurd h (by simp))
    (fun c hc h => by rw [hiF c hc] at h; exact absurd h (by simp))
    (fun c hc h => by rw [hiF c hc] at h; exact absurd h (by simp))
    (by rw [hcs]; exact List.pairwise_singleton _ _)
    (fun c hc k hk c' hc' h => by
      rcases h with h | h
      · rw [hiF c' hc'] at h; exact absurd h (by simp)
      · rw [hnc' c' hc'] at h; exact absurd h (by simp))
    (fun c hc h => by rw [hvF c hc] at h; exact absurd h (by simp))
    (fun c hc h => by rw [hiF c hc] at h; exact absurd h (by simp))
    (by rw [hcs]; simp)
    (fun c hc _ => by rw [hmem c hc]; exact huv)
    (fun c hc _ => by rw [hmem c hc]; exact ⟨(hUV tot (Or.inr (Or.inr (Or.inl rfl)))).1, (hUV tot (Or.inr (Or.inr (Or.inl rfl)))).2⟩)
    (fun c hc k hk => by
      rw [hmem c hc] at hk
      have hk' : k = p ∨ k = q ∨ k = e := by
        rcases hk.2 with h | h | ⟨h, -, -⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simpa [exCall] using h))
      have hk2 := hPQ k hk'
      refine ⟨hWj k (by rcases hk' with h | h | h <;> simp [h]), hk2.1, fun c' hc' _ => ?_⟩
      rw [hmem c' hc']; exact ⟨hk2.2.1, hk2.2.2⟩)
    (fun c hc _ => by
      rw [hmem c hc]
      show (exCall g n p q u v e rp rl t).Callee 0 (x0.s.m p) (x0.s.m q)
      rw [hp0, hq0]; exact exCall_callee g n p q u v e rp rl t hlt64)
    (fun c hc _ cl r ob' sr' hm k v hv => by
      rw [hmem c hc] at hm
      have hm' : BIt.call cl r ob' sr' ∈ exIt n := hm
      rw [(exIt_call n cl r ob' sr' hm').2.2.2] at hv
      simp [exSr] at hv)
    (fun c hc _ hb _ => by
      rw [hmem c hc]
      show outB 0 hb (exIt n) = outB 0 (fun _ => 0) (exIt n)
      exact outB_congr 0 (fun _ => 0) hb _ (fun ld s l hm => (exIt_str n ld s l hm).elim))
    (fun c hc _ => by
      rw [hmem c hc]
      show (exRO (n + 1)).2.length = tw (exIt n) * 2 ^ 0
      rw [tw_exIt]
      have := exRO_len (n + 1)
      rw [exRO_fst] at this
      exact this)
    (fun c hc _ => by
      rw [hmem c hc]
      show EnvOn (exEnvW g) P (g + 1 + (exG g n).pre.size) (g + 1 + (exG g n).pre.size + ((exG g n).body 0).size)
      rw [hbody]; exact hEnv)
    (fun c hc _ => by rw [hmem c hc]; exact hG)
    (fun c hc _ b' hb' => by
      rw [hmem c hc] at hb' ⊢
      have := huniq2 b' hb'
      subst this
      show (Int.ofNat (b' + (exCall g n p q u v e rp rl t).args.size + 6) + t).toNat = g
      have e1 : Int.ofNat (b' + (exCall g n p q u v e rp rl t).args.size + 6) = ((b' + (exCall g n p q u v e rp rl t).args.size + 6 : Nat) : Int) := rfl
      rw [e1]; omega)
    (fun c hc _ => by rw [hmem c hc]; show n + 1 < 2 ^ 40; exact hn)
    (fun c hc _ => by
      rw [hsum c hc, hmem c hc]
      show tw (exIt n) ≤ (n + 1) * 1 ∧ (n + 1) * 1 < 2 ^ 40
      rw [tw_exIt]; omega)
    (fun c hc _ => by
      rw [hsum c hc, hmem c hc]
      show (n + 1) * 1 * 2 ^ 0 + 15 ≤ n + 16
      omega)
    (by rw [hcs]; simpa using hroom)
    (fun c hc _ k hk => by
      rw [hmem c hc] at hk
      rcases hk with ⟨ld, c0, c1, en, m, h, -⟩ | h
      · exact (exIt_int n ld c0 c1 en m h).elim
      · exact (exFr_false n k h).elim)
    (fun c hc _ D h1 h2 => by
      rw [hmem c hc]
      show exPr (n + 1) D
      have e : (n + 1 + 1) * (n + 1 + 1) = (n + 2) * (n + 2) := rfl
      exact exPr_of (n + 1) D (by omega))
    (fun c hc k v h => by rw [hmem c hc] at h; simp [exCall, exSC, exSr] at h)
    (fun c hc _ c' hc' k v h => by rw [hmem c' hc'] at h; simp [exCall, exSC, exSr] at h)
    (fun c hc h _ => by rw [hvF c hc] at h; exact absurd h (by simp))
    (fun c hc h _ => by rw [hvF c hc] at h; exact absurd h (by simp))
    (fun c hc h _ => by rw [hvF c hc] at h; exact absurd h (by simp))
    (fun c hc h _ => by rw [hvF c hc] at h; exact absurd h (by simp))
    (fun c hc k v h => by rw [hmem c hc] at h; simp [exCall, exSC, exSr] at h)
    hdest
    (by rw [hcs]; simp [exCall, exSC]; have := exRO_len (n + 1); rw [exRO_fst] at this; omega)
    hP hE hpc
  exact key

/-! ### 具体の配置で閉じる: `exCaller_ok` の配置の仮定(`hF`・`huniq1`・`huniq2`・`hP`・`hE`)を具体の `P` で埋める -/

/-- 「列 `A` が `P` の位置 `b` に載っている」は、`A` の長さ未満の各位置の比較と同じ(有限の確認に落とす) -/
theorem sub_iff_lt (A P : Array I3) (b : Nat) :
    (∀ k z, A[k]? = some z → P[b + k]? = some z) ↔ ∀ k, k < A.size → P[b + k]? = A[k]? := by
  constructor
  · intro h k hk
    have : A[k]? = some A[k] := by simp [hk]
    rw [this]; exact h k _ this
  · intro h k z hz
    have hk : k < A.size := by
      rcases Nat.lt_or_ge k A.size with hk | hk
      · exact hk
      · have : A[k]? = none := by simp; omega
        rw [this] at hz; exact absurd hz (by simp)
    rw [h k hk]; exact hz

/-- 具体の呼び元: `g = 61` に再帰する関数の枠を置き、深さ `n = 2` で 1 回呼ぶ。セルは 20〜30、`bl` の相対距離は `t = 36` -/
def cl0 : SCall := exCall 61 2 24 25 26 27 28 29 30 36

def code0 : Array I3 :=
  stkBuildCode 0 20 21 22 23 (stkCntCode 0 20 [cl0.item]) (stkWrCode 0 21 [cl0.item])

/-- 具体の全体の並び: 関数の本体のコード、`mov sp, x29`、再帰する関数の枠(位置 `61`) -/
def P0 : Array I3 := code0 ++ #[I3.spMov 29] ++ fnFrame exPre exBody

/-- 具体の配置で、`exCaller_ok` の配置の仮定を全部埋めた。残るのは入力のセルの値・置き場の余地・開始位置だけ -/
theorem exCaller_closed (x0 : HSt) (K : Nat)
    (hp0 : x0.s.m 24 = 0) (hq0 : x0.s.m 25 = BitVec.ofNat 64 2) (he1 : x0.s.m 28 = 1)
    (hroom : K + (2 + 16) ≤ x0.sp.toNat) (hsp : x0.sp.toNat + (2 + 2) * (2 + 2) < 2 ^ 64)
    (hdest : (x0.s.m 22).toNat + (2 + 1) ≤ K) (hpc : x0.s.pc = 0) :
    ∃ y fin z : HSt, Steps3 P0 x0 z ∧ z.s.pc = 0 + code0.size + 1 ∧
      z.sp = fin.s.r 29 ∧ z.s.r = fin.s.r ∧ z.hb = fin.hb ∧
      SInv 20 [cl0] x0 K (2 + 16) 0 y ∧ rdSrc y.hb 1 y.s.m ([cl0].map SCall.item) = ([cl0].map SCall.ob).flatten ∧
      (sumN y.s.m ([cl0].map SCall.item) ≤ (y.s.m 23).toNat → z.s.r 0 = x0.s.m 22 ∧ (z.s.r 1).toNat = sumN y.s.m ([cl0].map SCall.item) ∧
        (∀ j, j < sumN y.s.m ([cl0].map SCall.item) * 1 → (([cl0].map SCall.ob).flatten)[j]? = some (z.hb ((x0.s.m 22).toNat + j)))) ∧
      ((y.s.m 23).toNat < sumN y.s.m ([cl0].map SCall.item) → z.s.r 0 = 0 ∧ z.s.r 1 = 0) := by
  have hF : ∀ k z, (fnFrame exPre exBody)[k]? = some z → P0[61 + k]? = some z := by
    rw [sub_iff_lt]; unfold P0 code0 cl0; decide +kernel
  have hP : ∀ k z, (stkBuildCode 0 20 21 22 23 (stkCntCode 0 20 ([cl0].map SCall.item)) (stkWrCode 0 21 ([cl0].map SCall.item)))[k]? = some z → P0[0 + k]? = some z := by
    rw [sub_iff_lt]; unfold P0 code0 cl0; decide +kernel
  have hE : P0[0 + (stkBuildCode 0 20 21 22 23 (stkCntCode 0 20 ([cl0].map SCall.item)) (stkWrCode 0 21 ([cl0].map SCall.item))).size]? = some (I3.spMov 29) := by
    unfold P0 code0 cl0; decide +kernel
  have hu1 : ∀ b', 61 + 1 + exPre.size ≤ b' → b' < 61 + 1 + exPre.size + exBody.size →
      (∀ k z, (condCall exL exInner)[k]? = some z → P0[b' + k]? = some z) → b' = 88 := by
    intro b' h1 h2 h
    rw [sub_iff_lt] at h
    have key : ∀ b', b' < 110 → 66 ≤ b' → (∀ k, k < (condCall exL exInner).size → P0[b' + k]? = (condCall exL exInner)[k]?) → b' = 88 := by
      unfold P0 code0 cl0; decide +kernel
    have hB : exBody.size = 40 := by decide
    have hPr : exPre.size = 4 := by decide
    exact key b' (by omega) (by omega) h
  have hu2 : ∀ b', (∀ k z, (stkCntBlk 0 20 29 30 36 cl0.args)[k]? = some z → P0[b' + k]? = some z) → b' = 2 := by
    intro b' h
    rw [sub_iff_lt] at h
    have hb : b' < P0.size := by
      rcases Nat.lt_or_ge b' P0.size with hc | hc
      · exact hc
      · have h0 := h 0 (by unfold stkCntBlk; simp [stkPreL]; omega)
        have : P0[b' + 0]? = none := by simp; omega
        rw [this] at h0
        unfold cl0 at h0
        simp [stkCntBlk, stkPreL, exCall, SCall.args] at h0
    have key : ∀ b', b' < 130 → (∀ k, k < (stkCntBlk 0 20 29 30 36 cl0.args).size → P0[b' + k]? = (stkCntBlk 0 20 29 30 36 cl0.args)[k]?) → b' = 2 := by
      unfold P0 code0 cl0; decide +kernel
    exact key b' (by have : P0.size = 108 := by unfold P0 code0 cl0; decide +kernel
                     omega) h
  refine exCaller_ok 61 2 (by decide) 20 21 22 23 24 25 26 27 28 29 30 36 [cl0] rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ (by decide) ?_ P0 0 x0 K hp0 hq0 he1 hroom hsp hdest hF 88 (by decide +kernel) hu1 2
    (by decide +kernel) hu2 hP hE hpc
  · intro j hj; omega
  · intro k hk; omega


/-- 具体の初期状態: セル 22(出力先)= 4000、セル 23(上限)= 4100、セル 25(入力の長さ)= 2、セル 28(上界の長さ)= 1、ほかは 0。`sp = 10000` -/
def x0c : HSt :=
  { s := { r := fun _ => 0, m := fun k => if k = 22 then 4000 else if k = 23 then 4100 else if k = 25 then 2 else if k = 28 then 1 else 0,
           z := false, n := false, v := false, pc := 0, lr := 0, stk := [] },
    h := fun _ => 0, sp := 10000, c := false, hb := fun _ => 0 }

/-- 仮定なしの閉じ込み: 具体の初期状態 `x0c`(`K = 5000`)で、具体の全体の並び `P0` が走り、結果の列を作る -/
theorem exCaller_final :
    ∃ y fin z : HSt, Steps3 P0 x0c z ∧ z.s.pc = 0 + code0.size + 1 ∧
      z.sp = fin.s.r 29 ∧ z.s.r = fin.s.r ∧ z.hb = fin.hb ∧
      SInv 20 [cl0] x0c 5000 (2 + 16) 0 y ∧ rdSrc y.hb 1 y.s.m ([cl0].map SCall.item) = ([cl0].map SCall.ob).flatten ∧
      (sumN y.s.m ([cl0].map SCall.item) ≤ (y.s.m 23).toNat → z.s.r 0 = x0c.s.m 22 ∧ (z.s.r 1).toNat = sumN y.s.m ([cl0].map SCall.item) ∧
        (∀ j, j < sumN y.s.m ([cl0].map SCall.item) * 1 → (([cl0].map SCall.ob).flatten)[j]? = some (z.hb ((x0c.s.m 22).toNat + j)))) ∧
      ((y.s.m 23).toNat < sumN y.s.m ([cl0].map SCall.item) → z.s.r 0 = 0 ∧ z.s.r 1 = 0) :=
  exCaller_closed x0c 5000 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl

/-! ### 深さ `n` の全称化: `exCaller_final` を任意の `n < 2^20` へ

機械語 `Pn n` は `n` で位置 10 の `movi 10 (n+1)` だけが `P0`(= `Pn 2`)と違う。`codeN n = 先頭 2 命令 ++ args ++ 尾`(`args` は 1 回だけ現れる)から、各位置の一致を出し、
配置の仮定(`hF`・`hP`・`hE`・`huniq1`・`huniq2`)を `n` に依らず埋める。一意性は位置 10 と `args` の位置 8 を無視した有限の確認(`key1`・`key2`)に落とす。 -/

def clN (n : Nat) : SCall := exCall 61 n 24 25 26 27 28 29 30 36
def codeN (n : Nat) : Array I3 :=
  stkBuildCode 0 20 21 22 23 (stkCntCode 0 20 [(clN n).item]) (stkWrCode 0 21 [(clN n).item])
def xN (n : Nat) : I3 := bb (I.movi 10 ((n : Int) + 1))
def codeT : Array I3 :=
  (stkPreL 0 ++ [I3.base (I2.bl 36)]).toArray ++
    (stkSkipL.toArray ++
    ((stkPostL 29 30).toArray ++
      (stkCntTail 20 ++
        (#[bb (I.ldr 9 20), bb (I.ldr 10 23), I3.cmpH 9 10,
            I3.bhi ((stkWrBlk 0 21 29 30).size + (shiftBlk 0).size + 7)] ++
          (#[bb (I.ldr 9 22), bb (I.str 9 21)] ++
            (stkWrBlk 0 21 29 30 ++
              (#[bb (I.ldr 0 22), bb (I.ldr 1 21), I3.subR 1 1 0] ++
                (shiftBlk 0 ++ #[bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)]))))))))
theorem codeN_eq (n : Nat) : codeN n = #[bb (I.movi 9 0), bb (I.str 9 20)] ++ ((clN n).args ++ codeT) := by
  unfold codeN stkBuildCode stkCntCode stkWrCode codeT
  simp [SCall.item, clN, exCall, exSC, SItem.blk, SItem.wblk, stkCntBlk, stkSkipL, SItem.isLit, stkCntCode, stkWrCode, Array.append_assoc]
theorem args_get (n j : Nat) (hj : j ≠ 9) : (clN n).args[j]? = (clN 2).args[j]? := by
  simp [clN, exCall, SCall.args, exSC, SirZH.argsCode, boundL, bndG, bndL]
  rcases Nat.lt_or_ge j 17 with h | h
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
theorem args_size (n : Nat) : (clN n).args.size = 17 := by
  simp [clN, exCall, SCall.args, exSC, SirZH.argsCode, boundL, bndG, bndL]
theorem args_9 (n : Nat) : (clN n).args[9]? = some (xN n) := by
  simp [clN, exCall, SCall.args, exSC, SirZH.argsCode, boundL, bndG, bndL, xN]

theorem codeN_size (n : Nat) : (codeN n).size = (codeN 2).size := by
  rw [codeN_eq, codeN_eq]; simp [args_size]
theorem codeN_get (n k : Nat) (hk : k ≠ 11) : (codeN n)[k]? = (codeN 2)[k]? := by
  rw [codeN_eq, codeN_eq]
  simp only [Array.getElem?_append, args_size]
  by_cases h1 : k < 2
  · simp [h1]
  · by_cases h2 : k - 2 < 17
    · simp [h1, h2]; exact args_get n (k - 2) (by omega)
    · simp [h1, h2]
theorem codeN_10 (n : Nat) : (codeN n)[11]? = some (xN n) := by
  rw [codeN_eq]
  simp only [Array.getElem?_append, args_size]
  have := args_9 n
  simpa using this

def Pn (n : Nat) : Array I3 := codeN n ++ #[I3.spMov 29] ++ fnFrame exPre exBody
theorem Pn2 : Pn 2 = P0 := rfl
theorem codeN_size60 (n : Nat) : (codeN n).size = 60 := by
  rw [codeN_size]; decide +kernel
theorem Pn_get (n k : Nat) (hk : k ≠ 11) : (Pn n)[k]? = P0[k]? := by
  rw [← Pn2]; unfold Pn
  simp only [Array.append_assoc, Array.getElem?_append, codeN_size60]
  by_cases h : k < 60
  · simp [h]; exact codeN_get n k hk
  · simp [h]
theorem Pn_10 (n : Nat) : (Pn n)[11]? = some (xN n) := by
  unfold Pn
  simp only [Array.append_assoc, Array.getElem?_append, codeN_size60]
  simpa using codeN_10 n
theorem Pn_size (n : Nat) : (Pn n).size = 108 := by
  unfold Pn; simp [codeN_size60]; decide +kernel
theorem Pn_code (n k : Nat) (z : I3) (h : (codeN n)[k]? = some z) : (Pn n)[k]? = some z := by
  unfold Pn
  simp only [Array.append_assoc, Array.getElem?_append, codeN_size60]
  have : k < 60 := by
    have := (Array.getElem?_eq_some_iff.mp h).1; have := codeN_size60 n; omega
  simpa [this] using h
theorem Pn_sp (n : Nat) : (Pn n)[60]? = some (I3.spMov 29) := by
  unfold Pn
  simp only [Array.append_assoc, Array.getElem?_append, codeN_size60]
  simp
theorem Pn_frame (n k : Nat) : (Pn n)[61 + k]? = (fnFrame exPre exBody)[k]? := by
  unfold Pn
  simp only [Array.append_assoc, Array.getElem?_append, codeN_size60]
  simp
  rw [if_neg (by omega), if_neg (by omega), show 61 + k - 60 - 1 = k by omega]

theorem key1 : ∀ b', b' < 110 → 66 ≤ b' → (∀ k, k < (condCall exL exInner).size → P0[b' + k]? = (condCall exL exInner)[k]?) → b' = 88 := by
  unfold P0 code0 cl0; decide +kernel
theorem key2 : ∀ b', b' < 130 → (∀ k, k < (stkCntBlk 0 20 29 30 36 (clN 2).args).size → (k = 9 ∨ b' + k = 11 ∨ P0[b' + k]? = (stkCntBlk 0 20 29 30 36 (clN 2).args)[k]?)) → b' = 2 := by
  unfold P0 code0 cl0 clN; decide +kernel

theorem blk_get (n k : Nat) (hk : k ≠ 9) : (stkCntBlk 0 20 29 30 36 (clN n).args)[k]? = (stkCntBlk 0 20 29 30 36 (clN 2).args)[k]? := by
  simp only [stkCntBlk, Array.getElem?_append, args_size]
  by_cases h : k < 17
  · simp [h]; exact args_get n k hk
  · simp [h]

theorem exCaller_closedN (n : Nat) (hn : n + 1 < 2 ^ 40) (x0 : HSt) (K : Nat)
    (hp0 : x0.s.m 24 = 0) (hq0 : x0.s.m 25 = BitVec.ofNat 64 n) (he1 : x0.s.m 28 = 1)
    (hroom : K + (n + 16) ≤ x0.sp.toNat) (hsp : x0.sp.toNat + (n + 2) * (n + 2) < 2 ^ 64)
    (hdest : (x0.s.m 22).toNat + (n + 1) ≤ K) (hpc : x0.s.pc = 0) :
    ∃ y fin z : HSt, Steps3 (Pn n) x0 z ∧ z.s.pc = 0 + (codeN n).size + 1 ∧
      z.sp = fin.s.r 29 ∧ z.s.r = fin.s.r ∧ z.hb = fin.hb ∧
      SInv 20 [clN n] x0 K (n + 16) 0 y ∧ rdSrc y.hb 1 y.s.m ([clN n].map SCall.item) = ([clN n].map SCall.ob).flatten ∧
      (sumN y.s.m ([clN n].map SCall.item) ≤ (y.s.m 23).toNat → z.s.r 0 = x0.s.m 22 ∧ (z.s.r 1).toNat = sumN y.s.m ([clN n].map SCall.item) ∧
        (∀ j, j < sumN y.s.m ([clN n].map SCall.item) * 1 → (([clN n].map SCall.ob).flatten)[j]? = some (z.hb ((x0.s.m 22).toNat + j)))) ∧
      ((y.s.m 23).toNat < sumN y.s.m ([clN n].map SCall.item) → z.s.r 0 = 0 ∧ z.s.r 1 = 0) := by
  have hF : ∀ k z, (fnFrame exPre exBody)[k]? = some z → (Pn n)[61 + k]? = some z := by
    intro k z h; rw [Pn_frame]; exact h
  have hP : ∀ k z, (stkBuildCode 0 20 21 22 23 (stkCntCode 0 20 ([clN n].map SCall.item)) (stkWrCode 0 21 ([clN n].map SCall.item)))[k]? = some z → (Pn n)[0 + k]? = some z := by
    intro k z h; rw [Nat.zero_add]; exact Pn_code n k z h
  have hE : (Pn n)[0 + (stkBuildCode 0 20 21 22 23 (stkCntCode 0 20 ([clN n].map SCall.item)) (stkWrCode 0 21 ([clN n].map SCall.item))).size]? = some (I3.spMov 29) := by
    have : (stkBuildCode 0 20 21 22 23 (stkCntCode 0 20 ([clN n].map SCall.item)) (stkWrCode 0 21 ([clN n].map SCall.item))).size = 60 := codeN_size60 n
    rw [this]; exact Pn_sp n
  have hu1 : ∀ b', 61 + 1 + exPre.size ≤ b' → b' < 61 + 1 + exPre.size + exBody.size →
      (∀ k z, (condCall exL exInner)[k]? = some z → (Pn n)[b' + k]? = some z) → b' = 88 := by
    intro b' h1 h2 h
    rw [sub_iff_lt] at h
    have hB : exBody.size = 40 := by decide
    have hPr : exPre.size = 4 := by decide
    refine key1 b' (by omega) (by omega) (fun k hk => ?_)
    rw [← h k hk, Pn_get n _ (by omega)]
  have hu2 : ∀ b', (∀ k z, (stkCntBlk 0 20 29 30 36 (clN n).args)[k]? = some z → (Pn n)[b' + k]? = some z) → b' = 2 := by
    intro b' h
    rw [sub_iff_lt] at h
    have hsz : (stkCntBlk 0 20 29 30 36 (clN n).args).size = (stkCntBlk 0 20 29 30 36 (clN 2).args).size := by
      simp [stkCntBlk, args_size]
    have hb : b' < 108 := by
      rcases Nat.lt_or_ge b' 108 with hc | hc
      · exact hc
      · have h0 := h 0 (by rw [hsz]; simp [stkCntBlk, stkPreL, args_size]; omega)
        have : (Pn n)[b' + 0]? = none := by
          rw [Array.getElem?_eq_none]; rw [Pn_size]; omega
        rw [this] at h0
        simp [stkCntBlk, args_size] at h0
    refine key2 b' (by omega) (fun k hk => ?_)
    by_cases h8 : k = 9
    · exact Or.inl h8
    by_cases h10 : b' + k = 11
    · exact Or.inr (Or.inl h10)
    right; right
    have hk' : k < (stkCntBlk 0 20 29 30 36 (clN n).args).size := by rw [hsz]; exact hk
    rw [← Pn_get n _ h10, h k hk']
    exact blk_get n k h8
  refine exCaller_ok 61 n hn 20 21 22 23 24 25 26 27 28 29 30 36 [clN n] rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ (by decide) ?_ (Pn n) 0 x0 K hp0 hq0 he1 hroom hsp hdest hF 88 (by decide +kernel) hu1 2
    (by rw [show (exCall 61 n 24 25 26 27 28 29 30 36).args.size = 17 from args_size n]; decide) hu2 hP hE hpc
  · intro j hj; omega
  · intro k hk; omega

def x0N (n : Nat) : HSt :=
  { s := { r := fun _ => 0, m := fun k => if k = 22 then 4000 else if k = 23 then 4100 else if k = 25 then BitVec.ofNat 64 n else if k = 28 then 1 else 0,
           z := false, n := false, v := false, pc := 0, lr := 0, stk := [] },
    h := fun _ => 0, sp := BitVec.ofNat 64 (2 ^ 40), c := false, hb := fun _ => 0 }

theorem exCaller_finalN (n : Nat) (hn : n < 2 ^ 20) :
    ∃ y fin z : HSt, Steps3 (Pn n) (x0N n) z ∧ z.s.pc = 0 + (codeN n).size + 1 ∧
      z.sp = fin.s.r 29 ∧ z.s.r = fin.s.r ∧ z.hb = fin.hb ∧
      SInv 20 [clN n] (x0N n) (2 ^ 30) (n + 16) 0 y ∧ rdSrc y.hb 1 y.s.m ([clN n].map SCall.item) = ([clN n].map SCall.ob).flatten ∧
      (sumN y.s.m ([clN n].map SCall.item) ≤ (y.s.m 23).toNat → z.s.r 0 = (x0N n).s.m 22 ∧ (z.s.r 1).toNat = sumN y.s.m ([clN n].map SCall.item) ∧
        (∀ j, j < sumN y.s.m ([clN n].map SCall.item) * 1 → (([clN n].map SCall.ob).flatten)[j]? = some (z.hb (((x0N n).s.m 22).toNat + j)))) ∧
      ((y.s.m 23).toNat < sumN y.s.m ([clN n].map SCall.item) → z.s.r 0 = 0 ∧ z.s.r 1 = 0) := by
  have hsp : (x0N n).sp.toNat = 2 ^ 40 := by simp [x0N]
  have h22 : (x0N n).s.m 22 = 4000 := by simp [x0N]
  have hn2 : (2 : Nat) ^ 20 < 2 ^ 30 := by decide
  have hp : (2 : Nat) ^ 20 * 2 ^ 20 < 2 ^ 63 := by decide
  refine exCaller_closedN n (by omega) (x0N n) (2 ^ 30) (by simp [x0N]) (by simp [x0N]) (by simp [x0N]) ?_ ?_ ?_ rfl
  · rw [hsp]; omega
  · rw [hsp]; have : (n + 2) * (n + 2) ≤ 2 ^ 21 * 2 ^ 21 := Nat.mul_le_mul (by omega) (by omega)
    have : (2:Nat) ^ 21 * 2 ^ 21 < 2 ^ 63 := by decide
    have : (2:Nat) ^ 40 < 2 ^ 63 := by decide
    omega
  · rw [h22]; simp; omega

#print axioms exCaller_finalN

/-! ### 実行時の前提を 1 つの不等式へ

`exCaller_closedN` の置き場の余地の前提(`hroom`・`hsp`・`hdest`)は、上界 `K` を `sp - (n + 16)` に取れば、`sp ≤ 2^60`(スタックポインタが現実の範囲)と「出力先 + `2n + 17` が `sp` に収まる」の 2 つだけになる。
結果の領域(`n + 1` バイト)と呼び先の枠(`n + 16`)が重ならずに `sp` の下へ収まる、という物理の条件そのもの。 -/

/-- 実行時の前提を 1 つの不等式にまとめた形 -/
theorem exCaller_closedR (n : Nat) (hn : n < 2 ^ 20) (x0 : HSt)
    (hp0 : x0.s.m 24 = 0) (hq0 : x0.s.m 25 = BitVec.ofNat 64 n) (he1 : x0.s.m 28 = 1)
    (hsp : x0.sp.toNat ≤ 2 ^ 60)
    (hfit : (x0.s.m 22).toNat + 2 * n + 17 ≤ x0.sp.toNat) (hpc : x0.s.pc = 0) :
    ∃ y fin z : HSt, Steps3 (Pn n) x0 z ∧ z.s.pc = 0 + (codeN n).size + 1 ∧
      z.sp = fin.s.r 29 ∧ z.s.r = fin.s.r ∧ z.hb = fin.hb ∧
      SInv 20 [clN n] x0 (x0.sp.toNat - (n + 16)) (n + 16) 0 y ∧ rdSrc y.hb 1 y.s.m ([clN n].map SCall.item) = ([clN n].map SCall.ob).flatten ∧
      (sumN y.s.m ([clN n].map SCall.item) ≤ (y.s.m 23).toNat → z.s.r 0 = x0.s.m 22 ∧ (z.s.r 1).toNat = sumN y.s.m ([clN n].map SCall.item) ∧
        (∀ j, j < sumN y.s.m ([clN n].map SCall.item) * 1 → (([clN n].map SCall.ob).flatten)[j]? = some (z.hb (((x0.s.m 22).toNat + j))))) ∧
      ((y.s.m 23).toNat < sumN y.s.m ([clN n].map SCall.item) → z.s.r 0 = 0 ∧ z.s.r 1 = 0) := by
  have h2 : (n + 2) * (n + 2) ≤ 2 ^ 21 * 2 ^ 21 := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (2:Nat) ^ 21 * 2 ^ 21 < 2 ^ 62 := by decide
  have h4 : (2:Nat) ^ 60 + 2 ^ 62 < 2 ^ 64 := by decide
  exact exCaller_closedN n (by have : (2:Nat) ^ 20 < 2 ^ 50 := by decide
                               omega) x0 (x0.sp.toNat - (n + 16)) hp0 hq0 he1 (by omega) (by omega) (by omega) hpc
#print axioms exCaller_closedR

/-! ### 文字の項(`(t ' i)`)を置き場を取る道へ入れる(段階 1: 欄・数える段・書く段の補題) -/

/-- 文字の項の数える段・書く段の命令列(`SItem` の `ck` の欄を使う。レジスタの道の `cntBlk (BIt.chr …)`・`blockS` と同じ形) -/
def SItem.cblk (tot : Nat) (it : SItem) : Array I3 := cntBlk tot (BIt.chr it.a it.cc it.ch)
def SItem.cwblk (sh scur : Nat) (it : SItem) : Array I3 := (blockS sh scur it.cc).toArray

/-! ### 再帰する関数の枝の判定と全体の形(Lean の側の拡張 段 1)

`sign_asm.py` の再帰の段 A(`DESIGN_RECURSIVE_BOUND.md` §7)が出す `g` は、`n < 1` の枝(底)と `n ≥ 1` の枝(本体 = `buildCode` の `[call; str]`)に分かれる。
今までの `fnFrame`(枝が無い)でなく、枝の判定 `brGuard`・底の枝・`b` を持つ全体 `gFrame` で表す。 -/

/-- 再帰する関数の枝の判定: `ldr x9,[n]; mov x10,#1; cmp x9,x10; b.ge`(`n ≥ 1` なら底の枝 `nb` 命令と `b` を飛ばして本体へ) -/
def brGuard (a nb : Nat) : Array I3 := #[bb (I.ldr 9 a), bb (I.movi 10 1), bb (I.cmpR 9 10), bb (I.bc Cond.ge (nb + 2))]

theorem guard_ok (P : Array I3) (b a nb : Nat) (x : HSt)
    (hP : ∀ k z, (brGuard a nb)[k]? = some z → P[b + k]? = some z) (hpc : x.s.pc = b) :
    ∃ x4 : HSt, Steps3 P x x4 ∧
      x4.s.pc = (if 1 ≤ (x.s.m a).toInt then b + 5 + nb else b + 4) ∧
      x4.s.m = x.s.m ∧ x4.h = x.h ∧ x4.hb = x.hb ∧ x4.sp = x.sp ∧ x4.s.stk = x.s.stk ∧
      (∀ j, j ≠ 9 → j ≠ 10 → x4.s.r j = x.s.r j) := by
  have hp0 : P[b]? = some (bb (I.ldr 9 a)) := by
    have := hP 0 (bb (I.ldr 9 a)) (by simp [brGuard]); simpa using this
  have hp1 : P[b + 1]? = some (bb (I.movi 10 1)) := hP 1 _ (by simp [brGuard])
  have hp2 : P[b + 2]? = some (bb (I.cmpR 9 10)) := hP 2 _ (by simp [brGuard])
  have hp3 : P[b + 3]? = some (bb (I.bc Cond.ge (nb + 2))) := hP 3 _ (by simp [brGuard])
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = step3 (bb (I.ldr 9 a)) x := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = step3 (bb (I.movi 10 1)) x1 := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x3, x3 = step3 (bb (I.cmpR 9 10)) x2 := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ x4, x4 = step3 (bb (I.bc Cond.ge (nb + 2))) x3 := ⟨_, rfl⟩
  have p1 : x1.s.pc = b + 1 := by rw [hx1]; simp [bb, step3, step2, step, hpc]
  have p2 : x2.s.pc = b + 2 := by rw [hx2]; simp [bb, step3, step2, step, p1]
  have p3 : x3.s.pc = b + 3 := by rw [hx3]; simp [bb, step3, step2, step, p2]
  have g4 : Steps3 P x x4 := by
    refine Steps3.go' _ b hpc hp0 ?_
    rw [← hx1]
    refine Steps3.go' _ (b + 1) p1 hp1 ?_
    rw [← hx2]
    refine Steps3.go' _ (b + 2) p2 hp2 ?_
    rw [← hx3]
    refine Steps3.go' _ (b + 3) p3 hp3 ?_
    rw [← hx4]; exact Steps3.refl _
  have r9 : x3.s.r 9 = x.s.m a := by rw [hx3, hx2, hx1]; simp [bb, step3, step2, step, St.set, St.flagsSub]
  have r10 : x3.s.r 10 = BitVec.ofInt 64 1 := by rw [hx3, hx2, hx1]; simp [bb, step3, step2, step, St.set, St.flagsSub]
  have e3 : x3.s = ({ x2.s with pc := x2.s.pc + 1 } : St).flagsSub (x2.s.r 9) (x2.s.r 10) := by
    rw [hx3]; rfl
  have hhold : Cond.ge.holds x3.s = decide (1 ≤ (x.s.m a).toInt) := by
    rw [e3, hold_ge]
    have h9 : x2.s.r 9 = x.s.m a := by rw [hx2, hx1]; simp [bb, step3, step2, step, St.set]
    have h10 : x2.s.r 10 = BitVec.ofInt 64 1 := by rw [hx2]; simp [bb, step3, step2, step, St.set]
    rw [h9, h10]
    have : (BitVec.ofInt 64 1).toInt = 1 := by decide
    rw [this]
  have m3 : x3.s.m = x.s.m := by rw [hx3, hx2, hx1]; simp [bb, step3, step2, step, St.set, St.flagsSub]
  have h3 : x3.h = x.h := by rw [hx3, hx2, hx1]; rfl
  have b3 : x3.hb = x.hb := by rw [hx3, hx2, hx1]; rfl
  have s3 : x3.sp = x.sp := by rw [hx3, hx2, hx1]; rfl
  have k3 : x3.s.stk = x.s.stk := by rw [hx3, hx2, hx1]; simp [bb, step3, step2, step, St.set, St.flagsSub]
  have rj3 : ∀ j, j ≠ 9 → j ≠ 10 → x3.s.r j = x.s.r j := by
    intro j h9 h10; rw [hx3, hx2, hx1]; simp [bb, step3, step2, step, St.set, St.flagsSub, h9, h10]
  by_cases hh : Cond.ge.holds x3.s = true
  · have e4 : x4 = { x3 with s := { x3.s with pc := x3.s.pc + (nb + 2) } } := by
      rw [hx4]; simp only [bb, step3, step2, step, hh, if_true]
    have hge : 1 ≤ (x.s.m a).toInt := by
      have := hhold; rw [hh] at this; simpa using this.symm
    refine ⟨x4, g4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e4, if_pos hge]; simp [p3]; omega
    · rw [e4]; exact m3
    · rw [e4]; exact h3
    · rw [e4]; exact b3
    · rw [e4]; exact s3
    · rw [e4]; exact k3
    · intro j h9 h10; rw [e4]; exact rj3 j h9 h10
  · have e4 : x4 = { x3 with s := { x3.s with pc := x3.s.pc + 1 } } := by
      have hh' : Cond.ge.holds x3.s = false := by simpa using hh
      rw [hx4]; simp only [bb, step3, step2, step, hh', Bool.false_eq_true, ↓reduceIte]
    have hlt : ¬ 1 ≤ (x.s.m a).toInt := by
      intro hge
      apply hh
      rw [hhold]; simpa using hge
    refine ⟨x4, g4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e4, if_neg hlt]; simp [p3]
    · rw [e4]; exact m3
    · rw [e4]; exact h3
    · rw [e4]; exact b3
    · rw [e4]; exact s3
    · rw [e4]; exact k3
    · intro j h9 h10; rw [e4]; exact rj3 j h9 h10

/-- 自分を末尾でない位置で呼ぶ再帰の関数の全体: `enter`・前処理・枝の判定・底の枝・`b`(本体を飛ばして `leave` へ)・本体・`leave`・`ret`。
`g : n ? n < 1 : \`a\` / (g (n - 1)) \`a\`` の実 asm はこの形(本体は `buildCode` で、呼びの項と文字列の項を持つ)。 -/
def gFrame (a : Nat) (pre base body : Array I3) : Array I3 :=
  #[I3.base I2.enter] ++ (pre ++ (brGuard a base.size ++ (base ++ (#[bb (I.b (body.size + 1))] ++ (body ++ #[I3.base I2.leave, I3.base I2.ret])))))

#print axioms guard_ok


/-! ### 段 2: 引数が Int のカウンタの再帰の呼びの中間部分(`intCall`)

実 asm の呼び: `ldr x0,[n]; mov x9,x0; mov x10,#1; movz x13; subs x9,x9,x10; csel x0,x13,x9,vs; str x0,[arg]; movz x13; ldr x9,[arg]; cmp x9,x13; b.eq`
(= `n - 1` を作って `arg` のセルへ置き、`__`(溢れ)なら呼びを飛ばす)+ 内側の呼び(`ldr x0,[arg]; ldr x8; ldr x15; bl`)+ `b +3; mov x0,#0; mov x1,#0`(飛ばしたときの `__`)。
`intCall_ok` は `condCall_ok` の兄弟: 内側の呼びの契約を、`arg` のセルが `n - 1` を持つ状態(安定なセルに `arg` を足す)で受け取る。 -/

/-- 引数の `n - 1`(`subs` の溢れなら `__`) -/
def intArg (V : W) : W := if V.ssubOverflow (BitVec.ofInt 64 1) then NICHE else V - BitVec.ofInt 64 1

def intPre (n arg : Nat) : List I3 :=
  [bb (I.ldr 0 n), bb (I.mov 9 0), bb (I.movi 10 1), bb (I.movz 13), bb (I.subs 9 9 10), bb (I.csel 0 13 9 Cond.vs),
   bb (I.str 0 arg), bb (I.movz 13), bb (I.ldr 9 arg), bb (I.cmpR 9 13)]

theorem intPre_m (n arg : Nat) (x : HSt) :
    (runB (intPre n arg) x).s.m = (fun k => if k = arg then intArg (x.s.m n) else x.s.m k) := by
  simp only [runB, intPre, List.foldl_cons, List.foldl_nil]
  funext k
  by_cases hk : k = arg
  · simp [bb, step3, step2, step, St.set, St.flagsSub, Cond.holds, intArg, hk]
  · simp [bb, step3, step2, step, St.set, St.flagsSub, hk]

theorem intPre_z (n arg : Nat) (x : HSt) :
    (runB (intPre n arg) x).s.z = decide (intArg (x.s.m n) = NICHE) := by
  simp only [runB, intPre, List.foldl_cons, List.foldl_nil]
  simp [bb, step3, step2, step, St.set, St.flagsSub, Cond.holds, intArg]

theorem intPre_f (n arg : Nat) (x : HSt) :
    (runB (intPre n arg) x).s.pc = x.s.pc + 10 ∧
    (runB (intPre n arg) x).h = x.h ∧ (runB (intPre n arg) x).hb = x.hb ∧ (runB (intPre n arg) x).sp = x.sp ∧
    (runB (intPre n arg) x).s.stk = x.s.stk ∧ (runB (intPre n arg) x).c = x.c := by
  simp only [runB, intPre, List.foldl_cons, List.foldl_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [bb, step3, step2, step, St.set, St.flagsSub]

theorem intPre_lin (n arg : Nat) : ∀ i ∈ intPre n arg, ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
  intro i hi y
  simp only [intPre, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [bb, step3, step2, step, St.set, St.flagsSub]

def intCall (n arg : Nat) (inner : Array I3) : Array I3 :=
  (intPre n arg).toArray ++ #[bb (I.bc Cond.eq (inner.size + 2))] ++ inner ++ #[bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)]

theorem intCall_size (n arg : Nat) (inner : Array I3) : (intCall n arg inner).size = inner.size + 14 := by
  simp [intCall, Array.size_append, intPre]; omega

theorem intCall_inner (n arg : Nat) (inner : Array I3) (k : Nat) :
    (intCall n arg inner)[11 + k]? = inner[k]? ∨ inner.size ≤ k := by
  by_cases hk : k < inner.size
  · left
    unfold intCall
    rw [Array.getElem?_append_left (by simp [Array.size_append, intPre]; omega)]
    rw [show 11 + k = ((intPre n arg).toArray ++ #[bb (I.bc Cond.eq (inner.size + 2))]).size + k by simp [intPre]]
    rw [Array.getElem?_append_right (by simp [intPre])]
    simp [intPre]
  · right; omega

theorem intCall_tail (n arg : Nat) (inner : Array I3) (j : Nat) :
    (intCall n arg inner)[inner.size + 11 + j]? = (#[bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)] : Array I3)[j]? := by
  unfold intCall
  rw [show inner.size + 11 + j = (((intPre n arg).toArray ++ #[bb (I.bc Cond.eq (inner.size + 2))]) ++ inner).size + j by
    simp [Array.size_append, intPre]; omega]
  rw [Array.getElem?_append_right (by simp [Array.size_append, intPre])]
  simp [Array.size_append, intPre]

theorem intCall_ok (sh scur cap : Nat) (Fr Tmp S : Nat → Prop) (M0 : Nat → W) (Env Env' : Array I3 → Nat → Prop)
    (Pr : Nat → Prop) (n arg : Nat) (hn : S n) (hna : n ≠ arg) (hSa : ¬ S arg) (hTa : Tmp arg) (hsa : scur ≠ arg) (hca : cap ≠ arg)
    (inner : Array I3) (r : Nat) (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))
    (hEnv : ∀ P b, Env P b → (∀ k z, (intCall n arg inner)[k]? = some z → P[b + k]? = some z) → Env' P (b + 11))
    (hskip : intArg (M0 n) = NICHE → r = 0)
    (hcont : intArg (M0 n) ≠ NICHE → CallOkT sh scur cap Fr (fun j => Tmp j ∧ j ≠ arg) (fun k => S k ∨ k = arg)
      (fun k => if k = arg then intArg (M0 n) else M0 k) Env' Pr (BIt.call inner r ob sr)) :
    CallOkT sh scur cap Fr Tmp S M0 Env Pr (BIt.call (intCall n arg inner) r ob sr) := by
  intro P b hE hP x hpc hPr hsr hr hob hS
  have hP10 : ∀ k z, (intPre n arg)[k]? = some z → P[b + k]? = some z := by
    intro k z hk
    have hk10 : k < 10 := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      simpa [intPre] using this
    refine hP k z ?_
    unfold intCall
    rw [Array.getElem?_append_left (by simp [Array.size_append, intPre]; omega), Array.getElem?_append_left (by simp [Array.size_append, intPre]; omega),
      Array.getElem?_append_left (by simp [intPre]; omega)]
    simpa using hk
  obtain ⟨g10, p10⟩ := seq_ok P (intPre n arg) b x hP10 (intPre_lin n arg) hpc
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := intPre_f n arg x
  have fm := intPre_m n arg x
  have fz := intPre_z n arg x
  obtain ⟨x10, hx10⟩ : ∃ y, y = runB (intPre n arg) x := ⟨_, rfl⟩
  rw [← hx10] at g10 p10 f1 f2 f3 f4 f5 f6 fm fz
  have hV : x.s.m n = M0 n := hS n hn
  have hbc : P[b + 10]? = some (bb (I.bc Cond.eq (inner.size + 2))) := by
    have := hP 10 (bb (I.bc Cond.eq (inner.size + 2))) (by
      unfold intCall
      rw [Array.getElem?_append_left (by simp [Array.size_append, intPre]; omega), Array.getElem?_append_left (by simp [Array.size_append, intPre])]
      simp [intPre])
    simpa using this
  have pc10 : x10.s.pc = b + 10 := by rw [f1, hpc]
  obtain ⟨x11, hx11⟩ : ∃ y, y = step3 (bb (I.bc Cond.eq (inner.size + 2))) x10 := ⟨_, rfl⟩
  have hz : x10.s.z = decide (intArg (M0 n) = NICHE) := by rw [fz, hV]
  have hm10 : ∀ k, x10.s.m k = if k = arg then intArg (M0 n) else x.s.m k := by intro k; rw [fm, hV]
  have g11 : Steps3 P x x11 := by
    refine g10.trans ?_
    rw [hx11]; exact go1 _ _ pc10 hbc
  have hsc : x10.s.m scur = x.s.m scur := by rw [fm]; simp [hsa]
  have hcp : x10.s.m cap = x.s.m cap := by rw [fm]; simp [hca]
  by_cases hN : intArg (M0 n) = NICHE
  · -- 飛ばす
    have r0 := hskip hN
    subst r0
    have e11 : x11 = { x10 with s := { x10.s with pc := x10.s.pc + (inner.size + 2) } } := by
      rw [hx11]; simp [bb, step3, step2, step, Cond.holds, hz, hN]
    have p11 : x11.s.pc = b + 12 + inner.size := by rw [e11]; simp [pc10]; omega
    have hT : ∀ k z, ([bb (I.movi 0 0), bb (I.movi 1 0)] : List I3)[k]? = some z → P[b + 12 + inner.size + k]? = some z := by
      intro k z hk
      have hk2 : k < 2 := by have := (List.getElem?_eq_some_iff.mp hk).1; simpa using this
      refine at_pc (hP (inner.size + 11 + (1 + k)) z ?_) (by omega)
      rw [intCall_tail]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp_all
    obtain ⟨g2, p2⟩ := seq_ok P [bb (I.movi 0 0), bb (I.movi 1 0)] (b + 12 + inner.size) x11 hT
      (by intro i hi y; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with h | h <;> subst h <;> simp [bb, step3, step2, step, St.set]) p11
    refine ⟨runB [bb (I.movi 0 0), bb (I.movi 1 0)] x11, (g11.trans g2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [p2, intCall_size]; simp; omega
    · simp [runB, bb, step3, step2, step, St.set]
    · intro j hj; omega
    · intro k _ _; simp [runB, bb, step3, step2, step, St.set, e11, f3]
    · intro j hj
      have : j ≠ arg := fun h => hj (h ▸ hTa)
      simp [runB, bb, step3, step2, step, St.set, e11, hm10, this]
    · simp [runB, bb, step3, step2, step, St.set, e11, f2]
    · simp [runB, bb, step3, step2, step, St.set, e11, f4]
    · simp [runB, bb, step3, step2, step, St.set, e11, f5]
  · have e11 : x11 = { x10 with s := { x10.s with pc := x10.s.pc + 1 } } := by
      rw [hx11]; simp [bb, step3, step2, step, Cond.holds, hz, hN]
    have p11 : x11.s.pc = b + 11 := by rw [e11]; simp [pc10]
    have m11 : x11.s.m = x10.s.m := by rw [e11]
    have hI : ∀ k z, inner[k]? = some z → P[b + 11 + k]? = some z := by
      intro k z hk
      have := hP (11 + k) z (by
        rcases intCall_inner n arg inner k with h | h
        · rw [h]; exact hk
        · exact absurd (Array.getElem?_eq_none h ▸ hk) (by simp))
      simpa [Nat.add_assoc] using this
    obtain ⟨y, gy, ypc, yr1, yob, yhb, ym, yh, ysp, ystk⟩ := hcont hN P (b + 11) (hEnv P b hE hP) hI x11 p11
      (by rw [m11, hsc]; exact hPr) (by rw [e11]; simpa [f3] using hsr) (by rw [m11, hcp]; exact hr) hob
      (by
        intro k hk
        rw [m11, hm10]
        rcases hk with hk | hk
        · have : k ≠ arg := fun h => hSa (h ▸ hk)
          simp [this, hS k hk]
        · simp [hk])
    obtain ⟨z, hz'⟩ : ∃ z, z = step3 (bb (I.b 3)) y := ⟨_, rfl⟩
    have hbj : P[b + 11 + inner.size]? = some (bb (I.b 3)) := by
      have := hP (inner.size + 11 + 0) (bb (I.b 3)) (by rw [intCall_tail]; simp)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
    have gz : Steps3 P y z := by rw [hz']; exact go1 _ _ ypc (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hbj)
    have ez : z = { y with s := { y.s with pc := y.s.pc + 3 } } := by rw [hz']; simp [bb, step3, step2, step]
    refine ⟨z, (g11.trans gy).trans gz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ez, intCall_size]; simp [ypc]; omega
    · rw [ez]; simpa using yr1
    · intro j hj; rw [ez]; simp only; rw [m11, hsc] at yob; exact yob j hj
    · intro k hk hF
      rw [ez]; simp only
      have := yhb k (by intro j hj; have := hk j hj; rw [m11, hsc]; exact this) hF
      rw [this, e11]; simp [f3]
    · intro j hj
      have hja : j ≠ arg := fun h => hj (h ▸ hTa)
      rw [ez]; simp only
      rw [ym j (fun h => hj h.1), m11, hm10]
      simp [hja]
    · rw [ez]; simp only; rw [yh, e11]; simp [f2]
    · rw [ez]; simp only; rw [ysp, e11]; simp [f4]
    · rw [ez]; simp only; rw [ystk, e11]; simp [f5]

#print axioms intCall_ok


/-! ### 段 3: 自分を末尾でない位置で呼ぶ再帰の関数 `g`(`g : n ? n < 1 : `a` / (g (n - 1)) `a``)の呼びの契約

実 asm(段 A の出力)の全体は `gFrame`(枝の判定 `brGuard` + 底の枝 + 本体)で、`fnFrame gPre (gBodyAll sh)` と一致する(`gFrame_eq`。実 asm との照合は `test_sirzbuild_lean.py` の `recframe`)。
底の枝も字面だけの `buildCode`(器を作って置き場へ書く。リテラルのアドレスを返すだけだと、直に書く自己呼びが読む先頭側が空く)。
`gK_all` は、深さ `v`(引数の値)の自己呼びの契約 `gKC`(`BIt.call (gInner t) (gR v).1 (gR v).2 …`)が、任意の `v + 1 < 2^62` で成り立つこと:
`v = 0` は `brGuard` が底の枝へ(`gBodyBase` = `gBuildBase`)、`v + 1` は本体(`gBodyRec` = `gBuildRec`)へ進み、本体の呼び `intCall` が `gKC v` を使う(`gCallOk`)。
深さについての帰納法で、`callFnQ_ok` が呼びの契約を作る。上界(置き場の大きさ)は `gPr`(入口の条件)に入る。 -/

def gN : Nat := 16
def gSd : Nat := 24
def gSl : Nat := 32
def gSc : Nat := 40
def gTot : Nat := 48
def gCap : Nat := 56
def gArg : Nat := 64
def gLd : Array I3 := #[bb (I.movi 11 0), I3.addI 11 11 0, bb (I.movi 12 1)]
def gLit : BIt := BIt.str gLd 0 1
def gLitHb : Nat → BitVec 8 := fun k => if k = 0 then 0x61 else 0
def gSr (sh : Nat) : Nat → Option (BitVec 8) := fun k => if k < 2 ^ sh then some (gLitHb k) else none
def gArgs : Array I3 := #[bb (I.ldr 0 gArg)]
def gInner (t : Int) : Array I3 := callSite gArgs gSc gCap t
def gCall (t : Int) : Array I3 := intCall gN gArg (gInner t)
def gItems (t : Int) (sh : Nat) (r : Nat) (ob : List (BitVec 8)) : List BIt := [BIt.call (gCall t) r ob (gSr sh), gLit]
def gPre : Array I3 := #[bb (I.str 0 gN)] ++ #[bb (I.str 8 gSd), bb (I.str 15 gSl)]
def gBase (sh : Nat) : Array I3 := buildCode sh gTot gSc gSd gSl gCap [gLit]
def gOff (sh : Nat) : Nat := 1 + gPre.size + 4 + (gBase sh).size + 1 + 16 + 11
def gT (sh : Nat) : Int := -((gOff sh : Int) + 3)
def gBodyC (sh : Nat) : Array I3 := buildCode sh gTot gSc gSd gSl gCap (gItems (gT sh) sh 0 [])
def gBodyAll (sh : Nat) : Array I3 := brGuard gN (gBase sh).size ++ (gBase sh ++ (#[bb (I.b ((gBodyC sh).size + 1))] ++ gBodyC sh))

theorem gFrame_eq (sh : Nat) : fnFrame gPre (gBodyAll sh) = gFrame gN gPre (gBase sh) (gBodyC sh) := by
  simp [fnFrame, gFrame, gBodyAll, Array.append_assoc]



def gEnvW (sh g : Nat) : Array I3 → Nat → Prop := fun P b =>
  (∀ k z, (fnFrame gPre (gBodyAll sh))[k]? = some z → P[g + k]? = some z) ∧
  ((∀ k z, (gCall (gT sh))[k]? = some z → P[b + k]? = some z) → (Int.ofNat (b + 11 + gArgs.size + 2) + gT sh).toNat = g)
def gEnvF (sh g : Nat) : Array I3 → Nat → Prop := FnEnv gArgs gPre (gBodyAll sh) gSc gCap (gT sh) g

theorem gFrame_size (sh : Nat) : (fnFrame gPre (gBodyAll sh)).size = (gBase sh).size + (gBodyC sh).size + 11 := by
  simp [fnFrame, gBodyAll, brGuard, gPre, Array.size_append]; omega
theorem gCall_size (sh : Nat) : (gCall (gT sh)).size = 18 := by
  simp [gCall, intCall_size, gInner, callSite, gArgs]
theorem gUniq (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) : ∀ j, j < (fnFrame gPre (gBodyAll sh)).size →
    (∀ k, k < 18 → j + k < (fnFrame gPre (gBodyAll sh)).size → (fnFrame gPre (gBodyAll sh))[j + k]? = (gCall (gT sh))[k]?) → 4 ≤ j → j = 25 + (gBase sh).size := by
  rcases hsh with rfl | rfl | rfl <;> decide +kernel

theorem gEnv_on (sh g : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (P : Array I3) (b : Nat) (hF : gEnvF sh g P b) :
    EnvOn (gEnvW sh g) P (g + 1 + gPre.size) (g + 1 + gPre.size + (gBodyAll sh).size) := by
  intro b' hlo hhi
  refine ⟨hF.1, fun hP => ?_⟩
  have hsz := gFrame_size sh
  have hps : gPre.size = 3 := by decide
  have hcs := gCall_size sh
  have hbs : (gBodyAll sh).size = (gBase sh).size + (gBodyC sh).size + 5 := by
    simp [gBodyAll, brGuard, Array.size_append]; omega
  have hlen : b' - g + 18 ≤ (fnFrame gPre (gBodyAll sh)).size ∨ True := Or.inr trivial
  have hu := gUniq sh hsh (b' - g) (by rw [hsz]; omega) (by
    intro k hk hjk
    have h1 : (gCall (gT sh))[k]? = some ((gCall (gT sh))[k]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    have h2 : (fnFrame gPre (gBodyAll sh))[b' - g + k]? = some ((fnFrame gPre (gBodyAll sh))[b' - g + k]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    have h3 := hP k _ h1
    have h4 := hF.1 (b' - g + k) _ h2
    have h5 : g + (b' - g + k) = b' + k := by omega
    rw [h5, h3] at h4
    rw [h1, h2]
    have := Option.some.inj h4
    rw [this]) (by omega)
  have hb' : b' = g + 25 + (gBase sh).size := by omega
  rw [hb']
  have e1 : gArgs.size = 1 := by decide
  simp only [gT, gOff, e1, hps, Int.ofNat_eq_coe]
  omega

/-- 仮引数が 1 つの呼び先の前処理(`str x0,[a]; str x8,[sdest]; str x15,[slim]`)。`preMem_ok` の 1 引数版 -/
theorem preMem1_ok (a sdest slim : Nat) (V0 : W) (had : a ≠ sdest) (has : a ≠ slim)
    (hsl : sdest ≠ slim) (Pr : Nat → Prop) (r : Nat) (Good : HSt → Prop)
    (hgood : ∀ x2 : HSt, Pr (x2.s.m sdest).toNat → r ≤ (x2.s.m slim).toNat → x2.s.m a = V0 → Good x2) (g : Nat) :
    ∀ (P : Array I3), (∀ k z, (#[bb (I.str 0 a)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)])[k]? = some z → P[g + 1 + k]? = some z) →
      ∀ x1 : HSt, x1.s.pc = g + 1 → x1.s.m = (fun _ => 0) → x1.s.r 0 = V0 → Pr (x1.s.r 8).toNat → r ≤ (x1.s.r 15).toNat →
      ∃ x2 : HSt, Steps3 P x1 x2 ∧ x2.s.pc = g + 1 + (#[bb (I.str 0 a)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]).size ∧
        x2.s.m sdest = x1.s.r 8 ∧ x2.s.m slim = x1.s.r 15 ∧ x2.hb = x1.hb ∧ x2.h = x1.h ∧ x2.sp = x1.sp ∧
        x2.s.stk = x1.s.stk ∧ Good x2 := by
  intro P hP x1 hpc _ hV hPr hr
  have h0 : P[g + 1 + 0]? = some (bb (I.str 0 a)) := hP 0 _ (by simp)
  have h1 : P[g + 1 + 1]? = some (bb (I.str 8 sdest)) := hP 1 _ (by simp)
  have h2 : P[g + 1 + 2]? = some (bb (I.str 15 slim)) := hP 2 _ (by simp)
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.str 0 a)) x1 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (bb (I.str 8 sdest)) u1 := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ v, v = step3 (bb (I.str 15 slim)) u2 := ⟨_, rfl⟩
  have pu1 : u1.s.pc = g + 1 + 1 := by simp [hu1, bb, step3, step2, step, hpc]
  have pu2 : u2.s.pc = g + 1 + 2 := by simp [hu2, bb, step3, step2, step, pu1]
  have pu3 : u3.s.pc = g + 1 + 3 := by simp [hu3, bb, step3, step2, step, pu2]
  have gu : Steps3 P x1 u3 := by
    have a1 : Steps3 P x1 u1 := by rw [hu1]; exact go1 _ _ hpc (by simpa using h0)
    have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ pu1 h1
    have a3 : Steps3 P u2 u3 := by rw [hu3]; exact go1 _ _ pu2 h2
    exact a1.trans (a2.trans a3)
  have m1 : u3.s.m sdest = x1.s.r 8 := by
    simp [hu3, hu2, hu1, bb, step3, step2, step, St.set, hsl]
  have m2 : u3.s.m slim = x1.s.r 15 := by
    simp [hu3, hu2, hu1, bb, step3, step2, step, St.set]
  have ma : u3.s.m a = V0 := by
    simp [hu3, hu2, hu1, bb, step3, step2, step, St.set, had, has, hV]
  have fu : u3.hb = x1.hb ∧ u3.h = x1.h ∧ u3.sp = x1.sp ∧ u3.s.stk = x1.s.stk := by
    simp [hu3, hu2, hu1, bb, step3, step2, step]
  refine ⟨u3, gu, by rw [pu3]; simp, m1, m2, fu.1, fu.2.1, fu.2.2.1, fu.2.2.2, hgood u3 ?_ ?_ ma⟩
  · rw [m1]; exact hPr
  · rw [m2]; exact hr

def gR (sh : Nat) : Nat → Nat × List (BitVec 8)
  | 0 => (tw [gLit], outB sh gLitHb [gLit])
  | v + 1 => (tw (gItems (gT sh) sh (gR sh v).1 (gR sh v).2), outB sh gLitHb (gItems (gT sh) sh (gR sh v).1 (gR sh v).2))
def gPr (sh : Nat) : Nat → Nat → Prop
  | 0 => NestPr sh (fun _ => False) (fun _ => True) [gLit]
  | v + 1 => NestPr sh (fun _ => False) (gPr sh v) (gItems (gT sh) sh (gR sh v).1 (gR sh v).2)

theorem LdOk_gLit : LdOk gLit := by
  intro P b hP x hpc
  have p0 : P[b]? = some (bb (I.movi 11 0)) := by simpa [gLd] using hP 0 (bb (I.movi 11 0)) (by simp [gLd])
  have p1 : P[b + 1]? = some (I3.addI 11 11 0) := by simpa [gLd] using hP 1 (I3.addI 11 11 0) (by simp [gLd])
  have p2 : P[b + 2]? = some (bb (I.movi 12 1)) := by simpa [gLd] using hP 2 (bb (I.movi 12 1)) (by simp [gLd])
  obtain ⟨g, pc⟩ := seq_ok P [bb (I.movi 11 0), I3.addI 11 11 0, bb (I.movi 12 1)] b x
    (by intro k z hk; have hk3 : k < 3 := by have := (List.getElem?_eq_some_iff.mp hk).1; simpa using this
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp at hk <;> subst hk <;> simpa using ‹_›)
    (by intro i hi y; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with h | h | h <;> subst h <;> simp [bb, step3, step2, step, St.set])
    hpc
  refine ⟨_, g, by simpa [gLd] using pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [runB, bb, step3, step2, step, St.set, gLit]

theorem gSS : ∀ k, k = gN → k ≠ gTot ∧ k ≠ gSc ∧ k ≠ gSd ∧ k ≠ gSl ∧ k ≠ gCap := by
  intro k hk; subst hk; decide

theorem gBuildBase (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (Env : Array I3 → Nat → Prop) (V : W) :
    ∀ (P : Array I3) (b : Nat), EnvOn Env P b (b + (gBase sh).size) →
      (∀ k z, (gBase sh)[k]? = some z → P[b + k]? = some z) →
      ∀ x : HSt, x.s.pc = b → x.s.m gN = V → BuildGood sh gSd gSl (fun _ => False) (fun _ => True) [gLit] x → (∀ k v, gSr sh k = some v → x.hb k = v) →
        tw [gLit] ≤ (x.s.m gSl).toNat → (outB sh gLitHb [gLit]).length = tw [gLit] * 2 ^ sh →
        ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (gBase sh).size ∧ (y.s.r 1).toNat = tw [gLit] ∧
          (∀ j, j < tw [gLit] * 2 ^ sh → (outB sh gLitHb [gLit])[j]? = some (y.hb ((x.s.m gSd).toNat + j))) ∧
          (∀ k, (∀ j, j < tw [gLit] * 2 ^ sh → k ≠ (x.s.m gSd).toNat + j) → ¬ (IntBuf [gLit] k ∨ False) → y.hb k = x.hb k) ∧
          y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧ y.s.r 0 = x.s.m gSd := by
  intro P b hE hP x hpc hV hG hsr hle hob
  refine buildBody_okQ (fun k => k = gN) (fun k => if k = gN then V else 0) sh gTot gSc gSd gSl gCap (fun _ => False) Env (fun _ => True) (fun j => j = gArg) hsh [gLit]
    ?hL ?hSS ?hTmb ?hcell ?hcc ?hcapc ?hcapcc ?hcapi ?hCO ?hob ?hFs ?hFi ?hnd ?hit ?his ?hil ?hid ?hen ?hdj ?hsb (outB sh gLitHb [gLit]) (gSr sh) ?hobsr
    P b hE hP x hpc (by intro k hk; subst hk; simpa using hV) hG hsr hle hob
  case hL => intro it hit; simp at hit; subst hit; exact LdOk_Q _ _ _ LdOk_gLit
  case hSS => intro k hk; subst hk; refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩ <;> simp [gLit]
  case hTmb => intro j hj; subst hj; refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> simp [gLit]; decide
  case hcell => decide
  case hcc => intro ld cc c h; simp [gLit] at h
  case hcapc => decide
  case hcapcc => intro ld cc c h; simp [gLit] at h
  case hcapi => intro ld c0 c1 en n h; simp [gLit] at h
  case hCO => intro it hit; simp at hit; subst hit; simp only [gLit, CallOkT]
  case hob => intro cl r ob sr h; simp [gLit] at h
  case hFs => intro ld s l h j hj; simp
  case hFi => intro ld c0 c1 en n h; simp [gLit] at h
  case hnd => simp [ccs, gLit]
  case hit => intro ld c0 c1 en n h; simp [gLit] at h
  case his => intro ld c0 c1 en n h; simp [gLit] at h
  case hil => intro ld c0 c1 en n h; simp [gLit] at h
  case hid => intro ld c0 c1 en n h; simp [gLit] at h
  case hen => intro ld c0 c1 en n h; simp [gLit] at h
  case hdj => simp [IntDisj, gLit]
  case hsb => intro ld s l h ld' c0 c1 en n h'; simp [gLit] at h'
  case hobsr =>
    intro hb hh
    simp only [outB, unitBytes, gLit, List.append_nil]
    apply List.map_congr_left
    intro j hj
    have hj' : j < 2 ^ sh := by simpa using List.mem_range.mp hj
    have := hh j (gLitHb j) (by simp [gSr, hj'])
    simp [this]

theorem gBuildRec (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (Env : Array I3 → Nat → Prop) (Prin : Nat → Prop) (V : W) (r : Nat) (ob : List (BitVec 8))
    (hobl : ob.length = r * 2 ^ sh)
    (hcall : CallOkT sh gSc gCap (fun _ => False) (fun j => j = gArg) (fun k => k = gN) (fun k => if k = gN then V else 0) Env Prin (BIt.call (gCall (gT sh)) r ob (gSr sh))) :
    ∀ (P : Array I3) (b : Nat), EnvOn Env P b (b + (gBodyC sh).size) →
      (∀ k z, (gBodyC sh)[k]? = some z → P[b + k]? = some z) →
      ∀ x : HSt, x.s.pc = b → x.s.m gN = V → BuildGood sh gSd gSl (fun _ => False) Prin (gItems (gT sh) sh r ob) x → (∀ k v, gSr sh k = some v → x.hb k = v) →
        tw (gItems (gT sh) sh r ob) ≤ (x.s.m gSl).toNat → (outB sh gLitHb (gItems (gT sh) sh r ob)).length = tw (gItems (gT sh) sh r ob) * 2 ^ sh →
        ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (gBodyC sh).size ∧ (y.s.r 1).toNat = tw (gItems (gT sh) sh r ob) ∧
          (∀ j, j < tw (gItems (gT sh) sh r ob) * 2 ^ sh → (outB sh gLitHb (gItems (gT sh) sh r ob))[j]? = some (y.hb ((x.s.m gSd).toNat + j))) ∧
          (∀ k, (∀ j, j < tw (gItems (gT sh) sh r ob) * 2 ^ sh → k ≠ (x.s.m gSd).toNat + j) → ¬ (IntBuf (gItems (gT sh) sh r ob) k ∨ False) → y.hb k = x.hb k) ∧
          y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧ y.s.r 0 = x.s.m gSd := by
  intro P b hE hP x hpc hV hG hsr hle hob
  refine buildBody_okQ (fun k => k = gN) (fun k => if k = gN then V else 0) sh gTot gSc gSd gSl gCap (fun _ => False) Env Prin (fun j => j = gArg) hsh (gItems (gT sh) sh r ob)
    ?hL ?hSS ?hTmb ?hcell ?hcc ?hcapc ?hcapcc ?hcapi ?hCO ?hob ?hFs ?hFi ?hnd ?hit ?his ?hil ?hid ?hen ?hdj ?hsb (outB sh gLitHb (gItems (gT sh) sh r ob)) (gSr sh) ?hobsr
    P b hE hP x hpc (by intro k hk; subst hk; simpa using hV) hG hsr hle hob
  case hL =>
    intro it hit
    simp [gItems] at hit
    rcases hit with rfl | rfl
    · trivial
    · exact LdOk_Q _ _ _ LdOk_gLit
  case hSS => intro k hk; subst hk; refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩ <;> simp [gItems, gLit]
  case hTmb => intro j hj; subst hj; refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> simp [gItems, gLit]; decide
  case hcell => decide
  case hcc => intro ld cc c h; simp [gItems, gLit] at h
  case hcapc => decide
  case hcapcc => intro ld cc c h; simp [gItems, gLit] at h
  case hcapi => intro ld c0 c1 en n h; simp [gItems, gLit] at h
  case hCO =>
    intro it hit
    simp [gItems] at hit
    rcases hit with rfl | rfl
    · exact hcall
    · simp only [gLit, CallOkT]
  case hob => intro cl r' ob' sr' h; simp [gItems, gLit] at h; obtain ⟨-, rfl, rfl, -⟩ := h; exact hobl
  case hFs => intro ld s l h j hj; simp
  case hFi => intro ld c0 c1 en n h; simp [gItems, gLit] at h
  case hnd => simp [ccs, gItems, gLit]
  case hit => intro ld c0 c1 en n h; simp [gItems, gLit] at h
  case his => intro ld c0 c1 en n h; simp [gItems, gLit] at h
  case hil => intro ld c0 c1 en n h; simp [gItems, gLit] at h
  case hid => intro ld c0 c1 en n h; simp [gItems, gLit] at h
  case hen => intro ld c0 c1 en n h; simp [gItems, gLit] at h
  case hdj => simp [IntDisj, gItems, gLit]
  case hsb => intro ld s l h ld' c0 c1 en n h'; simp [gItems, gLit] at h'
  case hobsr =>
    intro hb hh
    simp only [outB, unitBytes, gItems, gLit, List.append_nil]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j < 2 ^ sh := by simpa using List.mem_range.mp hj
    have := hh j (gLitHb j) (by simp [gSr, hj'])
    simp [this]

theorem gNoInt (items : List BIt) (h : ∀ ld c0 c1 en n, BIt.int ld c0 c1 en n ∉ items) (k : Nat) : ¬ (IntBuf items k ∨ False) := by
  rintro (⟨ld, c0, c1, en, n, hm, -, -⟩ | h')
  · exact h ld c0 c1 en n hm
  · exact h'

theorem gBodyBase (sh g : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (V : W) (hV : V.toInt < 1) :
    ∀ (P : Array I3), EnvOn (gEnvW sh g) P (g + 1 + gPre.size) (g + 1 + gPre.size + (gBodyAll sh).size) →
      (∀ k z, (gBodyAll sh)[k]? = some z → P[g + 1 + gPre.size + k]? = some z) →
      ∀ x2 : HSt, x2.s.pc = g + 1 + gPre.size → (gPr sh 0 (x2.s.m gSd).toNat ∧ x2.s.m gN = V) → (∀ k v, gSr sh k = some v → x2.hb k = v) →
        (gR sh 0).1 ≤ (x2.s.m gSl).toNat → (gR sh 0).2.length = (gR sh 0).1 * 2 ^ sh →
        ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + gPre.size + (gBodyAll sh).size ∧ (y.s.r 1).toNat = (gR sh 0).1 ∧
          (∀ j, j < (gR sh 0).1 * 2 ^ sh → (gR sh 0).2[j]? = some (y.hb ((x2.s.m gSd).toNat + j))) ∧
          (∀ k, (∀ j, j < (gR sh 0).1 * 2 ^ sh → k ≠ (x2.s.m gSd).toNat + j) → ¬ (fun _ => False) k → y.hb k = x2.hb k) ∧
          y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk := by
  intro P hEnv hP x2 hpc ⟨hN, hV2⟩ hsr hle hob
  have hall : ∀ k z, (brGuard gN (gBase sh).size ++ (gBase sh ++ (#[bb (I.b ((gBodyC sh).size + 1))] ++ gBodyC sh)))[k]? = some z → P[g + 1 + gPre.size + k]? = some z := hP
  obtain ⟨hG, hrest⟩ := hP_split hall
  obtain ⟨hB, hrest2⟩ := hP_split hrest
  obtain ⟨hJ, hC⟩ := hP_split hrest2
  have hgs : (brGuard gN (gBase sh).size).size = 4 := by simp [brGuard]
  obtain ⟨x4, g4, p4, m4, h4, hb4, sp4, k4, -⟩ := guard_ok P (g + 1 + gPre.size) gN (gBase sh).size x2 hG hpc
  have hlt : ¬ (1 ≤ (x2.s.m gN).toInt) := by rw [hV2]; omega
  rw [if_neg hlt] at p4
  have hx4 : x4.s.m gN = V := by rw [m4]; exact hV2
  have hEB : EnvOn (gEnvW sh g) P (g + 1 + gPre.size + 4) (g + 1 + gPre.size + 4 + (gBase sh).size) :=
    EnvOn_mono _ _ _ _ _ _ hEnv (by omega) (by simp [gBodyAll, brGuard, Array.size_append]; omega)
  have hG0 : BuildGood sh gSd gSl (fun _ => False) (fun _ => True) [gLit] x4 := by
    obtain ⟨n2, n3, n5, d6, d7, d8⟩ := hN
    unfold BuildGood
    rw [m4]
    refine ⟨?_, n2, n3, ?_, n5, d6, d7, d8⟩
    · intro cl r ob sr h; simp [gLit] at h
    · intro cl r ob sr h; simp [gLit] at h
  have hb0 : (gBase sh)[0]? = (gBase sh)[0]? := rfl
  obtain ⟨y, gy, py, r1, ob1, fr1, h1, sp1, k1, -⟩ := gBuildBase sh hsh (gEnvW sh g) V P (g + 1 + gPre.size + 4) hEB
    (fun k z hk => by have := hB k z hk; simpa [hgs, Nat.add_assoc] using this) x4 (by rw [p4]) hx4 hG0
    (by rw [hb4]; exact hsr) (by rw [m4]; exact hle) (by simpa [gR] using hob)
  obtain ⟨z, hz⟩ : ∃ z, z = step3 (bb (I.b ((gBodyC sh).size + 1))) y := ⟨_, rfl⟩
  have hjp : P[g + 1 + gPre.size + 4 + (gBase sh).size]? = some (bb (I.b ((gBodyC sh).size + 1))) := by
    have := hJ 0 (bb (I.b ((gBodyC sh).size + 1))) (by simp)
    simpa [hgs, Nat.add_assoc] using this
  have gz : Steps3 P y z := by rw [hz]; exact go1 _ _ py (by simpa using hjp)
  have ez : z = { y with s := { y.s with pc := y.s.pc + ((gBodyC sh).size + 1) } } := by rw [hz]; simp [bb, step3, step2, step]
  have hbs : (gBodyAll sh).size = (gBase sh).size + (gBodyC sh).size + 5 := by
    simp [gBodyAll, brGuard, Array.size_append]; omega
  refine ⟨z, (g4.trans gy).trans gz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ez]; simp [py, hbs]; omega
  · rw [ez]; simpa [gR] using r1
  · intro j hj
    rw [ez]; simp only
    have := ob1 j (by simpa [gR] using hj)
    simpa [gR, m4] using this
  · intro k hk hnk
    rw [ez]; simp only
    have := fr1 k (by intro j hj; have := hk j (by simpa [gR] using hj); rw [m4] at *; simpa using this)
      (gNoInt _ (by simp [gLit]) k)
    rw [this, hb4]
  · rw [ez]; simp only; rw [h1, h4]
  · rw [ez]; simp only; rw [sp1, sp4]
  · rw [ez]; simp only; rw [k1, k4]

theorem gBodyRec (sh g : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (V : W) (hV : 1 ≤ V.toInt) (Prin : Nat → Prop) (r : Nat) (ob : List (BitVec 8))
    (hobl : ob.length = r * 2 ^ sh)
    (hcall : CallOkT sh gSc gCap (fun _ => False) (fun j => j = gArg) (fun k => k = gN) (fun k => if k = gN then V else 0) (gEnvW sh g) Prin (BIt.call (gCall (gT sh)) r ob (gSr sh))) :
    ∀ (P : Array I3), EnvOn (gEnvW sh g) P (g + 1 + gPre.size) (g + 1 + gPre.size + (gBodyAll sh).size) →
      (∀ k z, (gBodyAll sh)[k]? = some z → P[g + 1 + gPre.size + k]? = some z) →
      ∀ x2 : HSt, x2.s.pc = g + 1 + gPre.size → (NestPr sh (fun _ => False) Prin (gItems (gT sh) sh r ob) (x2.s.m gSd).toNat ∧ x2.s.m gN = V) → (∀ k v, gSr sh k = some v → x2.hb k = v) →
        tw (gItems (gT sh) sh r ob) ≤ (x2.s.m gSl).toNat → (outB sh gLitHb (gItems (gT sh) sh r ob)).length = tw (gItems (gT sh) sh r ob) * 2 ^ sh →
        ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + gPre.size + (gBodyAll sh).size ∧ (y.s.r 1).toNat = tw (gItems (gT sh) sh r ob) ∧
          (∀ j, j < tw (gItems (gT sh) sh r ob) * 2 ^ sh → (outB sh gLitHb (gItems (gT sh) sh r ob))[j]? = some (y.hb ((x2.s.m gSd).toNat + j))) ∧
          (∀ k, (∀ j, j < tw (gItems (gT sh) sh r ob) * 2 ^ sh → k ≠ (x2.s.m gSd).toNat + j) → ¬ (fun _ => False) k → y.hb k = x2.hb k) ∧
          y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk := by
  intro P hEnv hP x2 hpc ⟨hN, hV2⟩ hsr hle hob
  have hall : ∀ k z, (brGuard gN (gBase sh).size ++ (gBase sh ++ (#[bb (I.b ((gBodyC sh).size + 1))] ++ gBodyC sh)))[k]? = some z → P[g + 1 + gPre.size + k]? = some z := hP
  obtain ⟨hG, hrest⟩ := hP_split hall
  obtain ⟨hB, hrest2⟩ := hP_split hrest
  obtain ⟨hJ, hC⟩ := hP_split hrest2
  have hgs : (brGuard gN (gBase sh).size).size = 4 := by simp [brGuard]
  obtain ⟨x4, g4, p4, m4, h4, hb4, sp4, k4, -⟩ := guard_ok P (g + 1 + gPre.size) gN (gBase sh).size x2 hG hpc
  have hge : 1 ≤ (x2.s.m gN).toInt := by rw [hV2]; exact hV
  rw [if_pos hge] at p4
  have hx4 : x4.s.m gN = V := by rw [m4]; exact hV2
  have hbs : (gBodyAll sh).size = (gBase sh).size + (gBodyC sh).size + 5 := by
    simp [gBodyAll, brGuard, Array.size_append]; omega
  have hEB : EnvOn (gEnvW sh g) P (g + 1 + gPre.size + 5 + (gBase sh).size) (g + 1 + gPre.size + 5 + (gBase sh).size + (gBodyC sh).size) :=
    EnvOn_mono _ _ _ _ _ _ hEnv (by omega) (by omega)
  obtain ⟨n2, n3, n5, d6, d7, d8⟩ := hN
  have hG0 : BuildGood sh gSd gSl (fun _ => False) Prin (gItems (gT sh) sh r ob) x4 := by
    unfold BuildGood
    rw [m4]
    refine ⟨?_, n2, n3, ?_, n5, d6, d7, d8⟩
    · intro cl r' ob' sr' hm
      have := call_r_le (gItems (gT sh) sh r ob) cl r' ob' sr' hm
      omega
    · intro cl r' ob' sr' hm k v hv
      rw [hbUpd_other]
      · rw [hb4]
        simp [gItems, gLit] at hm
        obtain ⟨-, -, -, rfl⟩ := hm
        exact hsr k v hv
      · intro ld c0 c1 en n hmi; simp [gItems, gLit] at hmi
  obtain ⟨y, gy, py, r1, ob1, fr1, h1, sp1, k1, -⟩ := gBuildRec sh hsh (gEnvW sh g) Prin V r ob hobl hcall P (g + 1 + gPre.size + 5 + (gBase sh).size) hEB
    (fun k z hk => by
      have := hC k z hk
      simp only [hgs, Array.size_singleton] at this
      have e : g + 1 + gPre.size + 4 + (gBase sh).size + 1 + k = g + 1 + gPre.size + 5 + (gBase sh).size + k := by omega
      rw [← e]; exact this) x4 p4 hx4 hG0
    (by rw [hb4]; exact hsr) (by rw [m4]; exact hle) hob
  refine ⟨y, g4.trans gy, ?_, r1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [py, hbs]; omega
  · intro j hj; have := ob1 j hj; rwa [m4] at this
  · intro k hk hnk
    have := fr1 k (by intro j hj; have := hk j hj; rw [m4] at *; simpa using this)
      (gNoInt _ (by simp [gItems, gLit]) k)
    rw [this, hb4]
  · rw [h1, h4]
  · rw [sp1, sp4]
  · rw [k1, k4]

def gM0 (v : Nat) : Nat → W := fun k => if k = gArg then intArg (BitVec.ofNat 64 (v + 1)) else if k = gN then BitVec.ofNat 64 (v + 1) else 0

def gKC (sh g v : Nat) : Prop :=
  CallOkT sh gSc gCap (fun _ => False) (fun _ => False) (fun k => k = gN ∨ k = gArg) (gM0 v) (gEnvF sh g) (gPr sh v)
    (BIt.call (gInner (gT sh)) (gR sh v).1 (gR sh v).2 (gSr sh))

def gHB (sh g v : Nat) : Prop :=
  ∀ (P : Array I3), EnvOn (gEnvW sh g) P (g + 1 + gPre.size) (g + 1 + gPre.size + (gBodyAll sh).size) →
    (∀ k z, (gBodyAll sh)[k]? = some z → P[g + 1 + gPre.size + k]? = some z) →
    ∀ x2 : HSt, x2.s.pc = g + 1 + gPre.size → (gPr sh v (x2.s.m gSd).toNat ∧ x2.s.m gN = BitVec.ofNat 64 v) → (∀ k v', gSr sh k = some v' → x2.hb k = v') →
      (gR sh v).1 ≤ (x2.s.m gSl).toNat → (gR sh v).2.length = (gR sh v).1 * 2 ^ sh →
      ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + gPre.size + (gBodyAll sh).size ∧ (y.s.r 1).toNat = (gR sh v).1 ∧
        (∀ j, j < (gR sh v).1 * 2 ^ sh → (gR sh v).2[j]? = some (y.hb ((x2.s.m gSd).toNat + j))) ∧
        (∀ k, (∀ j, j < (gR sh v).1 * 2 ^ sh → k ≠ (x2.s.m gSd).toNat + j) → ¬ (fun _ => False) k → y.hb k = x2.hb k) ∧
        y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk

theorem intArg_ofNat (v : Nat) (h : v + 1 < 2 ^ 62) : intArg (BitVec.ofNat 64 (v + 1)) = BitVec.ofNat 64 v := by
  unfold intArg
  have h1 : ¬ (BitVec.ofNat 64 (v + 1)).ssubOverflow (BitVec.ofInt 64 1) = true := by
    simp only [BitVec.ssubOverflow]
    have e1 : (BitVec.ofNat 64 (v + 1)).toInt = ((v + 1 : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega
    have e2 : (BitVec.ofInt 64 1).toInt = 1 := by simp
    rw [e1, e2]
    simp
    omega
  rw [if_neg h1]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem gKC_of_HB (sh g v : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hv : v + 1 < 2 ^ 62) (hB : gHB sh g v) : gKC sh g v := by
  unfold gKC
  refine callFnQ_ok sh gSc gCap (fun _ => False) (gPr sh v) (fun _ => False) (fun k => k = gN ∨ k = gArg) (gM0 v) (by simp) (by simp) (gEnvW sh g)
    (fun v0 _ => v0 = BitVec.ofNat 64 v) gArgs gPre (gBodyAll sh) (gT sh) g (gR sh v).1 (gR sh v).2 (gSr sh) gSd gSl
    (fun x2 => gPr sh v (x2.s.m gSd).toNat ∧ x2.s.m gN = BitVec.ofNat 64 v) ?hargs ?hpre ?hEI ?hbody
  case hargs =>
    intro P b hP x hpc hS
    have p0 : P[b]? = some (bb (I.ldr 0 gArg)) := by simpa [gArgs] using hP 0 (bb (I.ldr 0 gArg)) (by simp [gArgs])
    have ha := hS gArg (Or.inr rfl)
    have ha' : x.s.m gArg = BitVec.ofNat 64 v := by rw [ha]; simp [gM0, intArg_ofNat v hv]
    refine ⟨step3 (bb (I.ldr 0 gArg)) x, Steps3.go' _ b hpc p0 (Steps3.refl _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [bb, step3, step2, step, hpc, gArgs, St.set, ha']
  case hpre =>
    exact preMem1_ok gN gSd gSl (BitVec.ofNat 64 v) (by decide) (by decide) (by decide) (gPr sh v) (gR sh v).1 _
      (fun x2 hP _ hm => ⟨hP, hm⟩) g
  case hEI => intro P b hF; exact gEnv_on sh g hsh P b hF
  case hbody => exact hB

theorem gR_len (sh : Nat) : ∀ w, (gR sh w).2.length = (gR sh w).1 * 2 ^ sh
  | 0 => by
      simp only [gR]
      exact outB_len sh gLitHb [gLit] (by simp [gLit])
  | w + 1 => by
      simp only [gR]
      refine outB_len sh gLitHb _ ?_
      intro cl r ob sr h
      simp [gItems, gLit] at h
      obtain ⟨-, rfl, rfl, -⟩ := h
      exact gR_len sh w

theorem gCallOk (sh g w : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hw : w + 1 < 2 ^ 62) (hK : gKC sh g w) :
    CallOkT sh gSc gCap (fun _ => False) (fun j => j = gArg) (fun k => k = gN) (fun k => if k = gN then BitVec.ofNat 64 (w + 1) else 0) (gEnvW sh g) (gPr sh w)
      (BIt.call (gCall (gT sh)) (gR sh w).1 (gR sh w).2 (gSr sh)) := by
  refine intCall_ok sh gSc gCap (fun _ => False) (fun j => j = gArg) (fun k => k = gN) (fun k => if k = gN then BitVec.ofNat 64 (w + 1) else 0)
    (gEnvW sh g) (gEnvF sh g) (gPr sh w) gN gArg rfl (by decide) (by decide) rfl (by decide) (by decide) (gInner (gT sh)) _ _ _ ?hEnv ?hskip ?hcont
  case hEnv =>
    intro P b hW hP
    refine ⟨hW.1, fun _ => hW.2 hP⟩
  case hskip =>
    intro h
    exfalso
    have e : intArg (BitVec.ofNat 64 (w + 1)) = BitVec.ofNat 64 w := intArg_ofNat w hw
    have h' : intArg (BitVec.ofNat 64 (w + 1)) = NICHE := by simpa using h
    rw [e] at h'
    have h := h'
    have h2 := congrArg BitVec.toNat h
    simp [NICHE, BitVec.toNat_ofNat] at h2
    omega
  case hcont =>
    intro _
    have hM : (fun k => if k = gArg then intArg ((fun k => if k = gN then BitVec.ofNat 64 (w + 1) else 0) gN) else (fun k => if k = gN then BitVec.ofNat 64 (w + 1) else 0) k) = gM0 w := by
      funext k; simp [gM0]
    rw [hM]
    exact CallOkT_tmp sh gSc gCap _ _ _ _ _ _ _ (fun j hj => hj.elim) _ hK

theorem gHB_zero (sh g : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) : gHB sh g 0 := by
  intro P hE hP x2 hpc hg hsr hle hob
  exact gBodyBase sh g hsh (BitVec.ofNat 64 0) (by decide) P hE hP x2 hpc hg hsr hle hob

theorem gHB_succ (sh g w : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hw : w + 1 + 1 < 2 ^ 62) (hK : gKC sh g w) : gHB sh g (w + 1) := by
  intro P hE hP x2 hpc hg hsr hle hob
  have hV : 1 ≤ (BitVec.ofNat 64 (w + 1)).toInt := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega
  exact gBodyRec sh g hsh (BitVec.ofNat 64 (w + 1)) hV (gPr sh w) (gR sh w).1 (gR sh w).2 (gR_len sh w) (gCallOk sh g w hsh (by omega) hK)
    P hE hP x2 hpc hg hsr hle hob

/-- 再帰する関数 `g`(深さ `v` = 引数の値)の、自分への呼び(`ldr x0,[arg]; ldr x8; ldr x15; bl g`)の契約は、任意の深さで成り立つ -/
theorem gK_all (sh g : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) : ∀ v, v + 1 < 2 ^ 62 → gHB sh g v ∧ gKC sh g v := by
  intro v
  induction v with
  | zero => intro hv; exact ⟨gHB_zero sh g hsh, gKC_of_HB sh g 0 hsh hv (gHB_zero sh g hsh)⟩
  | succ w ih =>
    intro hv
    have hK := (ih (by omega)).2
    have hB := gHB_succ sh g w hsh hv hK
    exact ⟨hB, gKC_of_HB sh g (w + 1) hsh hv hB⟩


#print axioms gK_all


/-! ### 呼び元の側(Lean の側の拡張 段 4): Int の引数を渡して再帰する関数を `bl` で呼ぶ関数 `h : n ? ||g n||`

実 asm の `h` は `stkBuildCode` の形でなく、`enter`・仮引数の写し・上界(`mov x11,#2; ldr x9,[arg]; cmp x9,#0; b.ge; mov x9,#0; add x11,x11,x9`)・
置き場を取る前半(`stkPreL`)・`bl g`・後半(`mov x9,x0; mov x0,x1; mov sp,x29`)・`leave`・`ret`。
`g` の側は段 3 の `gK_all` の `gHB`。`g_call_ok` は `bl` から直に呼ぶ契約、`gPr_of` は置き場の入口の条件(`exPr_of` の兄弟)、
`hCaller_ok` は `h` の全体(閉じた形)。 -/

theorem gEnv_on' (sh g : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (P : Array I3)
    (hF1 : ∀ k z, (fnFrame gPre (gBodyAll sh))[k]? = some z → P[g + k]? = some z) :
    EnvOn (gEnvW sh g) P (g + 1 + gPre.size) (g + 1 + gPre.size + (gBodyAll sh).size) := by
  intro b' hlo hhi
  refine ⟨hF1, fun hP => ?_⟩
  have hsz := gFrame_size sh
  have hps : gPre.size = 3 := by decide
  have hcs := gCall_size sh
  have hbs : (gBodyAll sh).size = (gBase sh).size + (gBodyC sh).size + 5 := by
    simp [gBodyAll, brGuard, Array.size_append]; omega
  have hu := gUniq sh hsh (b' - g) (by rw [hsz]; omega) (by
    intro k hk hjk
    have h1 : (gCall (gT sh))[k]? = some ((gCall (gT sh))[k]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    have h2 : (fnFrame gPre (gBodyAll sh))[b' - g + k]? = some ((fnFrame gPre (gBodyAll sh))[b' - g + k]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    have h3 := hP k _ h1
    have h4 := hF1 (b' - g + k) _ h2
    have h5 : g + (b' - g + k) = b' + k := by omega
    rw [h5, h3] at h4
    rw [h1, h2]
    have := Option.some.inj h4
    rw [this]) (by omega)
  have hb' : b' = g + 25 + (gBase sh).size := by omega
  rw [hb']
  have e1 : gArgs.size = 1 := by decide
  simp only [gT, gOff, e1, hps, Int.ofNat_eq_coe]
  omega

theorem gR_fst (sh : Nat) : ∀ v, (gR sh v).1 = v + 1
  | 0 => by simp [gR, tw, gLit]
  | v + 1 => by
      have := gR_fst sh v
      simp [gR, tw, gItems, gLit, this]

/-- `g` を `bl` から直に呼ぶ契約(`x0` = 実引数、`x8` = 置き場、`x15` = 入る個数) -/
theorem g_call_ok (sh g v : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hv : v + 1 < 2 ^ 62) (hB : gHB sh g v)
    (t : Int) (P : Array I3) (pcb : Nat)
    (hG : ∀ k z, (fnFrame gPre (gBodyAll sh))[k]? = some z → P[g + k]? = some z)
    (hbl : P[pcb]? = some (I3.base (I2.bl t))) (hg : (Int.ofNat pcb + t).toNat = g)
    (x : HSt) (hpc : x.s.pc = pcb) (hr0 : x.s.r 0 = BitVec.ofNat 64 v)
    (hPr : gPr sh v (x.s.r 8).toNat) (hsr : ∀ k v', gSr sh k = some v' → x.hb k = v')
    (hlim : v + 1 ≤ (x.s.r 15).toNat) :
    ∃ z : HSt, Steps3 P x z ∧ z.s.pc = pcb + 1 ∧ (z.s.r 1).toNat = v + 1 ∧ z.s.m = x.s.m ∧
      z.h = x.h ∧ z.sp = x.sp ∧ z.s.stk = x.s.stk := by
  obtain ⟨hE, hG2⟩ := hP_split hG
  obtain ⟨hPre, hG3⟩ := hP_split hG2
  obtain ⟨hBody, hG4⟩ := hP_split hG3
  obtain ⟨x4, hx4⟩ : ∃ v, v = step3 (I3.base (I2.bl t)) x := ⟨_, rfl⟩
  obtain ⟨x5, hx5⟩ : ∃ v, v = step3 (I3.base I2.enter) x4 := ⟨_, rfl⟩
  have p4 : x4.s.pc = g := by rw [← hg]; simp [hx4, step3, step2, hpc]
  have p5 : x5.s.pc = g + 1 := by simp [hx5, step3, step2, p4]
  have g4 : Steps3 P x x4 := by rw [hx4]; exact go1 _ _ hpc hbl
  have g45 : Steps3 P x4 x5 := by rw [hx5]; exact go1 _ _ p4 (at_pc (hE 0 _ (by simp)) (by omega))
  have f4 : x4.s.m = x.s.m ∧ x4.h = x.h ∧ x4.hb = x.hb ∧ x4.sp = x.sp ∧ x4.s.stk = x.s.stk ∧ x4.s.r 8 = x.s.r 8 ∧
      x4.s.r 15 = x.s.r 15 ∧ x4.s.r 0 = x.s.r 0 ∧ x4.s.lr = pcb + 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx4, step3, step2, hpc]
  have f5 : x5.s.m = (fun _ => 0) ∧ x5.h = x.h ∧ x5.hb = x.hb ∧ x5.sp = x.sp ∧ x5.s.stk = (x.s.m, pcb + 1) :: x.s.stk ∧
      x5.s.r 8 = x.s.r 8 ∧ x5.s.r 15 = x.s.r 15 ∧ x5.s.r 0 = x.s.r 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx5, step3, step2, f4]
  obtain ⟨x6, g56, p6, d6, s6, hb6, h6, sp6, k6, good⟩ :=
    preMem1_ok gN gSd gSl (BitVec.ofNat 64 v) (by decide) (by decide) (by decide) (gPr sh v) (gR sh v).1
      (fun x2 => gPr sh v (x2.s.m gSd).toNat ∧ x2.s.m gN = BitVec.ofNat 64 v)
      (fun x2 hP _ hm => ⟨hP, hm⟩) g P (fun k z hk => at_pc (hPre k z hk) (by simp <;> omega)) x5 p5 f5.1
      (by rw [f5.2.2.2.2.2.2.2]; exact hr0)
      (by rw [f5.2.2.2.2.2.1]; exact hPr) (by rw [f5.2.2.2.2.2.2.1, gR_fst]; exact hlim)
  have hsr' : ∀ k v', gSr sh k = some v' → x6.hb k = v' := fun k v' hv' => by rw [hb6, f5.2.2.1]; exact hsr k v' hv'
  have hr' : (gR sh v).1 ≤ (x6.s.m gSl).toNat := by rw [s6, f5.2.2.2.2.2.2.1, gR_fst]; exact hlim
  obtain ⟨y, gy, py, r1, -, -, h7, sp7, k7⟩ := hB P (gEnv_on' sh g hsh P hG)
    (fun k z hk => at_pc (hBody k z hk) (by simp <;> omega)) x6 p6 good hsr' hr' (gR_len sh v)
  obtain ⟨x7, hx7⟩ : ∃ v, v = step3 (I3.base I2.leave) y := ⟨_, rfl⟩
  obtain ⟨x8, hx8⟩ : ∃ v, v = step3 (I3.base I2.ret) x7 := ⟨_, rfl⟩
  have hk7 : y.s.stk = (x.s.m, pcb + 1) :: x.s.stk := by rw [k7, k6, f5.2.2.2.2.1]
  have p7 : x7.s.pc = g + 1 + gPre.size + (gBodyAll sh).size + 1 := by simp [hx7, step3, step2, hk7, py]
  have f7 : x7.s.lr = pcb + 1 ∧ x7.s.m = x.s.m ∧ x7.s.stk = x.s.stk ∧ x7.h = y.h ∧ x7.sp = y.sp ∧
      x7.s.r = y.s.r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx7, step3, step2, hk7]
  have gz : Steps3 P y x8 := by
    have a1 : Steps3 P y x7 := by rw [hx7]; exact go1 _ _ py (at_pc (hG4 0 _ (by simp)) (by simp <;> omega))
    have a2 : Steps3 P x7 x8 := by rw [hx8]; exact go1 _ _ p7 (at_pc (hG4 1 _ (by simp)) (by simp <;> omega))
    exact a1.trans a2
  refine ⟨x8, g4.trans (g45.trans (g56.trans (gy.trans gz))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hx8, step3, step2, f7.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.2, r1, gR_fst]
  · simp [hx8, step3, step2, f7.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.1, h7, h6, f5.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.1, sp7, sp6, f5.2.2.2.1]
  · simp [hx8, step3, step2, f7.2.2.1]


theorem gPr_of (sh : Nat) : ∀ v D, 2 ^ sh ≤ D → D + (v + 2) * (v + 2) * 2 ^ sh < 2 ^ 64 → gPr sh v D
  | 0, D, h1, h2 => by
      simp only [gPr]
      have hw : 0 < 2 ^ sh := Nat.two_pow_pos sh
      refine ⟨fun j _ => id, ?_, ?_, ?_, ?_, ?_⟩
      · intro cl r ob sr h; simp [gLit] at h
      · intro D' _ _; trivial
      · simp [tw, gLit]; omega
      · intro ld s l h
        simp [gLit] at h
        obtain ⟨-, hs, hl⟩ := h
        subst hs; subst hl
        simp [tw, gLit]
        refine ⟨by omega, by omega⟩
      · intro ld c0 c1 en n h; simp [gLit] at h
  | v + 1, D, h1, h2 => by
      simp only [gPr]
      have hw : 0 < 2 ^ sh := Nat.two_pow_pos sh
      have ht : tw (gItems (gT sh) sh (gR sh v).1 (gR sh v).2) = v + 2 := by
        simp [tw, gItems, gLit, gR_fst]
      have hq : (v + 1 + 2) * (v + 1 + 2) = (v + 2) * (v + 2) + (2 * v + 5) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have hm : (v + 1 + 2) * (v + 1 + 2) * 2 ^ sh = (v + 2) * (v + 2) * 2 ^ sh + (2 * v + 5) * 2 ^ sh := by
        rw [hq, Nat.add_mul]
      refine ⟨fun j _ => id, ?_, ?_, ?_, ?_, ?_⟩
      · intro cl r ob sr h k v' hk
        simp [gItems, gLit] at h
        obtain ⟨-, -, -, rfl⟩ := h
        simp [gSr] at hk
        obtain ⟨hk1, -⟩ := hk
        refine ⟨id, fun j _ => by omega⟩
      · intro D' hD1 hD2
        rw [ht] at hD2
        apply gPr_of sh v D' (by omega)
        have : (v + 2) * 2 ^ sh ≤ (2 * v + 5) * 2 ^ sh := Nat.mul_le_mul_right _ (by omega)
        omega
      · rw [ht]
        have : (v + 2 + 1) * 2 ^ sh ≤ (v + 1 + 2) * (v + 1 + 2) * 2 ^ sh :=
          Nat.mul_le_mul_right _ (by
            have := Nat.le_mul_self (v + 1 + 2)
            omega)
        omega
      · intro ld s l h
        simp [gItems, gLit] at h
        obtain ⟨-, hs, hl⟩ := h
        subst hs; subst hl
        rw [ht]
        simp
        refine ⟨by omega, by omega⟩
      · intro ld c0 c1 en n h; simp [gItems, gLit] at h


def hN : Nat := 16
def hA : Nat := 24
def hTail : List I3 := [bb (I.mov 9 0), bb (I.mov 0 1), I3.spMov 29, I3.base I2.leave, I3.base I2.ret]

theorem hPL_split {P : Array I3} {b : Nat} {A B : List I3}
    (h : ∀ k z, (A ++ B)[k]? = some z → P[b + k]? = some z) :
    (∀ k z, A[k]? = some z → P[b + k]? = some z) ∧ (∀ k z, B[k]? = some z → P[b + A.length + k]? = some z) := by
  constructor
  · intro k z hk
    have hlt : k < A.length := by
      obtain ⟨hk', _⟩ := List.getElem?_eq_some_iff.mp hk; exact hk'
    apply h; rw [List.getElem?_append_left hlt]; exact hk
  · intro k z hk
    have := h (A.length + k) z (by rw [List.getElem?_append_right (Nat.le_add_right _ _)]; simpa using hk)
    rw [← Nat.add_assoc] at this; exact this



theorem ofInt2 : (BitVec.ofInt 64 2 : W).toNat = 2 := by decide

def hL1G : List I3 := [I3.base I2.enter, bb (I.str 0 hN), bb (I.ldr 0 hN), bb (I.str 0 hA), bb (I.ldr 0 hA), bb (I.movi 11 2), bb (I.movi 16 0), bb (I.ldr 9 hA)]
def hMidG : List I3 := [bb (I.cmpI 9 0), bb (I.bc Cond.ge 2), bb (I.movi 9 0), bb (I.mov 16 9), I3.addsC 11 11 9, I3.bhs 11, I3.lsrI 9 11 40, I3.cbnzF 9 9]
def hHeadG (sh : Nat) : List I3 := hL1G ++ (hMidG ++ stkPreL sh)

theorem hL1G_lin : ∀ i ∈ hL1G, ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
  intro i hi y
  simp [hL1G] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [bb, step3, step2, step]

theorem hPrefixG_ok (sh : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (v : Nat) (hv : v < 2 ^ 20) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (hHeadG sh)[k]? = some z → P[b + k]? = some z) (hpc : x.s.pc = b) (hr0 : x.s.r 0 = BitVec.ofNat 64 v) :
    ∃ x4 : HSt, Steps3 P x x4 ∧ x4.s.pc = b + 22 ∧ x4.s.r 0 = BitVec.ofNat 64 v ∧ x4.s.r 8 = x.sp - stkBytes sh (BitVec.ofNat 64 (v + 2)) ∧
      x4.s.r 15 = BitVec.ofNat 64 (v + 2) ∧ x4.sp = x.sp - stkBytes sh (BitVec.ofNat 64 (v + 2)) ∧ x4.hb = x.hb ∧ x4.h = x.h ∧
      x4.s.stk = (x.s.m, x.s.lr) :: x.s.stk ∧ x4.s.r 29 = x.s.r 29 := by
  obtain ⟨hP1, hP2⟩ := hPL_split hP
  obtain ⟨hP3, hP4⟩ := hPL_split hP2
  have hl1 : hL1G.length = 8 := by decide
  have hm : hMidG.length = 8 := by decide
  obtain ⟨g1, p1⟩ := seq_ok P hL1G b x hP1 hL1G_lin hpc
  rw [hl1] at p1
  have f1 : (runB hL1G x).s.r 0 = BitVec.ofNat 64 v ∧ (runB hL1G x).s.r 9 = BitVec.ofNat 64 v ∧ (runB hL1G x).s.r 11 = BitVec.ofInt 64 2 ∧
      (runB hL1G x).h = x.h ∧ (runB hL1G x).hb = x.hb ∧ (runB hL1G x).sp = x.sp ∧ (runB hL1G x).s.stk = (x.s.m, x.s.lr) :: x.s.stk ∧
      (runB hL1G x).s.r 8 = x.s.r 8 ∧ (runB hL1G x).s.r 15 = x.s.r 15 ∧ (runB hL1G x).s.r 29 = x.s.r 29 ∧ (runB hL1G x).s.lr = x.s.lr ∧
      (runB hL1G x).c = x.c := by
    simp [runB, hL1G, bb, step3, step2, step, St.set, hr0, hN, hA]
  obtain ⟨hr0', hr9', hr11', hh1, hb1, hs1, hk1, hr8', hr15', hr29', hlr1, hc1⟩ := f1
  obtain ⟨y0, hy0⟩ : ∃ y, y = runB hL1G x := ⟨_, rfl⟩
  rw [← hy0] at g1 p1 hr0' hr9' hr11' hh1 hb1 hs1 hk1 hr8' hr15' hr29' hlr1 hc1
  have at_ : ∀ k (i : I3), hMidG[k]? = some i → P[b + 8 + k]? = some i := fun k i hk => by
    have := hP3 k i hk; rw [hl1] at this; exact this
  have q0 := at_ 0 (bb (I.cmpI 9 0)) (by simp [hMidG])
  have q1 := at_ 1 (bb (I.bc Cond.ge 2)) (by simp [hMidG])
  have q3 := at_ 3 (bb (I.mov 16 9)) (by simp [hMidG])
  have q4 := at_ 4 (I3.addsC 11 11 9) (by simp [hMidG])
  have q5 := at_ 5 (I3.bhs 11) (by simp [hMidG])
  have q6 := at_ 6 (I3.lsrI 9 11 40) (by simp [hMidG])
  have q7 := at_ 7 (I3.cbnzF 9 9) (by simp [hMidG])
  obtain ⟨x5, hx5⟩ : ∃ y, y = step3 (bb (I.cmpI 9 0)) y0 := ⟨_, rfl⟩
  obtain ⟨x6, hx6⟩ : ∃ y, y = step3 (bb (I.bc Cond.ge 2)) x5 := ⟨_, rfl⟩
  obtain ⟨x7, hx7⟩ : ∃ y, y = step3 (bb (I.mov 16 9)) x6 := ⟨_, rfl⟩
  obtain ⟨x8, hx8⟩ : ∃ y, y = step3 (I3.addsC 11 11 9) x7 := ⟨_, rfl⟩
  obtain ⟨x9, hx9⟩ : ∃ y, y = step3 (I3.bhs 11) x8 := ⟨_, rfl⟩
  obtain ⟨x10, hx10⟩ : ∃ y, y = step3 (I3.lsrI 9 11 40) x9 := ⟨_, rfl⟩
  obtain ⟨x11, hx11⟩ : ∃ y, y = step3 (I3.cbnzF 9 9) x10 := ⟨_, rfl⟩
  have e5 : x5.s = ({ y0.s with pc := y0.s.pc + 1 } : St).flagsSub (y0.s.r 9) (immW 0) := by rw [hx5]; rfl
  have hhold : Cond.ge.holds x5.s = true := by
    rw [e5, hold_ge, hr9']
    have h0 : (immW 0).toInt = 0 := by simp [immW]
    have h1 : (BitVec.ofNat 64 v).toInt = (v : Int) := by
      rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega
    rw [h0, h1]; simp
  have p5 : x5.s.pc = b + 9 := by rw [hx5]; simp [bb, step3, step2, step, p1]
  have p6 : x6.s.pc = b + 11 := by
    rw [hx6]; simp only [bb, step3, step2, step, p5]
    have : Cond.ge.holds x5.s = true := hhold
    simp [this]
  have f5 : x5.s.r = y0.s.r ∧ x5.h = y0.h ∧ x5.hb = y0.hb ∧ x5.sp = y0.sp ∧ x5.s.stk = y0.s.stk ∧ x5.s.lr = y0.s.lr ∧ x5.c = y0.c := by
    rw [hx5]; simp [bb, step3, step2, step, St.flagsSub]
  have f6 : x6.s.r = x5.s.r ∧ x6.h = x5.h ∧ x6.hb = x5.hb ∧ x6.sp = x5.sp ∧ x6.s.stk = x5.s.stk ∧ x6.s.lr = x5.s.lr ∧ x6.c = x5.c := by
    rw [hx6]; simp only [bb, step3, step2, step, hhold]; simp
  have g5 : Steps3 P y0 x5 := by rw [hx5]; exact go1 _ _ (by omega) (by simpa using q0)
  have g6 : Steps3 P x5 x6 := by rw [hx6]; exact go1 _ _ p5 (by simpa [Nat.add_assoc] using q1)
  have r9' : x6.s.r 9 = BitVec.ofNat 64 v := by rw [f6.1, f5.1, hr9']
  have r11' : x6.s.r 11 = BitVec.ofInt 64 2 := by rw [f6.1, f5.1, hr11']
  have p7 : x7.s.pc = b + 12 := by rw [hx7]; simp [bb, step3, step2, step, p6]
  have g7 : Steps3 P x6 x7 := by rw [hx7]; exact go1 _ _ p6 (by simpa [Nat.add_assoc] using q3)
  have f7 : x7.s.r 9 = x6.s.r 9 ∧ x7.s.r 11 = x6.s.r 11 ∧ x7.h = x6.h ∧ x7.hb = x6.hb ∧ x7.sp = x6.sp ∧ x7.s.stk = x6.s.stk ∧ x7.s.lr = x6.s.lr ∧ x7.c = x6.c ∧
      (∀ j, j ≠ 16 → x7.s.r j = x6.s.r j) := by
    rw [hx7]; simp [bb, step3, step2, step, St.set]; intro j hj; simp [hj]
  have hvv : v + 2 < 2 ^ 64 := by omega
  have hsum : (BitVec.ofNat 64 v + BitVec.ofInt 64 2 : W) = BitVec.ofNat 64 (v + 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ofInt2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
  have hsum2 : (2#64 + BitVec.ofNat 64 v : W) = BitVec.ofNat 64 (v + 2) := by
    apply BitVec.eq_of_toNat_eq
    have h2 : (2#64 : W).toNat = 2 := by decide
    rw [BitVec.toNat_add, h2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
    omega
  have hnc : ¬ (2 ^ 64 ≤ (BitVec.ofNat 64 v : W).toNat + (BitVec.ofInt 64 2 : W).toNat) := by
    rw [ofInt2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]; omega
  have p8 : x8.s.pc = b + 13 := by rw [hx8]; simp [step3, p7]
  have g8 : Steps3 P x7 x8 := by rw [hx8]; exact go1 _ _ p7 (by simpa [Nat.add_assoc] using q4)
  have c8 : x8.c = false := by
    rw [hx8]; simp only [step3]
    rw [f7.2.1, r11', f7.1, r9']
    have hm : v % 2 ^ 64 = v := Nat.mod_eq_of_lt (by omega)
    simp [hm]; omega
  have r8_11 : x8.s.r 11 = BitVec.ofNat 64 (v + 2) := by
    rw [hx8]; simp [step3, St.set, f7.2.1, r11', f7.1, r9', hsum, hsum2]
  have f8 : x8.s.r 9 = BitVec.ofNat 64 v ∧ x8.h = x7.h ∧ x8.hb = x7.hb ∧ x8.sp = x7.sp ∧ x8.s.stk = x7.s.stk ∧ x8.s.lr = x7.s.lr ∧
      (∀ j, j ≠ 11 → x8.s.r j = x7.s.r j) := by
    rw [hx8]; simp [step3, St.set, f7.1, r9']; intro j hj; simp [hj]
  have p9 : x9.s.pc = b + 14 := by rw [hx9]; simp [step3, c8, p8]
  have g9 : Steps3 P x8 x9 := by rw [hx9]; exact go1 _ _ p8 (by simpa [Nat.add_assoc] using q5)
  have f9 : x9.s = { x8.s with pc := x8.s.pc + 1 } ∧ x9.h = x8.h ∧ x9.hb = x8.hb ∧ x9.sp = x8.sp ∧ x9.c = x8.c := by
    rw [hx9]; simp [step3, c8]
  have sh40 : (BitVec.ofNat 64 (v + 2) >>> 40 : W) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hvv]; omega
  have p10 : x10.s.pc = b + 15 := by rw [hx10]; simp [step3, f9.1, p8]
  have g10 : Steps3 P x9 x10 := by rw [hx10]; exact go1 _ _ p9 (by simpa [Nat.add_assoc] using q6)
  have r10_9 : x10.s.r 9 = 0 := by
    rw [hx10]; simp [step3, St.set, f9.1, r8_11, sh40]
  have p11 : x11.s.pc = b + 16 := by rw [hx11]; simp [step3, r10_9, p10]
  have g11 : Steps3 P x10 x11 := by rw [hx11]; exact go1 _ _ p10 (by simpa [Nat.add_assoc] using q7)
  have f10 : x10.s.r 11 = x9.s.r 11 ∧ (∀ j, j ≠ 9 → x10.s.r j = x9.s.r j) ∧ x10.h = x9.h ∧ x10.hb = x9.hb ∧ x10.sp = x9.sp ∧ x10.s.stk = x9.s.stk := by
    rw [hx10]; simp [step3, St.set]; intro j hj; simp [hj]
  have f11 : x11.s.r = x10.s.r ∧ x11.h = x10.h ∧ x11.hb = x10.hb ∧ x11.sp = x10.sp ∧ x11.s.stk = x10.s.stk := by
    rw [hx11]; simp [step3, r10_9]
  have r11fin : x11.s.r 11 = BitVec.ofNat 64 (v + 2) := by rw [f11.1, f10.1, f9.1]; simpa using r8_11
  have rj : ∀ j, j ≠ 9 → j ≠ 11 → j ≠ 16 → x11.s.r j = y0.s.r j := fun j h9 h11 h16 => by
    rw [f11.1, f10.2.1 j h9, f9.1]; simp only []
    rw [f8.2.2.2.2.2.2 j h11, f7.2.2.2.2.2.2.2.2 j h16, f6.1, f5.1]
  have e11 : x11.sp = x.sp ∧ x11.h = x.h ∧ x11.hb = x.hb ∧ x11.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [f11.2.2.2.1, f10.2.2.2.2.1, f9.2.2.2.1, f8.2.2.2.1, f7.2.2.2.2.1, f6.2.2.2.1, f5.2.2.2.1, hs1]
    · rw [f11.2.1, f10.2.2.1, f9.2.1, f8.2.1, f7.2.2.1, f6.2.1, f5.2.1, hh1]
    · rw [f11.2.2.1, f10.2.2.2.1, f9.2.2.1, f8.2.2.1, f7.2.2.2.1, f6.2.2.1, f5.2.2.1, hb1]
    · rw [f11.2.2.2.2, f10.2.2.2.2.2, f9.1, f8.2.2.2.2.1, f7.2.2.2.2.2.1, f6.2.2.2.2.1, f5.2.2.2.2.1, hk1]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := stkPre_ok sh hsh P (b + 16) x11 (fun k z hk => by
    have := hP4 k z hk; rw [hl1, hm] at this; simpa [Nat.add_assoc] using this) p11
  refine ⟨runB (stkPreL sh) x11, g1.trans (g5.trans (g6.trans (g7.trans (g8.trans (g9.trans (g10.trans (g11.trans a1))))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a2]
  · rw [a7 0 (by decide) (by decide) (by decide), rj 0 (by decide) (by decide) (by decide), hr0']
  · rw [a4, r11fin, e11.1]
  · rw [a5, r11fin]
  · rw [a3, r11fin, e11.1]
  · rw [a10, e11.2.2.1]
  · rw [a9, e11.2.1]
  · rw [a11, e11.2.2.2]
  · rw [a7 29 (by decide) (by decide) (by decide), rj 29 (by decide) (by decide) (by decide), hr29']




def hCodeG (sh : Nat) (t : Int) : Array I3 := (hHeadG sh).toArray ++ (#[I3.base (I2.bl t)] ++ (stkSkipL.toArray ++ hTail.toArray))

theorem hHeadG_len (sh : Nat) : (hHeadG sh).length = 22 := by simp [hHeadG, hL1G, hMidG, stkPreL]

theorem hCallerG_ok (sh g v : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hv : v < 2 ^ 20) (t : Int) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (hCodeG sh t)[k]? = some z → P[b + k]? = some z)
    (ht : (Int.ofNat (b + 22) + t).toNat = g)
    (hG : ∀ k z, (fnFrame gPre (gBodyAll sh))[k]? = some z → P[g + k]? = some z)
    (hpc : x.s.pc = b) (hr0 : x.s.r 0 = BitVec.ofNat 64 v)
    (hroom : (stkBytes sh (BitVec.ofNat 64 (v + 2))).toNat + 2 ^ sh ≤ x.sp.toNat) (hsp : x.sp.toNat ≤ 2 ^ 60)
    (hsr : ∀ k v', gSr sh k = some v' → x.hb k = v') :
    ∃ z : HSt, Steps3 P x z ∧ z.s.pc = x.s.lr ∧ z.s.r 0 = BitVec.ofNat 64 (v + 1) ∧ z.sp = z.s.r 29 ∧
      z.s.stk = x.s.stk ∧ z.s.m = x.s.m := by
  obtain ⟨hPh, hPr⟩ := hP_split hP
  obtain ⟨hPb, hPst⟩ := hP_split hPr
  obtain ⟨hPs, hPt⟩ := hP_split hPst
  have hhs : (hHeadG sh).toArray.size = 22 := by simp [hHeadG_len]
  have hPh' : ∀ k z, (hHeadG sh)[k]? = some z → P[b + k]? = some z := fun k z hk => hPh k z (by simpa using hk)
  have hbl : P[b + 22]? = some (I3.base (I2.bl t)) := by
    have := hPb 0 (I3.base (I2.bl t)) (by simp); rw [hhs] at this; simpa using this
  obtain ⟨x4, g4, p4, r04, r84, r154, sp4, hb4, h4, k4, r294⟩ := hPrefixG_ok sh hsh v hv P b x hPh' hpc hr0
  have hB := (gK_all sh g hsh v (by omega)).1
  have hbyt : (stkBytes sh (BitVec.ofNat 64 (v + 2))).toNat < 2 ^ 64 := (stkBytes sh (BitVec.ofNat 64 (v + 2))).isLt
  have hd : (x.sp - stkBytes sh (BitVec.ofNat 64 (v + 2))).toNat = x.sp.toNat - (stkBytes sh (BitVec.ofNat 64 (v + 2))).toNat := by
    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (Nat.le_add_right _ _) hroom))
  have h60 : (2:Nat) ^ 60 + 2 ^ 44 < 2 ^ 64 := by decide
  have hq : (v + 2) * (v + 2) ≤ 2 ^ 42 := by
    have h1 : v + 2 ≤ 2 ^ 21 := by have : (2:Nat) ^ 20 < 2 ^ 21 := by decide
                                   omega
    calc (v + 2) * (v + 2) ≤ 2 ^ 21 * 2 ^ 21 := Nat.mul_le_mul h1 h1
      _ = 2 ^ 42 := by decide
  have hq2 : (v + 2) * (v + 2) * 2 ^ sh ≤ 2 ^ 42 * 8 := Nat.mul_le_mul hq (by rcases hsh with rfl | rfl | rfl <;> decide)
  have hlt42 : (2:Nat) ^ 42 * 8 = 2 ^ 45 := by decide
  have hPr4 : gPr sh v (x4.s.r 8).toNat := by
    rw [r84, hd]
    apply gPr_of sh v _ (by omega)
    omega
  obtain ⟨zc, gzc, pzc, r1z0, mzc, hzc, spzc, kzc⟩ := g_call_ok sh g v hsh (by omega) hB t P (b + 22) hG hbl ht x4 p4 r04 hPr4
    (by rw [hb4]; exact hsr) (by rw [r154]; simp [BitVec.toNat_ofNat]; omega)
  have sk_at : P[b + 23]? = some (bb (I.b 3)) := by
    have := hPs 0 (bb (I.b 3)) (by simp [stkSkipL]); rw [hhs] at this; simpa using this
  obtain ⟨z, hzd⟩ : ∃ z, z = step3 (bb (I.b 3)) zc := ⟨_, rfl⟩
  have gz : Steps3 P x4 z := gzc.trans (by rw [hzd]; exact go1 _ _ pzc sk_at)
  have pz : z.s.pc = b + 26 := by simp [hzd, bb, step3, step2, step, pzc]
  have zs : z.s = { zc.s with pc := zc.s.pc + 3 } := by rw [hzd]; simp [bb, step3, step2, step]
  have r1z : (z.s.r 1).toNat = v + 1 := by rw [zs]; exact r1z0
  have mz : z.s.m = x4.s.m := by rw [zs]; exact mzc
  have hz : z.h = x4.h := by rw [hzd]; simp [bb, step3, step2, step, hzc]
  have spz : z.sp = x4.sp := by rw [hzd]; simp [bb, step3, step2, step, spzc]
  have kz : z.s.stk = x4.s.stk := by rw [zs]; exact kzc
  have hTl : ∀ k z', hTail[k]? = some z' → P[b + 22 + 1 + 3 + k]? = some z' := fun k z' hk => by
    have := hPt k z' (by simpa using hk); rw [hhs] at this
    simpa [Nat.add_assoc, stkSkipL] using this
  have t0 : P[b + 26]? = some (bb (I.mov 9 0)) := by simpa using hTl 0 _ (by simp [hTail])
  have t1 : P[b + 27]? = some (bb (I.mov 0 1)) := by simpa using hTl 1 _ (by simp [hTail])
  have t2 : P[b + 28]? = some (I3.spMov 29) := by simpa using hTl 2 _ (by simp [hTail])
  have t3 : P[b + 29]? = some (I3.base I2.leave) := by simpa using hTl 3 _ (by simp [hTail])
  have t4 : P[b + 30]? = some (I3.base I2.ret) := by simpa using hTl 4 _ (by simp [hTail])
  obtain ⟨z1, hz1⟩ : ∃ y, y = step3 (bb (I.mov 9 0)) z := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ y, y = step3 (bb (I.mov 0 1)) z1 := ⟨_, rfl⟩
  obtain ⟨z3, hz3⟩ : ∃ y, y = step3 (I3.spMov 29) z2 := ⟨_, rfl⟩
  obtain ⟨z4, hz4⟩ : ∃ y, y = step3 (I3.base I2.leave) z3 := ⟨_, rfl⟩
  obtain ⟨z5, hz5⟩ : ∃ y, y = step3 (I3.base I2.ret) z4 := ⟨_, rfl⟩
  have pz1 : z1.s.pc = b + 27 := by simp [hz1, bb, step3, step2, step, pz]
  have pz2 : z2.s.pc = b + 28 := by simp [hz2, bb, step3, step2, step, pz1]
  have pz3 : z3.s.pc = b + 29 := by simp [hz3, step3, pz2]
  have kz' : z.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by rw [kz, k4]
  have kz2 : z2.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by simp [hz2, hz1, bb, step3, step2, step, kz']
  have kz3 : z3.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by simp [hz3, hz2, hz1, bb, step3, step2, step, kz']
  have pz4 : z4.s.pc = b + 30 := by simp [hz4, step3, step2, kz3, pz3]
  have lz4 : z4.s.lr = x.s.lr := by simp [hz4, step3, step2, kz3]
  have s0 : Steps3 P z z1 := by rw [hz1]; exact go1 _ _ pz t0
  have s1 : Steps3 P z1 z2 := by rw [hz2]; exact go1 _ _ pz1 t1
  have s2 : Steps3 P z2 z3 := by rw [hz3]; exact go1 _ _ pz2 t2
  have s3 : Steps3 P z3 z4 := by rw [hz4]; exact go1 _ _ pz3 t3
  have s4 : Steps3 P z4 z5 := by rw [hz5]; exact go1 _ _ pz4 t4
  have r1' : z2.s.r 0 = z.s.r 1 := by simp [hz2, hz1, bb, step3, step2, step, St.set]
  have m4 : z4.s.m = x.s.m := by simp [hz4, step3, step2, kz3]
  refine ⟨z5, g4.trans (gz.trans (s0.trans (s1.trans (s2.trans (s3.trans s4))))), ?_, ?_, ?_, ?_, ?_⟩
  · simp [hz5, step3, step2, lz4]
  · have : z4.s.r 0 = z.s.r 1 := by
      have e3 : z3.s.r 0 = z.s.r 1 := by simp [hz3, step3, r1']
      simp [hz4, step3, step2, kz3, e3]
    simp only [hz5, step3, step2, this]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, r1z]
    omega
  · simp [hz5, step3, step2, hz4, hz3, kz2]
  · simp [hz5, step3, step2, hz4, kz3]
  · simp [hz5, step3, step2, m4]




#print axioms hCallerG_ok


/-! ### プログラム全体の合流(`h` を呼ぶ関数から `g` まで、前提なし)

`hCaller_ok` の前提を、具体の配置 `hP0`(`h` の枠 + `g` の枠、`bl g` の距離 9)と初期状態 `hx0`(`x0 = n`・`sp = 2^40`・0 番地にリテラル)から全部出す(`exCaller_finalN` の兄弟)。 -/

/-- `h` を呼ぶプログラム全体の命令列(`h` の枠 + `g` の枠。`bl g` の距離は 31 - 22 = 9) -/
def hP0 (sh : Nat) : Array I3 := hCodeG sh 9 ++ fnFrame gPre (gBodyAll sh)

/-- 初期状態: `x0 = n`・スタックポインタ `2^40`・ヒープの 0 番地にリテラルのバイト -/
def hx0 (n : Nat) : HSt :=
  { s := { r := fun j => if j = 0 then BitVec.ofNat 64 n else 0, m := fun _ => 0, z := false, n := false, v := false, pc := 0, lr := 0, stk := [] },
    h := fun _ => 0, sp := BitVec.ofNat 64 (2 ^ 40), c := false, hb := gLitHb }

theorem hCode_size (sh : Nat) (t : Int) : (hCodeG sh t).size = 31 := by
  simp [hCodeG, hHeadG, hL1G, hMidG, stkPreL, stkSkipL, hTail]

theorem hFinal (sh n : Nat) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hn : n < 2 ^ 20) :
    ∃ z : HSt, Steps3 (hP0 sh) (hx0 n) z ∧ z.s.pc = 0 ∧ z.s.r 0 = BitVec.ofNat 64 (n + 1) ∧ z.sp = z.s.r 29 := by
  have hs : (hCodeG sh 9).size = 31 := hCode_size sh 9
  have hsp : (hx0 n).sp.toNat = 2 ^ 40 := by
    simp [hx0, BitVec.toNat_ofNat]
  have hw : (2:Nat) ^ sh ≤ 8 := by rcases hsh with rfl | rfl | rfl <;> decide
  have hb := stkBytes_le (BitVec.ofNat 64 (n + 2)) sh (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have : (n + 2) * 2 ^ sh ≤ (2 ^ 20 + 2) * 8 := Nat.mul_le_mul (by omega) hw
    have : (2:Nat) ^ 20 * 8 + 16 + 15 < 2 ^ 64 := by decide
    omega)
  obtain ⟨z, g, p, r, s, -⟩ := hCallerG_ok sh 31 n hsh hn 9 (hP0 sh) 0 (hx0 n)
    (fun k z hk => by
      have hl : k < 31 := by obtain ⟨h, _⟩ := Array.getElem?_eq_some_iff.mp hk; omega
      simp only [hP0, Nat.zero_add]; rw [Array.getElem?_append_left (by omega)]; exact hk)
    (by simp)
    (fun k z hk => by
      simp only [hP0]; rw [Array.getElem?_append_right (by omega), hs]; simpa using hk)
    rfl (by simp [hx0])
    (by
      rw [hsp]
      have : (n + 2) * 2 ^ sh ≤ (2 ^ 20 + 2) * 8 := Nat.mul_le_mul (by omega) hw
      have : (2:Nat) ^ 20 * 8 + 16 + 15 + 4 < 2 ^ 40 := by decide
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
      omega)
    (by rw [hsp]; decide)
    (fun k v' hk => by
      simp [gSr] at hk; simp [hx0, hk.2])
  exact ⟨z, g, by simpa [hx0] using p, r, s⟩

#print axioms hFinal

end SirZH
