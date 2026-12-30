import SirZT
import Std.Tactic.BVDecide
/-!
# 既定の形(2026-12-29 から): Int の最小値を値の語と印の対で運ぶ命令列

alpha1 V5 では、Int の最小値 -2^63 は値である【仕様】。今の処理系の既定は、最小値を値の語(`NICHE` と同じビット列)と
印 x17(0 でなければ値)の対で運ぶ【実装】。`SirZT` の模型は前の既定(`--no-intmin`)の形で、値域を `[-M, M]` とし、
`NICHE` を必ず `!_` と読む。ここでは既定の形の命令列を、値域 `[-2^63, M]` の仕様に照らす。

項の種類(処理系の `imay`・`w1`・`uflag` の見分け):
  * `may`: 1 語で、`NICHE` は `!_`(前からの形)。
  * `w1`: 1 語で `!_` にならない。`NICHE` は最小値(値)。
  * `pair`: 値の語と印の対。値の語が `NICHE` の時だけ印を見る(0 なら `!_`、それ以外なら最小値)。

模型の機械は `SirZT.St` をそのまま使う。命令は `SirZT.I` に、既定の形だけが使う命令を足した `J`。
終わり(`ret` の前の合流点)と、最小値をまだ運べない所の罠 7 は、`pc` を決まった番地に置いて止まる。
-/

namespace SirZP
open SirZT

/-! ## 仕様: 値域 `[-2^63, M]` -/

def MINI : Int := -(2 ^ 63)
def clampD (z : Int) : Option Int := if MINI ≤ z ∧ z ≤ M then some z else none

/-- 対の読み: 値の語が `NICHE` なら、印が 0 で `!_`、0 でなければ最小値 -/
def decodeP (x f : W) : Option Int := if x = NICHE then (if f = 0 then none else some MINI) else some x.toInt

/-- 1 語の `!_` にならない値(`w1`): どのビット列も値 -/
def decodeW (x : W) : Option Int := some x.toInt

/-! ## 命令 -/

inductive J
  | i (x : I)                          -- SirZT の命令
  | tbnz (a t : Nat)                   -- tbnz xa, #63, 先(t 先)
  | tbz (a t : Nat)                    -- tbz xa, #63, 先
  | cbz (a t : Nat)
  | cbnz (a t : Nat)
  | subR (d a b : Nat)                 -- sub xd, xa, xb(旗は変えない)
  | addR (d a b : Nat)                 -- add xd, xa, xb(旗は変えない)
  | back (t : Nat)                     -- b(t 前へ。冷たい道から合流点へ戻る)
  | done                               -- 合流点(この後は `ldp; ret`)
  | cbzT (a : Nat)                     -- cbz xa, .Ltrap_intmin(罠 7: 最小値をまだ運べない所)
  | mov0 (d : Nat)                     -- mov xd, #0(印 0 など。`I.movi` は `BitVec.ofInt` で、simp が計算で開くと重いので分ける)
  | mov1 (d : Nat)                     -- mov xd, #1

def DONE : Nat := 100000
def TRAP : Nat := 100001

def stepJ (j : J) (s : St) : St :=
  let s' := { s with pc := s.pc + 1 }
  match j with
  | .i x => step x s
  | .tbnz a t => if (s.r a).msb then { s with pc := s.pc + t } else s'
  | .tbz a t => if (s.r a).msb then s' else { s with pc := s.pc + t }
  | .cbz a t => if s.r a = 0 then { s with pc := s.pc + t } else s'
  | .cbnz a t => if s.r a = 0 then s' else { s with pc := s.pc + t }
  | .subR d a b => s'.set d (s.r a - s.r b)
  | .addR d a b => s'.set d (s.r a + s.r b)
  | .back t => { s with pc := s.pc - t }
  | .done => { s with pc := DONE }
  | .cbzT a => if s.r a = 0 then { s with pc := TRAP } else s'
  | .mov0 d => s'.set d 0
  | .mov1 d => s'.set d 1

def runJ (p : Array J) : Nat → St → St
  | 0, s => s
  | n + 1, s => if h : s.pc < p.size then runJ p n (stepJ p[s.pc] s) else s

/-! ## 小さな字面(`simp` が `BitVec.ofInt` を計算で開かないように、先に決めておく) -/

theorem ofInt0 : BitVec.ofInt 64 0 = (0 : W) := by decide
theorem ofInt1 : BitVec.ofInt 64 1 = (1 : W) := by decide
theorem one_ne : ((1 : W) != 0) = true := by decide
theorem one_ne' : ((1 : W) = 0) = False := by simp

/-! ## 和: 両方の項が `w1`(1 語の値)

処理系の出力(`f : x y ? (m x) + (m y)`、`m` は最小値を 1 語で返す関数。`adds` から後):
```
adds x9, x9, x10 ; ccmp xzr, x9, #1, vc ; b.vs .L11 ; mov x0, x9
.L12: (合流点)
.L11: tbnz x10, #63, .L15 ; cbnz x10, .L14 ; b .L16
.L15: .L16: movz x13, #0x8000, lsl #48 ; sub x12, x9, x13 ; cbz x12, .L13
.L14: adrp x12, _sign_iovf ; mov x13, #1 ; str x13, [x12, :lo12:_sign_iovf] ; mov x17, #0 ; movz x0, #0x8000, lsl #48 ; b .L12
.L13: mov x17, #1 ; movz x0, #0x8000, lsl #48 ; b .L12
```
-/

-- BEGIN GENERATED
def tplWW_add : Array J := #[
  J.i (I.adds 9 9 10),
  J.i (I.ccmpVc 9),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 9),
  J.done,
  J.tbnz 10 3,
  J.cbnz 10 5,
  J.i (I.b 1),
  J.i (I.movz 13),
  J.subR 12 9 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 12,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 15]

def tplWW_sub : Array J := #[
  J.i (I.subs 9 9 10),
  J.i (I.ccmpVc 9),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 9),
  J.done,
  J.tbnz 10 3,
  J.addR 12 9 9,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 9,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 12]
-- END GENERATED


/-- 和の仕様をビット列で: 溢れなければ答えの語は `x + y` で、それが `NICHE` なら印は 0 でない。溢れれば `NICHE` と印 0 -/
def AddOk (x y r f : W) : Prop :=
  (x.saddOverflow y = false → r = x + y ∧ (x + y = NICHE → f ≠ 0)) ∧
  (x.saddOverflow y = true → r = NICHE ∧ f = 0)

theorem decodeP_of_addOk (x y r f : W) (h : AddOk x y r f) :
    decodeP r f = clampD (x.toInt + y.toInt) := by
  have hx := toInt_bounds x
  have hy := toInt_bounds y
  by_cases ho : x.saddOverflow y = true
  · obtain ⟨hr, hf⟩ := h.2 ho
    have : x.toInt + y.toInt ≥ 2 ^ 63 ∨ x.toInt + y.toInt < -(2 ^ 63) := by
      simp [BitVec.saddOverflow] at ho; omega
    simp only [decodeP, hr, hf, ite_true]
    unfold clampD; rw [if_neg]; intro hc; unfold MINI M at hc; omega
  · have ho' : x.saddOverflow y = false := by simpa using ho
    obtain ⟨hr, hf⟩ := h.1 ho'
    have h2 := BitVec.toInt_add_of_not_saddOverflow ho
    subst hr
    have hb : -(2 ^ 63 : Int) ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt < 2 ^ 63 := by
      simp [BitVec.saddOverflow] at ho; omega
    by_cases hn : x + y = NICHE
    · have hf' := hf hn
      have : x.toInt + y.toInt = -(2 ^ 63) := by rw [← h2, hn, toInt_niche]
      simp only [decodeP, hn, ite_true, hf', ite_false]
      unfold clampD; rw [if_pos (by unfold MINI M; omega), this]; rfl
    · have : (x + y).toInt ≠ -(2 ^ 63) := (ne_niche_iff _).1 hn
      simp only [decodeP, hn, ite_false]
      unfold clampD; rw [if_pos (by unfold MINI M; omega), h2]

set_option maxHeartbeats 1000000 in
/-- 実行の道ごとの終わりの状態(和、両方 w1)。道の条件を `simp` の正規形(`0#64` など)で渡して、命令を 1 つずつ進める -/
theorem tplWW_add_run (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    (runJ tplWW_add 40 s).pc = DONE ∧ AddOk x y ((runJ tplWW_add 40 s).r 0) ((runJ tplWW_add 40 s).r 17) := by
  by_cases ho : x.saddOverflow y = true
  · -- 溢れた: 冷たい道で見分けて、溢れの `!_`
    by_cases hm : y.msb = true
    · have hz2 : (x + y = NICHE) = False := eq_false (by unfold NICHE; bv_decide)
      have hz : (x + y - NICHE = 0#64) = False := eq_false (by unfold NICHE; bv_decide)
      simp [runJ, tplWW_add, stepJ, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, DONE, AddOk, cmpV_zero, ho, hm, hz, hz2]
    · have hm' : y.msb = false := by simpa using hm
      have hy0 : (y = 0#64) = False := eq_false (by intro e; subst e; revert ho; bv_decide)
      simp [runJ, tplWW_add, stepJ, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, DONE, AddOk, cmpV_zero, ho, hm', hy0]
  · have ho' : x.saddOverflow y = false := by simpa using ho
    by_cases hc : x + y = NICHE
    · -- 溢れずに最小値に着いた: 冷たい道で見分けて、印 1 の最小値
      by_cases hm : y.msb = true
      · have hc' : (x + y = NICHE) = True := eq_true hc
        have hc3 : (NICHE = x + y) = True := eq_true hc.symm
        have hc2 : (x + y - NICHE = 0#64) = True := eq_true (by rw [hc]; simp)
        simp [runJ, tplWW_add, stepJ, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, DONE, AddOk, cmpV_zero, ho', hm, hc', hc2, hc3]
      · have hm' : y.msb = false := by simpa using hm
        have hy0 : y = 0#64 := by unfold NICHE at hc; bv_decide
        subst hy0
        have hx : x = NICHE := by simpa using hc
        have hc' : (x = NICHE) = True := eq_true hx
        have hc3 : (NICHE = x) = True := eq_true hx.symm
        have hc2 : (x - NICHE = 0#64) = True := eq_true (by rw [hx]; simp)
        simp [runJ, tplWW_add, stepJ, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, DONE, AddOk, cmpV_zero, ho', hm', hc', hc2, hc3]
    · have hc' : (x + y = NICHE) = False := eq_false hc
      simp [runJ, tplWW_add, stepJ, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, DONE, AddOk, cmpV_zero, ho', hc']

theorem tplWW_add_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    let t := runJ tplWW_add 40 s
    t.pc = DONE ∧ decodeP (t.r 0) (t.r 17) = clampD (x.toInt + y.toInt) := by
  have k := tplWW_add_run s hs x y h9 h10
  exact ⟨k.1, decodeP_of_addOk x y _ _ k.2⟩

/-! ## 差: 両方の項が `w1`

冷たい道の見張り: 右が負なら溢れ(`tbnz x10, #63`)。そうでなければ答えの 2 倍が 0 か(`add x12, x9, x9; cbz`)で、
溢れずに最小値に着いたかを見る(右が 0 以上で溢れた答えは 1 以上 2^63 未満なので、2 倍は 0 にならない)。 -/

def SubOk (x y r f : W) : Prop :=
  (x.ssubOverflow y = false → r = x - y ∧ (x - y = NICHE → f ≠ 0)) ∧
  (x.ssubOverflow y = true → r = NICHE ∧ f = 0)

theorem decodeP_of_subOk (x y r f : W) (h : SubOk x y r f) :
    decodeP r f = clampD (x.toInt - y.toInt) := by
  have hx := toInt_bounds x
  have hy := toInt_bounds y
  by_cases ho : x.ssubOverflow y = true
  · obtain ⟨hr, hf⟩ := h.2 ho
    have : x.toInt - y.toInt ≥ 2 ^ 63 ∨ x.toInt - y.toInt < -(2 ^ 63) := by
      simp [BitVec.ssubOverflow] at ho; omega
    simp only [decodeP, hr, hf, ite_true]
    unfold clampD; rw [if_neg]; intro hc; unfold MINI M at hc; omega
  · have ho' : x.ssubOverflow y = false := by simpa using ho
    obtain ⟨hr, hf⟩ := h.1 ho'
    have h2 := BitVec.toInt_sub_of_not_ssubOverflow ho
    subst hr
    have hb : -(2 ^ 63 : Int) ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt < 2 ^ 63 := by
      simp [BitVec.ssubOverflow] at ho; omega
    by_cases hn : x - y = NICHE
    · have hf' := hf hn
      have : x.toInt - y.toInt = -(2 ^ 63) := by rw [← h2, hn, toInt_niche]
      simp only [decodeP, hn, ite_true, hf', ite_false]
      unfold clampD; rw [if_pos (by unfold MINI M; omega), this]; rfl
    · have : (x - y).toInt ≠ -(2 ^ 63) := (ne_niche_iff _).1 hn
      simp only [decodeP, hn, ite_false]
      unfold clampD; rw [if_pos (by unfold MINI M; omega), h2]

set_option maxHeartbeats 1000000 in
theorem tplWW_sub_run (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    (runJ tplWW_sub 40 s).pc = DONE ∧ SubOk x y ((runJ tplWW_sub 40 s).r 0) ((runJ tplWW_sub 40 s).r 17) := by
  by_cases ho : x.ssubOverflow y = true
  · by_cases hm : y.msb = true
    · simp [runJ, tplWW_sub, stepJ, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, DONE, SubOk, cmpV_zero, ho, hm]
    · have hm' : y.msb = false := by simpa using hm
      have hz : (x - y + (x - y) = 0#64) = False := eq_false (by bv_decide)
      simp [runJ, tplWW_sub, stepJ, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, DONE, SubOk, cmpV_zero, ho, hm', hz]
  · have ho' : x.ssubOverflow y = false := by simpa using ho
    by_cases hc : x - y = NICHE
    · have hm' : y.msb = false := by unfold NICHE at hc; bv_decide
      have hc' : (x - y = NICHE) = True := eq_true hc
      have hc3 : (NICHE = x - y) = True := eq_true hc.symm
      have hz : (x - y + (x - y) = 0#64) = True := eq_true (by rw [hc]; unfold NICHE; decide)
      simp [runJ, tplWW_sub, stepJ, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, DONE, SubOk, cmpV_zero, ho', hm', hc', hc3, hz]
    · have hc' : (x - y = NICHE) = False := eq_false hc
      simp [runJ, tplWW_sub, stepJ, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, DONE, SubOk, cmpV_zero, ho', hc']

theorem tplWW_sub_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    let t := runJ tplWW_sub 40 s
    t.pc = DONE ∧ decodeP (t.r 0) (t.r 17) = clampD (x.toInt - y.toInt) := by
  have k := tplWW_sub_run s hs x y h9 h10
  exact ⟨k.1, decodeP_of_subOk x y _ _ k.2⟩

end SirZP
