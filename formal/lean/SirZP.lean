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
  | cmn1 (a : Nat)                     -- cmn xa, #1(xa + 1 の旗。商・余りで割る数が -1 かを見る)
  | csetEq (d : Nat)                   -- cset xd, eq
  | subI1 (d a : Nat)                  -- sub xd, xa, #1(旗は変えない。積の冷たい道で、項が 1 かを見る)
  | addI1 (d a : Nat)                  -- add xd, xa, #1(旗は変えない。積の冷たい道で、上の 64 ビットが -1 かを見る)
  | strF14                             -- str x14, [x12, :lo12:_sign_iovf](溢れた印。商の溢れの道は x14 を使う)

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
  | .cmn1 a => { s' with z := decide (s.r a + 1 = 0), n := (s.r a + 1).msb, v := (s.r a).saddOverflow 1 }
  | .csetEq d => s'.set d (if s.z then 1 else 0)
  | .strF14 => { s' with iovf := s.r 14 != 0 }
  | .addI1 d a => s'.set d (s.r a + 1)
  | .subI1 d a => s'.set d (s.r a - 1)

def runJ (p : Array J) : Nat → St → St
  | 0, s => s
  | n + 1, s => if h : s.pc < p.size then runJ p n (stepJ p[s.pc] s) else s

/-! ## 小さな字面(`simp` が `BitVec.ofInt` を計算で開かないように、先に決めておく) -/

theorem ofInt0 : BitVec.ofInt 64 0 = (0 : W) := by decide
theorem ofInt1 : BitVec.ofInt 64 1 = (1 : W) := by decide
theorem one_ne : ((1 : W) != 0) = true := by decide
theorem one_ne' : ((1 : W) = 0) = False := by simp

/-! ## 実行を道に分ける補題

`simp` は、`pc` が決まった字面の状態の時だけ 1 歩進める(`runJ_eq`)。分岐で状態が `if` になったら、実行を両方の道へ配る(`runJ_ite`)。
こうすると `simp` は、実行の道の木だけを開く(条件の決まらない所で燃料を開き続けない)。残った式は、ビット列と真偽だけの式になるので `bv_decide` で閉じる。 -/

theorem runJ_eq (p : Array J) (n : Nat) (r m : Nat → W) (z nn v : Bool) (pc lr : Nat) (stk : List ((Nat → W) × Nat)) (iovf : Bool) (out : Nat → W) :
    runJ p (n + 1) (St.mk r m z nn v pc lr stk iovf out) =
      if h : pc < p.size then runJ p n (stepJ p[pc] (St.mk r m z nn v pc lr stk iovf out)) else St.mk r m z nn v pc lr stk iovf out := rfl
theorem runJ_zero (p : Array J) (s : St) : runJ p 0 s = s := rfl
theorem runJ_ite (p : Array J) (n : Nat) (c : Prop) [Decidable c] (a b : St) :
    runJ p n (if c then a else b) = if c then runJ p n a else runJ p n b := by split <;> rfl
theorem pc_ite (c : Prop) [Decidable c] (a b : St) : (if c then a else b).pc = if c then a.pc else b.pc := by split <;> rfl
theorem r_ite (c : Prop) [Decidable c] (a b : St) (k : Nat) : (if c then a else b).r k = if c then a.r k else b.r k := by split <;> rfl
theorem st_pc0 (s : St) (hs : s.pc = 0) : s = St.mk s.r s.m s.z s.n s.v 0 s.lr s.stk s.iovf s.out := by cases s; simp_all

/-! ## 項の種類と、ビット列の上の仕様

項(左は x9 と印 x16、右は x10 と印 x17)の種類は、処理系がその項について知っている事:
  * `val`: 1 語で、`!_` にも最小値にもならない(前提 `x ≠ NICHE`)。
  * `may`: 1 語で、`NICHE` は `!_`(最小値にはならない)。
  * `w1`: 1 語で `!_` にならない。`NICHE` は最小値(値)。
  * `pair`: 値の語と印の対。値の語が `NICHE` の時だけ印を見る(0 なら `!_`、それ以外なら最小値)。
答えの種類 `rk` は `pair`(関数が答えを対で返す)・`may`(最小値は運べず、罠 7 で止まる)・`w1`(`!_` を返さない)。 -/

inductive K | val | may | w1 | pair
  deriving DecidableEq

/-- 項の前提(処理系が知っている事) -/
def pre : K → W → Prop
  | .val, x => x ≠ NICHE
  | _, _ => True

/-- 項が値である(`!_` でない) -/
def present : K → W → W → Bool
  | .val, _, _ => true
  | .may, x, _ => x != NICHE
  | .w1, _, _ => true
  | .pair, x, f => x != NICHE || f != 0

/-- 演算の答えが Int の値域 `[-2^63, M]` に入る(溢れない・0 で割らない) -/
def okA : AOp → W → W → Bool
  | .add, a, b => !a.saddOverflow b
  | .sub, a, b => !a.ssubOverflow b
  | .mul, a, b => !a.smulOverflow b
  | .div, a, b => b != 0 && !(a == NICHE && b == -1)
  | .mod, a, b => b != 0

def valA : AOp → W → W → W
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a.sdiv b
  | .mod, a, b => a.srem b

/-- 答えの表し方: 値があれば語 w(と、対なら印)、無ければ `!_` -/
def encOk : K → Bool → W → W → W → Prop
  | .pair, has, w, r, f => (has → r = w ∧ (w = NICHE → f ≠ 0)) ∧ (has = false → r = NICHE ∧ f = 0)
  | .w1, has, w, r, _ => has ∧ r = w
  | _, has, w, r, _ => (has → r = w ∧ w ≠ NICHE) ∧ (has = false → r = NICHE)

/-- 仕様(alpha1 V5・`!_` は算術の単位元): 両方が値なら演算(値域を出れば `!_`)、片方だけ値ならその値、どちらも無ければ `!_`。
合流点に着いて答えが仕様どおりか、最小値を運べない所で罠 7 に止まる(答えがちょうど最小値の時だけ) -/
def Spec (o : AOp) (kl kr rk : K) (x fx y fy : W) (t : St) : Prop :=
  (t.pc = DONE ∧ encOk rk
      ((present kl x fx && present kr y fy && okA o x y) || (present kl x fx && !present kr y fy) || (!present kl x fx && present kr y fy))
      (if present kl x fx && present kr y fy then valA o x y else if present kl x fx then x else y)
      (t.r 0) (t.r 17)) ∨
  (t.pc = TRAP ∧ present kl x fx ∧ present kr y fy ∧ okA o x y ∧ valA o x y = NICHE)

/-! ## ビット列の仕様から、Int の仕様へ(和・差)

`Spec` は答えの語と印をビット列で言う。ここで、それが値域 `[-2^63, M]` の Int の仕様(`clampD`、`!_` は算術の単位元)と同じであることを示す。 -/

/-- 項の値(Int)。`val`・`w1` は語の値、`may` は `NICHE` なら `!_`、`pair` は対の読み -/
def decK : K → W → W → Option Int
  | .val, x, _ => some x.toInt
  | .w1, x, _ => some x.toInt
  | .may, x, _ => decode x
  | .pair, x, f => decodeP x f

def arithIntD : AOp → Int → Int → Option Int
  | .add, a, b => clampD (a + b)
  | .sub, a, b => clampD (a - b)
  | .mul, a, b => clampD (a * b)
  | .div, a, b => if b = 0 then none else clampD (a.tdiv b)
  | .mod, a, b => if b = 0 then none else clampD (a - a.tdiv b * b)

/-- `!_` は算術の単位元(SirZT.arith と同じ) -/
def arithD (o : AOp) : Option Int → Option Int → Option Int
  | some a, some b => arithIntD o a b
  | some a, none => some a
  | none, some b => some b
  | none, none => none

theorem decK_eq (k : K) (x f : W) (hp : pre k x) :
    decK k x f = if present k x f then some x.toInt else none := by
  cases k <;> simp only [decK, present, pre] at hp ⊢
  · simp
  · by_cases h : x = NICHE <;> simp [decode, h]
  · simp
  · by_cases h : x = NICHE
    · by_cases hf : f = 0
      · simp [decodeP, h, hf]
      · simp [decodeP, h, hf, toInt_niche, MINI]
    · simp [decodeP, h]

theorem decodeP_val (w f : W) (h : w = NICHE → f ≠ 0) : decodeP w f = some w.toInt := by
  by_cases hw : w = NICHE
  · have hf := h hw
    simp only [decodeP, hw, ite_true, toInt_niche, MINI]
    rw [if_neg hf]
  · simp [decodeP, hw]

theorem clampD_some (z : Int) (h : -(2 ^ 63 : Int) ≤ z ∧ z < 2 ^ 63) : clampD z = some z := by
  unfold clampD; rw [if_pos]; unfold MINI M; omega

theorem clampD_none (z : Int) (h : z < -(2 ^ 63) ∨ z ≥ 2 ^ 63) : clampD z = none := by
  unfold clampD; rw [if_neg]; unfold MINI M; omega

/-- 積の上の 64 ビットが、下の 64 ビットを 63 右へずらした物と同じ ⇔ 積は溢れない(`cmp x12, x11, asr #63` の見張り) -/
theorem smulh_eq_iff (x y : W) : (smulh x y == (x * y).sshiftRight 63) = !x.smulOverflow y := by
  have hb := prod_bound x y
  have hlo : (x * y).toInt = (x.toInt * y.toInt).bmod (2 ^ 64) := by rw [BitVec.toInt_mul]
  have hsh : ((x * y).sshiftRight 63).toInt = (x * y).toInt >>> 63 := by rw [BitVec.toInt_sshiftRight]
  have hhi : (smulh x y).toInt = (x.toInt * y.toInt / 2 ^ 64).bmod (2 ^ 64) := by
    unfold smulh; rw [BitVec.toInt_ofInt]
  generalize hP : x.toInt * y.toInt = P at hb hlo hhi
  rw [Int.shiftRight_eq_div_pow] at hsh
  have hov : x.smulOverflow y = (decide (P ≥ 2 ^ 63) || decide (P < -(2 ^ 63))) := by
    simp only [BitVec.smulOverflow, hP]
  rw [hov]
  by_cases hc : smulh x y = (x * y).sshiftRight 63
  · have e := congrArg BitVec.toInt hc
    rw [hhi, hsh, hlo] at e
    have hr : -(2 ^ 63 : Int) ≤ P ∧ P < 2 ^ 63 := by
      simp only [Int.bmod_def] at e hlo ⊢; omega
    simp only [hc, beq_self_eq_true]
    simp; omega
  · have : P < -(2 ^ 63) ∨ P ≥ 2 ^ 63 := by
      refine Classical.byContradiction fun hn => ?_
      apply hc
      apply BitVec.eq_of_toInt_eq
      rw [hhi, hsh, hlo]
      simp only [Int.bmod_def]; omega
    have hne : (smulh x y == (x * y).sshiftRight 63) = false := by simpa using hc
    rw [hne]
    simp; omega

/-- 両方が値の時: `okA` と `valA` は、Int の演算と `clampD` に同じ -/
theorem core_as (o : AOp) (x y : W) :
    arithIntD o x.toInt y.toInt = if okA o x y then some (valA o x y).toInt else none := by
  have hx := toInt_bounds x
  have hy := toInt_bounds y
  cases o
  · by_cases hv : x.saddOverflow y = true
    · simp only [arithIntD, okA, hv, Bool.not_true, Bool.false_eq_true, ite_false]
      apply clampD_none; simp [BitVec.saddOverflow] at hv; omega
    · simp only [arithIntD, okA, hv, Bool.not_false, ite_true, valA]
      rw [BitVec.toInt_add_of_not_saddOverflow hv]
      apply clampD_some; simp [BitVec.saddOverflow] at hv; omega
  · by_cases hv : x.ssubOverflow y = true
    · simp only [arithIntD, okA, hv, Bool.not_true, Bool.false_eq_true, ite_false]
      apply clampD_none; simp [BitVec.ssubOverflow] at hv; omega
    · simp only [arithIntD, okA, hv, Bool.not_false, ite_true, valA]
      rw [BitVec.toInt_sub_of_not_ssubOverflow hv]
      apply clampD_some; simp [BitVec.ssubOverflow] at hv; omega
  · by_cases hv : x.smulOverflow y = true
    · simp only [arithIntD, okA, hv, Bool.not_true, Bool.false_eq_true, ite_false]
      apply clampD_none; simp [BitVec.smulOverflow] at hv; omega
    · simp only [arithIntD, okA, hv, Bool.not_false, ite_true, valA]
      rw [BitVec.toInt_mul_of_not_smulOverflow hv]
      apply clampD_some; simp [BitVec.smulOverflow] at hv; omega
  · -- 商: 0 で割れば `!_`。最小値 ÷ -1 は 2^63 で値域の外。ほかは BitVec の商の値
    by_cases hy0 : y = 0
    · have : y.toInt = 0 := by rw [hy0]; rfl
      simp [arithIntD, okA, hy0, this]
    · have hyt : y.toInt ≠ 0 := by intro e; apply hy0; apply BitVec.eq_of_toInt_eq; simp [e]
      by_cases hm : x = NICHE ∧ y = -1
      · obtain ⟨h1, h2⟩ := hm
        have e1 : x.toInt = -(2 ^ 63) := by rw [h1, toInt_niche]
        have e2 : y.toInt = -1 := by rw [h2]; decide
        have hk : okA .div x y = false := by simp [okA, h1, h2]
        simp only [arithIntD, hyt, ite_false, hk, Bool.false_eq_true]
        rw [e1, e2, Int.tdiv_neg, Int.tdiv_one]; apply clampD_none; omega
      · have hm' : x ≠ BitVec.intMin 64 ∨ y ≠ -1#64 := by
          by_cases h1 : x = NICHE
          · right; intro h2; exact hm ⟨h1, h2⟩
          · left; exact h1
        have hq := BitVec.toInt_sdiv_of_ne_or_ne x y hm'
        have hok : okA .div x y = true := by
          have hy0' : (y != 0) = true := by simpa using hy0
          have hn : (x == NICHE && y == -1) = false := by
            cases h1 : (x == NICHE) <;> cases h2 : (y == -1) <;> simp_all
          simp only [okA, hy0', hn, Bool.not_false, Bool.and_self]
        simp only [arithIntD, hyt, ite_false, hok, ite_true, valA]
        rw [← hq]; exact clampD_some _ (toInt_bounds _)
  · -- 余り: 0 で割れば `!_`。ほかは BitVec の余り(いつも値域の中)
    by_cases hy0 : y = 0
    · have : y.toInt = 0 := by rw [hy0]; rfl
      simp [arithIntD, okA, hy0, this]
    · have hyt : y.toInt ≠ 0 := by intro e; apply hy0; apply BitVec.eq_of_toInt_eq; simp [e]
      have hok : okA .mod x y = true := by
        have hy0' : (y != 0) = true := by simpa using hy0
        simpa [okA] using hy0'
      simp only [arithIntD, hyt, ite_false, hok, ite_true, valA]
      have e : x.toInt - x.toInt.tdiv y.toInt * y.toInt = (x.srem y).toInt := by
        rw [BitVec.toInt_srem, Int.tmod_def, Int.mul_comm]
      rw [e]; exact clampD_some _ (toInt_bounds _)

/-- `Spec` どおりの答えは、Int の仕様の答え(和・差・積・商・余り)。答えを対で返す時は対の読みで、1 語で返す時は 1 語の読みで -/
theorem spec_int (o : AOp) (kl kr : K) (x fx y fy : W) (t : St)
    (pl : pre kl x) (pr : pre kr y) (h : Spec o kl kr .pair x fx y fy t) (hd : t.pc = DONE) :
    decodeP (t.r 0) (t.r 17) = arithD o (decK kl x fx) (decK kr y fy) := by
  have hdt : t.pc ≠ TRAP := by rw [hd]; decide
  rcases h with ⟨-, he⟩ | ⟨ht, -⟩
  · rw [decK_eq kl x fx pl, decK_eq kr y fy pr]
    simp only [encOk] at he
    obtain ⟨h1, h2⟩ := he
    cases hl : present kl x fx <;> cases hr : present kr y fy <;> simp only [hl, hr] at h1 h2 <;>
      simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
        Bool.false_or, Bool.or_false, Bool.true_or, ite_true, ite_false, Bool.false_eq_true, forall_const] at h1 h2
    · obtain ⟨hr0, hf⟩ := h2; simp [arithD, decodeP, hr0, hf]
    · obtain ⟨hr0, hf⟩ := h1; simp only [ite_false, ite_true, arithD]; rw [hr0]; exact decodeP_val _ _ hf
    · obtain ⟨hr0, hf⟩ := h1; simp only [ite_false, ite_true, arithD]; rw [hr0]; exact decodeP_val _ _ hf
    · simp only [ite_true, arithD]; rw [core_as o x y]
      cases hk : okA o x y
      · simp only [hk, Bool.false_eq_true, ite_false] at h2 ⊢
        obtain ⟨hr0, hf⟩ := (by simpa using h2 : t.r 0 = NICHE ∧ t.r 17 = 0); simp [decodeP, hr0, hf]
      · simp only [hk, ite_true, forall_const] at h1 ⊢
        obtain ⟨hr0, hf⟩ := h1; rw [hr0]; exact decodeP_val _ _ hf
  · exact absurd ht hdt

theorem spec_int_may (o : AOp) (kl kr : K) (x fx y fy : W) (t : St)
    (pl : pre kl x) (pr : pre kr y) (h : Spec o kl kr .may x fx y fy t) (hd : t.pc = DONE) :
    decode (t.r 0) = arithD o (decK kl x fx) (decK kr y fy) := by
  have hdt : t.pc ≠ TRAP := by rw [hd]; decide
  rcases h with ⟨-, he⟩ | ⟨ht, -⟩
  · rw [decK_eq kl x fx pl, decK_eq kr y fy pr]
    simp only [encOk] at he
    obtain ⟨h1, h2⟩ := he
    cases hl : present kl x fx <;> cases hr : present kr y fy <;> simp only [hl, hr] at h1 h2 <;>
      simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
        Bool.false_or, Bool.or_false, Bool.true_or, ite_true, ite_false, Bool.false_eq_true, forall_const] at h1 h2
    · simp [arithD, decode, h2]
    · obtain ⟨hr0, hn⟩ := h1; simp only [ite_false, ite_true, arithD]; rw [hr0]; simp [decode, hn]
    · obtain ⟨hr0, hn⟩ := h1; simp only [ite_false, ite_true, arithD]; rw [hr0]; simp [decode, hn]
    · simp only [ite_true, arithD]; rw [core_as o x y]
      cases hk : okA o x y
      · simp only [hk, Bool.false_eq_true, ite_false] at h2 ⊢
        have hr0 : t.r 0 = NICHE := by simpa using h2
        simp [decode, hr0]
      · simp only [hk, ite_true, forall_const] at h1 ⊢
        obtain ⟨hr0, hn⟩ := h1; rw [hr0]; simp [decode, hn]
  · exact absurd ht hdt

/-! ## 余り: `sdiv; msub` で求める余りは `srem`(`bv_decide` に掛け算と割り算の回路から見つけさせると時間切れになるので、先に示す) -/

/-- `msub` で求める余り(商と掛けて引く)は、BitVec の余り `srem` -/
theorem sub_sdiv_mul (x y : W) : x - x.sdiv y * y = x.srem y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_sdiv]
  rw [Int.bmod_mul_bmod, Int.sub_bmod_bmod]
  have hx := toInt_bounds x
  have hy := toInt_bounds y
  have e : x.toInt - x.toInt.tdiv y.toInt * y.toInt = x.toInt.tmod y.toInt := by
    rw [Int.tmod_def]; rw [Int.mul_comm]
  rw [e]
  have ha : (x.toInt.tmod y.toInt).natAbs = x.toInt.natAbs % y.toInt.natAbs := Int.natAbs_tmod _ _
  have hb : x.toInt.natAbs % y.toInt.natAbs ≤ x.toInt.natAbs := Nat.mod_le _ _
  have hc : x.toInt.natAbs ≤ 2 ^ 63 := by omega
  by_cases hy0 : y.toInt.natAbs = 0
  · have : y.toInt = 0 := by omega
    rw [this, Int.tmod_zero]
    apply Int.bmod_eq_of_le <;> simp <;> omega
  · have hd : x.toInt.natAbs % y.toInt.natAbs < y.toInt.natAbs := Nat.mod_lt _ (by omega)
    have hyb : y.toInt.natAbs ≤ 2 ^ 63 := by omega
    apply Int.bmod_eq_of_le <;> simp <;> omega

/-- 余りが印のビット列(最小値)になるのは、0 で割った(答えは割られる数のまま)時だけ -/
theorem srem_eq_niche (x y : W) : (x.srem y = NICHE) = (y = 0 ∧ x = NICHE) := by
  apply propext
  by_cases hy0 : y = 0
  · subst hy0; simp [BitVec.srem_zero]
  · simp only [hy0, false_and, iff_false]
    intro h
    have h1 := congrArg BitVec.toInt h
    rw [BitVec.toInt_srem, toInt_niche] at h1
    have ha : (x.toInt.tmod y.toInt).natAbs = x.toInt.natAbs % y.toInt.natAbs := Int.natAbs_tmod _ _
    have hyt : y.toInt ≠ 0 := by intro e; apply hy0; apply BitVec.eq_of_toInt_eq; simp [e]
    have hd : x.toInt.natAbs % y.toInt.natAbs < y.toInt.natAbs := Nat.mod_lt _ (by omega)
    have hy := toInt_bounds y
    omega

/-- 等しさを `if` の中へ配る(余りの補題が `if` の枝の中で効くように) -/
theorem ite_eq_dist (c : Prop) [Decidable c] (a b d : W) : ((if c then a else b) = d) = ((c ∧ a = d) ∨ (¬ c ∧ b = d)) := by
  by_cases h : c <;> simp [h]

/-! ## 今の処理系の出力(`sirzp_gen.py` が作る。手で直さない) -/

-- テンプレートと定理は、演算ごとのファイル SirZPadd・SirZPsub・SirZPdiv・SirZPmod(`sirzp_gen.py --write` が作る)。
-- 1 つのファイルにまとめると、終わりの方で Lean の手続きが大きくなり、CI で SAT 解き手を起こせなくなった(error code 12)。

end SirZP
