import SirZLoopO
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (15): ループの中の自分への非末尾呼びの実例(SirZLoopP)

`selftail_rec_ok` の仮定(`hdom`・`hself` ほか)が実際に満たされる(空虚でない)ことを、小さな関数で確かめる。
`f x = if x ≤ 0 then 0 else f ((x - 1) + f (x - 1))`(自分への末尾呼びの引数の中に、自分への非末尾呼び)。意味は `x ≥ 0` で常に 0。尺度は `x`。
-/
namespace SirZBody

def cR : Cn := Cn.val (SirZAsm.E.cmp .le (SirZAsm.E.var 0) (SirZAsm.E.lit 0))
def vR : SirZAsm.E := SirZAsm.E.lit 0
def sub1 : SirZAsm.E := SirZAsm.E.op .sub (SirZAsm.E.var 0) (SirZAsm.E.lit 1)
def asR0 : SirZAsm.E := SirZAsm.E.op .add sub1 (SirZAsm.E.call1 0 sub1)
def Φr : Nat → List (Option Int) → Option Int := fun _ vs => match vs with
  | [some z] => if 0 ≤ z then some 0 else none
  | _ => none

theorem M_big : (1000 : Int) < M := by unfold M; decide

theorem sub1_val (z : Int) (h1 : 1 ≤ z) (h2 : z ≤ 1000) : sem2 Φr (envOf [some z]) sub1 = some (z - 1) := by
  have hM := M_big
  have e1 : clamp (z - 1) = some (z - 1) := by simp [clamp]; omega
  have e2 : clamp (1 : Int) = some 1 := by simp [clamp]; omega
  simp [sub1, sem2, envOf, arith, arithInt, e1, e2]

theorem asR_val (z : Int) (h1 : 1 ≤ z) (h2 : z ≤ 1000) : sem2 Φr (envOf [some z]) asR0 = some (z - 1) := by
  have hM := M_big
  have e1 : clamp (z - 1) = some (z - 1) := by simp [clamp]; omega
  have e2 : clamp (1 : Int) = some 1 := by simp [clamp]; omega
  have e3 : clamp (z - 1 + 0) = some (z - 1) := by simp [clamp]; omega
  have hs := sub1_val z h1 h2
  simp only [asR0, sem2, hs, callSem, List.all_cons, List.all_nil, Option.isSome_some, Bool.and_self, if_true, Φr,
    show 0 ≤ z - 1 by omega, arith, arithInt, e3]

theorem cR_true (z : Int) (h : z ≤ 0) (h2 : -1000 ≤ z) : ctruth (envOf [some z]) cR = true := by
  have hM := M_big
  have e : clamp (0 : Int) = some 0 := by simp [clamp]; omega
  simp [cR, ctruth, sem, envOf, cmpSem, e, CmpOp.holds, h]

theorem cR_false (z : Int) (h : 1 ≤ z) : ctruth (envOf [some z]) cR = false := by
  have hM := M_big
  have e : clamp (0 : Int) = some 0 := by simp [clamp]; omega
  simp [cR, ctruth, sem, envOf, cmpSem, e, CmpOp.holds]; omega

theorem LΦ_val : ∀ n (z : Int), 0 ≤ z → z ≤ 1000 → z.toNat = n → LΦ Φr cR vR [asR0] (n + 1) (envOf [some z]) = some 0 := by
  intro n
  induction n with
  | zero =>
    intro z h0 h1 hz
    have : z = 0 := by omega
    subst this
    have := M_big
    simp [LΦ, cR_true 0 (by omega) (by omega), vR, sem2, clamp]; omega
  | succ n ih =>
    intro z h0 h1 hz
    have hz1 : 1 ≤ z := by omega
    have ih' := ih (z - 1) (by omega) (by omega) (by omega)
    rw [LΦ, if_neg (by rw [cR_false z hz1]; simp)]
    simp only [List.map_cons, List.map_nil, asR_val z hz1 h1, callSem, List.all_cons, List.all_nil, Option.isSome_some, Bool.and_self, if_true]
    exact ih'

/-- 尺度つきの停止の条件: 呼びは `x` が真に減る引数(`z0` 未満)についてだけ -/
theorem LDom_val (z0 : Int) : ∀ n (z : Int), 0 ≤ z → z ≤ z0 → z0 ≤ 1000 → z.toNat = n →
    LDom Φr (fun f ws => if f = 0 then (∃ w, ws = [some w] ∧ 0 ≤ w ∧ w ≤ 1000) ∧ (match ws with | [some w] => w.toNat | _ => 0) < z0.toNat else False)
      cR vR [asR0] (n + 1) (envOf [some z]) := by
  intro n
  induction n with
  | zero =>
    intro z h0 h1 h2 hz
    have : z = 0 := by omega
    subst this
    refine ⟨fun _ => by simp [vR, Term], fun h => ?_⟩
    have := cR_true 0 (by omega) (by omega)
    simp [this] at h
  | succ n ih =>
    intro z h0 h1 h2 hz
    have hz1 : 1 ≤ z := by omega
    refine ⟨fun h => ?_, fun _ => ⟨?_, fun _ => ?_⟩⟩
    · have := cR_false z hz1
      rw [this] at h; cases h
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      simp only [asR0, sub1, Term]
      refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fun _ => ?_⟩
      have hs1 : sem2 Φr (envOf [some z]) (SirZAsm.E.op .sub (SirZAsm.E.var 0) (SirZAsm.E.lit 1)) = some (z - 1) := sub1_val z hz1 (by omega)
      rw [hs1]
      simp only [if_true]
      refine ⟨⟨z - 1, rfl, by omega, by omega⟩, ?_⟩
      show (z - 1).toNat < z0.toNat
      omega
    · simp only [List.map_cons, List.map_nil]
      rw [asR_val z hz1 (by omega)]
      exact ih (z - 1) (by omega) (by omega) h2 (by omega)

def novR0 : AOp → SirZAsm.E → SirZAsm.E → Bool := fun _ _ _ => false
def tgtR : Nat → Nat := fun _ => 0
def arR : Nat → Nat := fun _ => 1
def fnR : Array I2 := fcodeG 1 (loopCode novR0 tgtR cR vR [asR0] (0 + 1 + 1))

/-- **実例**: `f x = if x ≤ 0 then 0 else f ((x-1) + f (x-1))`(自分への非末尾呼びを引数に持つループ)。`x = z`(0 ≤ z ≤ 1000)で入ると、戻り先に着き `x0 = 0` -/
theorem selftail_rec_example (z : Int) (hz0 : 0 ≤ z) (hz1 : z ≤ 1000) (s : St) (hs : s.pc = 0) (hr : s.r 0 = encode (some z)) :
    ∃ s', Steps2 fnR s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (some 0) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  have hM := M_big
  have := selftail_rec_ok novR0 Φr (fun f vs _ => by
      cases vs with
      | nil => intro w h; simp [Φr] at h
      | cons a t => cases t with
        | cons _ _ => intro w h; simp [Φr] at h
        | nil => cases a with
          | none => intro w h; simp [Φr] at h
          | some y => intro w h; simp only [Φr] at h; split at h <;> simp at h <;> subst h <;> omega)
    (fun o l r h => by simp [novR0] at h) (fun o l r h => by simp [novR0] at h) tgtR arR fnR 0
    (fun _ _ => False) (fun f vs s0 hf hpc hl ha hr hreg hdm => hdm.elim)
    cR vR [asR0] (by simp [cR, SirZAsm.Cn.lits, SirZAsm.E.lits]; omega) (by simp [cR, Cn.maxVar, SirZAsm.E.maxVar])
    (by simp [vR, SirZAsm.E.lits2, SirZAsm.E.arOk, SirZAsm.E.maxVar, arR]; omega)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp [asR0, sub1, SirZAsm.E.lits2, SirZAsm.E.arOk, SirZAsm.E.maxVar, arR]; omega)
    0 rfl rfl (fun k x h => by simpa [fnR] using h)
    (fun vs => match vs with | [some w] => w.toNat | _ => 0) (fun vs => ∃ w, vs = [some w] ∧ 0 ≤ w ∧ w ≤ 1000)
    (fun vs => (match vs with | [some w] => w.toNat | _ => 0) + 1)
    (by rintro vs ⟨w, rfl, h0, h1⟩
        exact LDom_val w w.toNat w h0 (Int.le_refl _) h1 rfl)
    (by rintro vs ⟨w, rfl, h0, h1⟩
        simp only [Φr, if_pos h0]
        exact (LΦ_val w.toNat w h0 h1 rfl).symm)
  have key := this [some z] s hs rfl (by intro w hw; simp at hw; subst hw; exact ⟨z, rfl⟩)
    (by intro w hw; simp at hw; subst hw; intro y hy; cases hy; omega)
    (by intro j hj; simp at hj; subst hj; simpa using hr) ⟨z, rfl, hz0, hz1⟩
  simpa [Φr, hz0] using key

#print axioms selftail_rec_example

end SirZBody
