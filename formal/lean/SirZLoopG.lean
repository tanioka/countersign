import SirZLoopF
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (6): 実例で空虚でないことを確かめる(SirZLoopG)

呼びのない末尾呼びの関数 `g x y = (x ≤ 0) : y ; g (x-1) (y+x)` について、`loop_ok` から `loop_real_chk` までの前提を全部具体的に満たす。
-/
namespace SirZBody

def cEx : Cn := Cn.val (SirZAsm.E.cmp .le (SirZAsm.E.var 0) (SirZAsm.E.lit 0))
def vEx : SirZAsm.E := SirZAsm.E.var 1
def asEx : List SirZAsm.E := [SirZAsm.E.op .sub (SirZAsm.E.var 0) (SirZAsm.E.lit 1), SirZAsm.E.op .add (SirZAsm.E.var 1) (SirZAsm.E.var 0)]
def bodyEx : Array I2 := loopCode novR (fun _ => 0) cEx vEx asEx 3
def P2Ex : Array I2 := Array.replicate 3 (I2.base (I.movi 0 0)) ++ bodyEx

theorem hG_Ex : ∀ k x, bodyEx[k]? = some x → P2Ex[3 + k]? = some x := by
  intro k x h
  simp [P2Ex, Array.getElem?_append, h]

def ρEx : Nat → Option Int := fun j => some (if j = 0 then 2 else 0)

theorem ex_ldom : LDom (fun _ _ => none) (fun _ _ => False) cEx vEx asEx 3 ρEx := by
  simp (config := {decide := true}) [LDom, cEx, vEx, asEx, Term, ctruth, ρEx, sem2, envOf, sem, arith, arithInt, clamp, M, cmpSem, CmpOp.holds]

def s0Ex : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := 3, lr := 0, stk := [] }

theorem ex_reach : ∃ s', Steps2 P2Ex s0Ex s' ∧ s'.pc = 3 + bodyEx.size ∧
    s'.r 0 = encode (LΦ (fun _ _ => none) cEx vEx asEx 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR (fun _ _ => none) (fun _ _ => False)
    (fun f vs _ z hz => by simp at hz) novR_sound (novR_sound2 _) (fun _ => 0) (fun _ => 0) P2Ex
    (fun f vs s _ _ _ _ _ hd => hd.elim) cEx vEx asEx (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asEx])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asEx])
    (by intro x hx; simp [asEx] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asEx, M]) 3 hG_Ex
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s0Ex ex_ldom rfl
    (fun j hj => by simp [s0Ex])
  exact ⟨s', h1, h2, h3⟩

def itemsEx : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 2, .ins (emb (I.ldr 0 1)), .bL 4, .lab 2, .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.movz 13)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.mov 9 0)), .ins (emb (I.ldr 10 0)), .ins (emb (I.movz 13)), .ins (emb (I.adds 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 3, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 3, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 3, .ins (emb (I.movz 0)), .lab 4]

def f0Ex : FSt := { r := s0Ex.r, m := s0Ex.m, n := false, z := false, c := false, v := false, pc := 0 }

/-- **実例**: 末尾呼びのループ `g x y` が実機(`HaltsK`)で、`loop_ok` が出す値(`x0 = encode (LΦ …)`)で止まる。前提はすべて具体的に満たされる -/
theorem loop_example : ∃ g, HaltsK (fun _ _ => 0) itemsEx f0Ex g ∧ g.r 0 = encode (LΦ (fun _ _ => none) cEx vEx asEx 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := ex_reach
  have hs : (bodyEx.mapM toLC).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match bodyEx.mapM toLC with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsEx q = true := by
    have : (match bodyEx.mapM toLC with | some q => labOKbL itemsEx q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 0) q = true := by
    have : (match bodyEx.mapM toLC with | some q => dacFinalbL (fun _ => 0) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hN : q.all (fun x => match x with | .ic (.call _) => false | _ => true) = true := by
    have : (match bodyEx.mapM toLC with | some q => q.all (fun x => match x with | .ic (.call _) => false | _ => true) | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyEx.size := by
    have : (match bodyEx.mapM toLC with | some q => decide (q.size = bodyEx.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hnc : ∀ j (h : j < q.size) id, q[j] ≠ .ic (.call id) := by
    intro j h id he
    have := (Array.all_eq_true.mp hN) j h
    rw [he] at this; simp at this
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2Ex (3 + q.size) := by
    intro u v huv hu hv
    have hsz' : P2Ex.size = 3 + q.size := by
      rw [hsz]; simp [P2Ex]
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  refine loop_real_chk (fun _ _ => 0) (fun _ => 0) (fun _ => Nat.zero_le _) (fun _ _ _ _ => rfl) P2Ex bodyEx 3 q hq hG_Ex hF s0Ex
    (fun j h id t hq' _ _ _ _ => absurd hq' (hnc j h id)) (fun j h id t hq' _ _ _ _ => absurd hq' (hnc j h id)) hS itemsEx hL
    (autoDL q) hD.1 hD.2 rfl _ s' ⟨h1, by omega, h3⟩ f0Ex ?_ rfl
  simp [RelX, relS, s0Ex, f0Ex]

#print axioms loop_example

end SirZBody
