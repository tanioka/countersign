import SirZLoopG
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (7): 呼びを含むループの実例(SirZLoopH)

`f p = p`(恒等、コードは `ret` だけ)を呼ぶ `g x y = (x ≤ 0) : y ; g ((f x) - 1) (y + x)`。呼び先の契約 `hcall` を実際に与え、`hav` は一般の補題で出す。
-/
namespace SirZBody

/-- 本体の後ろに命令が無く、その呼びが最後の命令でなければ、呼び先の道は終わり番地に着けない(着くなら終点で、行き先は呼びの次) -/
theorem hav_of_size (P2 : Array I2) (a n j : Nat) (hsz : P2.size = a + n) (hj : j + 1 < n) :
    ∀ s'' : St, s''.pc = a + j + 1 → ∀ u : St, Steps2 P2 u s'' → u.pc = a + n → u = s'' := by
  intro s'' hpc u hu hupc
  cases hu with
  | refl => rfl
  | step _ _ hlt _ => exact absurd hlt (by omega)

def asEx2 : List SirZAsm.E := [SirZAsm.E.op .sub (SirZAsm.E.call1 0 (SirZAsm.E.var 0)) (SirZAsm.E.lit 1), SirZAsm.E.op .add (SirZAsm.E.var 1) (SirZAsm.E.var 0)]
def bodyEx2 : Array I2 := loopCode novR (fun _ => 0) cEx vEx asEx2 3
def P2Ex2 : Array I2 := #[I2.ret, I2.ret, I2.ret] ++ bodyEx2
def ΦEx2 : Nat → List (Option Int) → Option Int := fun _ vs => vs.getD 0 none

theorem hG_Ex2 : ∀ k x, bodyEx2[k]? = some x → P2Ex2[3 + k]? = some x := by
  intro k x h
  simp [P2Ex2, Array.getElem?_append, h]

theorem ex2_ldom : LDom ΦEx2 (fun _ _ => True) cEx vEx asEx2 3 ρEx := by
  simp (config := {decide := true}) [LDom, vEx, asEx2, Term, ρEx, sem2, envOf, sem, arith, arithInt, clamp, cmpSem, CmpOp.holds, ΦEx2, callSem, cEx, ctruth]

theorem ex2_reach : ∃ s', Steps2 P2Ex2 s0Ex s' ∧ s'.pc = 3 + bodyEx2.size ∧
    s'.r 0 = encode (LΦ ΦEx2 cEx vEx asEx2 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR ΦEx2 (fun _ _ => True)
    (fun f vs hv z hz => by
      cases h : vs with
      | nil => simp [ΦEx2, h] at hz
      | cons w ws => simp [ΦEx2, h] at hz; exact hv w (by simp [h]) z hz)
    novR_sound (novR_sound2 _) (fun _ => 0) (fun _ => 1) P2Ex2
    (fun f vs s hpc hlen _ _ hr _ => by
      refine ⟨{ s with pc := s.lr }, Steps2.go .ret (by simp [P2Ex2, hpc]; omega) (by simp [P2Ex2, hpc]) (Steps2.refl _), rfl, ?_, rfl, rfl, rfl⟩
      match vs, hlen with
      | [v], _ => simpa [ΦEx2, step2] using hr 0 (by simp))
    cEx vEx asEx2 (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asEx2])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asEx2])
    (by intro x hx; simp [asEx2] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asEx2, M]) 3 hG_Ex2
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s0Ex ex2_ldom rfl
    (fun j hj => by simp [s0Ex])
  exact ⟨s', h1, h2, h3⟩

def itemsEx2 : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 2, .ins (emb (I.ldr 0 1)), .bL 6, .lab 2, .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 2)), .ins (FI.call 0), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 9 13)), .bcL (embC .ne) 3, .ins (emb (I.mov 0 10)), .bL 4, .lab 3, .ins (emb (I.movz 13)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .lab 4, .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.mov 9 0)), .ins (emb (I.ldr 10 0)), .ins (emb (I.movz 13)), .ins (emb (I.adds 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 5, .ins (emb (I.movz 0)), .lab 6]

/-- 呼びの位置 `j` ごとに、`bodyEx2[j]` が `bl (0 - (3 + j))`(行き先は番地 0)で、最後の命令ではない -/
def callPosOK (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call _)), some (.bl t) => decide (t = -((3 + j : Nat) : Int)) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

def κEx2 : Nat → FSt → SirZAsm.W := fun _ f => f.r 0

theorem loop_example2 : ∃ g, HaltsK κEx2 itemsEx2 f0Ex g ∧ g.r 0 = encode (LΦ ΦEx2 cEx vEx asEx2 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := ex2_reach
  have hs : (bodyEx2.mapM toLC).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match bodyEx2.mapM toLC with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsEx2 q = true := by
    have : (match bodyEx2.mapM toLC with | some q => labOKbL itemsEx2 q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match bodyEx2.mapM toLC with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOK q bodyEx2 = true := by
    have : (match bodyEx2.mapM toLC with | some q => callPosOK q bodyEx2 | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyEx2.size := by
    have : (match bodyEx2.mapM toLC with | some q => decide (q.size = bodyEx2.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2Ex2.size = 3 + q.size := by rw [hsz]; simp [P2Ex2]
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyEx2[j]? = some (.bl t) ∧ t = -((3 + j : Nat) : Int) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyEx2[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, this.1, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2Ex2 (3 + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex2[3 + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex2 s0Ex s → s.pc = 3 + j →
      ∃ s'', Steps2 P2Ex2 (step2 (.bl t) s) s'' ∧ s''.pc = 3 + j + 1 ∧ s''.r 0 = κEx2 id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, ht, _⟩ := hcp j h id he
    have hP' : P2Ex2[3 + j]? = some (.bl t') := by simp [P2Ex2, Array.getElem?_append, hb]
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    have hst : (step2 (.bl t) s).pc = 0 := by
      show (Int.ofNat s.pc + t).toNat = 0
      rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
    refine ⟨step2 .ret (step2 (.bl t) s), Steps2.go .ret (by rw [hst]; simp [P2Ex2]; omega) (by simp [hst, P2Ex2]) (Steps2.refl _), ?_, ?_, ?_⟩
    · simp [step2, hpc]
    · simp [step2, κEx2, liftF]
    · simp [step2]
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex2[3 + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex2 s0Ex s → s.pc = 3 + j →
      ∀ s'', Steps2 P2Ex2 (step2 (.bl t) s) s'' → s''.pc = 3 + j + 1 →
      ∀ u, Steps2 P2Ex2 (step2 (.bl t) s) u → Steps2 P2Ex2 u s'' → u.pc = 3 + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2Ex2 3 q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk κEx2 (fun _ => 1) (fun _ => by decide) (fun _ _ _ h => by simpa [κEx2] using h 0 Nat.one_pos) P2Ex2 bodyEx2 3 q hq hG_Ex2 hF s0Ex
    hcall hav hS itemsEx2 hL (autoDL q) hD.1 hD.2 rfl _ s' ⟨h1, by omega, h3⟩ f0Ex ?_ rfl
  simp [RelX, relS, s0Ex, f0Ex]

#print axioms loop_example2

end SirZBody

