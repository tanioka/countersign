import SirZLoopJ
open SirZT SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (10): 複数の呼び先の実例(SirZLoopK)

呼び先 `f p = p + 1`(番地 0)と `h p = p + 2`(番地 11)の 2 つを呼ぶ末尾呼びループ。神託は呼び先の番号ごとに `κK`(定数 `k` つき)。
-/
namespace SirZBody

/-- 呼び先 `p + k` の神託: `x0` だけで決まる(`x0 + k` が溢れたか、結果が `!_` の符号化なら niche。実コードの `ccmp`・`b.vs` と同じ) -/
def κK (k : Int) (f : FSt) : SirZT.W :=
  if (f.r 0).saddOverflow (BitVec.ofInt 64 k) || cmpV 0 (f.r 0 + BitVec.ofInt 64 k) then NICHE else f.r 0 + BitVec.ofInt 64 k

theorem pK_run (k : Int) (C : Array I2) (hc0 : C.getD 0 I2.ret = I2.enter) (hc1 : C.getD 1 I2.ret = I2.base (I.str 0 0))
    (hc2 : C.getD 2 I2.ret = I2.base (I.ldr 0 0)) (hc3 : C.getD 3 I2.ret = I2.base (I.mov 9 0))
    (hc4 : C.getD 4 I2.ret = I2.base (I.movi 10 k)) (hc5 : C.getD 5 I2.ret = I2.base (I.adds 9 9 10))
    (hc6 : C.getD 6 I2.ret = I2.base (I.ccmpVc 9)) (hc7 : C.getD 7 I2.ret = I2.base I.bvsC)
    (hc8 : C.getD 8 I2.ret = I2.base (I.mov 0 9)) (hc9 : C.getD 9 I2.ret = I2.leave) (hc10 : C.getD 10 I2.ret = I2.ret)
    (P : Array I2) (b : Nat) (hP : ∀ i < 11, P.getD (b + i) I2.ret = C.getD i I2.ret) (s : St) (hs : s.pc = b) :
    ∃ n, n ≤ 11 ∧ (exec P n s).pc = s.lr ∧ (exec P n s).r 0 = κK k (liftF s) ∧ (exec P n s).m = s.m ∧
    (exec P n s).lr = s.lr ∧ (exec P n s).stk = s.stk ∧ ∀ i < n, b ≤ (exec P i s).pc ∧ (exec P i s).pc < b + 11 := by
  have g0 : P.getD b I2.ret = I2.enter := by rw [← hc0]; simpa using hP 0 (by omega)
  have g1 := hP 1 (by omega); have g2 := hP 2 (by omega); have g3 := hP 3 (by omega)
  have g4 := hP 4 (by omega); have g5 := hP 5 (by omega); have g6 := hP 6 (by omega); have g7 := hP 7 (by omega)
  have g8 := hP 8 (by omega); have g9 := hP 9 (by omega); have g10 := hP 10 (by omega)
  rw [hc1] at g1; rw [hc2] at g2; rw [hc3] at g3; rw [hc4] at g4; rw [hc5] at g5
  rw [hc6] at g6; rw [hc7] at g7; rw [hc8] at g8; rw [hc9] at g9; rw [hc10] at g10
  by_cases hA : (s.r 0).saddOverflow (BitVec.ofInt 64 k) = true
  · refine ⟨10, by omega, ?_⟩
    refine ⟨by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, κK, liftF, hA], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, κK, liftF, hA], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, κK, liftF, hA], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, κK, liftF, hA], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, κK, liftF, hA], ?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, κK, liftF, hA] <;> omega
  · have hA' : (s.r 0).saddOverflow (BitVec.ofInt 64 k) = false := by simpa using hA
    by_cases hB : cmpV (0#64) (s.r 0 + BitVec.ofInt 64 k) = true
    · have hB0 : cmpV 0 (s.r 0 + BitVec.ofInt 64 k) = true := hB
      refine ⟨10, by omega, ?_⟩
      refine ⟨by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hA, hB, κK, liftF, hA'], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hA, hB, κK, liftF, hA'], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hA, hB, κK, liftF, hA'], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hA, hB, κK, liftF, hA'], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hA, hB, κK, liftF, hA'], ?_⟩
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hA, hB, κK, liftF, hA', hB, hB0] <;> omega
    · have hB' : cmpV (0#64) (s.r 0 + BitVec.ofInt 64 k) = false := by simpa using hB
      have hB0' : cmpV 0 (s.r 0 + BitVec.ofInt 64 k) = false := hB'
      refine ⟨11, by omega, ?_⟩
      refine ⟨by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hA, hB, κK, liftF, hA', hB'], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hA, hB, κK, liftF, hA', hB'], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hA, hB, κK, liftF, hA', hB'], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hA, hB, κK, liftF, hA', hB'], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hA, hB, κK, liftF, hA', hB'], ?_⟩
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hA, hB, κK, liftF, hA', hB'] <;> omega


/-! ### 2 つの呼び先を呼ぶループの実例 -/

def bodyH : SirZT.E := SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.lit 2)
def fcF1 : Array I2 := fcode novR 1 bodyF
def fcH2 : Array I2 := fcode novR 1 bodyH
def asEx4 : List SirZT.E := [SirZT.E.op .sub (SirZT.E.call1 1 (SirZT.E.call1 0 (SirZT.E.var 0))) (SirZT.E.lit 4), SirZT.E.op .add (SirZT.E.var 1) (SirZT.E.var 0)]
def tgt4 : Nat → Nat := fun f => if f = 0 then 0 else 11
def body4 : Nat → SirZT.E := fun f => if f = 0 then bodyF else bodyH
def Φ4 : Nat → List (Option Int) → Option Int := leafΦ body4
def idOf4 : Nat → Nat := fun a => if a = 0 then 0 else 1
def κ4 : Nat → FSt → SirZT.W := fun id f => if id = 0 then κK 1 f else κK 2 f
def bodyEx4 : Array I2 := loopCode novR tgt4 cEx vEx asEx4 25
def P2Ex4 : Array I2 := fcF1 ++ fcH2 ++ #[I2.ret, I2.ret, I2.ret] ++ bodyEx4
def s04 : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := 25, lr := 0, stk := [] }
def f04 : FSt := { r := s04.r, m := s04.m, n := false, z := false, c := false, v := false, pc := 0 }
def itemsEx4 : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 7, .ins (emb (I.ldr 0 1)), .bL 53, .lab 7, .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 2)), .ins (FI.call 0), .ins (emb (I.str 0 2)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 19, .ins (emb (I.ldr 0 2)), .ins (FI.call 1), .bL 20, .lab 19, .ins (emb (I.movz 0)), .lab 20, .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 4)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 9 13)), .bcL (embC .ne) 27, .ins (emb (I.mov 0 10)), .bL 31, .lab 27, .ins (emb (I.subs 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 31, .ins (emb (I.mov 0 9)), .lab 31, .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.mov 9 0)), .ins (emb (I.ldr 10 0)), .ins (emb (I.adds 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 39, .ins (emb (I.mov 0 9)), .lab 39, .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 52, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 52, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 52, .ins (emb (I.movz 0)), .lab 53]

theorem fcF1_size : fcF1.size = 11 := by decide +kernel
theorem fcH2_size : fcH2.size = 11 := by decide +kernel
theorem P2Ex4_size : P2Ex4.size = 25 + bodyEx4.size := by simp [P2Ex4, fcF1_size, fcH2_size]; omega

theorem fcF1_0 : fcF1.getD 0 I2.ret = I2.enter := by decide +kernel
theorem fcF1_1 : fcF1.getD 1 I2.ret = I2.base (I.str 0 0) := by decide +kernel
theorem fcF1_2 : fcF1.getD 2 I2.ret = I2.base (I.ldr 0 0) := by decide +kernel
theorem fcF1_3 : fcF1.getD 3 I2.ret = I2.base (I.mov 9 0) := by decide +kernel
theorem fcF1_4 : fcF1.getD 4 I2.ret = I2.base (I.movi 10 1) := by decide +kernel
theorem fcF1_5 : fcF1.getD 5 I2.ret = I2.base (I.adds 9 9 10) := by decide +kernel
theorem fcF1_6 : fcF1.getD 6 I2.ret = I2.base (I.ccmpVc 9) := by decide +kernel
theorem fcF1_7 : fcF1.getD 7 I2.ret = I2.base I.bvsC := by decide +kernel
theorem fcF1_8 : fcF1.getD 8 I2.ret = I2.base (I.mov 0 9) := by decide +kernel
theorem fcF1_9 : fcF1.getD 9 I2.ret = I2.leave := by decide +kernel
theorem fcF1_10 : fcF1.getD 10 I2.ret = I2.ret := by decide +kernel
theorem fcH2_0 : fcH2.getD 0 I2.ret = I2.enter := by decide +kernel
theorem fcH2_1 : fcH2.getD 1 I2.ret = I2.base (I.str 0 0) := by decide +kernel
theorem fcH2_2 : fcH2.getD 2 I2.ret = I2.base (I.ldr 0 0) := by decide +kernel
theorem fcH2_3 : fcH2.getD 3 I2.ret = I2.base (I.mov 9 0) := by decide +kernel
theorem fcH2_4 : fcH2.getD 4 I2.ret = I2.base (I.movi 10 2) := by decide +kernel
theorem fcH2_5 : fcH2.getD 5 I2.ret = I2.base (I.adds 9 9 10) := by decide +kernel
theorem fcH2_6 : fcH2.getD 6 I2.ret = I2.base (I.ccmpVc 9) := by decide +kernel
theorem fcH2_7 : fcH2.getD 7 I2.ret = I2.base I.bvsC := by decide +kernel
theorem fcH2_8 : fcH2.getD 8 I2.ret = I2.base (I.mov 0 9) := by decide +kernel
theorem fcH2_9 : fcH2.getD 9 I2.ret = I2.leave := by decide +kernel
theorem fcH2_10 : fcH2.getD 10 I2.ret = I2.ret := by decide +kernel

theorem P2Ex4_getD_F (i : Nat) (hi : i < 11) : P2Ex4.getD (0 + i) I2.ret = fcF1.getD i I2.ret := by
  have hi' : i < fcF1.size := by rw [fcF1_size]; exact hi
  have e : P2Ex4[0 + i]? = fcF1[i]? := by
    simp only [P2Ex4, Nat.zero_add]
    rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left hi']
  simp only [Array.getD_eq_getD_getElem?, e]

theorem P2Ex4_getD_H (i : Nat) (hi : i < 11) : P2Ex4.getD (11 + i) I2.ret = fcH2.getD i I2.ret := by
  have hi' : i < fcH2.size := by rw [fcH2_size]; exact hi
  have e : P2Ex4[11 + i]? = fcH2[i]? := by
    simp only [P2Ex4]
    rw [Array.getElem?_append_left (by simp [fcF1_size, fcH2_size]; omega), Array.getElem?_append_left (by simp [fcF1_size, fcH2_size]; omega),
      Array.getElem?_append_right (by simp [fcF1_size])]
    simp [fcF1_size]
  simp only [Array.getD_eq_getD_getElem?, e]

theorem hG_Ex4 : ∀ k x, bodyEx4[k]? = some x → P2Ex4[25 + k]? = some x := by
  intro k x h
  have hs : (fcF1 ++ fcH2 ++ #[I2.ret, I2.ret, I2.ret]).size = 25 := by simp [fcF1_size, fcH2_size]
  have e1 : P2Ex4[25 + k]? = bodyEx4[k]? := by
    simp only [P2Ex4, Array.getElem?_append, hs]
    rw [if_neg (by omega)]
    simp
  rw [e1]; exact h

theorem hb_4 : ∀ f : Nat, (body4 f).lits ∧ (body4 f).maxVar ≤ (fun _ => 1) f := by
  intro f; by_cases h : f = 0 <;> simp [body4, h, bodyF, bodyH, E.lits, E.maxVar, M]

theorem hP_4 : ∀ (f : Nat) k x, (fcode novR ((fun _ => 1) f) (body4 f))[k]? = some x → P2Ex4[tgt4 f + k]? = some x := by
  intro f k x h
  by_cases hf : f = 0
  · subst hf
    simp only [body4, tgt4, if_true] at h ⊢
    have hk : k < fcF1.size := by
      have := (Array.getElem?_eq_some_iff.mp h).1; simpa [fcF1] using this
    have h' : fcF1[k]? = some x := h
    simp only [P2Ex4, Nat.zero_add]
    rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left hk]; exact h'
  · simp only [body4, tgt4, hf, if_false] at h ⊢
    have hk : k < fcH2.size := by
      have := (Array.getElem?_eq_some_iff.mp h).1; simpa [fcH2] using this
    have h' : fcH2[k]? = some x := h
    have hk' : k < 11 := by rw [← fcH2_size]; exact hk
    simp only [P2Ex4]
    rw [Array.getElem?_append_left (by simp [fcF1_size, fcH2_size]; omega), Array.getElem?_append_left (by simp [fcF1_size, fcH2_size]; omega),
      Array.getElem?_append_right (by simp [fcF1_size])]
    simpa [fcF1_size] using h'

theorem ex4_ldom : LDom Φ4 (fun _ _ => True) cEx vEx asEx4 3 ρEx := by
  simp (config := {decide := true}) [LDom, vEx, asEx4, Term, ρEx, sem2, envOf, sem, arith, arithInt, clamp, Φ4, leafΦ, body4, bodyF, bodyH, callSem]

theorem ex4_reach : ∃ s', Steps2 P2Ex4 s04 s' ∧ s'.pc = 25 + bodyEx4.size ∧
    s'.r 0 = encode (LΦ Φ4 cEx vEx asEx4 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR Φ4 (fun _ _ => True)
    (leafΦ_inR body4 (fun f => (hb_4 f).1)) novR_sound (novR_sound2 _) tgt4 (fun _ => 1) P2Ex4
    (hcall_leaf novR (fun _ _ => True) novR_sound body4 (fun _ => 1) tgt4 P2Ex4 hb_4 hP_4)
    cEx vEx asEx4 (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asEx4])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asEx4])
    (by intro x hx; simp [asEx4] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asEx4, M]) 25 hG_Ex4
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s04 ex4_ldom rfl
    (fun j hj => by simp [s04])
  exact ⟨s', h1, h2, h3⟩

/-- 呼び先 `p + k`(11 命令、番地 `b`)への `bl` の結果: 戻り先に着き、`x0 = κK k`、`m` は元のまま -/
theorem callee_ok (k : Int) (C : Array I2) (hc0 : C.getD 0 I2.ret = I2.enter) (hc1 : C.getD 1 I2.ret = I2.base (I.str 0 0))
    (hc2 : C.getD 2 I2.ret = I2.base (I.ldr 0 0)) (hc3 : C.getD 3 I2.ret = I2.base (I.mov 9 0))
    (hc4 : C.getD 4 I2.ret = I2.base (I.movi 10 k)) (hc5 : C.getD 5 I2.ret = I2.base (I.adds 9 9 10))
    (hc6 : C.getD 6 I2.ret = I2.base (I.ccmpVc 9)) (hc7 : C.getD 7 I2.ret = I2.base I.bvsC)
    (hc8 : C.getD 8 I2.ret = I2.base (I.mov 0 9)) (hc9 : C.getD 9 I2.ret = I2.leave) (hc10 : C.getD 10 I2.ret = I2.ret)
    (P : Array I2) (b : Nat) (hP : ∀ i < 11, P.getD (b + i) I2.ret = C.getD i I2.ret) (hsz : b + 11 ≤ P.size)
    (s : St) (t : Int) (hst : (step2 (.bl t) s).pc = b) :
    ∃ s'', Steps2 P (step2 (.bl t) s) s'' ∧ s''.pc = s.pc + 1 ∧ s''.r 0 = κK k (liftF s) ∧ s''.m = s.m := by
  obtain ⟨n, _, c1, c2, c3, c4, c5, c6⟩ := pK_run k C hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 P b hP _ hst
  refine ⟨exec P n (step2 (.bl t) s), steps2_exec P n _ (fun i hi => by have := c6 i hi; omega), ?_, ?_, ?_⟩
  · rw [c1]; simp [step2]
  · rw [c2]; simp [κK, liftF, step2]
  · rw [c3]; simp [step2]

def callPosOK4 (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call id)), some (.bl t) =>
        ((decide (id = 0) && decide (t = -((25 + j : Nat) : Int))) || (decide (id = 1) && decide (t = 11 - ((25 + j : Nat) : Int)))) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

/-- **実例**: 2 つの呼び先(`f p = p + 1`、`h p = p + 2`)を呼ぶ末尾呼びループ。呼び先の番号ごとに別の神託 `κ4` -/
theorem loop_example4 : ∃ g, HaltsK κ4 itemsEx4 f04 g ∧ g.r 0 = encode (LΦ Φ4 cEx vEx asEx4 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := ex4_reach
  have hs : (toLCs idOf4 25 bodyEx4).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idOf4 25 bodyEx4 with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsEx4 q = true := by
    have : (match toLCs idOf4 25 bodyEx4 with | some q => labOKbL itemsEx4 q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idOf4 25 bodyEx4 with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOK4 q bodyEx4 = true := by
    have : (match toLCs idOf4 25 bodyEx4 with | some q => callPosOK4 q bodyEx4 | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyEx4.size := by
    have : (match toLCs idOf4 25 bodyEx4 with | some q => decide (q.size = bodyEx4.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2Ex4.size = 25 + q.size := by rw [hsz, P2Ex4_size]
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyEx4[j]? = some (.bl t) ∧
      ((id = 0 ∧ t = -((25 + j : Nat) : Int)) ∨ (id = 1 ∧ t = 11 - ((25 + j : Nat) : Int))) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyEx4[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, this.1, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2Ex4 (25 + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex4[25 + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex4 s04 s → s.pc = 25 + j →
      ∃ s'', Steps2 P2Ex4 (step2 (.bl t) s) s'' ∧ s''.pc = 25 + j + 1 ∧ s''.r 0 = κ4 id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, hid, _⟩ := hcp j h id he
    have hP' : P2Ex4[25 + j]? = some (.bl t') := by
      have hs' : (fcF1 ++ fcH2 ++ #[I2.ret, I2.ret, I2.ret]).size = 25 := by simp [fcF1_size, fcH2_size]
      simp only [P2Ex4, Array.getElem?_append, hs']
      rw [if_neg (by omega)]
      simpa using hb
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    rcases hid with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
    · have hst : (step2 (.bl t) s).pc = 0 := by
        show (Int.ofNat s.pc + t).toNat = 0
        rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
      obtain ⟨s'', a1, a2, a3, a4⟩ := callee_ok 1 fcF1 fcF1_0 fcF1_1 fcF1_2 fcF1_3 fcF1_4 fcF1_5 fcF1_6 fcF1_7 fcF1_8 fcF1_9 fcF1_10
        P2Ex4 0 P2Ex4_getD_F (by rw [hP2]; omega) s t hst
      exact ⟨s'', a1, by rw [a2, hpc], by simpa [κ4] using a3, a4⟩
    · have hst : (step2 (.bl t) s).pc = 11 := by
        show (Int.ofNat s.pc + t).toNat = 11
        rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
      obtain ⟨s'', a1, a2, a3, a4⟩ := callee_ok 2 fcH2 fcH2_0 fcH2_1 fcH2_2 fcH2_3 fcH2_4 fcH2_5 fcH2_6 fcH2_7 fcH2_8 fcH2_9 fcH2_10
        P2Ex4 11 P2Ex4_getD_H (by rw [hP2]; omega) s t hst
      exact ⟨s'', a1, by rw [a2, hpc], by simpa [κ4] using a3, a4⟩
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex4[25 + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex4 s04 s → s.pc = 25 + j →
      ∀ s'', Steps2 P2Ex4 (step2 (.bl t) s) s'' → s''.pc = 25 + j + 1 →
      ∀ u, Steps2 P2Ex4 (step2 (.bl t) s) u → Steps2 P2Ex4 u s'' → u.pc = 25 + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2Ex4 25 q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk' κ4 (fun _ => 1) (fun _ => by decide)
    (fun id f g h => by by_cases hid : id = 0 <;> simp [κ4, κK, hid, h 0 Nat.one_pos]) P2Ex4 25 q
    (embedL_of_toLCs idOf4 P2Ex4 bodyEx4 25 q hq hG_Ex4) hF s04 hcall hav hS itemsEx4 hL (autoDL q) hD.1 hD.2 (by simp [s04]) _ s'
    ⟨h1, by omega, h3⟩ f04 ?_ rfl
  simp [RelX, relS, s04, f04]

#print axioms loop_example4

end SirZBody
