import SirZLoopH
open SirZT SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (8): 呼び先が実際にコンパイルした関数のループ(SirZLoopI)

`f p = p + 1`(コードは `fcode novR 1 body` の 11 命令、番地 0 から。溢れれば冷たい道へ飛ぶ)を呼ぶ。溢れの枝のほかは直線コードなので、入口の `x0` が何であっても(整数の符号化かどうかを問わず)
走りきった結果は `x0` の値だけで決まり、神託 `κF` を実コードから定義できる。呼び出し時の状態についての不変条件は要らない。
-/
namespace SirZBody

deriving instance DecidableEq for I
deriving instance DecidableEq for I2

def bodyF : SirZT.E := SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.lit 1)
def fcF : Array I2 := fcode novR 1 bodyF

/-- 命令を `n` 個走らせる(`pc` が範囲外なら `ret` を置く = 実際には使わない) -/
def exec (p : Array I2) : Nat → St → St
  | 0, s => s
  | n + 1, s => exec p n (step2 (p.getD s.pc I2.ret) s)

theorem steps2_exec (p : Array I2) : ∀ (n : Nat) (s : St), (∀ i < n, (exec p i s).pc < p.size) → Steps2 p s (exec p n s) := by
  intro n
  induction n with
  | zero => intro s _; exact Steps2.refl s
  | succ n ih =>
    intro s h
    have h0 : s.pc < p.size := by simpa [exec] using h 0 (by omega)
    refine Steps2.step s _ h0 ?_
    have : p[s.pc] = p.getD s.pc I2.ret := by simp [Array.getD, h0]
    rw [this]
    exact ih _ (fun i hi => by simpa [exec] using h (i + 1) (by omega))

/-- 呼び先の神託: `x0` だけで決まる(`x0 + 1` が溢れたら niche) -/
def κF : Nat → FSt → SirZT.W := fun _ f =>
  if (f.r 0).saddOverflow (BitVec.ofInt 64 1) then NICHE else f.r 0 + BitVec.ofInt 64 1

theorem fcF_size : fcF.size = 11 := by decide +kernel

theorem fcF_0 : fcF.getD 0 I2.ret = I2.enter := by decide +kernel
theorem fcF_1 : fcF.getD 1 I2.ret = I2.base (I.str 0 0) := by decide +kernel
theorem fcF_2 : fcF.getD 2 I2.ret = I2.base (I.ldr 0 0) := by decide +kernel
theorem fcF_3 : fcF.getD 3 I2.ret = I2.base (I.mov 9 0) := by decide +kernel
theorem fcF_4 : fcF.getD 4 I2.ret = I2.base (I.movi 10 1) := by decide +kernel
theorem fcF_5 : fcF.getD 5 I2.ret = I2.base (I.adds 9 9 10) := by decide +kernel
theorem fcF_6 : fcF.getD 6 I2.ret = I2.base (I.ccmpVc 9) := by decide +kernel
theorem fcF_7 : fcF.getD 7 I2.ret = I2.base I.bvsC := by decide +kernel
theorem fcF_8 : fcF.getD 8 I2.ret = I2.base (I.mov 0 9) := by decide +kernel
theorem fcF_9 : fcF.getD 9 I2.ret = I2.leave := by decide +kernel
theorem fcF_10 : fcF.getD 10 I2.ret = I2.ret := by decide +kernel

/-- `x + 1` が溢れなければ、`ccmp xzr, x9, #1, vc` の V は立たない(結果は `!_` の符号化にならない) -/
theorem cmpV_succ (x : BitVec 64) (h : x.saddOverflow (BitVec.ofInt 64 1) = false) :
    cmpV 0 (x + BitVec.ofInt 64 1) = false := by
  have h' : ¬ x.saddOverflow (BitVec.ofInt 64 1) = true := by rw [h]; decide
  have e := BitVec.toInt_add_of_not_saddOverflow h'
  have hx := BitVec.toInt_lt (x := x)
  have hx2 := BitVec.le_toInt (x := x)
  have h1 : (BitVec.ofInt 64 1).toInt = 1 := by decide
  unfold cmpV
  simp only [BitVec.ssubOverflow, BitVec.saddOverflow, h1] at *
  simp at *
  omega

theorem exec_step (p : Array I2) (n : Nat) (s : St) (i : I2) (h : p.getD s.pc I2.ret = i) :
    exec p (n + 1) s = exec p n (step2 i s) := by
  simp [exec, h]

theorem exec_succ' (p : Array I2) : ∀ (n : Nat) (s : St), exec p (n + 1) s = step2 (p.getD (exec p n s).pc I2.ret) (exec p n s) := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; rw [exec, ih (step2 (p.getD s.pc I2.ret) s)]; rfl

theorem pF_run (P : Array I2) (hP : ∀ i < 11, P.getD i I2.ret = fcF.getD i I2.ret) (s : St) (hs : s.pc = 0) :
    ∃ n, n ≤ 11 ∧ (exec P n s).pc = s.lr ∧ (exec P n s).r 0 = κF 0 (liftF s) ∧ (exec P n s).m = s.m ∧
    (exec P n s).lr = s.lr ∧ (exec P n s).stk = s.stk ∧ ∀ i < n, (exec P i s).pc < 11 := by
  have g0 := hP 0 (by omega); have g1 := hP 1 (by omega); have g2 := hP 2 (by omega); have g3 := hP 3 (by omega)
  have g4 := hP 4 (by omega); have g5 := hP 5 (by omega); have g6 := hP 6 (by omega); have g7 := hP 7 (by omega)
  have g8 := hP 8 (by omega); have g9 := hP 9 (by omega); have g10 := hP 10 (by omega)
  rw [fcF_0] at g0; rw [fcF_1] at g1; rw [fcF_2] at g2; rw [fcF_3] at g3; rw [fcF_4] at g4; rw [fcF_5] at g5
  rw [fcF_6] at g6; rw [fcF_7] at g7; rw [fcF_8] at g8; rw [fcF_9] at g9; rw [fcF_10] at g10
  by_cases hov : (s.r 0).saddOverflow (BitVec.ofInt 64 1) = true
  · refine ⟨10, by omega, ?_⟩
    have hN := hov; simp only [show BitVec.ofInt 64 1 = 1#64 from rfl] at hN
    refine ⟨by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, hN], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, hN, κF, liftF], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, hN], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, hN], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, hN], ?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, hN]
  · have hov' : (s.r 0).saddOverflow (BitVec.ofInt 64 1) = false := by simpa using hov
    refine ⟨11, by omega, ?_⟩
    have hc := cmpV_succ _ hov'
    simp only [show BitVec.ofInt 64 1 = 1#64 from rfl] at hov' hc
    have hc' : cmpV (0#64) (s.r 0 + 1#64) = false := hc
    refine ⟨by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hov', hc'], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hov', hc', κF, liftF], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hov', hc'],
      by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hov', hc'], by simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hov', hc'], ?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [exec, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hov', hc']

def s03 : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := fcF.size + 3, lr := 0, stk := [] }

def asEx3 : List SirZT.E := [SirZT.E.op .sub (SirZT.E.call1 0 (SirZT.E.var 0)) (SirZT.E.lit 2), SirZT.E.op .add (SirZT.E.var 1) (SirZT.E.var 0)]
def ΦEx3 : Nat → List (Option Int) → Option Int := leafΦ (fun _ => bodyF)
def bodyEx3 : Array I2 := loopCode novR (fun _ => 0) cEx vEx asEx3 (fcF.size + 3)
def P2Ex3 : Array I2 := fcF ++ #[I2.ret, I2.ret, I2.ret] ++ bodyEx3
def itemsEx3 : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 7, .ins (emb (I.ldr 0 1)), .bL 44, .lab 7, .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 2)), .ins (FI.call 0), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 2)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 9 13)), .bcL (embC .ne) 18, .ins (emb (I.mov 0 10)), .bL 22, .lab 18, .ins (emb (I.subs 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 22, .ins (emb (I.mov 0 9)), .lab 22, .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.mov 9 0)), .ins (emb (I.ldr 10 0)), .ins (emb (I.adds 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 30, .ins (emb (I.mov 0 9)), .lab 30, .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 43, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 43, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 43, .ins (emb (I.movz 0)), .lab 44]

theorem hG_Ex3 : ∀ k x, bodyEx3[k]? = some x → P2Ex3[(fcF.size + 3) + k]? = some x := by
  intro k x h
  have hs : (fcF ++ #[I2.ret, I2.ret, I2.ret]).size = fcF.size + 3 := by simp
  have e1 : P2Ex3[(fcF.size + 3) + k]? = bodyEx3[k]? := by
    simp only [P2Ex3, Array.getElem?_append, hs]
    rw [if_neg (by omega)]
    simp
  rw [e1]; exact h

theorem hP_Ex3 : ∀ (f : Nat) k x, (fcode novR 1 bodyF)[k]? = some x → P2Ex3[0 + k]? = some x := by
  intro f k x h
  have hk : k < fcF.size := by
    have := (Array.getElem?_eq_some_iff.mp h).1; simpa [fcF] using this
  have h' : fcF[k]? = some x := h
  have hs : (fcF ++ #[I2.ret, I2.ret, I2.ret])[k]? = some x := by
    rw [Array.getElem?_append_left hk]; exact h'
  simp only [P2Ex3, Nat.zero_add]
  rw [Array.getElem?_append_left (by simp; omega)]; exact hs

theorem hPF_Ex3 : ∀ i < 11, P2Ex3.getD i I2.ret = fcF.getD i I2.ret := by
  intro i hi
  have hi' : i < fcF.size := by rw [fcF_size]; exact hi
  have e : P2Ex3[i]? = fcF[i]? := by
    simp only [P2Ex3]
    rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left hi']
  simp only [Array.getD_eq_getD_getElem?, e]

theorem ex3_ldom : LDom ΦEx3 (fun _ _ => True) cEx vEx asEx3 3 ρEx := by
  simp (config := {decide := true}) [LDom, vEx, asEx3, Term, ρEx, sem2, envOf, sem, arith, arithInt, clamp, ΦEx3, leafΦ, bodyF, callSem, cEx, ctruth]

theorem hb_F : ∀ f : Nat, ((fun _ => bodyF) f).lits ∧ ((fun _ => bodyF) f).maxVar ≤ (fun _ => 1) f := by
  intro f; simp [bodyF, E.lits, E.maxVar, M]

theorem ex3_reach : ∃ s', Steps2 P2Ex3 s03 s' ∧ s'.pc = (fcF.size + 3) + bodyEx3.size ∧
    s'.r 0 = encode (LΦ ΦEx3 cEx vEx asEx3 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR ΦEx3 (fun _ _ => True)
    (leafΦ_inR (fun _ => bodyF) (fun f => (hb_F f).1)) novR_sound (novR_sound2 _) (fun _ => 0) (fun _ => 1) P2Ex3
    (hcall_leaf novR (fun _ _ => True) novR_sound (fun _ => bodyF) (fun _ => 1) (fun _ => 0) P2Ex3 hb_F hP_Ex3)
    cEx vEx asEx3 (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asEx3])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asEx3])
    (by intro x hx; simp [asEx3] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asEx3, M]) (fcF.size + 3) hG_Ex3
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s03 ex3_ldom rfl
    (fun j hj => by simp [s03])
  exact ⟨s', h1, h2, h3⟩

def callPosOKa (a : Nat) (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call _)), some (.bl t) => decide (t = -((a + j : Nat) : Int)) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

def f03 : FSt := { r := s03.r, m := s03.m, n := false, z := false, c := false, v := false, pc := 0 }

/-- **実例**: 呼び先が実際にコンパイルした関数(`f p = p + 1` の 11 命令)のループ。神託 `κF` は実コードの結果で、
呼び出し時の `x0` についての不変条件は要らない(直線コードの結果は `x0` だけで決まる) -/
theorem loop_example3 : ∃ g, HaltsK κF itemsEx3 f03 g ∧ g.r 0 = encode (LΦ ΦEx3 cEx vEx asEx3 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := ex3_reach
  have hs : (bodyEx3.mapM toLC).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match bodyEx3.mapM toLC with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsEx3 q = true := by
    have : (match bodyEx3.mapM toLC with | some q => labOKbL itemsEx3 q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match bodyEx3.mapM toLC with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOKa (fcF.size + 3) q bodyEx3 = true := by
    have : (match bodyEx3.mapM toLC with | some q => callPosOKa (fcF.size + 3) q bodyEx3 | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyEx3.size := by
    have : (match bodyEx3.mapM toLC with | some q => decide (q.size = bodyEx3.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2Ex3.size = (fcF.size + 3) + q.size := by rw [hsz]; simp [P2Ex3]; omega
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyEx3[j]? = some (.bl t) ∧ t = -(((fcF.size + 3) + j : Nat) : Int) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyEx3[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, this.1, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2Ex3 ((fcF.size + 3) + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex3[(fcF.size + 3) + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex3 s03 s → s.pc = (fcF.size + 3) + j →
      ∃ s'', Steps2 P2Ex3 (step2 (.bl t) s) s'' ∧ s''.pc = (fcF.size + 3) + j + 1 ∧ s''.r 0 = κF id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, ht, _⟩ := hcp j h id he
    have hP' : P2Ex3[(fcF.size + 3) + j]? = some (.bl t') := by
      have hs' : (fcF ++ #[I2.ret, I2.ret, I2.ret]).size = fcF.size + 3 := by simp
      simp only [P2Ex3, Array.getElem?_append, hs']
      rw [if_neg (by omega)]
      simpa using hb
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    have hst : (step2 (.bl t) s).pc = 0 := by
      show (Int.ofNat s.pc + t).toNat = 0
      rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
    have hsz13 : 11 ≤ P2Ex3.size := by rw [hP2]; have := fcF_size; omega
    obtain ⟨n, _, c1, c2, c3, c4, c5, c6⟩ := pF_run P2Ex3 hPF_Ex3 (step2 (.bl t) s) hst
    refine ⟨exec P2Ex3 n (step2 (.bl t) s), steps2_exec P2Ex3 n _ (fun i hi => by have := c6 i hi; omega), ?_, ?_, ?_⟩
    · rw [c1]; simp [step2, hpc]
    · rw [c2]; simp [κF, liftF, step2]; rfl
    · rw [c3]; simp [step2]
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex3[(fcF.size + 3) + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex3 s03 s → s.pc = (fcF.size + 3) + j →
      ∀ s'', Steps2 P2Ex3 (step2 (.bl t) s) s'' → s''.pc = (fcF.size + 3) + j + 1 →
      ∀ u, Steps2 P2Ex3 (step2 (.bl t) s) u → Steps2 P2Ex3 u s'' → u.pc = (fcF.size + 3) + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2Ex3 (fcF.size + 3) q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk κF (fun _ => 1) (fun _ => by decide) (fun _ _ _ h => by simp [κF, h 0 Nat.one_pos]) P2Ex3 bodyEx3 (fcF.size + 3) q hq hG_Ex3 hF s03
    hcall hav hS itemsEx3 hL (autoDL q) hD.1 hD.2 (by simp [s03]) _ s' ⟨h1, by omega, h3⟩ f03 ?_ rfl
  simp [RelX, relS, s03, f03]

#print axioms loop_example3

end SirZBody
