import SirZLoopH
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (8): 呼び先が実際にコンパイルした関数のループ(SirZLoopI)

`f p = p + 1`(コードは `fcode novR 1 body` の 10 命令、番地 0 から)を呼ぶ。直線コードなので、入口の `x0` が何であっても(整数の符号化かどうかを問わず)
走りきった結果は `x0` の値だけで決まり、神託 `κF` を実コードから定義できる。呼び出し時の状態についての不変条件は要らない。
-/
namespace SirZBody

deriving instance DecidableEq for I
deriving instance DecidableEq for I2

def bodyF : SirZAsm.E := SirZAsm.E.op .add (SirZAsm.E.var 0) (SirZAsm.E.lit 1)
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
def κF : Nat → FSt → SirZAsm.W := fun _ f =>
  if (f.r 0).saddOverflow (BitVec.ofInt 64 1) then NICHE else f.r 0 + BitVec.ofInt 64 1

theorem fcF_size : fcF.size = 10 := by decide +kernel

theorem fcF_0 : fcF.getD 0 I2.ret = I2.enter := by decide +kernel
theorem fcF_1 : fcF.getD 1 I2.ret = I2.base (I.str 0 0) := by decide +kernel
theorem fcF_2 : fcF.getD 2 I2.ret = I2.base (I.ldr 0 0) := by decide +kernel
theorem fcF_3 : fcF.getD 3 I2.ret = I2.base (I.mov 9 0) := by decide +kernel
theorem fcF_4 : fcF.getD 4 I2.ret = I2.base (I.movi 10 1) := by decide +kernel
theorem fcF_5 : fcF.getD 5 I2.ret = I2.base (I.movz 13) := by decide +kernel
theorem fcF_6 : fcF.getD 6 I2.ret = I2.base (I.adds 9 9 10) := by decide +kernel
theorem fcF_7 : fcF.getD 7 I2.ret = I2.base (I.csel 0 13 9 Cond.vs) := by decide +kernel
theorem fcF_8 : fcF.getD 8 I2.ret = I2.leave := by decide +kernel
theorem fcF_9 : fcF.getD 9 I2.ret = I2.ret := by decide +kernel

theorem exec_step (p : Array I2) (n : Nat) (s : St) (i : I2) (h : p.getD s.pc I2.ret = i) :
    exec p (n + 1) s = exec p n (step2 i s) := by
  simp [exec, h]

theorem exec_succ' (p : Array I2) : ∀ (n : Nat) (s : St), exec p (n + 1) s = step2 (p.getD (exec p n s).pc I2.ret) (exec p n s) := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; rw [exec, ih (step2 (p.getD s.pc I2.ret) s)]; rfl

theorem pF_run (P : Array I2) (hP : ∀ i < 10, P.getD i I2.ret = fcF.getD i I2.ret) (s : St) (hs : s.pc = 0) :
    (exec P 10 s).pc = s.lr ∧ (exec P 10 s).r 0 = κF 0 (liftF s) ∧ (exec P 10 s).m = s.m ∧
    (exec P 10 s).lr = s.lr ∧ (exec P 10 s).stk = s.stk ∧ ∀ i < 10, (exec P i s).pc = i := by
  obtain ⟨s1, h1⟩ : ∃ s1, s1 = step2 I2.enter s := ⟨_, rfl⟩
  have p1 : s1.pc = 1 := by simp [h1, step2, hs]
  obtain ⟨s2, h2⟩ : ∃ s2, s2 = step2 (I2.base (I.str 0 0)) s1 := ⟨_, rfl⟩
  have p2 : s2.pc = 2 := by simp [h2, step2, step, p1]
  obtain ⟨s3, h3⟩ : ∃ s3, s3 = step2 (I2.base (I.ldr 0 0)) s2 := ⟨_, rfl⟩
  have p3 : s3.pc = 3 := by simp [h3, step2, step, p2, St.set]
  obtain ⟨s4, h4⟩ : ∃ s4, s4 = step2 (I2.base (I.mov 9 0)) s3 := ⟨_, rfl⟩
  have p4 : s4.pc = 4 := by simp [h4, step2, step, p3, St.set]
  obtain ⟨s5, h5⟩ : ∃ s5, s5 = step2 (I2.base (I.movi 10 1)) s4 := ⟨_, rfl⟩
  have p5 : s5.pc = 5 := by simp [h5, step2, step, p4, St.set]
  obtain ⟨s6, h6⟩ : ∃ s6, s6 = step2 (I2.base (I.movz 13)) s5 := ⟨_, rfl⟩
  have p6 : s6.pc = 6 := by simp [h6, step2, step, p5, St.set]
  obtain ⟨s7, h7⟩ : ∃ s7, s7 = step2 (I2.base (I.adds 9 9 10)) s6 := ⟨_, rfl⟩
  have p7 : s7.pc = 7 := by simp [h7, step2, step, p6, St.set]
  obtain ⟨s8, h8⟩ : ∃ s8, s8 = step2 (I2.base (I.csel 0 13 9 Cond.vs)) s7 := ⟨_, rfl⟩
  have p8 : s8.pc = 8 := by simp [h8, step2, step, p7, St.set]
  obtain ⟨s9, h9⟩ : ∃ s9, s9 = step2 I2.leave s8 := ⟨_, rfl⟩
  have k8 : s8.stk = (s.m, s.lr) :: s.stk := by simp [h8, h7, h6, h5, h4, h3, h2, h1, step2, step, St.set]
  have p9 : s9.pc = 9 := by simp [h9, step2, p8, k8]
  have e : exec P 10 s = step2 I2.ret s9 := by
    rw [exec_step P 9 s I2.enter (by rw [hs, hP 0 (by omega)]; exact fcF_0), ← h1,
      exec_step P 8 s1 (I2.base (I.str 0 0)) (by rw [p1, hP 1 (by omega)]; exact fcF_1), ← h2,
      exec_step P 7 s2 (I2.base (I.ldr 0 0)) (by rw [p2, hP 2 (by omega)]; exact fcF_2), ← h3,
      exec_step P 6 s3 (I2.base (I.mov 9 0)) (by rw [p3, hP 3 (by omega)]; exact fcF_3), ← h4,
      exec_step P 5 s4 (I2.base (I.movi 10 1)) (by rw [p4, hP 4 (by omega)]; exact fcF_4), ← h5,
      exec_step P 4 s5 (I2.base (I.movz 13)) (by rw [p5, hP 5 (by omega)]; exact fcF_5), ← h6,
      exec_step P 3 s6 (I2.base (I.adds 9 9 10)) (by rw [p6, hP 6 (by omega)]; exact fcF_6), ← h7,
      exec_step P 2 s7 (I2.base (I.csel 0 13 9 Cond.vs)) (by rw [p7, hP 7 (by omega)]; exact fcF_7), ← h8,
      exec_step P 1 s8 I2.leave (by rw [p8, hP 8 (by omega)]; exact fcF_8), ← h9,
      exec_step P 0 s9 I2.ret (by rw [p9, hP 9 (by omega)]; exact fcF_9)]
    rfl
  have r9 : s9.r 0 = κF 0 (liftF s) := by
    simp [h9, k8, step2, h8, h7, h6, h5, h4, h3, h2, h1, step, St.set, κF, liftF, Cond.holds]
    rfl
  have m9 : s9.m = s.m := by simp [h9, k8, step2]
  have l9 : s9.lr = s.lr := by simp [h9, k8, step2]
  have k9 : s9.stk = s.stk := by simp [h9, k8, step2]
  have x0 : exec P 0 s = s := rfl
  have x1 : exec P 1 s = s1 := by rw [exec_succ', x0, hs, hP 0 (by omega), fcF_0, h1]
  have x2 : exec P 2 s = s2 := by rw [exec_succ', x1, p1, hP 1 (by omega), fcF_1, h2]
  have x3 : exec P 3 s = s3 := by rw [exec_succ', x2, p2, hP 2 (by omega), fcF_2, h3]
  have x4 : exec P 4 s = s4 := by rw [exec_succ', x3, p3, hP 3 (by omega), fcF_3, h4]
  have x5 : exec P 5 s = s5 := by rw [exec_succ', x4, p4, hP 4 (by omega), fcF_4, h5]
  have x6 : exec P 6 s = s6 := by rw [exec_succ', x5, p5, hP 5 (by omega), fcF_5, h6]
  have x7 : exec P 7 s = s7 := by rw [exec_succ', x6, p6, hP 6 (by omega), fcF_6, h7]
  have x8 : exec P 8 s = s8 := by rw [exec_succ', x7, p7, hP 7 (by omega), fcF_7, h8]
  have x9 : exec P 9 s = s9 := by rw [exec_succ', x8, p8, hP 8 (by omega), fcF_8, h9]
  rw [e]
  refine ⟨by simp [step2, p9, r9, m9, l9, k9], by simp [step2, p9, r9, m9, l9, k9], by simp [step2, p9, r9, m9, l9, k9], by simp [step2, p9, r9, m9, l9, k9], by simp [step2, p9, r9, m9, l9, k9], ?_⟩
  intro i hi
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [x0, hs]
  · simp [x1, p1]
  · simp [x2, p2]
  · simp [x3, p3]
  · simp [x4, p4]
  · simp [x5, p5]
  · simp [x6, p6]
  · simp [x7, p7]
  · simp [x8, p8]
  · simp [x9, p9]

def s03 : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := fcF.size + 3, lr := 0, stk := [] }

def asEx3 : List SirZAsm.E := [SirZAsm.E.op .sub (SirZAsm.E.call1 0 (SirZAsm.E.var 0)) (SirZAsm.E.lit 2), SirZAsm.E.op .add (SirZAsm.E.var 1) (SirZAsm.E.var 0)]
def ΦEx3 : Nat → List (Option Int) → Option Int := leafΦ (fun _ => bodyF)
def bodyEx3 : Array I2 := loopCode novR (fun _ => 0) cEx vEx asEx3 (fcF.size + 3)
def P2Ex3 : Array I2 := fcF ++ #[I2.ret, I2.ret, I2.ret] ++ bodyEx3
def itemsEx3 : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 2, .ins (emb (I.ldr 0 1)), .bL 6, .lab 2, .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 2)), .ins (FI.call 0), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 2)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 9 13)), .bcL (embC .ne) 3, .ins (emb (I.mov 0 10)), .bL 4, .lab 3, .ins (emb (I.movz 13)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .lab 4, .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.mov 9 0)), .ins (emb (I.ldr 10 0)), .ins (emb (I.movz 13)), .ins (emb (I.adds 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 5, .ins (emb (I.movz 0)), .lab 6]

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

theorem hPF_Ex3 : ∀ i < 10, P2Ex3.getD i I2.ret = fcF.getD i I2.ret := by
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

/-- **実例**: 呼び先が実際にコンパイルした関数(`f p = p + 1` の 10 命令)のループ。神託 `κF` は実コードの結果で、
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
    have hsz13 : 10 ≤ P2Ex3.size := by rw [hP2]; have := fcF_size; omega
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := pF_run P2Ex3 hPF_Ex3 (step2 (.bl t) s) hst
    refine ⟨exec P2Ex3 10 (step2 (.bl t) s), steps2_exec P2Ex3 10 _ (fun i hi => by rw [c6 i hi]; omega), ?_, ?_, ?_⟩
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
