import SirZLoopK
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (11): 分岐のある呼び先(SirZLoopL)

呼び先 `p > 0`(`E.cmp .gt p 0`、`p > 0` なら `p`、でなければ niche)をコンパイルした 11 命令は、途中に条件分岐 `bc le` を持つ。
走りきった結果は入口の `x0` だけで決まるが、辿る道は `x0` の符号で 2 通り(9 歩と 10 歩)に分かれる。場合分けして `κG` を示す。
-/
namespace SirZBody

/-- 呼び先 `p > 0` の神託: `x0 ≤ 0` なら niche、でなければ `x0` -/
def κG (f : FSt) : SirZAsm.W := if (f.r 0).toInt ≤ 0 then NICHE else f.r 0

theorem pG_run (C : Array I2) (hc0 : C.getD 0 I2.ret = I2.enter) (hc1 : C.getD 1 I2.ret = I2.base (I.str 0 0))
    (hc2 : C.getD 2 I2.ret = I2.base (I.ldr 9 0)) (hc3 : C.getD 3 I2.ret = I2.base (I.movi 10 0))
    (hc4 : C.getD 4 I2.ret = I2.base (I.cmpR 9 10)) (hc5 : C.getD 5 I2.ret = I2.base (I.bc Cond.le 3))
    (hc6 : C.getD 6 I2.ret = I2.base (I.ldr 0 0)) (hc7 : C.getD 7 I2.ret = I2.base (I.b 2))
    (hc8 : C.getD 8 I2.ret = I2.base (I.movz 0)) (hc9 : C.getD 9 I2.ret = I2.leave) (hc10 : C.getD 10 I2.ret = I2.ret)
    (P : Array I2) (b : Nat) (hP : ∀ i < 11, P.getD (b + i) I2.ret = C.getD i I2.ret) (s : St) (hs : s.pc = b) :
    ∃ n, (exec P n s).pc = s.lr ∧ (exec P n s).r 0 = κG (liftF s) ∧ (exec P n s).m = s.m ∧
    (exec P n s).lr = s.lr ∧ (exec P n s).stk = s.stk ∧ ∀ i < n, (exec P i s).pc < b + 11 := by
  have hP0 : P.getD b I2.ret = C.getD 0 I2.ret := by simpa using hP 0 (by omega)
  obtain ⟨s1, h1⟩ : ∃ s1, s1 = step2 I2.enter s := ⟨_, rfl⟩
  have p1 : s1.pc = b + 1 := by simp [h1, step2, hs]
  obtain ⟨s2, h2⟩ : ∃ s2, s2 = step2 (I2.base (I.str 0 0)) s1 := ⟨_, rfl⟩
  have p2 : s2.pc = b + 2 := by simp [h2, step2, step, p1]
  obtain ⟨s3, h3⟩ : ∃ s3, s3 = step2 (I2.base (I.ldr 9 0)) s2 := ⟨_, rfl⟩
  have p3 : s3.pc = b + 3 := by simp [h3, step2, step, p2, St.set]
  obtain ⟨s4, h4⟩ : ∃ s4, s4 = step2 (I2.base (I.movi 10 0)) s3 := ⟨_, rfl⟩
  have p4 : s4.pc = b + 4 := by simp [h4, step2, step, p3, St.set]
  obtain ⟨s5, h5⟩ : ∃ s5, s5 = step2 (I2.base (I.cmpR 9 10)) s4 := ⟨_, rfl⟩
  have p5 : s5.pc = b + 5 := by simp [h5, step2, step, p4, St.set, St.flagsSub]
  have x0 : exec P 0 s = s := rfl
  have x1 : exec P 1 s = s1 := by rw [exec_succ', x0, hs, hP0, hc0, h1]
  have x2 : exec P 2 s = s2 := by rw [exec_succ', x1, p1, hP 1 (by omega), hc1, h2]
  have x3 : exec P 3 s = s3 := by rw [exec_succ', x2, p2, hP 2 (by omega), hc2, h3]
  have x4 : exec P 4 s = s4 := by rw [exec_succ', x3, p3, hP 3 (by omega), hc3, h4]
  have x5 : exec P 5 s = s5 := by rw [exec_succ', x4, p4, hP 4 (by omega), hc4, h5]
  have k5 : s5.stk = (s.m, s.lr) :: s.stk := by simp [h5, h4, h3, h2, h1, step2, step, St.set, St.flagsSub]
  have l5 : s5.lr = s.lr := by simp [h5, h4, h3, h2, h1, step2, step, St.set, St.flagsSub]
  have r5 : s5.r 0 = s.r 0 := by simp [h5, h4, h3, h2, h1, step2, step, St.set, St.flagsSub]
  have m5 : s5.m = fun i => if i = 0 then s.r 0 else 0 := by
    simp [h5, h4, h3, h2, h1, step2, step, St.set, St.flagsSub]
  have hcond : Cond.le.holds s5 = decide ((s.r 0).toInt ≤ 0) := by
    have : s5 = (({ s4 with pc := s4.pc + 1 } : St).flagsSub (s4.r 9) (s4.r 10)) := by
      rw [h5]; rfl
    rw [this, holds_pc, hold_le]
    have h9 : s4.r 9 = s.r 0 := by simp [h4, h3, h2, h1, step2, step, St.set]
    have h10 : s4.r 10 = 0 := by simp [h4, step2, step, St.set]
    rw [h9, h10]; simp
  obtain ⟨s6, h6⟩ : ∃ s6, s6 = step2 (I2.base (I.bc Cond.le 3)) s5 := ⟨_, rfl⟩
  have x6 : exec P 6 s = s6 := by rw [exec_succ', x5, p5, hP 5 (by omega), hc5, h6]
  by_cases hle : (s.r 0).toInt ≤ 0
  · have hh : Cond.le.holds s5 = true := by rw [hcond]; simpa using hle
    have p6 : s6.pc = b + 8 := by simp [h6, step2, step, hh, p5]
    obtain ⟨s7, h7⟩ : ∃ s7, s7 = step2 (I2.base (I.movz 0)) s6 := ⟨_, rfl⟩
    have p7 : s7.pc = b + 9 := by simp [h7, step2, step, p6, St.set]
    obtain ⟨s8, h8⟩ : ∃ s8, s8 = step2 I2.leave s7 := ⟨_, rfl⟩
    have k7 : s7.stk = (s.m, s.lr) :: s.stk := by simp [h7, h6, step2, step, hh, St.set, k5]
    have p8 : s8.pc = b + 10 := by simp [h8, step2, p7, k7]
    have x7 : exec P 7 s = s7 := by rw [exec_succ', x6, p6, hP 8 (by omega), hc8, h7]
    have x8 : exec P 8 s = s8 := by rw [exec_succ', x7, p7, hP 9 (by omega), hc9, h8]
    have x9 : exec P 9 s = step2 I2.ret s8 := by rw [exec_succ', x8, p8, hP 10 (by omega), hc10]
    refine ⟨9, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [x9]; simp [k5, l5, r5, m5, step2, h8, k7, step2, h7, h6, hh, step, St.set, l5]
    · rw [x9]; simp [k5, l5, r5, m5, step2, h8, k7, h7, h6, hh, step, St.set, κG, liftF, hle, NICHE]
    · rw [x9]; simp [k5, l5, r5, m5, step2, h8, k7, h7, h6, hh, step, St.set]
    · rw [x9]; simp [k5, l5, r5, m5, step2, h8, k7, h7, h6, hh, step, St.set]
    · rw [x9]; simp [k5, l5, r5, m5, step2, h8, k7, h7, h6, hh, step, St.set]
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [x0, hs]
      · simp [x1, p1]
      · simp [x2, p2]
      · simp [x3, p3]
      · simp [x4, p4]
      · simp [x5, p5]
      · simp [x6, p6]
      · simp [x7, p7]
      · simp [x8, p8]
  · have hh : Cond.le.holds s5 = false := by rw [hcond]; simpa using hle
    have p6 : s6.pc = b + 6 := by simp [h6, step2, step, hh, p5]
    obtain ⟨s7, h7⟩ : ∃ s7, s7 = step2 (I2.base (I.ldr 0 0)) s6 := ⟨_, rfl⟩
    have p7 : s7.pc = b + 7 := by simp [h7, step2, step, p6, St.set]
    obtain ⟨s8, h8⟩ : ∃ s8, s8 = step2 (I2.base (I.b 2)) s7 := ⟨_, rfl⟩
    have p8 : s8.pc = b + 9 := by simp [h8, step2, step, p7]
    obtain ⟨s9, h9⟩ : ∃ s9, s9 = step2 I2.leave s8 := ⟨_, rfl⟩
    have k8 : s8.stk = (s.m, s.lr) :: s.stk := by simp [h8, h7, h6, step2, step, hh, St.set, k5]
    have p9 : s9.pc = b + 10 := by simp [h9, step2, p8, k8]
    have x7 : exec P 7 s = s7 := by rw [exec_succ', x6, p6, hP 6 (by omega), hc6, h7]
    have x8 : exec P 8 s = s8 := by rw [exec_succ', x7, p7, hP 7 (by omega), hc7, h8]
    have x9 : exec P 9 s = s9 := by rw [exec_succ', x8, p8, hP 9 (by omega), hc9, h9]
    have x10 : exec P 10 s = step2 I2.ret s9 := by rw [exec_succ', x9, p9, hP 10 (by omega), hc10]
    refine ⟨10, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [x10]; simp [k5, l5, r5, m5, step2, h9, k8, h8, h7, h6, hh, step, St.set, l5]
    · rw [x10]; simp [k5, l5, r5, m5, step2, h9, k8, h8, h7, h6, hh, step, St.set, κG, liftF, hle, m5, r5]
    · rw [x10]; simp [k5, l5, r5, m5, step2, h9, k8, h8, h7, h6, hh, step, St.set]
    · rw [x10]; simp [k5, l5, r5, m5, step2, h9, k8, h8, h7, h6, hh, step, St.set]
    · rw [x10]; simp [k5, l5, r5, m5, step2, h9, k8, h8, h7, h6, hh, step, St.set]
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- 呼び先 `p > 0`(11 命令、番地 `b`)への `bl` の結果: 戻り先に着き、`x0 = κG`、`m` は元のまま。道は `x0` の符号で 2 通り -/
theorem calleeG_ok (C : Array I2) (hc0 : C.getD 0 I2.ret = I2.enter) (hc1 : C.getD 1 I2.ret = I2.base (I.str 0 0))
    (hc2 : C.getD 2 I2.ret = I2.base (I.ldr 9 0)) (hc3 : C.getD 3 I2.ret = I2.base (I.movi 10 0))
    (hc4 : C.getD 4 I2.ret = I2.base (I.cmpR 9 10)) (hc5 : C.getD 5 I2.ret = I2.base (I.bc Cond.le 3))
    (hc6 : C.getD 6 I2.ret = I2.base (I.ldr 0 0)) (hc7 : C.getD 7 I2.ret = I2.base (I.b 2))
    (hc8 : C.getD 8 I2.ret = I2.base (I.movz 0)) (hc9 : C.getD 9 I2.ret = I2.leave) (hc10 : C.getD 10 I2.ret = I2.ret)
    (P : Array I2) (b : Nat) (hP : ∀ i < 11, P.getD (b + i) I2.ret = C.getD i I2.ret) (hsz : b + 11 ≤ P.size)
    (s : St) (t : Int) (hst : (step2 (.bl t) s).pc = b) :
    ∃ s'', Steps2 P (step2 (.bl t) s) s'' ∧ s''.pc = s.pc + 1 ∧ s''.r 0 = κG (liftF s) ∧ s''.m = s.m := by
  obtain ⟨n, c1, c2, c3, c4, c5, c6⟩ := pG_run C hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 P b hP _ hst
  refine ⟨exec P n (step2 (.bl t) s), steps2_exec P n _ (fun i hi => by have := c6 i hi; omega), ?_, ?_, ?_⟩
  · rw [c1]; simp [step2]
  · rw [c2]; simp [κG, liftF, step2]; rfl
  · rw [c3]; simp [step2]

def fcG : Array I2 := fcode novR 1 (SirZAsm.E.cmp .gt (SirZAsm.E.var 0) (SirZAsm.E.lit 0))
theorem fcG_size : fcG.size = 11 := by decide +kernel
theorem fcG_0 : fcG.getD 0 I2.ret = I2.enter := by decide +kernel
theorem fcG_1 : fcG.getD 1 I2.ret = I2.base (I.str 0 0) := by decide +kernel
theorem fcG_2 : fcG.getD 2 I2.ret = I2.base (I.ldr 9 0) := by decide +kernel
theorem fcG_3 : fcG.getD 3 I2.ret = I2.base (I.movi 10 0) := by decide +kernel
theorem fcG_4 : fcG.getD 4 I2.ret = I2.base (I.cmpR 9 10) := by decide +kernel
theorem fcG_5 : fcG.getD 5 I2.ret = I2.base (I.bc Cond.le 3) := by decide +kernel
theorem fcG_6 : fcG.getD 6 I2.ret = I2.base (I.ldr 0 0) := by decide +kernel
theorem fcG_7 : fcG.getD 7 I2.ret = I2.base (I.b 2) := by decide +kernel
theorem fcG_8 : fcG.getD 8 I2.ret = I2.base (I.movz 0) := by decide +kernel
theorem fcG_9 : fcG.getD 9 I2.ret = I2.leave := by decide +kernel
theorem fcG_10 : fcG.getD 10 I2.ret = I2.ret := by decide +kernel

def asEx5 : List SirZAsm.E := [SirZAsm.E.op .sub (SirZAsm.E.call1 0 (SirZAsm.E.var 0)) (SirZAsm.E.lit 1), SirZAsm.E.op .add (SirZAsm.E.var 1) (SirZAsm.E.var 0)]
def tgt5 : Nat → Nat := fun _ => 0
def bodyG : SirZAsm.E := SirZAsm.E.cmp .gt (SirZAsm.E.var 0) (SirZAsm.E.lit 0)
def body5 : Nat → SirZAsm.E := fun _ => bodyG
def Φ5 : Nat → List (Option Int) → Option Int := leafΦ body5
def idOf5 : Nat → Nat := fun _ => 0
def κ5 : Nat → FSt → SirZAsm.W := fun _ f => κG f
def bodyEx5 : Array I2 := loopCode novR tgt5 cEx vEx asEx5 14
def P2Ex5 : Array I2 := fcG ++ #[I2.ret, I2.ret, I2.ret] ++ bodyEx5
def s05 : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := 14, lr := 0, stk := [] }
def f05 : FSt := { r := s05.r, m := s05.m, n := false, z := false, c := false, v := false, pc := 0 }
def itemsEx5 : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 2, .ins (emb (I.ldr 0 1)), .bL 6, .lab 2, .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 2)), .ins (FI.call 0), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 9 13)), .bcL (embC .ne) 3, .ins (emb (I.mov 0 10)), .bL 4, .lab 3, .ins (emb (I.movz 13)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .lab 4, .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.mov 9 0)), .ins (emb (I.ldr 10 0)), .ins (emb (I.movz 13)), .ins (emb (I.adds 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 5, .ins (emb (I.movz 0)), .lab 6]

theorem P2Ex5_size : P2Ex5.size = 14 + bodyEx5.size := by simp [P2Ex5, fcG_size]; omega

theorem P2Ex5_getD_G (i : Nat) (hi : i < 11) : P2Ex5.getD (0 + i) I2.ret = fcG.getD i I2.ret := by
  have hi' : i < fcG.size := by rw [fcG_size]; exact hi
  have e : P2Ex5[0 + i]? = fcG[i]? := by
    simp only [P2Ex5, Nat.zero_add]
    rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left hi']
  simp only [Array.getD_eq_getD_getElem?, e]

theorem hG_Ex5 : ∀ k x, bodyEx5[k]? = some x → P2Ex5[14 + k]? = some x := by
  intro k x h
  have hs : (fcG ++ #[I2.ret, I2.ret, I2.ret]).size = 14 := by simp [fcG_size]
  have e1 : P2Ex5[14 + k]? = bodyEx5[k]? := by
    simp only [P2Ex5, Array.getElem?_append, hs]
    rw [if_neg (by omega)]
    simp
  rw [e1]; exact h

theorem hb_5 : ∀ f : Nat, (body5 f).lits ∧ (body5 f).maxVar ≤ (fun _ => 1) f := by
  intro f; simp [body5, bodyG, E.lits, E.maxVar, M]

theorem hP_5 : ∀ (f : Nat) k x, (fcode novR ((fun _ => 1) f) (body5 f))[k]? = some x → P2Ex5[tgt5 f + k]? = some x := by
  intro f k x h
  simp only [body5, tgt5, Nat.zero_add] at h ⊢
  have hk : k < fcG.size := by
    have := (Array.getElem?_eq_some_iff.mp h).1; simpa [fcG, bodyG] using this
  have h' : fcG[k]? = some x := h
  simp only [P2Ex5]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left hk]; exact h'

theorem ex5_ldom : LDom Φ5 (fun _ _ => True) cEx vEx asEx5 3 ρEx := by
  simp (config := {decide := true}) [LDom, vEx, asEx5, Term, ρEx, sem2, envOf, sem, arith, arithInt, clamp, Φ5, leafΦ, body5, bodyG, callSem, cmpSem, CmpOp.holds]

theorem ex5_reach : ∃ s', Steps2 P2Ex5 s05 s' ∧ s'.pc = 14 + bodyEx5.size ∧
    s'.r 0 = encode (LΦ Φ5 cEx vEx asEx5 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR Φ5 (fun _ _ => True)
    (leafΦ_inR body5 (fun f => (hb_5 f).1)) novR_sound (novR_sound2 _) tgt5 (fun _ => 1) P2Ex5
    (hcall_leaf novR (fun _ _ => True) novR_sound body5 (fun _ => 1) tgt5 P2Ex5 hb_5 hP_5)
    cEx vEx asEx5 (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asEx5])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asEx5])
    (by intro x hx; simp [asEx5] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asEx5, M]) 14 hG_Ex5
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s05 ex5_ldom rfl
    (fun j hj => by simp [s05])
  exact ⟨s', h1, h2, h3⟩

def callPosOK5 (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call id)), some (.bl t) =>
        decide (id = 0) && decide (t = -((14 + j : Nat) : Int)) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

/-- **実例**: 分岐を持つ呼び先(`p > 0` なら `p`、でなければ niche。11 命令に `bc le`)を呼ぶ末尾呼びループ -/
theorem loop_example5 : ∃ g, HaltsK κ5 itemsEx5 f05 g ∧ g.r 0 = encode (LΦ Φ5 cEx vEx asEx5 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := ex5_reach
  have hs : (toLCs idOf5 14 bodyEx5).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idOf5 14 bodyEx5 with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsEx5 q = true := by
    have : (match toLCs idOf5 14 bodyEx5 with | some q => labOKbL itemsEx5 q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idOf5 14 bodyEx5 with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOK5 q bodyEx5 = true := by
    have : (match toLCs idOf5 14 bodyEx5 with | some q => callPosOK5 q bodyEx5 | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyEx5.size := by
    have : (match toLCs idOf5 14 bodyEx5 with | some q => decide (q.size = bodyEx5.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2Ex5.size = 14 + q.size := by rw [hsz, P2Ex5_size]
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyEx5[j]? = some (.bl t) ∧
      (id = 0 ∧ t = -((14 + j : Nat) : Int)) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyEx5[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, ⟨this.1.1, this.1.2⟩, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2Ex5 (14 + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex5[14 + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex5 s05 s → s.pc = 14 + j →
      ∃ s'', Steps2 P2Ex5 (step2 (.bl t) s) s'' ∧ s''.pc = 14 + j + 1 ∧ s''.r 0 = κ5 id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, ⟨_, ht⟩, _⟩ := hcp j h id he
    have hP' : P2Ex5[14 + j]? = some (.bl t') := by
      have hs' : (fcG ++ #[I2.ret, I2.ret, I2.ret]).size = 14 := by simp [fcG_size]
      simp only [P2Ex5, Array.getElem?_append, hs']
      rw [if_neg (by omega)]
      simpa using hb
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    have hst : (step2 (.bl t) s).pc = 0 := by
      show (Int.ofNat s.pc + t).toNat = 0
      rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
    obtain ⟨s'', a1, a2, a3, a4⟩ := calleeG_ok fcG fcG_0 fcG_1 fcG_2 fcG_3 fcG_4 fcG_5 fcG_6 fcG_7 fcG_8 fcG_9 fcG_10
      P2Ex5 0 P2Ex5_getD_G (by rw [hP2]; omega) s t hst
    exact ⟨s'', a1, by rw [a2, hpc], by simpa [κ5] using a3, a4⟩
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex5[14 + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex5 s05 s → s.pc = 14 + j →
      ∀ s'', Steps2 P2Ex5 (step2 (.bl t) s) s'' → s''.pc = 14 + j + 1 →
      ∀ u, Steps2 P2Ex5 (step2 (.bl t) s) u → Steps2 P2Ex5 u s'' → u.pc = 14 + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2Ex5 14 q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk' κ5 (fun _ => 1) (fun _ => by decide)
    (fun id f g h => by simp [κ5, κG, h 0 Nat.one_pos]) P2Ex5 14 q
    (embedL_of_toLCs idOf5 P2Ex5 bodyEx5 14 q hq hG_Ex5) hF s05 hcall hav hS itemsEx5 hL (autoDL q) hD.1 hD.2 (by simp [s05]) _ s'
    ⟨h1, by omega, h3⟩ f05 ?_ rfl
  simp [RelX, relS, s05, f05]

#print axioms loop_example5

end SirZBody
