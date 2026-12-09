import SirZLoopZ5
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (27): 3 段の入れ子の呼び先(SirZLoopZ6)

ループが呼ぶ関数 `f`(`cA6`、0 番地)→ `m`(`cB6`、18 番地)→ `n`(`cC6`、36 番地)→ 葉 `h`(`hLeaf`、54 番地)。
`n p = (h p) + 1`、`m p = (n p) + 1`、`f p = (m p) + 1` で `f p = p + 4`(どれもコンパイラの模型の出力、18 命令)。
内側の契約を `innerOK_mixed` で一段ずつ積む(神託は `κ2`・`κ1`・`κS` と一段ごとに `κCK` で包む)。
-/
namespace SirZBody

def cA6 : Array I2 := fcodeG 1 (compileS2 novR 1 (fun _ => 18) 2 0 fE)
def cB6 : Array I2 := fcodeG 1 (compileS2 novR 1 (fun _ => 36) 20 0 fE)
def cC6 : Array I2 := fcodeG 1 (compileS2 novR 1 (fun _ => 54) 38 0 fE)
theorem cA6_size : cA6.size = 18 := by decide +kernel
theorem cB6_size : cB6.size = 18 := by decide +kernel
theorem cC6_size : cC6.size = 18 := by decide +kernel
theorem cA6_chk : calleeChkK cA6 (autoDCK cA6 1) 1 0 idOfN arInN = true := by decide +kernel
theorem cB6_chk : calleeChkK cB6 (autoDCK cB6 1) 1 18 idOfN arInN = true := by decide +kernel
theorem cC6_chk : calleeChkK cC6 (autoDCK cC6 1) 1 36 idOfN arInN = true := by decide +kernel

/-- どの `bl` も 5 番地の `bl 13` だけ -/
def blOnly13 (c : Array I2) : Bool := (List.range c.size).all (fun j => match c.getD j I2.ret with
  | .bl t => decide (j = 5 ∧ t = 13)
  | _ => true)
theorem blOnly13_bl (c : Array I2) (hc : blOnly13 c = true) (j : Nat) (t : Int) (h : c.getD j I2.ret = I2.bl t) : j = 5 ∧ t = 13 := by
  have hj : j < c.size := Classical.byContradiction fun hh => by
    have : c.getD j I2.ret = I2.ret := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    rw [this] at h; cases h
  have := (List.all_eq_true.mp hc) j (List.mem_range.mpr hj)
  rw [h] at this; simpa using this
theorem cA6_bo : blOnly13 cA6 = true := by decide +kernel
theorem cB6_bo : blOnly13 cB6 = true := by decide +kernel
theorem cC6_bo : blOnly13 cC6 = true := by decide +kernel

def κ2 : Nat → FSt → SirZAsm.W := fun _ f => κCK cC6 1 κN idOfN 36 f
def κ1 : Nat → FSt → SirZAsm.W := fun _ f => κCK cB6 1 κ2 idOfN 18 f
theorem κ2_argdep : ∀ id (f g : FSt), (∀ i, i < arInN id → f.r i = g.r i) → κ2 id f = κ2 id g :=
  fun _ f g h => κCK_argdep cC6 1 κN idOfN 36 f g h
theorem κ1_argdep : ∀ id (f g : FSt), (∀ i, i < arInN id → f.r i = g.r i) → κ1 id f = κ1 id g :=
  fun _ f g h => κCK_argdep cB6 1 κ2 idOfN 18 f g h

def tblT6c (o : Nat) : Bool := (List.range 100).all (fun i => decide (κCK cA6 1 κ1 idOfN 0 (gz (o + i)) = encode (some (((o + i : Nat) : Int) + 4))))

theorem tblT6c_0 : tblT6c 0 = true := by decide +kernel
theorem tblT6c_100 : tblT6c 100 = true := by decide +kernel
theorem tblT6c_200 : tblT6c 200 = true := by decide +kernel
theorem tblT6c_300 : tblT6c 300 = true := by decide +kernel
theorem tblT6c_400 : tblT6c 400 = true := by decide +kernel
theorem tblT6c_500 : tblT6c 500 = true := by decide +kernel
theorem tblT6c_600 : tblT6c 600 = true := by decide +kernel
theorem tblT6c_700 : tblT6c 700 = true := by decide +kernel
theorem tblT6c_800 : tblT6c 800 = true := by decide +kernel
theorem tblT6c_900 : tblT6c 900 = true := by decide +kernel
theorem tblT6c_1000 : tblT6c 1000 = true := by decide +kernel
theorem tblT6c_all (k : Nat) (hk : k ≤ 10) : tblT6c (100 * k) = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tblT6c_0
  · exact tblT6c_100
  · exact tblT6c_200
  · exact tblT6c_300
  · exact tblT6c_400
  · exact tblT6c_500
  · exact tblT6c_600
  · exact tblT6c_700
  · exact tblT6c_800
  · exact tblT6c_900
  · exact tblT6c_1000
theorem tblT6_z (z : Nat) (hz : z ≤ 1000) : κCK cA6 1 κ1 idOfN 0 (gz z) = encode (some ((z : Int) + 4)) := by
  have h := (List.all_eq_true.mp (tblT6c_all (z / 100) (by omega))) (z % 100) (List.mem_range.mpr (by omega))
  have e : 100 * (z / 100) + z % 100 = z := by omega
  rw [e] at h
  simpa using h

theorem κCK_cA6_enc (f : FSt) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) (h : f.r 0 = encode (some z)) :
    κCK cA6 1 κ1 idOfN 0 f = encode (some (z + 4)) := by
  have e : κCK cA6 1 κ1 idOfN 0 f = κCK cA6 1 κ1 idOfN 0 (gz z.toNat) := by
    apply κCK_argdep
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [gz, h, Int.toNat_of_nonneg h0]
  rw [e]
  have := tblT6_z z.toNat (by omega)
  simpa [Int.toNat_of_nonneg h0] using this

/-! ## 実例 -/

def asExS : List SirZAsm.E := [SirZAsm.E.op .sub (SirZAsm.E.var 0) (SirZAsm.E.lit 1), SirZAsm.E.op .add (SirZAsm.E.var 1) (SirZAsm.E.call1 0 (SirZAsm.E.var 0))]
def tgtS : Nat → Nat := fun _ => 0
def bodyS : Nat → SirZAsm.E := fun _ => SirZAsm.E.op .add (SirZAsm.E.var 0) (SirZAsm.E.lit 4)
def ΦS : Nat → List (Option Int) → Option Int := leafΦ bodyS
def DomS : Nat → List (Option Int) → Prop := fun _ vs => ∃ z, vs = [some z] ∧ 0 ≤ z ∧ z ≤ 1000
def κS : Nat → FSt → SirZAsm.W := fun _ f => κCK cA6 1 κ1 idOfN 0 f
def bodyExS : Array I2 := loopCode novR tgtS cEx vEx asExS 67
def P2ExS : Array I2 := cA6 ++ cB6 ++ cC6 ++ hLeaf ++ #[I2.ret, I2.ret, I2.ret] ++ bodyExS
def s0S : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := 67, lr := 0, stk := [] }
def f0S : FSt := { r := s0S.r, m := s0S.m, n := false, z := false, c := false, v := false, pc := 0 }
def itemsExS : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 2, .ins (emb (I.ldr 0 1)), .bL 6, .lab 2, .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.movz 13)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.str 0 3)), .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 4)), .ins (emb (I.ldr 0 4)), .ins (FI.call 0), .ins (emb (I.mov 10 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 10 13)), .bcL (embC .ne) 3, .ins (emb (I.mov 0 9)), .bL 4, .lab 3, .ins (emb (I.movz 13)), .ins (emb (I.adds 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .lab 4, .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 5, .ins (emb (I.movz 0)), .lab 6]

theorem P2ExS_size : P2ExS.size = 67 + bodyExS.size := by simp [P2ExS, cA6_size, cB6_size, cC6_size, hLeaf_size]; omega

theorem hG_ExS : ∀ k x, bodyExS[k]? = some x → P2ExS[67 + k]? = some x := by
  intro k x h
  have hs : (cA6 ++ cB6 ++ cC6 ++ hLeaf ++ #[I2.ret, I2.ret, I2.ret]).size = 67 := by simp [cA6_size, cB6_size, cC6_size, hLeaf_size]
  have e1 : P2ExS[67 + k]? = bodyExS[k]? := by
    simp only [P2ExS, Array.getElem?_append, hs]
    rw [if_neg (by omega)]
    simp
  rw [e1]; exact h




theorem embA6_t : (List.range cA6.size).all (fun i => decide (P2ExS.getD (0 + i) I2.ret = cA6.getD i I2.ret)) = true := by decide +kernel
theorem embB6_t : (List.range cB6.size).all (fun i => decide (P2ExS.getD (18 + i) I2.ret = cB6.getD i I2.ret)) = true := by decide +kernel
theorem embC6_t : (List.range cC6.size).all (fun i => decide (P2ExS.getD (36 + i) I2.ret = cC6.getD i I2.ret)) = true := by decide +kernel
theorem embH6_t : (List.range hLeaf.size).all (fun i => decide (P2ExS.getD (54 + i) I2.ret = hLeaf.getD i I2.ret)) = true := by decide +kernel
theorem P2ExS_A (i : Nat) (hi : i < cA6.size) : P2ExS.getD (0 + i) I2.ret = cA6.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embA6_t) i (List.mem_range.mpr hi)
theorem P2ExS_B (i : Nat) (hi : i < cB6.size) : P2ExS.getD (18 + i) I2.ret = cB6.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embB6_t) i (List.mem_range.mpr hi)
theorem P2ExS_C (i : Nat) (hi : i < cC6.size) : P2ExS.getD (36 + i) I2.ret = cC6.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embC6_t) i (List.mem_range.mpr hi)
theorem P2ExS_h (i : Nat) (hi : i < hLeaf.size) : P2ExS.getD (54 + i) I2.ret = hLeaf.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embH6_t) i (List.mem_range.mpr hi)
theorem P2ExS_sz : 54 + hLeaf.size ≤ P2ExS.size := by
  simp [P2ExS, cA6_size, cB6_size, cC6_size, hLeaf_size]; omega

/-- 一番内側 `n`(`cC6`)の呼び(葉 `hLeaf`) -/
theorem PNS_C : InnerOK P2ExS cC6 36 κN idOfN := by
  refine innerOK_of_chk P2ExS cC6 36 κN idOfN (fun _ => (hLeaf, autoDC hLeaf 1, 1)) ?_
  intro j t' hj
  obtain ⟨rfl, rfl⟩ := blOnly13_bl cC6 cC6_bo j t' hj
  have e : (Int.ofNat (36 + 5) + 13).toNat = 54 := by decide
  rw [e]
  exact ⟨hLeaf_chk, fun i hi => P2ExS_h i hi, P2ExS_sz, fun f => by simp [κN, idOfN]⟩
/-- `m`(`cB6`)の呼び(入れ子の `n`) -/
theorem PNS_B : InnerOK P2ExS cB6 18 κ2 idOfN := by
  refine innerOK_mixed P2ExS cB6 18 κ2 idOfN ?_
  intro j t' hj
  obtain ⟨rfl, rfl⟩ := blOnly13_bl cB6 cB6_bo j t' hj
  have e : (Int.ofNat (18 + 5) + 13).toNat = 36 := by decide
  refine Or.inl ⟨cC6, autoDCK cC6 1, 1, arInN, idOfN, κN, 36, e, fun _ f g h => κC_argdep hLeaf 1 f g h,
    calleeChkK_sound _ _ _ _ _ _ cC6_chk, fun i hi => P2ExS_C i hi, by have := P2ExS_sz; simp [cC6_size, hLeaf_size] at *; omega, PNS_C, fun f => ?_⟩
  rfl
/-- `f`(`cA6`)の呼び(入れ子の `m`) -/
theorem PNS_A : InnerOK P2ExS cA6 0 κ1 idOfN := by
  refine innerOK_mixed P2ExS cA6 0 κ1 idOfN ?_
  intro j t' hj
  obtain ⟨rfl, rfl⟩ := blOnly13_bl cA6 cA6_bo j t' hj
  have e : (Int.ofNat (0 + 5) + 13).toNat = 18 := by decide
  refine Or.inl ⟨cB6, autoDCK cB6 1, 1, arInN, idOfN, κ2, 18, e, κ2_argdep,
    calleeChkK_sound _ _ _ _ _ _ cB6_chk, fun i hi => P2ExS_B i hi, by have := P2ExS_sz; simp [cB6_size, hLeaf_size] at *; omega, PNS_B, fun f => ?_⟩
  rfl

theorem ΦS_val (f : Nat) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) : ΦS f [some z] = some (z + 4) := by
  have hM : (3000 : Int) < M := by unfold M; decide
  have e1 : clamp (4 : Int) = some 4 := by simp [clamp]; omega
  have e2 : clamp (z + z) = some (z + z) := by simp [clamp]; omega
  have e3 : clamp (z + 4) = some (z + 4) := by simp [clamp]; omega
  simp [ΦS, leafΦ, bodyS, sem, envOf, arith, arithInt, e1, e2, e3]

theorem hcallS : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgtS f → vs.length = (fun _ => 1) f → (∀ v ∈ vs, ∃ z, v = some z) →
    (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) → DomS f vs →
    ∃ s', Steps2 P2ExS s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (ΦS f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro f vs s hpc hlen hall hin hreg hdom
  obtain ⟨z, rfl, h0, h1⟩ := hdom
  have hr0 : s.r 0 = encode (some z) := by simpa using hreg 0 (by simp)
  obtain ⟨s', a1, a2, a3, a4, a5, a6⟩ := calleeK_entry cA6 (autoDCK cA6 1) 1 arInN idOfN κ1 κ1_argdep P2ExS 0
    (calleeChkK_sound _ _ _ _ _ _ cA6_chk) P2ExS_A (by simp [P2ExS, cA6_size, cB6_size, cC6_size, hLeaf_size]) PNS_A s (by simpa [tgtS] using hpc)
  refine ⟨s', a1, a2, ?_, a4, a5, a6⟩
  rw [a3, κCK_cA6_enc (liftF s) z h0 h1 (by simpa [liftF] using hr0), ΦS_val f z h0 h1]

theorem exS_ldom : LDom ΦS DomS cEx vEx asExS 3 ρEx := by
  have hM := M_big
  simp (config := {decide := true}) [LDom, vEx, asExS, Term, ρEx, sem2, envOf, sem, arith, arithInt, clamp, ΦS, leafΦ, bodyS, DomS, callSem, cmpSem, CmpOp.holds]

theorem hbS : ∀ f : Nat, (bodyS f).lits := by
  intro f; simp [bodyS, E.lits, M]

theorem exS_reach : ∃ s', Steps2 P2ExS s0S s' ∧ s'.pc = 67 + bodyExS.size ∧
    s'.r 0 = encode (LΦ ΦS cEx vEx asExS 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR ΦS DomS
    (leafΦ_inR bodyS hbS) novR_sound (novR_sound2 _) tgtS (fun _ => 1) P2ExS hcallS
    cEx vEx asExS (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asExS])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asExS])
    (by intro x hx; simp [asExS] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asExS, M]) 67 hG_ExS
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s0S exS_ldom rfl
    (fun j hj => by simp [s0S])
  exact ⟨s', h1, h2, h3⟩

def callPosOKS (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call id)), some (.bl t) =>
        decide (id = 0) && decide (t = -((67 + j : Nat) : Int)) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

/-- **実例**: 分岐を持つ呼び先(`p > 0` なら `p`、でなければ niche。11 命令に `bc le`)を呼ぶ末尾呼びループ -/
theorem loop_exampleS : ∃ g, HaltsK κS itemsExS f0S g ∧ g.r 0 = encode (LΦ ΦS cEx vEx asExS 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := exS_reach
  have hs : (toLCs idOfN 67 bodyExS).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idOfN 67 bodyExS with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsExS q = true := by
    have : (match toLCs idOfN 67 bodyExS with | some q => labOKbL itemsExS q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idOfN 67 bodyExS with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOKS q bodyExS = true := by
    have : (match toLCs idOfN 67 bodyExS with | some q => callPosOKS q bodyExS | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyExS.size := by
    have : (match toLCs idOfN 67 bodyExS with | some q => decide (q.size = bodyExS.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2ExS.size = 67 + q.size := by rw [hsz, P2ExS_size]
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyExS[j]? = some (.bl t) ∧
      (id = 0 ∧ t = -((67 + j : Nat) : Int)) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyExS[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, ⟨this.1.1, this.1.2⟩, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2ExS (67 + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2ExS[67 + j]? = some (.bl t) → ∀ s : St, Steps2 P2ExS s0S s → s.pc = 67 + j →
      ∃ s'', Steps2 P2ExS (step2 (.bl t) s) s'' ∧ s''.pc = 67 + j + 1 ∧ s''.r 0 = κS id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, ⟨_, ht⟩, _⟩ := hcp j h id he
    have hP' : P2ExS[67 + j]? = some (.bl t') := by
      have hs' : (cA6 ++ cB6 ++ cC6 ++ hLeaf ++ #[I2.ret, I2.ret, I2.ret]).size = 67 := by simp [cA6_size, cB6_size, cC6_size, hLeaf_size]
      simp only [P2ExS, Array.getElem?_append, hs']
      rw [if_neg (by omega)]
      simpa using hb
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    have hst : (step2 (.bl t) s).pc = 0 := by
      show (Int.ofNat s.pc + t).toNat = 0
      rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
    obtain ⟨s'', a1, a2, a3, a4, -⟩ := calleeK_ok cA6 (autoDCK cA6 1) 1 arInN idOfN κ1 κ1_argdep P2ExS 0
      (calleeChkK_sound _ _ _ _ _ _ cA6_chk) P2ExS_A (by simp [P2ExS, cA6_size, cB6_size, cC6_size, hLeaf_size]) PNS_A s t hst
    exact ⟨s'', a1, by rw [a2, hpc], by simpa [κS] using a3, a4⟩
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2ExS[67 + j]? = some (.bl t) → ∀ s : St, Steps2 P2ExS s0S s → s.pc = 67 + j →
      ∀ s'', Steps2 P2ExS (step2 (.bl t) s) s'' → s''.pc = 67 + j + 1 →
      ∀ u, Steps2 P2ExS (step2 (.bl t) s) u → Steps2 P2ExS u s'' → u.pc = 67 + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2ExS 67 q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk' κS (fun _ => 1) (fun _ => by decide)
    (fun id f g h => by simpa [κS] using κCK_argdep cA6 1 κ1 idOfN 0 f g h) P2ExS 67 q
    (embedL_of_toLCs idOfN P2ExS bodyExS 67 q hq hG_ExS) hF s0S hcall hav hS itemsExS hL (autoDL q) hD.1 hD.2 (by simp [s0S]) _ s'
    ⟨h1, by omega, h3⟩ f0S ?_ rfl
  simp [RelX, relS, s0S, f0S]




#print axioms SirZBody.loop_exampleS
end SirZBody
