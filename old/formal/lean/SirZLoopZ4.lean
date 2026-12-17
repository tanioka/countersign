import SirZLoopZ
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (25): 呼び先が引数の個数の違う葉を呼ぶ(SirZLoopZ4)

ループが呼ぶ関数 `f`(`cTopM44`、0 番地)が、引数 1 個の葉 `h p = p + 1`(`hLeaf`、28 番地)と引数 2 個の葉 `k p q = p + q`(`fcP`、38 番地)を呼ぶ:
`f p = (h p) + (k p 5) = 2p + 6`(コンパイラの模型 `fcodeG 1 (compileS2 …)` の出力)。呼びの行き先から番号への `idOfM4` と、番号ごとの引数の個数 `arIn4`(0 は 1 個、他は 2 個)、番号ごとの葉の神託 `κI44`。
-/
namespace SirZBody

def fE4 : SirZAsm.E := SirZAsm.E.op .add (SirZAsm.E.call1 0 (SirZAsm.E.var 0)) (SirZAsm.E.call2 1 (SirZAsm.E.var 0) (SirZAsm.E.lit 5))
def cTop04 (A B : Nat) : Array I2 := fcodeG 1 (compileS2 novR 1 (fun i => if i = 0 then A else B) 2 0 fE4)
/-- 外側の呼び先: 呼び先 `h`・`k` は自分の直後に並べる(28・38 番地) -/
def cTopM4 : Array I2 := cTop04 ((cTop04 0 0).size) ((cTop04 0 0).size + hLeaf.size)
theorem cTopM4_size : cTopM4.size = 28 := by decide +kernel
def idOfM4 : Nat → Nat := fun a => if a = 28 then 0 else 1
def arIn4 : Nat → Nat := fun i => if i = 0 then 1 else 2
/-- 呼び先の番号ごとの神託: 0 は `h`、それ以外は `k` -/
def κI4 : Nat → FSt → SirZAsm.W := fun i f => if i = 0 then κC hLeaf 1 f else κC fcP 2 f
theorem κI44_argdep : ∀ id (f g : FSt), (∀ i, i < arIn4 id → f.r i = g.r i) → κI4 id f = κI4 id g := by
  intro id f g h
  simp only [κI4]
  split
  · rename_i hid; exact κC_argdep hLeaf 1 f g (fun i hi => h i (by simp [arIn4, hid]; omega))
  · rename_i hid; exact κC_argdep fcP 2 f g (fun i hi => h i (by simp [arIn4, hid]; omega))
theorem cTopM4_chk : calleeChkK cTopM4 (autoDCK cTopM4 1) 1 0 idOfM4 arIn4 = true := by decide +kernel

def blOnly4 : Bool := (List.range 28).all (fun j => match cTopM4.getD j I2.ret with
  | .bl t => decide ((j = 5 ∧ t = 23) ∨ (j = 11 ∧ t = 27))
  | _ => true)
theorem blOnly4_t : blOnly4 = true := by decide +kernel
theorem cTopM4_bl (j : Nat) (t : Int) (h : cTopM4.getD j I2.ret = I2.bl t) : (j = 5 ∧ t = 23) ∨ (j = 11 ∧ t = 27) := by
  have hj : j < 28 := Classical.byContradiction fun hh => by
    have : cTopM4.getD j I2.ret = I2.ret := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [cTopM4_size]; omega)]; rfl
    rw [this] at h; cases h
  have := (List.all_eq_true.mp blOnly4_t) j (List.mem_range.mpr hj)
  rw [h] at this; simpa using this

def tblT4c (o : Nat) : Bool := (List.range 100).all (fun i => decide (κCK cTopM4 1 κI4 idOfM4 0 (gz (o + i)) = encode (some (((o + i : Nat) : Int) + ((o + i : Nat) : Int) + 6))))

theorem tblT4c_0 : tblT4c 0 = true := by decide +kernel
theorem tblT4c_100 : tblT4c 100 = true := by decide +kernel
theorem tblT4c_200 : tblT4c 200 = true := by decide +kernel
theorem tblT4c_300 : tblT4c 300 = true := by decide +kernel
theorem tblT4c_400 : tblT4c 400 = true := by decide +kernel
theorem tblT4c_500 : tblT4c 500 = true := by decide +kernel
theorem tblT4c_600 : tblT4c 600 = true := by decide +kernel
theorem tblT4c_700 : tblT4c 700 = true := by decide +kernel
theorem tblT4c_800 : tblT4c 800 = true := by decide +kernel
theorem tblT4c_900 : tblT4c 900 = true := by decide +kernel
theorem tblT4c_1000 : tblT4c 1000 = true := by decide +kernel
theorem tblT4c_all (k : Nat) (hk : k ≤ 10) : tblT4c (100 * k) = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tblT4c_0
  · exact tblT4c_100
  · exact tblT4c_200
  · exact tblT4c_300
  · exact tblT4c_400
  · exact tblT4c_500
  · exact tblT4c_600
  · exact tblT4c_700
  · exact tblT4c_800
  · exact tblT4c_900
  · exact tblT4c_1000
theorem tblT4_z (z : Nat) (hz : z ≤ 1000) : κCK cTopM4 1 κI4 idOfM4 0 (gz z) = encode (some ((z : Int) + (z : Int) + 6)) := by
  have h := (List.all_eq_true.mp (tblT4c_all (z / 100) (by omega))) (z % 100) (List.mem_range.mpr (by omega))
  have e : 100 * (z / 100) + z % 100 = z := by omega
  rw [e] at h
  simpa using h

theorem κCK_cTopM4_enc (f : FSt) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) (h : f.r 0 = encode (some z)) :
    κCK cTopM4 1 κI4 idOfM4 0 f = encode (some (z + z + 6)) := by
  have e : κCK cTopM4 1 κI4 idOfM4 0 f = κCK cTopM4 1 κI4 idOfM4 0 (gz z.toNat) := by
    apply κCK_argdep
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [gz, h, Int.toNat_of_nonneg h0]
  rw [e]
  have := tblT4_z z.toNat (by omega)
  simpa [Int.toNat_of_nonneg h0] using this

/-! ## 実例 -/

def asExU : List SirZAsm.E := [SirZAsm.E.op .sub (SirZAsm.E.var 0) (SirZAsm.E.lit 1), SirZAsm.E.op .add (SirZAsm.E.var 1) (SirZAsm.E.call1 0 (SirZAsm.E.var 0))]
def tgtU : Nat → Nat := fun _ => 0
def bodyU : Nat → SirZAsm.E := fun _ => SirZAsm.E.op .add (SirZAsm.E.op .add (SirZAsm.E.var 0) (SirZAsm.E.var 0)) (SirZAsm.E.lit 6)
def ΦU : Nat → List (Option Int) → Option Int := leafΦ bodyU
def DomU : Nat → List (Option Int) → Prop := fun _ vs => ∃ z, vs = [some z] ∧ 0 ≤ z ∧ z ≤ 1000
def κU : Nat → FSt → SirZAsm.W := fun _ f => κCK cTopM4 1 κI4 idOfM4 0 f
def bodyExU : Array I2 := loopCode novR tgtU cEx vEx asExU 52
def P2ExU : Array I2 := cTopM4 ++ hLeaf ++ fcP ++ #[I2.ret, I2.ret, I2.ret] ++ bodyExU
def s0U : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := 52, lr := 0, stk := [] }
def f0U : FSt := { r := s0U.r, m := s0U.m, n := false, z := false, c := false, v := false, pc := 0 }
def itemsExU : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 2, .ins (emb (I.ldr 0 1)), .bL 6, .lab 2, .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.movz 13)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.str 0 3)), .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 4)), .ins (emb (I.ldr 0 4)), .ins (FI.call 0), .ins (emb (I.mov 10 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 10 13)), .bcL (embC .ne) 3, .ins (emb (I.mov 0 9)), .bL 4, .lab 3, .ins (emb (I.movz 13)), .ins (emb (I.adds 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .lab 4, .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 5, .ins (emb (I.movz 0)), .lab 6]

theorem P2ExU_size : P2ExU.size = 52 + bodyExU.size := by simp [P2ExU, cTopM4_size, hLeaf_size, fcP_size]; omega

theorem hG_ExU : ∀ k x, bodyExU[k]? = some x → P2ExU[52 + k]? = some x := by
  intro k x h
  have hs : (cTopM4 ++ hLeaf ++ fcP ++ #[I2.ret, I2.ret, I2.ret]).size = 52 := by simp [cTopM4_size, hLeaf_size, fcP_size]
  have e1 : P2ExU[52 + k]? = bodyExU[k]? := by
    simp only [P2ExU, Array.getElem?_append, hs]
    rw [if_neg (by omega)]
    simp
  rw [e1]; exact h


theorem embTop4_t : (List.range cTopM4.size).all (fun i => decide (P2ExU.getD (0 + i) I2.ret = cTopM4.getD i I2.ret)) = true := by decide +kernel
theorem embH4_t : (List.range hLeaf.size).all (fun i => decide (P2ExU.getD (28 + i) I2.ret = hLeaf.getD i I2.ret)) = true := by decide +kernel
theorem embK4_t : (List.range fcP.size).all (fun i => decide (P2ExU.getD (38 + i) I2.ret = fcP.getD i I2.ret)) = true := by decide +kernel

theorem P2ExU_out (i : Nat) (hi : i < cTopM4.size) : P2ExU.getD (0 + i) I2.ret = cTopM4.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embTop4_t) i (List.mem_range.mpr hi)
theorem P2ExU_h (i : Nat) (hi : i < hLeaf.size) : P2ExU.getD (28 + i) I2.ret = hLeaf.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embH4_t) i (List.mem_range.mpr hi)
theorem P2ExU_k (i : Nat) (hi : i < fcP.size) : P2ExU.getD (38 + i) I2.ret = fcP.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embK4_t) i (List.mem_range.mpr hi)

/-- 外側の呼び先 `cTopM4` の 2 つの呼び(5 番地は葉 `hLeaf`、10 番地は葉 `fcP`)の契約 -/
theorem PNU_inner : InnerOK P2ExU cTopM4 0 κI4 idOfM4 := by
  refine innerOK_of_chk P2ExU cTopM4 0 κI4 idOfM4 (fun a => if a = 28 then (hLeaf, autoDC hLeaf 1, 1) else (fcP, autoDC fcP 2, 2)) ?_
  intro j t' hj
  rcases cTopM4_bl j t' hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : (Int.ofNat (0 + 5) + 23).toNat = 28 := by decide
    rw [e]; simp only [if_true]
    exact ⟨hLeaf_chk, fun i hi => P2ExU_h i hi, by simp [P2ExU, cTopM4_size, hLeaf_size, fcP_size]; omega, fun f => by simp [κI4, idOfM4]⟩
  · have e : (Int.ofNat (0 + 11) + 27).toNat = 38 := by decide
    rw [e]; simp only [show (38 : Nat) ≠ 28 by decide, ite_false]
    exact ⟨fcP_chk, fun i hi => P2ExU_k i hi, by simp [P2ExU, cTopM4_size, hLeaf_size, fcP_size]; omega, fun f => by simp [κI4, idOfM4]⟩

theorem ΦU_val (f : Nat) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) : ΦU f [some z] = some (z + z + 6) := by
  have hM : (3000 : Int) < M := by unfold M; decide
  have e1 : clamp (6 : Int) = some 6 := by simp [clamp]; omega
  have e2 : clamp (z + z) = some (z + z) := by simp [clamp]; omega
  have e3 : clamp (z + z + 6) = some (z + z + 6) := by simp [clamp]; omega
  simp [ΦU, leafΦ, bodyU, sem, envOf, arith, arithInt, e1, e2, e3]

theorem hcallU : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgtU f → vs.length = (fun _ => 1) f → (∀ v ∈ vs, ∃ z, v = some z) →
    (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) → DomU f vs →
    ∃ s', Steps2 P2ExU s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (ΦU f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro f vs s hpc hlen hall hin hreg hdom
  obtain ⟨z, rfl, h0, h1⟩ := hdom
  have hr0 : s.r 0 = encode (some z) := by simpa using hreg 0 (by simp)
  obtain ⟨s', a1, a2, a3, a4, a5, a6⟩ := calleeK_entry cTopM4 (autoDCK cTopM4 1) 1 arIn4 idOfM4 κI4 κI44_argdep P2ExU 0
    (calleeChkK_sound _ _ _ _ _ _ cTopM4_chk) P2ExU_out (by simp [P2ExU, cTopM4_size, hLeaf_size, fcP_size]) PNU_inner s (by simpa [tgtU] using hpc)
  refine ⟨s', a1, a2, ?_, a4, a5, a6⟩
  rw [a3, κCK_cTopM4_enc (liftF s) z h0 h1 (by simpa [liftF] using hr0), ΦU_val f z h0 h1]

theorem exU_ldom : LDom ΦU DomU cEx vEx asExU 3 ρEx := by
  have hM := M_big
  simp (config := {decide := true}) [LDom, vEx, asExU, Term, ρEx, sem2, envOf, sem, arith, arithInt, clamp, ΦU, leafΦ, bodyU, DomU, callSem, cmpSem, CmpOp.holds]

theorem hbU : ∀ f : Nat, (bodyU f).lits := by
  intro f; simp [bodyU, E.lits, M]

theorem exU_reach : ∃ s', Steps2 P2ExU s0U s' ∧ s'.pc = 52 + bodyExU.size ∧
    s'.r 0 = encode (LΦ ΦU cEx vEx asExU 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR ΦU DomU
    (leafΦ_inR bodyU hbU) novR_sound (novR_sound2 _) tgtU (fun _ => 1) P2ExU hcallU
    cEx vEx asExU (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asExU])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asExU])
    (by intro x hx; simp [asExU] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asExU, M]) 52 hG_ExU
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s0U exU_ldom rfl
    (fun j hj => by simp [s0U])
  exact ⟨s', h1, h2, h3⟩

def callPosOKU (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call id)), some (.bl t) =>
        decide (id = 0) && decide (t = -((52 + j : Nat) : Int)) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

/-- **実例**: 分岐を持つ呼び先(`p > 0` なら `p`、でなければ niche。11 命令に `bc le`)を呼ぶ末尾呼びループ -/
theorem loop_exampleU : ∃ g, HaltsK κU itemsExU f0U g ∧ g.r 0 = encode (LΦ ΦU cEx vEx asExU 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := exU_reach
  have hs : (toLCs idOfN 52 bodyExU).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idOfN 52 bodyExU with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsExU q = true := by
    have : (match toLCs idOfN 52 bodyExU with | some q => labOKbL itemsExU q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idOfN 52 bodyExU with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOKU q bodyExU = true := by
    have : (match toLCs idOfN 52 bodyExU with | some q => callPosOKU q bodyExU | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyExU.size := by
    have : (match toLCs idOfN 52 bodyExU with | some q => decide (q.size = bodyExU.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2ExU.size = 52 + q.size := by rw [hsz, P2ExU_size]
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyExU[j]? = some (.bl t) ∧
      (id = 0 ∧ t = -((52 + j : Nat) : Int)) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyExU[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, ⟨this.1.1, this.1.2⟩, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2ExU (52 + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2ExU[52 + j]? = some (.bl t) → ∀ s : St, Steps2 P2ExU s0U s → s.pc = 52 + j →
      ∃ s'', Steps2 P2ExU (step2 (.bl t) s) s'' ∧ s''.pc = 52 + j + 1 ∧ s''.r 0 = κU id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, ⟨_, ht⟩, _⟩ := hcp j h id he
    have hP' : P2ExU[52 + j]? = some (.bl t') := by
      have hs' : (cTopM4 ++ hLeaf ++ fcP ++ #[I2.ret, I2.ret, I2.ret]).size = 52 := by simp [cTopM4_size, hLeaf_size, fcP_size]
      simp only [P2ExU, Array.getElem?_append, hs']
      rw [if_neg (by omega)]
      simpa using hb
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    have hst : (step2 (.bl t) s).pc = 0 := by
      show (Int.ofNat s.pc + t).toNat = 0
      rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
    obtain ⟨s'', a1, a2, a3, a4, -⟩ := calleeK_ok cTopM4 (autoDCK cTopM4 1) 1 arIn4 idOfM4 κI4 κI44_argdep P2ExU 0
      (calleeChkK_sound _ _ _ _ _ _ cTopM4_chk) P2ExU_out (by simp [P2ExU, cTopM4_size, hLeaf_size, fcP_size]) PNU_inner s t hst
    exact ⟨s'', a1, by rw [a2, hpc], by simpa [κU] using a3, a4⟩
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2ExU[52 + j]? = some (.bl t) → ∀ s : St, Steps2 P2ExU s0U s → s.pc = 52 + j →
      ∀ s'', Steps2 P2ExU (step2 (.bl t) s) s'' → s''.pc = 52 + j + 1 →
      ∀ u, Steps2 P2ExU (step2 (.bl t) s) u → Steps2 P2ExU u s'' → u.pc = 52 + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2ExU 52 q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk' κU (fun _ => 1) (fun _ => by decide)
    (fun id f g h => by simpa [κU] using κCK_argdep cTopM4 1 κI4 idOfM4 0 f g h) P2ExU 52 q
    (embedL_of_toLCs idOfN P2ExU bodyExU 52 q hq hG_ExU) hF s0U hcall hav hS itemsExU hL (autoDL q) hD.1 hD.2 (by simp [s0U]) _ s'
    ⟨h1, by omega, h3⟩ f0U ?_ rfl
  simp [RelX, relS, s0U, f0U]




#print axioms SirZBody.loop_exampleU
end SirZBody
