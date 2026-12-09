import SirZLoopZ
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (24): 呼び先が複数の別の関数を呼ぶ(SirZLoopZ3)

ループが呼ぶ関数 `f`(`cTopM`、0 番地)が、2 つの別の葉 `h p = p + 1`(`hLeaf`、27 番地)と `k p = p + 2`(`kLeaf`、37 番地)を呼ぶ:
`f p = (h p) + (k p) = 2p + 3`(コンパイラの模型 `fcodeG 1 (compileS2 …)` の出力)。呼びの行き先の番地から呼び先の番号への `idOf2` で、神託 `κI` は番号ごとの葉の神託。
-/
namespace SirZBody

def fE2 : SirZAsm.E := SirZAsm.E.op .add (SirZAsm.E.call1 0 (SirZAsm.E.var 0)) (SirZAsm.E.call1 1 (SirZAsm.E.var 0))
def kLeaf : Array I2 := fcode novR 1 (SirZAsm.E.op .add (SirZAsm.E.var 0) (SirZAsm.E.lit 2))
def cTop0 (A B : Nat) : Array I2 := fcodeG 1 (compileS2 novR 1 (fun i => if i = 0 then A else B) 2 0 fE2)
/-- 外側の呼び先: 呼び先 `h`・`k` は自分の直後に並べる(27・37 番地) -/
def cTopM : Array I2 := cTop0 ((cTop0 0 0).size) ((cTop0 0 0).size + hLeaf.size)
theorem cTopM_size : cTopM.size = 27 := by decide +kernel
theorem kLeaf_size : kLeaf.size = 10 := by decide +kernel
def idOf2 : Nat → Nat := fun a => if a = 27 then 0 else 1
/-- 呼び先の番号ごとの神託: 0 は `h`、それ以外は `k` -/
def κI : Nat → FSt → SirZAsm.W := fun i f => if i = 0 then κC hLeaf 1 f else κC kLeaf 1 f
theorem κI_argdep : ∀ id (f g : FSt), (∀ i, i < arInN id → f.r i = g.r i) → κI id f = κI id g := by
  intro id f g h
  simp only [κI]
  split
  · exact κC_argdep hLeaf 1 f g h
  · exact κC_argdep kLeaf 1 f g h
theorem cTopM_chk : calleeChkK cTopM (autoDCK cTopM 1) 1 0 idOf2 arInN = true := by decide +kernel
theorem kLeaf_chk : calleeChk kLeaf (autoDC kLeaf 1) 1 = true := by decide +kernel

def blOnlyT : Bool := (List.range 27).all (fun j => match cTopM.getD j I2.ret with
  | .bl t => decide ((j = 5 ∧ t = 22) ∨ (j = 10 ∧ t = 27))
  | _ => true)
theorem blOnlyT_t : blOnlyT = true := by decide +kernel
theorem cTopM_bl (j : Nat) (t : Int) (h : cTopM.getD j I2.ret = I2.bl t) : (j = 5 ∧ t = 22) ∨ (j = 10 ∧ t = 27) := by
  have hj : j < 27 := Classical.byContradiction fun hh => by
    have : cTopM.getD j I2.ret = I2.ret := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [cTopM_size]; omega)]; rfl
    rw [this] at h; cases h
  have := (List.all_eq_true.mp blOnlyT_t) j (List.mem_range.mpr hj)
  rw [h] at this; simpa using this

def tblTc (o : Nat) : Bool := (List.range 100).all (fun i => decide (κCK cTopM 1 κI idOf2 0 (gz (o + i)) = encode (some (((o + i : Nat) : Int) + ((o + i : Nat) : Int) + 3))))

theorem tblTc_0 : tblTc 0 = true := by decide +kernel
theorem tblTc_100 : tblTc 100 = true := by decide +kernel
theorem tblTc_200 : tblTc 200 = true := by decide +kernel
theorem tblTc_300 : tblTc 300 = true := by decide +kernel
theorem tblTc_400 : tblTc 400 = true := by decide +kernel
theorem tblTc_500 : tblTc 500 = true := by decide +kernel
theorem tblTc_600 : tblTc 600 = true := by decide +kernel
theorem tblTc_700 : tblTc 700 = true := by decide +kernel
theorem tblTc_800 : tblTc 800 = true := by decide +kernel
theorem tblTc_900 : tblTc 900 = true := by decide +kernel
theorem tblTc_1000 : tblTc 1000 = true := by decide +kernel
theorem tblTc_all (k : Nat) (hk : k ≤ 10) : tblTc (100 * k) = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tblTc_0
  · exact tblTc_100
  · exact tblTc_200
  · exact tblTc_300
  · exact tblTc_400
  · exact tblTc_500
  · exact tblTc_600
  · exact tblTc_700
  · exact tblTc_800
  · exact tblTc_900
  · exact tblTc_1000
theorem tblT_z (z : Nat) (hz : z ≤ 1000) : κCK cTopM 1 κI idOf2 0 (gz z) = encode (some ((z : Int) + (z : Int) + 3)) := by
  have h := (List.all_eq_true.mp (tblTc_all (z / 100) (by omega))) (z % 100) (List.mem_range.mpr (by omega))
  have e : 100 * (z / 100) + z % 100 = z := by omega
  rw [e] at h
  simpa using h

theorem κCK_cTopM_enc (f : FSt) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) (h : f.r 0 = encode (some z)) :
    κCK cTopM 1 κI idOf2 0 f = encode (some (z + z + 3)) := by
  have e : κCK cTopM 1 κI idOf2 0 f = κCK cTopM 1 κI idOf2 0 (gz z.toNat) := by
    apply κCK_argdep
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [gz, h, Int.toNat_of_nonneg h0]
  rw [e]
  have := tblT_z z.toNat (by omega)
  simpa [Int.toNat_of_nonneg h0] using this

/-! ## 実例 -/

def asExV : List SirZAsm.E := [SirZAsm.E.op .sub (SirZAsm.E.var 0) (SirZAsm.E.lit 1), SirZAsm.E.op .add (SirZAsm.E.var 1) (SirZAsm.E.call1 0 (SirZAsm.E.var 0))]
def tgtV : Nat → Nat := fun _ => 0
def bodyV : Nat → SirZAsm.E := fun _ => SirZAsm.E.op .add (SirZAsm.E.op .add (SirZAsm.E.var 0) (SirZAsm.E.var 0)) (SirZAsm.E.lit 3)
def ΦV : Nat → List (Option Int) → Option Int := leafΦ bodyV
def DomV : Nat → List (Option Int) → Prop := fun _ vs => ∃ z, vs = [some z] ∧ 0 ≤ z ∧ z ≤ 1000
def κV : Nat → FSt → SirZAsm.W := fun _ f => κCK cTopM 1 κI idOf2 0 f
def bodyExV : Array I2 := loopCode novR tgtV cEx vEx asExV 50
def P2ExV : Array I2 := cTopM ++ hLeaf ++ kLeaf ++ #[I2.ret, I2.ret, I2.ret] ++ bodyExV
def s0V : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := 50, lr := 0, stk := [] }
def f0V : FSt := { r := s0V.r, m := s0V.m, n := false, z := false, c := false, v := false, pc := 0 }
def itemsExV : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 2, .ins (emb (I.ldr 0 1)), .bL 6, .lab 2, .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.movz 13)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.str 0 3)), .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 4)), .ins (emb (I.ldr 0 4)), .ins (FI.call 0), .ins (emb (I.mov 10 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 10 13)), .bcL (embC .ne) 3, .ins (emb (I.mov 0 9)), .bL 4, .lab 3, .ins (emb (I.movz 13)), .ins (emb (I.adds 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .lab 4, .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 5, .ins (emb (I.movz 0)), .lab 6]

theorem P2ExV_size : P2ExV.size = 50 + bodyExV.size := by simp [P2ExV, cTopM_size, hLeaf_size, kLeaf_size]; omega

theorem hG_ExV : ∀ k x, bodyExV[k]? = some x → P2ExV[50 + k]? = some x := by
  intro k x h
  have hs : (cTopM ++ hLeaf ++ kLeaf ++ #[I2.ret, I2.ret, I2.ret]).size = 50 := by simp [cTopM_size, hLeaf_size, kLeaf_size]
  have e1 : P2ExV[50 + k]? = bodyExV[k]? := by
    simp only [P2ExV, Array.getElem?_append, hs]
    rw [if_neg (by omega)]
    simp
  rw [e1]; exact h


theorem embTop_t : (List.range cTopM.size).all (fun i => decide (P2ExV.getD (0 + i) I2.ret = cTopM.getD i I2.ret)) = true := by decide +kernel
theorem embH_t : (List.range hLeaf.size).all (fun i => decide (P2ExV.getD (27 + i) I2.ret = hLeaf.getD i I2.ret)) = true := by decide +kernel
theorem embK_t : (List.range kLeaf.size).all (fun i => decide (P2ExV.getD (37 + i) I2.ret = kLeaf.getD i I2.ret)) = true := by decide +kernel

theorem P2ExV_out (i : Nat) (hi : i < cTopM.size) : P2ExV.getD (0 + i) I2.ret = cTopM.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embTop_t) i (List.mem_range.mpr hi)
theorem P2ExV_h (i : Nat) (hi : i < hLeaf.size) : P2ExV.getD (27 + i) I2.ret = hLeaf.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embH_t) i (List.mem_range.mpr hi)
theorem P2ExV_k (i : Nat) (hi : i < kLeaf.size) : P2ExV.getD (37 + i) I2.ret = kLeaf.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embK_t) i (List.mem_range.mpr hi)

/-- 外側の呼び先 `cTopM` の 2 つの呼び(5 番地は葉 `hLeaf`、10 番地は葉 `kLeaf`)の契約 -/
theorem PNV_inner : InnerOK P2ExV cTopM 0 κI idOf2 := by
  refine innerOK_of_chk P2ExV cTopM 0 κI idOf2 (fun a => if a = 27 then (hLeaf, autoDC hLeaf 1, 1) else (kLeaf, autoDC kLeaf 1, 1)) ?_
  intro j t' hj
  rcases cTopM_bl j t' hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : (Int.ofNat (0 + 5) + 22).toNat = 27 := by decide
    rw [e]; simp only [if_true]
    exact ⟨hLeaf_chk, fun i hi => P2ExV_h i hi, by simp [P2ExV, cTopM_size, hLeaf_size, kLeaf_size]; omega, fun f => by simp [κI, idOf2]⟩
  · have e : (Int.ofNat (0 + 10) + 27).toNat = 37 := by decide
    rw [e]; simp only [show (37 : Nat) ≠ 27 by decide, ite_false]
    exact ⟨kLeaf_chk, fun i hi => P2ExV_k i hi, by simp [P2ExV, cTopM_size, hLeaf_size, kLeaf_size]; omega, fun f => by simp [κI, idOf2]⟩

theorem ΦV_val (f : Nat) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) : ΦV f [some z] = some (z + z + 3) := by
  have hM : (3000 : Int) < M := by unfold M; decide
  have e1 : clamp (3 : Int) = some 3 := by simp [clamp]; omega
  have e2 : clamp (z + z) = some (z + z) := by simp [clamp]; omega
  have e3 : clamp (z + z + 3) = some (z + z + 3) := by simp [clamp]; omega
  simp [ΦV, leafΦ, bodyV, sem, envOf, arith, arithInt, e1, e2, e3]

theorem hcallV : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgtV f → vs.length = (fun _ => 1) f → (∀ v ∈ vs, ∃ z, v = some z) →
    (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) → DomV f vs →
    ∃ s', Steps2 P2ExV s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (ΦV f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro f vs s hpc hlen hall hin hreg hdom
  obtain ⟨z, rfl, h0, h1⟩ := hdom
  have hr0 : s.r 0 = encode (some z) := by simpa using hreg 0 (by simp)
  obtain ⟨s', a1, a2, a3, a4, a5, a6⟩ := calleeK_entry cTopM (autoDCK cTopM 1) 1 arInN idOf2 κI κI_argdep P2ExV 0
    (calleeChkK_sound _ _ _ _ _ _ cTopM_chk) P2ExV_out (by simp [P2ExV, cTopM_size, hLeaf_size, kLeaf_size]) PNV_inner s (by simpa [tgtV] using hpc)
  refine ⟨s', a1, a2, ?_, a4, a5, a6⟩
  rw [a3, κCK_cTopM_enc (liftF s) z h0 h1 (by simpa [liftF] using hr0), ΦV_val f z h0 h1]

theorem exV_ldom : LDom ΦV DomV cEx vEx asExV 3 ρEx := by
  have hM := M_big
  simp (config := {decide := true}) [LDom, vEx, asExV, Term, ρEx, sem2, envOf, sem, arith, arithInt, clamp, ΦV, leafΦ, bodyV, DomV, callSem, cmpSem, CmpOp.holds]

theorem hbV : ∀ f : Nat, (bodyV f).lits := by
  intro f; simp [bodyV, E.lits, M]

theorem exV_reach : ∃ s', Steps2 P2ExV s0V s' ∧ s'.pc = 50 + bodyExV.size ∧
    s'.r 0 = encode (LΦ ΦV cEx vEx asExV 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR ΦV DomV
    (leafΦ_inR bodyV hbV) novR_sound (novR_sound2 _) tgtV (fun _ => 1) P2ExV hcallV
    cEx vEx asExV (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asExV])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asExV])
    (by intro x hx; simp [asExV] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asExV, M]) 50 hG_ExV
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s0V exV_ldom rfl
    (fun j hj => by simp [s0V])
  exact ⟨s', h1, h2, h3⟩

def callPosOKV (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call id)), some (.bl t) =>
        decide (id = 0) && decide (t = -((50 + j : Nat) : Int)) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

/-- **実例**: 分岐を持つ呼び先(`p > 0` なら `p`、でなければ niche。11 命令に `bc le`)を呼ぶ末尾呼びループ -/
theorem loop_exampleV : ∃ g, HaltsK κV itemsExV f0V g ∧ g.r 0 = encode (LΦ ΦV cEx vEx asExV 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := exV_reach
  have hs : (toLCs idOfN 50 bodyExV).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idOfN 50 bodyExV with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsExV q = true := by
    have : (match toLCs idOfN 50 bodyExV with | some q => labOKbL itemsExV q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idOfN 50 bodyExV with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOKV q bodyExV = true := by
    have : (match toLCs idOfN 50 bodyExV with | some q => callPosOKV q bodyExV | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyExV.size := by
    have : (match toLCs idOfN 50 bodyExV with | some q => decide (q.size = bodyExV.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2ExV.size = 50 + q.size := by rw [hsz, P2ExV_size]
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyExV[j]? = some (.bl t) ∧
      (id = 0 ∧ t = -((50 + j : Nat) : Int)) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyExV[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, ⟨this.1.1, this.1.2⟩, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2ExV (50 + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2ExV[50 + j]? = some (.bl t) → ∀ s : St, Steps2 P2ExV s0V s → s.pc = 50 + j →
      ∃ s'', Steps2 P2ExV (step2 (.bl t) s) s'' ∧ s''.pc = 50 + j + 1 ∧ s''.r 0 = κV id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, ⟨_, ht⟩, _⟩ := hcp j h id he
    have hP' : P2ExV[50 + j]? = some (.bl t') := by
      have hs' : (cTopM ++ hLeaf ++ kLeaf ++ #[I2.ret, I2.ret, I2.ret]).size = 50 := by simp [cTopM_size, hLeaf_size, kLeaf_size]
      simp only [P2ExV, Array.getElem?_append, hs']
      rw [if_neg (by omega)]
      simpa using hb
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    have hst : (step2 (.bl t) s).pc = 0 := by
      show (Int.ofNat s.pc + t).toNat = 0
      rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
    obtain ⟨s'', a1, a2, a3, a4, -⟩ := calleeK_ok cTopM (autoDCK cTopM 1) 1 arInN idOf2 κI κI_argdep P2ExV 0
      (calleeChkK_sound _ _ _ _ _ _ cTopM_chk) P2ExV_out (by simp [P2ExV, cTopM_size, hLeaf_size, kLeaf_size]) PNV_inner s t hst
    exact ⟨s'', a1, by rw [a2, hpc], by simpa [κV] using a3, a4⟩
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2ExV[50 + j]? = some (.bl t) → ∀ s : St, Steps2 P2ExV s0V s → s.pc = 50 + j →
      ∀ s'', Steps2 P2ExV (step2 (.bl t) s) s'' → s''.pc = 50 + j + 1 →
      ∀ u, Steps2 P2ExV (step2 (.bl t) s) u → Steps2 P2ExV u s'' → u.pc = 50 + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2ExV 50 q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk' κV (fun _ => 1) (fun _ => by decide)
    (fun id f g h => by simpa [κV] using κCK_argdep cTopM 1 κI idOf2 0 f g h) P2ExV 50 q
    (embedL_of_toLCs idOfN P2ExV bodyExV 50 q hq hG_ExV) hF s0V hcall hav hS itemsExV hL (autoDL q) hD.1 hD.2 (by simp [s0V]) _ s'
    ⟨h1, by omega, h3⟩ f0V ?_ rfl
  simp [RelX, relS, s0V, f0V]




#print axioms SirZBody.loop_exampleV
end SirZBody
