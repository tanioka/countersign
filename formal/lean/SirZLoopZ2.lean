import SirZLoopZ
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (23): 2 段の入れ子の呼び先(SirZLoopZ2)

ループが呼ぶ関数 `f`(`cOutR`、0 番地)が、コンパイラの模型の出す別の関数 `m`(`cMidR`、18 番地)を呼び、`m` がさらに葉 `h`(`hLeaf`、36 番地)を呼ぶ。
`f p = (m p) + 1`、`m p = (h p) + 1`、`h p = p + 1` で、`f p = p + 3`。内側の呼び先が入れ子のとき(`calleeK_ok` で入る呼び先)の契約 `innerOK_nested` を足す。
-/
namespace SirZBody

/-- 内側の呼び先が入れ子(`calleeK_ok` で入る)の場合の内側の契約 -/
theorem innerOK_nested (P C : Array I2) (b : Nat) (κ : Nat → FSt → SirZAsm.W) (idOf : Nat → Nat)
    (hT : ∀ j t, C.getD j I2.ret = I2.bl t →
      ∃ (C' : Array I2) (D' : List (List RL)) (ar' : Nat) (arIn' idOf' : Nat → Nat) (κ' : Nat → FSt → SirZAsm.W) (b' : Nat),
        b' = (Int.ofNat (b + j) + t).toNat ∧ (∀ id (f g : FSt), (∀ i, i < arIn' id → f.r i = g.r i) → κ' id f = κ' id g) ∧
        CCK C' D' ar' b' idOf' arIn' ∧ (∀ i < C'.size, P.getD (b' + i) I2.ret = C'.getD i I2.ret) ∧ b' + C'.size ≤ P.size ∧
        InnerOK P C' b' κ' idOf' ∧ ∀ f, κ (idOf b') f = κCK C' ar' κ' idOf' b' f) :
    InnerOK P C b κ idOf := by
  intro j t hj s hs
  obtain ⟨C', D', ar', arIn', idOf', κ', b', hb', hκ', hcc, hP, hsz, hin, hκ⟩ := hT j t hj
  subst hb'
  have hst : (step2 (.bl t) s).pc = (Int.ofNat (b + j) + t).toNat := by
    show (Int.ofNat s.pc + t).toNat = _
    rw [hs]
  obtain ⟨s'', a1, a2, a3, a4, a5⟩ := calleeK_ok C' D' ar' arIn' idOf' κ' hκ' P _ hcc hP hsz hin s t hst
  refine ⟨s'', a1, a2, ?_, a4, a5⟩
  rw [a3, hκ]

def cMidR : Array I2 := fcodeG 1 (compileS2 novR 1 (fun _ => 36) 20 0 fE)
theorem cMidR_size : cMidR.size = 18 := by decide +kernel
theorem cMidR_chk : calleeChkK cMidR (autoDCK cMidR 1) 1 18 idOfN arInN = true := by decide +kernel
def blOnlyM : Bool := (List.range 18).all (fun j => match cMidR.getD j I2.ret with
  | .bl t => decide (j = 5 ∧ t = 13)
  | _ => true)
theorem blOnlyM_t : blOnlyM = true := by decide +kernel
theorem cMidR_bl (j : Nat) (t : Int) (h : cMidR.getD j I2.ret = I2.bl t) : j = 5 ∧ t = 13 := by
  have hj : j < 18 := Classical.byContradiction fun hh => by
    have : cMidR.getD j I2.ret = I2.ret := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [cMidR_size]; omega)]; rfl
    rw [this] at h; cases h
  have := (List.all_eq_true.mp blOnlyM_t) j (List.mem_range.mpr hj)
  rw [h] at this; simpa using this

def κ1 : Nat → FSt → SirZAsm.W := fun _ f => κCK cMidR 1 κN idOfN 18 f
theorem κ1_argdep : ∀ id (f g : FSt), (∀ i, i < arInN id → f.r i = g.r i) → κ1 id f = κ1 id g :=
  fun _ f g h => κCK_argdep cMidR 1 κN idOfN 18 f g h

def tblM : Bool := (List.range 1001).all (fun z => decide (κCK cMidR 1 κN idOfN 18 (gz z) = encode (some ((z : Int) + 2))))
theorem tblM_t : tblM = true := by decide +kernel
theorem κ1_enc (f : FSt) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) (h : f.r 0 = encode (some z)) :
    κ1 0 f = encode (some (z + 2)) := by
  have e : κCK cMidR 1 κN idOfN 18 f = κCK cMidR 1 κN idOfN 18 (gz z.toNat) := by
    apply κCK_argdep
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [gz, h, Int.toNat_of_nonneg h0]
  show κCK cMidR 1 κN idOfN 18 f = _
  rw [e]
  have := (List.all_eq_true.mp tblM_t) z.toNat (List.mem_range.mpr (by omega))
  simpa [Int.toNat_of_nonneg h0] using this

def tblTc (o : Nat) : Bool := (List.range 100).all (fun i => decide (κCK cOutR 1 κ1 idOfN 0 (gz (o + i)) = encode (some (((o + i : Nat) : Int) + 3))))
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
theorem tblT_z (z : Nat) (hz : z ≤ 1000) : κCK cOutR 1 κ1 idOfN 0 (gz z) = encode (some ((z : Int) + 3)) := by
  have h := (List.all_eq_true.mp (tblTc_all (z / 100) (by omega))) (z % 100) (List.mem_range.mpr (by omega))
  have e : 100 * (z / 100) + z % 100 = z := by omega
  rw [e] at h
  simpa using h

theorem κCK_cOutR_enc3 (f : FSt) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) (h : f.r 0 = encode (some z)) :
    κCK cOutR 1 κ1 idOfN 0 f = encode (some (z + 3)) := by
  have e : κCK cOutR 1 κ1 idOfN 0 f = κCK cOutR 1 κ1 idOfN 0 (gz z.toNat) := by
    apply κCK_argdep
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [gz, h, Int.toNat_of_nonneg h0]
  rw [e]
  have := tblT_z z.toNat (by omega)
  simpa [Int.toNat_of_nonneg h0] using this

/-! ## 実例の列(`cOutR ++ cMidR ++ hLeaf ++ 余白 ++ 本体`)がそれぞれを含む -/

/-! ## 実例 -/

def asExW : List SirZAsm.E := [SirZAsm.E.op .sub (SirZAsm.E.var 0) (SirZAsm.E.lit 1), SirZAsm.E.op .add (SirZAsm.E.var 1) (SirZAsm.E.call1 0 (SirZAsm.E.var 0))]
def tgtW : Nat → Nat := fun _ => 0
def bodyW : Nat → SirZAsm.E := fun _ => SirZAsm.E.op .add (SirZAsm.E.var 0) (SirZAsm.E.lit 3)
def ΦW : Nat → List (Option Int) → Option Int := leafΦ bodyW
def DomW : Nat → List (Option Int) → Prop := fun _ vs => ∃ z, vs = [some z] ∧ 0 ≤ z ∧ z ≤ 1000
def κW : Nat → FSt → SirZAsm.W := fun _ f => κCK cOutR 1 κ1 idOfN 0 f
def bodyExW : Array I2 := loopCode novR tgtW cEx vEx asExW 49
def P2ExW : Array I2 := cOutR ++ cMidR ++ hLeaf ++ #[I2.ret, I2.ret, I2.ret] ++ bodyExW
def s0W : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := 49, lr := 0, stk := [] }
def f0W : FSt := { r := s0W.r, m := s0W.m, n := false, z := false, c := false, v := false, pc := 0 }
def itemsExW : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 2, .ins (emb (I.ldr 0 1)), .bL 6, .lab 2, .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.movz 13)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.str 0 3)), .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 4)), .ins (emb (I.ldr 0 4)), .ins (FI.call 0), .ins (emb (I.mov 10 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 10 13)), .bcL (embC .ne) 3, .ins (emb (I.mov 0 9)), .bL 4, .lab 3, .ins (emb (I.movz 13)), .ins (emb (I.adds 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .lab 4, .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 5, .ins (emb (I.movz 0)), .lab 6]

theorem P2ExW_size : P2ExW.size = 49 + bodyExW.size := by simp [P2ExW, cOutR_size, cMidR_size, hLeaf_size]; omega

theorem hG_ExW : ∀ k x, bodyExW[k]? = some x → P2ExW[49 + k]? = some x := by
  intro k x h
  have hs : (cOutR ++ cMidR ++ hLeaf ++ #[I2.ret, I2.ret, I2.ret]).size = 49 := by simp [cOutR_size, cMidR_size, hLeaf_size]
  have e1 : P2ExW[49 + k]? = bodyExW[k]? := by
    simp only [P2ExW, Array.getElem?_append, hs]
    rw [if_neg (by omega)]
    simp
  rw [e1]; exact h


theorem embTop_t : (List.range cOutR.size).all (fun i => decide (P2ExW.getD (0 + i) I2.ret = cOutR.getD i I2.ret)) = true := by decide +kernel
theorem embMid_t : (List.range cMidR.size).all (fun i => decide (P2ExW.getD (18 + i) I2.ret = cMidR.getD i I2.ret)) = true := by decide +kernel
theorem embLeaf_t : (List.range hLeaf.size).all (fun i => decide (P2ExW.getD (36 + i) I2.ret = hLeaf.getD i I2.ret)) = true := by decide +kernel

theorem P2ExW_out (i : Nat) (hi : i < cOutR.size) : P2ExW.getD (0 + i) I2.ret = cOutR.getD i I2.ret := by
  have h := (List.all_eq_true.mp embTop_t) i (List.mem_range.mpr hi)
  simpa using h

theorem P2ExW_mid (i : Nat) (hi : i < cMidR.size) : P2ExW.getD (18 + i) I2.ret = cMidR.getD i I2.ret := by
  have h := (List.all_eq_true.mp embMid_t) i (List.mem_range.mpr hi)
  simpa using h

theorem P2ExW_leaf (i : Nat) (hi : i < hLeaf.size) : P2ExW.getD (36 + i) I2.ret = hLeaf.getD i I2.ret := by
  have h := (List.all_eq_true.mp embLeaf_t) i (List.mem_range.mpr hi)
  simpa using h

/-- 中の呼び先 `cMidR`(18 番地)の中の呼び(葉 `hLeaf`、36 番地) -/
theorem PNW_innerMid : InnerOK P2ExW cMidR 18 κN idOfN := by
  refine innerOK_of_chk P2ExW cMidR 18 κN idOfN (fun _ => (hLeaf, autoDC hLeaf 1, 1)) ?_
  intro j t' hj
  obtain ⟨rfl, rfl⟩ := cMidR_bl j t' hj
  have e : (Int.ofNat (18 + 5) + 13).toNat = 36 := by decide
  rw [e]
  refine ⟨hLeaf_chk, fun i hi => P2ExW_leaf i hi, by simp [P2ExW, cOutR_size, cMidR_size, hLeaf_size]; omega, fun f => rfl⟩

/-- 外側の呼び先 `cOutR`(0 番地)の中の呼びは、入れ子の呼び先 `cMidR`(18 番地、さらに葉を呼ぶ) -/
theorem PNW_inner : InnerOK P2ExW cOutR 0 κ1 idOfN := by
  refine innerOK_nested P2ExW cOutR 0 κ1 idOfN ?_
  intro j t' hj
  obtain ⟨rfl, rfl⟩ := cOutR_bl j t' hj
  have e : (Int.ofNat (0 + 5) + 13).toNat = 18 := by decide
  rw [e]
  exact ⟨cMidR, autoDCK cMidR 1, 1, arInN, idOfN, κN, 18, rfl, fun _ f g h => κC_argdep hLeaf 1 f g h,
    calleeChkK_sound _ _ _ _ _ _ cMidR_chk, fun i hi => P2ExW_mid i hi,
    by simp [P2ExW, cOutR_size, cMidR_size, hLeaf_size]; omega, PNW_innerMid, fun f => rfl⟩

theorem ΦW_val (f : Nat) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) : ΦW f [some z] = some (z + 3) := by
  have hM : (3000 : Int) < M := by unfold M; decide
  have e1 : clamp (3 : Int) = some 3 := by simp [clamp]; omega
  have e3 : clamp (z + 3) = some (z + 3) := by simp [clamp]; omega
  simp [ΦW, leafΦ, bodyW, sem, envOf, arith, arithInt, e1, e3]

theorem hcallW : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgtW f → vs.length = (fun _ => 1) f → (∀ v ∈ vs, ∃ z, v = some z) →
    (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) → DomW f vs →
    ∃ s', Steps2 P2ExW s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (ΦW f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro f vs s hpc hlen hall hin hreg hdom
  obtain ⟨z, rfl, h0, h1⟩ := hdom
  have hr0 : s.r 0 = encode (some z) := by simpa using hreg 0 (by simp)
  obtain ⟨s', a1, a2, a3, a4, a5, a6⟩ := calleeK_entry cOutR (autoDCK cOutR 1) 1 arInN idOfN κ1 κ1_argdep P2ExW 0
    (calleeChkK_sound _ _ _ _ _ _ cOutR_chk) P2ExW_out (by simp [P2ExW, cOutR_size, cMidR_size, hLeaf_size]) PNW_inner s (by simpa [tgtW] using hpc)
  refine ⟨s', a1, a2, ?_, a4, a5, a6⟩
  rw [a3, κCK_cOutR_enc3 (liftF s) z h0 h1 (by simpa [liftF] using hr0), ΦW_val f z h0 h1]

theorem exW_ldom : LDom ΦW DomW cEx vEx asExW 3 ρEx := by
  have hM := M_big
  simp (config := {decide := true}) [LDom, vEx, asExW, Term, ρEx, sem2, envOf, sem, arith, arithInt, clamp, ΦW, leafΦ, bodyW, DomW, callSem, cmpSem, CmpOp.holds]

theorem hbW : ∀ f : Nat, (bodyW f).lits := by
  intro f; simp [bodyW, E.lits, M]

theorem exW_reach : ∃ s', Steps2 P2ExW s0W s' ∧ s'.pc = 49 + bodyExW.size ∧
    s'.r 0 = encode (LΦ ΦW cEx vEx asExW 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR ΦW DomW
    (leafΦ_inR bodyW hbW) novR_sound (novR_sound2 _) tgtW (fun _ => 1) P2ExW hcallW
    cEx vEx asExW (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asExW])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asExW])
    (by intro x hx; simp [asExW] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asExW, M]) 49 hG_ExW
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s0W exW_ldom rfl
    (fun j hj => by simp [s0W])
  exact ⟨s', h1, h2, h3⟩

def callPosOKW (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call id)), some (.bl t) =>
        decide (id = 0) && decide (t = -((49 + j : Nat) : Int)) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

/-- **実例**: 分岐を持つ呼び先(`p > 0` なら `p`、でなければ niche。11 命令に `bc le`)を呼ぶ末尾呼びループ -/
theorem loop_exampleW : ∃ g, HaltsK κW itemsExW f0W g ∧ g.r 0 = encode (LΦ ΦW cEx vEx asExW 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := exW_reach
  have hs : (toLCs idOfN 49 bodyExW).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idOfN 49 bodyExW with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsExW q = true := by
    have : (match toLCs idOfN 49 bodyExW with | some q => labOKbL itemsExW q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idOfN 49 bodyExW with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOKW q bodyExW = true := by
    have : (match toLCs idOfN 49 bodyExW with | some q => callPosOKW q bodyExW | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyExW.size := by
    have : (match toLCs idOfN 49 bodyExW with | some q => decide (q.size = bodyExW.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2ExW.size = 49 + q.size := by rw [hsz, P2ExW_size]
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyExW[j]? = some (.bl t) ∧
      (id = 0 ∧ t = -((49 + j : Nat) : Int)) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyExW[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, ⟨this.1.1, this.1.2⟩, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2ExW (49 + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2ExW[49 + j]? = some (.bl t) → ∀ s : St, Steps2 P2ExW s0W s → s.pc = 49 + j →
      ∃ s'', Steps2 P2ExW (step2 (.bl t) s) s'' ∧ s''.pc = 49 + j + 1 ∧ s''.r 0 = κW id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, ⟨_, ht⟩, _⟩ := hcp j h id he
    have hP' : P2ExW[49 + j]? = some (.bl t') := by
      have hs' : (cOutR ++ cMidR ++ hLeaf ++ #[I2.ret, I2.ret, I2.ret]).size = 49 := by simp [cOutR_size, cMidR_size, hLeaf_size]
      simp only [P2ExW, Array.getElem?_append, hs']
      rw [if_neg (by omega)]
      simpa using hb
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    have hst : (step2 (.bl t) s).pc = 0 := by
      show (Int.ofNat s.pc + t).toNat = 0
      rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
    obtain ⟨s'', a1, a2, a3, a4, -⟩ := calleeK_ok cOutR (autoDCK cOutR 1) 1 arInN idOfN κ1 κ1_argdep P2ExW 0
      (calleeChkK_sound _ _ _ _ _ _ cOutR_chk) P2ExW_out (by simp [P2ExW, cOutR_size, cMidR_size, hLeaf_size]) PNW_inner s t hst
    exact ⟨s'', a1, by rw [a2, hpc], by simpa [κW] using a3, a4⟩
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2ExW[49 + j]? = some (.bl t) → ∀ s : St, Steps2 P2ExW s0W s → s.pc = 49 + j →
      ∀ s'', Steps2 P2ExW (step2 (.bl t) s) s'' → s''.pc = 49 + j + 1 →
      ∀ u, Steps2 P2ExW (step2 (.bl t) s) u → Steps2 P2ExW u s'' → u.pc = 49 + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2ExW 49 q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk' κW (fun _ => 1) (fun _ => by decide)
    (fun id f g h => by simpa [κW] using κCK_argdep cOutR 1 κ1 idOfN 0 f g h) P2ExW 49 q
    (embedL_of_toLCs idOfN P2ExW bodyExW 49 q hq hG_ExW) hF s0W hcall hav hS itemsExW hL (autoDL q) hD.1 hD.2 (by simp [s0W]) _ s'
    ⟨h1, by omega, h3⟩ f0W ?_ rfl
  simp [RelX, relS, s0W, f0W]




#print axioms SirZBody.loop_exampleW
end SirZBody
