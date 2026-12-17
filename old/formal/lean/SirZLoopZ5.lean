import SirZLoopZ
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (26): 葉でない呼び先が複数ある(SirZLoopZ5)

ループが呼ぶ関数 `f`(`cTopM5`、0 番地)が、入れ子の関数 `m`(`cMid5`、27 番地。葉 `h`(`hLeaf`、45 番地)を呼ぶ)と葉 `k p = p + 2`(`kLeaf5`、55 番地)を呼ぶ:
`m p = (h p) + 1 = p + 2`、`f p = (m p) + (k p) = 2p + 4`(どれもコンパイラの模型の出力)。呼びの行き先ごとに「葉」「入れ子」を混ぜる契約 `innerOK_mixed` を足す。
-/
namespace SirZBody

/-- 内側の呼び先が、行き先ごとに「入れ子(`calleeK_ok` で入る)」か「葉(`calleeChk`)」のどちらか -/
theorem innerOK_mixed (P C : Array I2) (b : Nat) (κ : Nat → FSt → SirZAsm.W) (idOf : Nat → Nat)
    (hT : ∀ j t, C.getD j I2.ret = I2.bl t →
      (∃ (C' : Array I2) (D' : List (List RL)) (ar' : Nat) (arIn' idOf' : Nat → Nat) (κ' : Nat → FSt → SirZAsm.W) (b' : Nat),
        b' = (Int.ofNat (b + j) + t).toNat ∧ (∀ id (f g : FSt), (∀ i, i < arIn' id → f.r i = g.r i) → κ' id f = κ' id g) ∧
        CCK C' D' ar' b' idOf' arIn' ∧ (∀ i < C'.size, P.getD (b' + i) I2.ret = C'.getD i I2.ret) ∧ b' + C'.size ≤ P.size ∧
        InnerOK P C' b' κ' idOf' ∧ ∀ f, κ (idOf b') f = κCK C' ar' κ' idOf' b' f) ∨
      (∃ (C' : Array I2) (D' : List (List RL)) (ar' : Nat),
        calleeChk C' D' ar' = true ∧ (∀ i < C'.size, P.getD ((Int.ofNat (b + j) + t).toNat + i) I2.ret = C'.getD i I2.ret) ∧
        (Int.ofNat (b + j) + t).toNat + C'.size ≤ P.size ∧ ∀ f, κ (idOf (Int.ofNat (b + j) + t).toNat) f = κC C' ar' f)) :
    InnerOK P C b κ idOf := by
  intro j t hj s hs
  have hst : (step2 (.bl t) s).pc = (Int.ofNat (b + j) + t).toNat := by
    show (Int.ofNat s.pc + t).toNat = _
    rw [hs]
  rcases hT j t hj with ⟨C', D', ar', arIn', idOf', κ', b', hb', hκ', hcc, hP, hsz, hin, hκ⟩ | ⟨C', D', ar', hchk, hP, hsz, hκ⟩
  · subst hb'
    obtain ⟨s'', a1, a2, a3, a4, a5⟩ := calleeK_ok C' D' ar' arIn' idOf' κ' hκ' P _ hcc hP hsz hin s t hst
    refine ⟨s'', a1, a2, ?_, a4, a5⟩
    rw [a3, hκ]
  · obtain ⟨s'', a1, a2, a3, a4, a5⟩ := calleeA_ok _ _ _ hchk P _ hP hsz s t hst
    exact ⟨s'', a1, a2, by rw [a3, hκ], a4, a5⟩

def fE5 : SirZAsm.E := SirZAsm.E.op .add (SirZAsm.E.call1 0 (SirZAsm.E.var 0)) (SirZAsm.E.call1 1 (SirZAsm.E.var 0))
def kLeaf5 : Array I2 := fcode novR 1 (SirZAsm.E.op .add (SirZAsm.E.var 0) (SirZAsm.E.lit 2))
def cTop05 (A B : Nat) : Array I2 := fcodeG 1 (compileS2 novR 1 (fun i => if i = 0 then A else B) 2 0 fE5)
def cTopM5 : Array I2 := cTop05 27 55
def cMid5 : Array I2 := fcodeG 1 (compileS2 novR 1 (fun _ => 45) 29 0 fE)
theorem cTopM5_size : cTopM5.size = 27 := by decide +kernel
theorem cMid5_size : cMid5.size = 18 := by decide +kernel
theorem kLeaf5_size : kLeaf5.size = 10 := by decide +kernel
def idOfF5 : Nat → Nat := fun a => if a = 27 then 0 else 1
/-- 番号 0 は入れ子の `m`、それ以外は葉 `k` -/
def κI5 : Nat → FSt → SirZAsm.W := fun i f => if i = 0 then κCK cMid5 1 κN idOfN 27 f else κC kLeaf5 1 f
theorem κI5_argdep : ∀ id (f g : FSt), (∀ i, i < arInN id → f.r i = g.r i) → κI5 id f = κI5 id g := by
  intro id f g h
  simp only [κI5]
  split
  · exact κCK_argdep cMid5 1 κN idOfN 27 f g h
  · exact κC_argdep kLeaf5 1 f g h
theorem cTopM5_chk : calleeChkK cTopM5 (autoDCK cTopM5 1) 1 0 idOfF5 arInN = true := by decide +kernel
theorem cMid5_chk : calleeChkK cMid5 (autoDCK cMid5 1) 1 27 idOfN arInN = true := by decide +kernel
theorem kLeaf5_chk : calleeChk kLeaf5 (autoDC kLeaf5 1) 1 = true := by decide +kernel

def blOnlyT : Bool := (List.range 27).all (fun j => match cTopM5.getD j I2.ret with
  | .bl t => decide ((j = 5 ∧ t = 22) ∨ (j = 10 ∧ t = 45))
  | _ => true)
theorem blOnlyT_t : blOnlyT = true := by decide +kernel
theorem cTopM5_bl (j : Nat) (t : Int) (h : cTopM5.getD j I2.ret = I2.bl t) : (j = 5 ∧ t = 22) ∨ (j = 10 ∧ t = 45) := by
  have hj : j < 27 := Classical.byContradiction fun hh => by
    have : cTopM5.getD j I2.ret = I2.ret := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [cTopM5_size]; omega)]; rfl
    rw [this] at h; cases h
  have := (List.all_eq_true.mp blOnlyT_t) j (List.mem_range.mpr hj)
  rw [h] at this; simpa using this
def blOnlyM : Bool := (List.range 18).all (fun j => match cMid5.getD j I2.ret with
  | .bl t => decide (j = 5 ∧ t = 13)
  | _ => true)
theorem blOnlyM_t : blOnlyM = true := by decide +kernel
theorem cMid5_bl (j : Nat) (t : Int) (h : cMid5.getD j I2.ret = I2.bl t) : j = 5 ∧ t = 13 := by
  have hj : j < 18 := Classical.byContradiction fun hh => by
    have : cMid5.getD j I2.ret = I2.ret := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [cMid5_size]; omega)]; rfl
    rw [this] at h; cases h
  have := (List.all_eq_true.mp blOnlyM_t) j (List.mem_range.mpr hj)
  rw [h] at this; simpa using this

def tblT5c (o : Nat) : Bool := (List.range 100).all (fun i => decide (κCK cTopM5 1 κI5 idOfF5 0 (gz (o + i)) = encode (some (((o + i : Nat) : Int) + ((o + i : Nat) : Int) + 4))))

theorem tblT5c_0 : tblT5c 0 = true := by decide +kernel
theorem tblT5c_100 : tblT5c 100 = true := by decide +kernel
theorem tblT5c_200 : tblT5c 200 = true := by decide +kernel
theorem tblT5c_300 : tblT5c 300 = true := by decide +kernel
theorem tblT5c_400 : tblT5c 400 = true := by decide +kernel
theorem tblT5c_500 : tblT5c 500 = true := by decide +kernel
theorem tblT5c_600 : tblT5c 600 = true := by decide +kernel
theorem tblT5c_700 : tblT5c 700 = true := by decide +kernel
theorem tblT5c_800 : tblT5c 800 = true := by decide +kernel
theorem tblT5c_900 : tblT5c 900 = true := by decide +kernel
theorem tblT5c_1000 : tblT5c 1000 = true := by decide +kernel
theorem tblT5c_all (k : Nat) (hk : k ≤ 10) : tblT5c (100 * k) = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tblT5c_0
  · exact tblT5c_100
  · exact tblT5c_200
  · exact tblT5c_300
  · exact tblT5c_400
  · exact tblT5c_500
  · exact tblT5c_600
  · exact tblT5c_700
  · exact tblT5c_800
  · exact tblT5c_900
  · exact tblT5c_1000
theorem tblT5_z (z : Nat) (hz : z ≤ 1000) : κCK cTopM5 1 κI5 idOfF5 0 (gz z) = encode (some ((z : Int) + (z : Int) + 4)) := by
  have h := (List.all_eq_true.mp (tblT5c_all (z / 100) (by omega))) (z % 100) (List.mem_range.mpr (by omega))
  have e : 100 * (z / 100) + z % 100 = z := by omega
  rw [e] at h
  simpa using h

theorem κCK_cTopM5_enc (f : FSt) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) (h : f.r 0 = encode (some z)) :
    κCK cTopM5 1 κI5 idOfF5 0 f = encode (some (z + z + 4)) := by
  have e : κCK cTopM5 1 κI5 idOfF5 0 f = κCK cTopM5 1 κI5 idOfF5 0 (gz z.toNat) := by
    apply κCK_argdep
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [gz, h, Int.toNat_of_nonneg h0]
  rw [e]
  have := tblT5_z z.toNat (by omega)
  simpa [Int.toNat_of_nonneg h0] using this

/-! ## 実例 -/

def asExT : List SirZAsm.E := [SirZAsm.E.op .sub (SirZAsm.E.var 0) (SirZAsm.E.lit 1), SirZAsm.E.op .add (SirZAsm.E.var 1) (SirZAsm.E.call1 0 (SirZAsm.E.var 0))]
def tgtT : Nat → Nat := fun _ => 0
def bodyT : Nat → SirZAsm.E := fun _ => SirZAsm.E.op .add (SirZAsm.E.op .add (SirZAsm.E.var 0) (SirZAsm.E.var 0)) (SirZAsm.E.lit 4)
def ΦT : Nat → List (Option Int) → Option Int := leafΦ bodyT
def DomT : Nat → List (Option Int) → Prop := fun _ vs => ∃ z, vs = [some z] ∧ 0 ≤ z ∧ z ≤ 1000
def κT : Nat → FSt → SirZAsm.W := fun _ f => κCK cTopM5 1 κI5 idOfF5 0 f
def bodyExT : Array I2 := loopCode novR tgtT cEx vEx asExT 68
def P2ExT : Array I2 := cTopM5 ++ cMid5 ++ hLeaf ++ kLeaf5 ++ #[I2.ret, I2.ret, I2.ret] ++ bodyExT
def s0T : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := 68, lr := 0, stk := [] }
def f0T : FSt := { r := s0T.r, m := s0T.m, n := false, z := false, c := false, v := false, pc := 0 }
def itemsExT : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 2, .ins (emb (I.ldr 0 1)), .bL 6, .lab 2, .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.movz 13)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.str 0 3)), .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 4)), .ins (emb (I.ldr 0 4)), .ins (FI.call 0), .ins (emb (I.mov 10 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 10 13)), .bcL (embC .ne) 3, .ins (emb (I.mov 0 9)), .bL 4, .lab 3, .ins (emb (I.movz 13)), .ins (emb (I.adds 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .lab 4, .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 5, .ins (emb (I.movz 0)), .lab 6]

theorem P2ExT_size : P2ExT.size = 68 + bodyExT.size := by simp [P2ExT, cTopM5_size, cMid5_size, hLeaf_size, kLeaf5_size]; omega

theorem hG_ExT : ∀ k x, bodyExT[k]? = some x → P2ExT[68 + k]? = some x := by
  intro k x h
  have hs : (cTopM5 ++ cMid5 ++ hLeaf ++ kLeaf5 ++ #[I2.ret, I2.ret, I2.ret]).size = 68 := by simp [cTopM5_size, cMid5_size, hLeaf_size, kLeaf5_size]
  have e1 : P2ExT[68 + k]? = bodyExT[k]? := by
    simp only [P2ExT, Array.getElem?_append, hs]
    rw [if_neg (by omega)]
    simp
  rw [e1]; exact h



theorem embTop_t : (List.range cTopM5.size).all (fun i => decide (P2ExT.getD (0 + i) I2.ret = cTopM5.getD i I2.ret)) = true := by decide +kernel
theorem embM_t : (List.range cMid5.size).all (fun i => decide (P2ExT.getD (27 + i) I2.ret = cMid5.getD i I2.ret)) = true := by decide +kernel
theorem embH_t : (List.range hLeaf.size).all (fun i => decide (P2ExT.getD (45 + i) I2.ret = hLeaf.getD i I2.ret)) = true := by decide +kernel
theorem embK_t : (List.range kLeaf5.size).all (fun i => decide (P2ExT.getD (55 + i) I2.ret = kLeaf5.getD i I2.ret)) = true := by decide +kernel

theorem P2ExT_out (i : Nat) (hi : i < cTopM5.size) : P2ExT.getD (0 + i) I2.ret = cTopM5.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embTop_t) i (List.mem_range.mpr hi)
theorem P2ExT_m (i : Nat) (hi : i < cMid5.size) : P2ExT.getD (27 + i) I2.ret = cMid5.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embM_t) i (List.mem_range.mpr hi)
theorem P2ExT_h (i : Nat) (hi : i < hLeaf.size) : P2ExT.getD (45 + i) I2.ret = hLeaf.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embH_t) i (List.mem_range.mpr hi)
theorem P2ExT_k (i : Nat) (hi : i < kLeaf5.size) : P2ExT.getD (55 + i) I2.ret = kLeaf5.getD i I2.ret := by
  simpa using (List.all_eq_true.mp embK_t) i (List.mem_range.mpr hi)

/-- `m`(`cMid5`)の中の呼び(葉 `hLeaf`)の契約 -/
theorem PNT_mid : InnerOK P2ExT cMid5 27 κN idOfN := by
  refine innerOK_of_chk P2ExT cMid5 27 κN idOfN (fun _ => (hLeaf, autoDC hLeaf 1, 1)) ?_
  intro j t' hj
  obtain ⟨rfl, rfl⟩ := cMid5_bl j t' hj
  have e : (Int.ofNat (27 + 5) + 13).toNat = 45 := by decide
  rw [e]
  exact ⟨hLeaf_chk, fun i hi => P2ExT_h i hi, by simp [P2ExT, cTopM5_size, cMid5_size, hLeaf_size, kLeaf5_size]; omega, fun f => by simp [κN, idOfN]⟩

/-- 外側 `cTopM5` の 2 つの呼び: 5 番地は入れ子の `m`、10 番地は葉 `k` -/
theorem PNT_inner : InnerOK P2ExT cTopM5 0 κI5 idOfF5 := by
  refine innerOK_mixed P2ExT cTopM5 0 κI5 idOfF5 ?_
  intro j t' hj
  rcases cTopM5_bl j t' hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : (Int.ofNat (0 + 5) + 22).toNat = 27 := by decide
    refine Or.inl ⟨cMid5, autoDCK cMid5 1, 1, arInN, idOfN, κN, 27, e, fun _ f g h => κC_argdep hLeaf 1 f g h,
      calleeChkK_sound _ _ _ _ _ _ cMid5_chk, fun i hi => P2ExT_m i hi, by simp [P2ExT, cTopM5_size, cMid5_size, hLeaf_size, kLeaf5_size]; omega,
      PNT_mid, fun f => ?_⟩
    simp [κI5, idOfF5]
  · have e : (Int.ofNat (0 + 10) + 45).toNat = 55 := by decide
    refine Or.inr ⟨kLeaf5, autoDC kLeaf5 1, 1, kLeaf5_chk, ?_, ?_, fun f => ?_⟩
    · rw [e]; exact fun i hi => P2ExT_k i hi
    · rw [e]; simp [P2ExT, cTopM5_size, cMid5_size, hLeaf_size, kLeaf5_size]; omega
    · rw [e]; simp [κI5, idOfF5]

theorem ΦT_val (f : Nat) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) : ΦT f [some z] = some (z + z + 4) := by
  have hM : (3000 : Int) < M := by unfold M; decide
  have e1 : clamp (4 : Int) = some 4 := by simp [clamp]; omega
  have e2 : clamp (z + z) = some (z + z) := by simp [clamp]; omega
  have e3 : clamp (z + z + 4) = some (z + z + 4) := by simp [clamp]; omega
  simp [ΦT, leafΦ, bodyT, sem, envOf, arith, arithInt, e1, e2, e3]

theorem hcallT : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgtT f → vs.length = (fun _ => 1) f → (∀ v ∈ vs, ∃ z, v = some z) →
    (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) → DomT f vs →
    ∃ s', Steps2 P2ExT s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (ΦT f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro f vs s hpc hlen hall hin hreg hdom
  obtain ⟨z, rfl, h0, h1⟩ := hdom
  have hr0 : s.r 0 = encode (some z) := by simpa using hreg 0 (by simp)
  obtain ⟨s', a1, a2, a3, a4, a5, a6⟩ := calleeK_entry cTopM5 (autoDCK cTopM5 1) 1 arInN idOfF5 κI5 κI5_argdep P2ExT 0
    (calleeChkK_sound _ _ _ _ _ _ cTopM5_chk) P2ExT_out (by simp [P2ExT, cTopM5_size, cMid5_size, hLeaf_size, kLeaf5_size]) PNT_inner s (by simpa [tgtT] using hpc)
  refine ⟨s', a1, a2, ?_, a4, a5, a6⟩
  rw [a3, κCK_cTopM5_enc (liftF s) z h0 h1 (by simpa [liftF] using hr0), ΦT_val f z h0 h1]

theorem exT_ldom : LDom ΦT DomT cEx vEx asExT 3 ρEx := by
  have hM := M_big
  simp (config := {decide := true}) [LDom, vEx, asExT, Term, ρEx, sem2, envOf, sem, arith, arithInt, clamp, ΦT, leafΦ, bodyT, DomT, callSem, cmpSem, CmpOp.holds]

theorem hbT : ∀ f : Nat, (bodyT f).lits := by
  intro f; simp [bodyT, E.lits, M]

theorem exT_reach : ∃ s', Steps2 P2ExT s0T s' ∧ s'.pc = 68 + bodyExT.size ∧
    s'.r 0 = encode (LΦ ΦT cEx vEx asExT 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR ΦT DomT
    (leafΦ_inR bodyT hbT) novR_sound (novR_sound2 _) tgtT (fun _ => 1) P2ExT hcallT
    cEx vEx asExT (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asExT])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asExT])
    (by intro x hx; simp [asExT] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asExT, M]) 68 hG_ExT
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s0T exT_ldom rfl
    (fun j hj => by simp [s0T])
  exact ⟨s', h1, h2, h3⟩

def callPosOKT (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call id)), some (.bl t) =>
        decide (id = 0) && decide (t = -((68 + j : Nat) : Int)) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

/-- **実例**: 分岐を持つ呼び先(`p > 0` なら `p`、でなければ niche。11 命令に `bc le`)を呼ぶ末尾呼びループ -/
theorem loop_exampleT : ∃ g, HaltsK κT itemsExT f0T g ∧ g.r 0 = encode (LΦ ΦT cEx vEx asExT 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := exT_reach
  have hs : (toLCs idOfN 68 bodyExT).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idOfN 68 bodyExT with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsExT q = true := by
    have : (match toLCs idOfN 68 bodyExT with | some q => labOKbL itemsExT q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idOfN 68 bodyExT with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOKT q bodyExT = true := by
    have : (match toLCs idOfN 68 bodyExT with | some q => callPosOKT q bodyExT | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyExT.size := by
    have : (match toLCs idOfN 68 bodyExT with | some q => decide (q.size = bodyExT.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2ExT.size = 68 + q.size := by rw [hsz, P2ExT_size]
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyExT[j]? = some (.bl t) ∧
      (id = 0 ∧ t = -((68 + j : Nat) : Int)) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyExT[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, ⟨this.1.1, this.1.2⟩, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2ExT (68 + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2ExT[68 + j]? = some (.bl t) → ∀ s : St, Steps2 P2ExT s0T s → s.pc = 68 + j →
      ∃ s'', Steps2 P2ExT (step2 (.bl t) s) s'' ∧ s''.pc = 68 + j + 1 ∧ s''.r 0 = κT id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, ⟨_, ht⟩, _⟩ := hcp j h id he
    have hP' : P2ExT[68 + j]? = some (.bl t') := by
      have hs' : (cTopM5 ++ cMid5 ++ hLeaf ++ kLeaf5 ++ #[I2.ret, I2.ret, I2.ret]).size = 68 := by simp [cTopM5_size, cMid5_size, hLeaf_size, kLeaf5_size]
      simp only [P2ExT, Array.getElem?_append, hs']
      rw [if_neg (by omega)]
      simpa using hb
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    have hst : (step2 (.bl t) s).pc = 0 := by
      show (Int.ofNat s.pc + t).toNat = 0
      rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
    obtain ⟨s'', a1, a2, a3, a4, -⟩ := calleeK_ok cTopM5 (autoDCK cTopM5 1) 1 arInN idOfF5 κI5 κI5_argdep P2ExT 0
      (calleeChkK_sound _ _ _ _ _ _ cTopM5_chk) P2ExT_out (by simp [P2ExT, cTopM5_size, cMid5_size, hLeaf_size, kLeaf5_size]) PNT_inner s t hst
    exact ⟨s'', a1, by rw [a2, hpc], by simpa [κT] using a3, a4⟩
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2ExT[68 + j]? = some (.bl t) → ∀ s : St, Steps2 P2ExT s0T s → s.pc = 68 + j →
      ∀ s'', Steps2 P2ExT (step2 (.bl t) s) s'' → s''.pc = 68 + j + 1 →
      ∀ u, Steps2 P2ExT (step2 (.bl t) s) u → Steps2 P2ExT u s'' → u.pc = 68 + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2ExT 68 q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk' κT (fun _ => 1) (fun _ => by decide)
    (fun id f g h => by simpa [κT] using κCK_argdep cTopM5 1 κI5 idOfF5 0 f g h) P2ExT 68 q
    (embedL_of_toLCs idOfN P2ExT bodyExT 68 q hq hG_ExT) hF s0T hcall hav hS itemsExT hL (autoDL q) hD.1 hD.2 (by simp [s0T]) _ s'
    ⟨h1, by omega, h3⟩ f0T ?_ rfl
  simp [RelX, relS, s0T, f0T]




#print axioms SirZBody.loop_exampleT
end SirZBody
