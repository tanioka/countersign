import SirZLoopR
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (22): 呼び先がコンパイラの出した入れ子の関数(SirZLoopZ)

`loop_example8` の外側の呼び先 `cOut` は手書きだった。ここでは外側の呼び先 `f p = (h p) + 1`(`h p = p + 1`)を、コンパイラの模型
`fcodeG 1 (compileS2 …)`(呼びを含む式のコード)で出したものにする(`cOutR`、18 命令)。呼びの命令 `bl` は 5 番地目で、`h`(`hLeaf`)の頭 18 番地へ飛ぶ。
外側の呼び先の検査器 `calleeChkK`・神託の値 `κCK`・入れ子の契約 `InnerOK` を、手書きでなくこのコードについて示す。
-/
namespace SirZBody

def fE : SirZAsm.E := SirZAsm.E.op .add (SirZAsm.E.call1 0 (SirZAsm.E.var 0)) (SirZAsm.E.lit 1)
def cOutR0 (T : Nat) : Array I2 := fcodeG 1 (compileS2 novR 1 (fun _ => T) 2 0 fE)
/-- コンパイラの模型が出す外側の呼び先(呼び先 `h` の位置は自分の大きさ = 18) -/
def cOutR : Array I2 := cOutR0 (cOutR0 0).size
theorem cOutR_size : cOutR.size = 18 := by decide +kernel
theorem cOutR_chk : calleeChkK cOutR (autoDCK cOutR 1) 1 0 idOfN arInN = true := by decide +kernel

/-- 外側の呼び先の中の `bl` は 5 番地目の 1 つだけ(行き先は +13) -/
def blOnlyB : Bool := (List.range 18).all (fun j => match cOutR.getD j I2.ret with
  | .bl t => decide (j = 5 ∧ t = 13)
  | _ => true)
theorem blOnlyB_t : blOnlyB = true := by decide +kernel
theorem cOutR_bl (j : Nat) (t : Int) (h : cOutR.getD j I2.ret = I2.bl t) : j = 5 ∧ t = 13 := by
  have hj : j < 18 := Classical.byContradiction fun hh => by
    have : cOutR.getD j I2.ret = I2.ret := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [cOutR_size]; omega)]; rfl
    rw [this] at h; cases h
  have := (List.all_eq_true.mp blOnlyB_t) j (List.mem_range.mpr hj)
  rw [h] at this; simpa using this

def gz (z : Nat) : FSt := { r := fun i => if i = 0 then encode (some (z : Int)) else 0, m := fun _ => 0, n := false, z := false, c := false, v := false, pc := 0 }

def tblB : Bool := (List.range 1001).all (fun z => decide (κCK cOutR 1 κN idOfN 0 (gz z) = encode (some ((z : Int) + 2))))
theorem tblB_t : tblB = true := by decide +kernel

/-- 外側の呼び先 `f p = (h p) + 1` の神託の値: `0 ≤ z ≤ 1000` なら `z + 2`(引数だけに依る性質と、全部の `z` の走りを `decide +kernel` で) -/
theorem κCK_cOutR_enc (f : FSt) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) (h : f.r 0 = encode (some z)) :
    κCK cOutR 1 κN idOfN 0 f = encode (some (z + 2)) := by
  have e : κCK cOutR 1 κN idOfN 0 f = κCK cOutR 1 κN idOfN 0 (gz z.toNat) := by
    apply κCK_argdep
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [gz, h, Int.toNat_of_nonneg h0]
  rw [e]
  have := (List.all_eq_true.mp tblB_t) z.toNat (List.mem_range.mpr (by omega))
  simpa [Int.toNat_of_nonneg h0] using this

/-! ## 実例 -/

def asExZ : List SirZAsm.E := [SirZAsm.E.op .sub (SirZAsm.E.var 0) (SirZAsm.E.lit 1), SirZAsm.E.op .add (SirZAsm.E.var 1) (SirZAsm.E.call1 0 (SirZAsm.E.var 0))]
def tgtZ : Nat → Nat := fun _ => 0
def bodyZ : Nat → SirZAsm.E := fun _ => SirZAsm.E.op .add (SirZAsm.E.var 0) (SirZAsm.E.lit 2)
def ΦZ : Nat → List (Option Int) → Option Int := leafΦ bodyZ
def DomZ : Nat → List (Option Int) → Prop := fun _ vs => ∃ z, vs = [some z] ∧ 0 ≤ z ∧ z ≤ 1000
def κZ : Nat → FSt → SirZAsm.W := fun _ f => κCK cOutR 1 κN idOfN 0 f
def bodyExZ : Array I2 := loopCode novR tgtZ cEx vEx asExZ 31
def P2ExZ : Array I2 := cOutR ++ hLeaf ++ #[I2.ret, I2.ret, I2.ret] ++ bodyExZ
def s0Z : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := 31, lr := 0, stk := [] }
def f0Z : FSt := { r := s0Z.r, m := s0Z.m, n := false, z := false, c := false, v := false, pc := 0 }
def itemsExZ : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 2, .ins (emb (I.ldr 0 1)), .bL 6, .lab 2, .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.movz 13)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.str 0 3)), .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 4)), .ins (emb (I.ldr 0 4)), .ins (FI.call 0), .ins (emb (I.mov 10 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 10 13)), .bcL (embC .ne) 3, .ins (emb (I.mov 0 9)), .bL 4, .lab 3, .ins (emb (I.movz 13)), .ins (emb (I.adds 9 9 10)), .ins (emb (I.csel 0 13 9 Cond.vs)), .lab 4, .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 5, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 5, .ins (emb (I.movz 0)), .lab 6]

theorem P2ExZ_size : P2ExZ.size = 31 + bodyExZ.size := by simp [P2ExZ, cOutR_size, hLeaf_size]; omega

theorem P2ExZ_out (i : Nat) (hi : i < cOutR.size) : P2ExZ.getD (0 + i) I2.ret = cOutR.getD i I2.ret := by
  have : P2ExZ[0 + i]? = cOutR[i]? := by
    simp only [P2ExZ, Nat.zero_add]
    rw [Array.getElem?_append_left (by simp [cOutR_size, hLeaf_size] at hi ⊢; omega), Array.getElem?_append_left (by simp [cOutR_size, hLeaf_size] at hi ⊢; omega),
      Array.getElem?_append_left hi]
  simp only [Nat.zero_add] at this ⊢
  simp [Array.getD_eq_getD_getElem?, this]

theorem P2ExZ_leaf (i : Nat) (hi : i < hLeaf.size) : P2ExZ.getD (18 + i) I2.ret = hLeaf.getD i I2.ret := by
  have h5 : cOutR.size = 18 := by simp [cOutR_size]
  have : P2ExZ[18 + i]? = hLeaf[i]? := by
    simp only [P2ExZ]
    have hl : hLeaf.size = 10 := hLeaf_size
    rw [Array.getElem?_append_left (by simp [h5, hl] at hi ⊢; omega), Array.getElem?_append_left (by simp [h5, hl] at hi ⊢; omega),
      Array.getElem?_append_right (by simp [h5])]
    simp [h5]
  simp [Array.getD_eq_getD_getElem?, this]

theorem hG_ExZ : ∀ k x, bodyExZ[k]? = some x → P2ExZ[31 + k]? = some x := by
  intro k x h
  have hs : (cOutR ++ hLeaf ++ #[I2.ret, I2.ret, I2.ret]).size = 31 := by simp [cOutR_size, hLeaf_size]
  have e1 : P2ExZ[31 + k]? = bodyExZ[k]? := by
    simp only [P2ExZ, Array.getElem?_append, hs]
    rw [if_neg (by omega)]
    simp
  rw [e1]; exact h

theorem PNZ_inner : InnerOK P2ExZ cOutR 0 κN idOfN := by
  refine innerOK_of_chk P2ExZ cOutR 0 κN idOfN (fun _ => (hLeaf, autoDC hLeaf 1, 1)) ?_
  intro j t' hj
  obtain ⟨rfl, rfl⟩ := cOutR_bl j t' hj
  have e : (Int.ofNat (0 + 5) + 13).toNat = 18 := by decide
  rw [e]
  refine ⟨hLeaf_chk, fun i hi => P2ExZ_leaf i hi, by simp [P2ExZ, cOutR_size, hLeaf_size]; omega, fun f => rfl⟩

theorem ΦZ_val (f : Nat) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) : ΦZ f [some z] = some (z + 2) := by
  have hM : (3000 : Int) < M := by unfold M; decide
  have e1 : clamp (2 : Int) = some 2 := by simp [clamp]; omega
  have e3 : clamp (z + 2) = some (z + 2) := by simp [clamp]; omega
  simp [ΦZ, leafΦ, bodyZ, sem, envOf, arith, arithInt, e1, e3]

theorem hcallZ : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgtZ f → vs.length = (fun _ => 1) f → (∀ v ∈ vs, ∃ z, v = some z) →
    (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) → DomZ f vs →
    ∃ s', Steps2 P2ExZ s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (ΦZ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro f vs s hpc hlen hall hin hreg hdom
  obtain ⟨z, rfl, h0, h1⟩ := hdom
  have hr0 : s.r 0 = encode (some z) := by simpa using hreg 0 (by simp)
  obtain ⟨s', a1, a2, a3, a4, a5, a6⟩ := calleeK_entry cOutR (autoDCK cOutR 1) 1 arInN idOfN κN
    (fun _ f g h => by simp only [κN]; exact κC_argdep hLeaf 1 f g h) P2ExZ 0
    (calleeChkK_sound _ _ _ _ _ _ cOutR_chk) P2ExZ_out (by simp [P2ExZ, cOutR_size, hLeaf_size]) PNZ_inner s (by simpa [tgtZ] using hpc)
  refine ⟨s', a1, a2, ?_, a4, a5, a6⟩
  rw [a3, κCK_cOutR_enc (liftF s) z h0 h1 (by simpa [liftF] using hr0), ΦZ_val f z h0 h1]

theorem exZ_ldom : LDom ΦZ DomZ cEx vEx asExZ 3 ρEx := by
  have hM := M_big
  simp (config := {decide := true}) [LDom, vEx, asExZ, Term, ρEx, sem2, envOf, sem, arith, arithInt, clamp, ΦZ, leafΦ, bodyZ, DomZ, callSem, cmpSem, CmpOp.holds]

theorem hbZ : ∀ f : Nat, (bodyZ f).lits := by
  intro f; simp [bodyZ, E.lits, M]

theorem exZ_reach : ∃ s', Steps2 P2ExZ s0Z s' ∧ s'.pc = 31 + bodyExZ.size ∧
    s'.r 0 = encode (LΦ ΦZ cEx vEx asExZ 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR ΦZ DomZ
    (leafΦ_inR bodyZ hbZ) novR_sound (novR_sound2 _) tgtZ (fun _ => 1) P2ExZ hcallZ
    cEx vEx asExZ (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asExZ])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asExZ])
    (by intro x hx; simp [asExZ] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asExZ, M]) 31 hG_ExZ
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s0Z exZ_ldom rfl
    (fun j hj => by simp [s0Z])
  exact ⟨s', h1, h2, h3⟩

def callPosOKZ (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call id)), some (.bl t) =>
        decide (id = 0) && decide (t = -((31 + j : Nat) : Int)) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

/-- **実例**: 分岐を持つ呼び先(`p > 0` なら `p`、でなければ niche。11 命令に `bc le`)を呼ぶ末尾呼びループ -/
theorem loop_exampleZ : ∃ g, HaltsK κZ itemsExZ f0Z g ∧ g.r 0 = encode (LΦ ΦZ cEx vEx asExZ 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := exZ_reach
  have hs : (toLCs idOfN 31 bodyExZ).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idOfN 31 bodyExZ with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsExZ q = true := by
    have : (match toLCs idOfN 31 bodyExZ with | some q => labOKbL itemsExZ q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idOfN 31 bodyExZ with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOKZ q bodyExZ = true := by
    have : (match toLCs idOfN 31 bodyExZ with | some q => callPosOKZ q bodyExZ | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyExZ.size := by
    have : (match toLCs idOfN 31 bodyExZ with | some q => decide (q.size = bodyExZ.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2ExZ.size = 31 + q.size := by rw [hsz, P2ExZ_size]
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyExZ[j]? = some (.bl t) ∧
      (id = 0 ∧ t = -((31 + j : Nat) : Int)) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyExZ[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, ⟨this.1.1, this.1.2⟩, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2ExZ (31 + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2ExZ[31 + j]? = some (.bl t) → ∀ s : St, Steps2 P2ExZ s0Z s → s.pc = 31 + j →
      ∃ s'', Steps2 P2ExZ (step2 (.bl t) s) s'' ∧ s''.pc = 31 + j + 1 ∧ s''.r 0 = κZ id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, ⟨_, ht⟩, _⟩ := hcp j h id he
    have hP' : P2ExZ[31 + j]? = some (.bl t') := by
      have hs' : (cOutR ++ hLeaf ++ #[I2.ret, I2.ret, I2.ret]).size = 31 := by simp [cOutR_size, hLeaf_size]
      simp only [P2ExZ, Array.getElem?_append, hs']
      rw [if_neg (by omega)]
      simpa using hb
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    have hst : (step2 (.bl t) s).pc = 0 := by
      show (Int.ofNat s.pc + t).toNat = 0
      rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
    obtain ⟨s'', a1, a2, a3, a4, -⟩ := calleeK_ok_chk cOutR (autoDCK cOutR 1) 1 arInN idOfN κN
      (fun _ f g h => by simp only [κN]; exact κC_argdep hLeaf 1 f g h) P2ExZ 0 cOutR_chk P2ExZ_out
      (by simp [P2ExZ, cOutR_size, hLeaf_size]) (fun _ => (hLeaf, autoDC hLeaf 1, 1)) (fun j' t' hj' => by
        obtain ⟨rfl, rfl⟩ := cOutR_bl j' t' hj'
        have e : (Int.ofNat (0 + 5) + 13).toNat = 18 := by decide
        rw [e]
        exact ⟨hLeaf_chk, fun i hi => P2ExZ_leaf i hi, by simp [P2ExZ, cOutR_size, hLeaf_size]; omega, fun f => rfl⟩) s t hst
    exact ⟨s'', a1, by rw [a2, hpc], by simpa [κZ] using a3, a4⟩
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2ExZ[31 + j]? = some (.bl t) → ∀ s : St, Steps2 P2ExZ s0Z s → s.pc = 31 + j →
      ∀ s'', Steps2 P2ExZ (step2 (.bl t) s) s'' → s''.pc = 31 + j + 1 →
      ∀ u, Steps2 P2ExZ (step2 (.bl t) s) u → Steps2 P2ExZ u s'' → u.pc = 31 + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2ExZ 31 q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk' κZ (fun _ => 1) (fun _ => by decide)
    (fun id f g h => by simpa [κZ] using κCK_argdep cOutR 1 κN idOfN 0 f g h) P2ExZ 31 q
    (embedL_of_toLCs idOfN P2ExZ bodyExZ 31 q hq hG_ExZ) hF s0Z hcall hav hS itemsExZ hL (autoDL q) hD.1 hD.2 (by simp [s0Z]) _ s'
    ⟨h1, by omega, h3⟩ f0Z ?_ rfl
  simp [RelX, relS, s0Z, f0Z]



#print axioms SirZBody.loop_exampleZ
end SirZBody
