import SirZLoopQ
import SirZLoopI
open SirZT SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (17): 入れ子の呼び先をループ本体から呼ぶ実例(SirZLoopR)

`calleeK_ok` は `bl` で入る形。`loop_ok` の呼び先の契約 `hcall` は入口 `pc = tgt f` の状態から直接始まる(`lr` は何でもよい)ので、入口の形 `calleeK_entry` を先に示す。
-/
namespace SirZBody

/-- 入口の形: 状態 `s0` が呼び先 `C` の先頭(`pc = b`)にあれば、`lr` に戻り、`x0 = κCK`、記憶・`lr`・スタックは元のまま -/
theorem calleeK_entry (C : Array I2) (D : List (List RL)) (ar : Nat) (arIn : Nat → Nat) (idOf : Nat → Nat)
    (κ : Nat → FSt → SirZT.W) (hκ : ∀ id (f g : FSt), (∀ i, i < arIn id → f.r i = g.r i) → κ id f = κ id g)
    (P : Array I2) (b : Nat) (hcc : CCK C D ar b idOf arIn)
    (hP : ∀ i < C.size, P.getD (b + i) I2.ret = C.getD i I2.ret) (hsz : b + C.size ≤ P.size) (hin : InnerOK P C b κ idOf)
    (s0 : St) (s0pc : s0.pc = b) :
    ∃ s'', Steps2 P s0 s'' ∧ s''.pc = s0.lr ∧ s''.r 0 = κCK C ar κ idOf b (liftF s0) ∧
      s''.m = s0.m ∧ s''.lr = s0.lr ∧ s''.stk = s0.stk := by
  have hcc0 := hcc
  obtain ⟨h3, hc0, hcl, hcr, hd0, hdr, hd1, hbody⟩ := hcc
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s0 := ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = canon s0.r ar := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = step2 I2.enter t0 := ⟨_, rfl⟩
  have s1pc : s1.pc = b + 1 := by simp [hs1, step2, s0pc]
  have t1pc : t1.pc = 1 := by simp [ht1, step2, ht0, canon]
  have hI : InvK C D b ((s0.m, s0.lr) :: s0.stk) t1.stk s1 t1 := by
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, rfl⟩
    · intro k hk
      have hk0 := hd1 k (by rw [t1pc] at hk; exact hk)
      obtain ⟨i, hi, rfl⟩ := hd0 k hk0
      simp [RegAt, hs1, ht1, step2, ht0, canon, hi]
    · intro k _; simp [hs1, ht1, step2]
    · simp [hs1, step2]
  obtain ⟨n, u, g2, hn1, hn2, hn4, hn5⟩ :=
    calleeK_reach C D ar arIn b idOf κ hκ hcc0 P hP hsz hin _ _ C.size s1 t1 (by omega) hI
  have hPb : P.getD b I2.ret = I2.enter := by simpa using (hP 0 (by omega)).trans hc0
  have g1 : Steps2 P s0 s1 := by
    rw [hs1]; exact steps2_one P s0 I2.enter (by omega) (by rw [s0pc]; exact hPb)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := hn1
  have upc : u.pc = b + (C.size - 2) := by rw [u3, hn2]; omega
  have hPl : P.getD u.pc I2.ret = I2.leave := by rw [upc]; exact (hP (C.size - 2) (by omega)).trans hcl
  have g3 : Steps2 P u (step2 I2.leave u) := steps2_one P u _ (by omega) hPl
  obtain ⟨u2s, hu2s⟩ : ∃ u2s, u2s = step2 I2.leave u := ⟨_, rfl⟩
  have hu2 : u2s = { u with pc := u.pc + 1, m := s0.m, lr := s0.lr, stk := s0.stk } := by
    rw [hu2s]; simp [step2, u6]
  have u2pc : u2s.pc = b + (C.size - 1) := by rw [hu2]; simp [upc]; omega
  have hPr : P.getD u2s.pc I2.ret = I2.ret := by rw [u2pc]; exact (hP (C.size - 1) (by omega)).trans hcr
  have g4 : Steps2 P u2s (step2 I2.ret u2s) := steps2_one P u2s _ (by omega) hPr
  refine ⟨step2 I2.ret u2s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have g3' : Steps2 P u u2s := by rw [hu2s]; exact g3
    exact g1.trans (g2.trans (g3'.trans g4))
  · simp [step2, hu2]
  · have hr0 : u.r 0 = (execK κ idOf b C n t1).r 0 := u4 (RL.r 0) (by rw [hn2]; exact hdr)
    have hk : κCK C ar κ idOf b (liftF s0) = (execK κ idOf b C n t1).r 0 := by
      have e1 : execK κ idOf b C (n + 1) t0 = execK κ idOf b C n t1 := by
        rw [execK_step]
        have : C.getD t0.pc I2.ret = I2.enter := by rw [ht0]; exact hc0
        rw [this, ht1]; rfl
      have e2 : runLK κ idOf b C C.size t0 = execK κ idOf b C (n + 1) t0 := by
        refine runLK_exec κ idOf b C (n + 1) t0 C.size (by omega) (by rw [e1]; exact hn2) (fun i hi => ?_)
        cases i with
        | zero => show t0.pc < C.size - 2; rw [ht0]; show 0 < C.size - 2; omega
        | succ j =>
          rw [execK_step]
          have : C.getD t0.pc I2.ret = I2.enter := by rw [ht0]; exact hc0
          rw [this]
          have e : stepK κ idOf b I2.enter t0 = t1 := by rw [ht1]; rfl
          rw [e]; exact hn4 j (by omega)
      have e3 : κCK C ar κ idOf b (liftF s0) = (runLK κ idOf b C C.size t0).r 0 := by simp [κCK, liftF, ht0]
      rw [e3, e2, e1]
    rw [hk, ← hr0]; simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]

/-! ## 神託の値 -/
theorem κC_leaf1 (F : Array I2) (hsz : F.size = 11) (g0 : F.getD 0 I2.ret = I2.enter) (g1 : F.getD 1 I2.ret = I2.base (I.str 0 0))
    (g2 : F.getD 2 I2.ret = I2.base (I.ldr 0 0)) (g3 : F.getD 3 I2.ret = I2.base (I.mov 9 0))
    (g4 : F.getD 4 I2.ret = I2.base (I.movi 10 1)) (g5 : F.getD 5 I2.ret = I2.base (I.adds 9 9 10))
    (g6 : F.getD 6 I2.ret = I2.base (I.ccmpVc 9)) (g7 : F.getD 7 I2.ret = I2.base I.bvsC)
    (g8 : F.getD 8 I2.ret = I2.base (I.mov 0 9)) (g9 : F.getD 9 I2.ret = I2.leave) (g10 : F.getD 10 I2.ret = I2.ret)
    (f : FSt) : κC F 1 f = κF 0 f := by
  have hs : F.size - 2 = 9 := by rw [hsz]
  by_cases hov : (f.r 0).saddOverflow (BitVec.ofInt 64 1) = true
  · have hN := hov; simp only [show BitVec.ofInt 64 1 = 1#64 from rfl] at hN
    have e : runL F F.size (canon f.r 1) = exec F 8 (canon f.r 1) :=
      runL_exec F 8 _ F.size (by rw [hsz]; omega) (by rw [hs]; simp [exec, canon, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hN]) (fun i hi => by
        rw [hs]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [exec, canon, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hN])
    rw [κC, e]; simp [exec, canon, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hN, κF, liftF]
  · have hov' : (f.r 0).saddOverflow (BitVec.ofInt 64 1) = false := by simpa using hov
    have hc := cmpV_succ _ hov'
    simp only [show BitVec.ofInt 64 1 = 1#64 from rfl] at hov' hc
    have hc' : cmpV (0#64) (f.r 0 + 1#64) = false := hc
    have e : runL F F.size (canon f.r 1) = exec F 9 (canon f.r 1) :=
      runL_exec F 9 _ F.size (by rw [hsz]; omega) (by rw [hs]; simp [exec, canon, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hov', hc']) (fun i hi => by
        rw [hs]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [exec, canon, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hov', hc'])
    rw [κC, e]; simp [exec, canon, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, step2, step, St.set, St.flagsSub, hov', hc', κF, liftF]

theorem κC_fcF (f : FSt) : κC fcF 1 f = κF 0 f :=
  κC_leaf1 fcF fcF_size fcF_0 fcF_1 fcF_2 fcF_3 fcF_4 fcF_5 fcF_6 fcF_7 fcF_8 fcF_9 fcF_10 f

theorem hLeaf_eq : hLeaf = fcF := rfl

set_option maxRecDepth 4000 in
theorem κCK_cOut (f : FSt) : κCK cOut 1 κN idOfN 0 f = κF 0 f + κF 0 f := by
  have hN : ∀ g, κN 0 g = κF 0 g := fun g => by simp only [κN, hLeaf_eq]; exact κC_fcF g
  simp [κCK, runLK, cOut, canon, stepK, step2, step, St.set, hN, liftF, idOfN, Array.getD, κF]

theorem ofInt_sov (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) : (BitVec.ofInt 64 z).saddOverflow (BitVec.ofInt 64 1) = false := by
  have e1 : (BitVec.ofInt 64 z).toInt = z := by
    rw [BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  have e2 : (BitVec.ofInt 64 1).toInt = 1 := by
    rw [BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  simp [BitVec.saddOverflow, e1, e2]
  omega

theorem κF_enc (f : FSt) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) (h : f.r 0 = encode (some z)) :
    κF 0 f = encode (some (z + 1)) := by
  have hs := ofInt_sov z h0 h1
  simp only [encode] at h
  simp only [κF, h, hs, if_false, encode, BitVec.ofInt_add]
  simp

theorem κCK_cOut_enc (f : FSt) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) (h : f.r 0 = encode (some z)) :
    κCK cOut 1 κN idOfN 0 f = encode (some (2 * z + 2)) := by
  rw [κCK_cOut, κF_enc f z h0 h1 h]
  simp only [encode]
  rw [← BitVec.ofInt_add]
  congr 1; omega

/-! ## 実例 -/

def asEx8 : List SirZT.E := [SirZT.E.op .sub (SirZT.E.var 0) (SirZT.E.lit 1), SirZT.E.op .add (SirZT.E.var 1) (SirZT.E.call1 0 (SirZT.E.var 0))]
def tgt8 : Nat → Nat := fun _ => 0
def body8 : Nat → SirZT.E := fun _ => SirZT.E.op .add (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.lit 1)) (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.lit 1))
def Φ8 : Nat → List (Option Int) → Option Int := leafΦ body8
def Dom8 : Nat → List (Option Int) → Prop := fun _ vs => ∃ z, vs = [some z] ∧ 0 ≤ z ∧ z ≤ 1000
def κ8 : Nat → FSt → SirZT.W := fun _ f => κCK cOut 1 κN idOfN 0 f
def bodyEx8 : Array I2 := loopCode novR tgt8 cEx vEx asEx8 19
def P2Ex8 : Array I2 := cOut ++ hLeaf ++ #[I2.ret, I2.ret, I2.ret] ++ bodyEx8
def s08 : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := 19, lr := 0, stk := [] }
def f08 : FSt := { r := s08.r, m := s08.m, n := false, z := false, c := false, v := false, pc := 0 }
def itemsEx8 : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 7, .ins (emb (I.ldr 0 1)), .bL 46, .lab 7, .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 14, .ins (emb (I.mov 0 9)), .lab 14, .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 1)), .ins (emb (I.str 0 3)), .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 4)), .ins (emb (I.ldr 0 4)), .ins (FI.call 0), .ins (emb (I.mov 10 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 10 13)), .bcL (embC .ne) 28, .ins (emb (I.mov 0 9)), .bL 32, .lab 28, .ins (emb (I.adds 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 32, .ins (emb (I.mov 0 9)), .lab 32, .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 45, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 45, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 45, .ins (emb (I.movz 0)), .lab 46]

theorem P2Ex8_size : P2Ex8.size = 19 + bodyEx8.size := by simp [P2Ex8, cOut, hLeaf_size]; omega

theorem P2Ex8_out (i : Nat) (hi : i < cOut.size) : P2Ex8.getD (0 + i) I2.ret = cOut.getD i I2.ret := by
  have : P2Ex8[0 + i]? = cOut[i]? := by
    simp only [P2Ex8, Nat.zero_add]
    rw [Array.getElem?_append_left (by simp [cOut, hLeaf_size] at hi ⊢; omega), Array.getElem?_append_left (by simp [cOut, hLeaf_size] at hi ⊢; omega),
      Array.getElem?_append_left hi]
  simp only [Nat.zero_add] at this ⊢
  simp [Array.getD_eq_getD_getElem?, this]

theorem P2Ex8_leaf (i : Nat) (hi : i < hLeaf.size) : P2Ex8.getD (5 + i) I2.ret = hLeaf.getD i I2.ret := by
  have h5 : cOut.size = 5 := by simp [cOut]
  have : P2Ex8[5 + i]? = hLeaf[i]? := by
    simp only [P2Ex8]
    have hl : hLeaf.size = 11 := hLeaf_size
    rw [Array.getElem?_append_left (by simp [h5, hl] at hi ⊢; omega), Array.getElem?_append_left (by simp [h5, hl] at hi ⊢; omega),
      Array.getElem?_append_right (by simp [h5])]
    simp [h5]
  simp [Array.getD_eq_getD_getElem?, this]

theorem hG_Ex8 : ∀ k x, bodyEx8[k]? = some x → P2Ex8[19 + k]? = some x := by
  intro k x h
  have hs : (cOut ++ hLeaf ++ #[I2.ret, I2.ret, I2.ret]).size = 19 := by simp [cOut, hLeaf_size]
  have e1 : P2Ex8[19 + k]? = bodyEx8[k]? := by
    simp only [P2Ex8, Array.getElem?_append, hs]
    rw [if_neg (by omega)]
    simp
  rw [e1]; exact h

theorem PN8_inner : InnerOK P2Ex8 cOut 0 κN idOfN := by
  refine innerOK_of_chk P2Ex8 cOut 0 κN idOfN (fun _ => (hLeaf, autoDC hLeaf 1, 1)) ?_
  intro j t' hj
  have hjt : j = 1 ∧ t' = 4 := by
    rcases j with _ | _ | _ | _ | _ | j <;> simp [cOut, Array.getD_eq_getD_getElem?] at hj ⊢
    exact hj.symm
  obtain ⟨rfl, rfl⟩ := hjt
  have e : (Int.ofNat (0 + 1) + 4).toNat = 5 := by decide
  rw [e]
  refine ⟨hLeaf_chk, fun i hi => P2Ex8_leaf i hi, by simp [P2Ex8, cOut, hLeaf_size]; omega, fun f => rfl⟩

theorem Φ8_val (f : Nat) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) : Φ8 f [some z] = some (2 * z + 2) := by
  have hM : (3000 : Int) < M := by unfold M; decide
  have e1 : clamp (z + 1) = some (z + 1) := by simp [clamp]; omega
  have e2 : clamp (1 : Int) = some 1 := by simp [clamp]; omega
  have e3 : clamp (z + 1 + (z + 1)) = some (2 * z + 2) := by simp [clamp]; omega
  simp [Φ8, leafΦ, body8, sem, envOf, arith, arithInt, e1, e2, e3]

theorem hcall8 : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt8 f → vs.length = (fun _ => 1) f → (∀ v ∈ vs, ∃ z, v = some z) →
    (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom8 f vs →
    ∃ s', Steps2 P2Ex8 s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ8 f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro f vs s hpc hlen hall hin hreg hdom
  obtain ⟨z, rfl, h0, h1⟩ := hdom
  have hr0 : s.r 0 = encode (some z) := by simpa using hreg 0 (by simp)
  obtain ⟨s', a1, a2, a3, a4, a5, a6⟩ := calleeK_entry cOut (autoDCK cOut 1) 1 arInN idOfN κN
    (fun _ f g h => by simp only [κN]; exact κC_argdep hLeaf 1 f g h) P2Ex8 0
    (calleeChkK_sound _ _ _ _ _ _ cOut_chk) P2Ex8_out (by simp [P2Ex8, cOut, hLeaf_size]) PN8_inner s (by simpa [tgt8] using hpc)
  refine ⟨s', a1, a2, ?_, a4, a5, a6⟩
  rw [a3, κCK_cOut_enc (liftF s) z h0 h1 (by simpa [liftF] using hr0), Φ8_val f z h0 h1]

theorem ex8_ldom : LDom Φ8 Dom8 cEx vEx asEx8 3 ρEx := by
  have hM := M_big
  simp (config := {decide := true}) [LDom, vEx, asEx8, Term, ρEx, sem2, envOf, sem, arith, arithInt, clamp, Φ8, leafΦ, body8, Dom8, callSem, cmpSem, CmpOp.holds]

theorem hb8 : ∀ f : Nat, (body8 f).lits := by
  intro f; simp [body8, E.lits, M]

theorem ex8_reach : ∃ s', Steps2 P2Ex8 s08 s' ∧ s'.pc = 19 + bodyEx8.size ∧
    s'.r 0 = encode (LΦ Φ8 cEx vEx asEx8 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR Φ8 Dom8
    (leafΦ_inR body8 hb8) novR_sound (novR_sound2 _) tgt8 (fun _ => 1) P2Ex8 hcall8
    cEx vEx asEx8 (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asEx8])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asEx8])
    (by intro x hx; simp [asEx8] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asEx8, M]) 19 hG_Ex8
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s08 ex8_ldom rfl
    (fun j hj => by simp [s08])
  exact ⟨s', h1, h2, h3⟩

def callPosOK8 (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call id)), some (.bl t) =>
        decide (id = 0) && decide (t = -((19 + j : Nat) : Int)) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

/-- **実例**: 分岐を持つ呼び先(`p > 0` なら `p`、でなければ niche。11 命令に `bc le`)を呼ぶ末尾呼びループ -/
theorem loop_example8 : ∃ g, HaltsK κ8 itemsEx8 f08 g ∧ g.r 0 = encode (LΦ Φ8 cEx vEx asEx8 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := ex8_reach
  have hs : (toLCs idOfN 19 bodyEx8).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idOfN 19 bodyEx8 with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsEx8 q = true := by
    have : (match toLCs idOfN 19 bodyEx8 with | some q => labOKbL itemsEx8 q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idOfN 19 bodyEx8 with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOK8 q bodyEx8 = true := by
    have : (match toLCs idOfN 19 bodyEx8 with | some q => callPosOK8 q bodyEx8 | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyEx8.size := by
    have : (match toLCs idOfN 19 bodyEx8 with | some q => decide (q.size = bodyEx8.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2Ex8.size = 19 + q.size := by rw [hsz, P2Ex8_size]
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyEx8[j]? = some (.bl t) ∧
      (id = 0 ∧ t = -((19 + j : Nat) : Int)) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyEx8[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, ⟨this.1.1, this.1.2⟩, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2Ex8 (19 + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex8[19 + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex8 s08 s → s.pc = 19 + j →
      ∃ s'', Steps2 P2Ex8 (step2 (.bl t) s) s'' ∧ s''.pc = 19 + j + 1 ∧ s''.r 0 = κ8 id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, ⟨_, ht⟩, _⟩ := hcp j h id he
    have hP' : P2Ex8[19 + j]? = some (.bl t') := by
      have hs' : (cOut ++ hLeaf ++ #[I2.ret, I2.ret, I2.ret]).size = 19 := by simp [cOut, hLeaf_size]
      simp only [P2Ex8, Array.getElem?_append, hs']
      rw [if_neg (by omega)]
      simpa using hb
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    have hst : (step2 (.bl t) s).pc = 0 := by
      show (Int.ofNat s.pc + t).toNat = 0
      rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
    obtain ⟨s'', a1, a2, a3, a4, -⟩ := calleeK_ok_chk cOut (autoDCK cOut 1) 1 arInN idOfN κN
      (fun _ f g h => by simp only [κN]; exact κC_argdep hLeaf 1 f g h) P2Ex8 0 cOut_chk P2Ex8_out
      (by simp [P2Ex8, cOut, hLeaf_size]) (fun _ => (hLeaf, autoDC hLeaf 1, 1)) (fun j' t' hj' => by
        have hjt : j' = 1 ∧ t' = 4 := by
          rcases j' with _ | _ | _ | _ | _ | j' <;> simp [cOut, Array.getD_eq_getD_getElem?] at hj' ⊢
          exact hj'.symm
        obtain ⟨rfl, rfl⟩ := hjt
        have e : (Int.ofNat (0 + 1) + 4).toNat = 5 := by decide
        rw [e]
        exact ⟨hLeaf_chk, fun i hi => P2Ex8_leaf i hi, by simp [P2Ex8, cOut, hLeaf_size]; omega, fun f => rfl⟩) s t hst
    exact ⟨s'', a1, by rw [a2, hpc], by simpa [κ8] using a3, a4⟩
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex8[19 + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex8 s08 s → s.pc = 19 + j →
      ∀ s'', Steps2 P2Ex8 (step2 (.bl t) s) s'' → s''.pc = 19 + j + 1 →
      ∀ u, Steps2 P2Ex8 (step2 (.bl t) s) u → Steps2 P2Ex8 u s'' → u.pc = 19 + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2Ex8 19 q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk' κ8 (fun _ => 1) (fun _ => by decide)
    (fun id f g h => by simpa [κ8] using κCK_argdep cOut 1 κN idOfN 0 f g h) P2Ex8 19 q
    (embedL_of_toLCs idOfN P2Ex8 bodyEx8 19 q hq hG_Ex8) hF s08 hcall hav hS itemsEx8 hL (autoDL q) hD.1 hD.2 (by simp [s08]) _ s'
    ⟨h1, by omega, h3⟩ f08 ?_ rfl
  simp [RelX, relS, s08, f08]


#print axioms loop_example8

end SirZBody
