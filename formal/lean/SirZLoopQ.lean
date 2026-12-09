import SirZLoopP
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (16): 内側の契約 `InnerOK` を検査から出す(SirZLoopQ)

`calleeK_ok` が仮定する `InnerOK`(内側の呼びの契約)を、内側の呼び先が検査 `calleeChk` を通すことから出す。
内側の呼び先は「番地 `a` ↦ (コード, 証明書, 引数の個数)」の表 `T` で与え、`κ (idOf a) = κC (コード) (引数の個数)` とする。
これで入れ子の呼び先は、手書きの契約の証明なしに `decide +kernel` の検査だけでつながる。
-/
namespace SirZBody

theorem innerOK_of_chk (P C : Array I2) (b : Nat) (κ : Nat → FSt → SirZAsm.W) (idOf : Nat → Nat)
    (T : Nat → Array I2 × List (List RL) × Nat)
    (hT : ∀ j t, C.getD j I2.ret = I2.bl t →
      calleeChk (T (Int.ofNat (b + j) + t).toNat).1 (T (Int.ofNat (b + j) + t).toNat).2.1 (T (Int.ofNat (b + j) + t).toNat).2.2 = true ∧
      (∀ i < (T (Int.ofNat (b + j) + t).toNat).1.size,
        P.getD ((Int.ofNat (b + j) + t).toNat + i) I2.ret = (T (Int.ofNat (b + j) + t).toNat).1.getD i I2.ret) ∧
      (Int.ofNat (b + j) + t).toNat + (T (Int.ofNat (b + j) + t).toNat).1.size ≤ P.size ∧
      ∀ f, κ (idOf (Int.ofNat (b + j) + t).toNat) f = κC (T (Int.ofNat (b + j) + t).toNat).1 (T (Int.ofNat (b + j) + t).toNat).2.2 f) :
    InnerOK P C b κ idOf := by
  intro j t hj s hs
  obtain ⟨hchk, hP, hsz, hκ⟩ := hT j t hj
  have hst : (step2 (.bl t) s).pc = (Int.ofNat (b + j) + t).toNat := by
    show (Int.ofNat s.pc + t).toNat = _
    rw [hs]
  obtain ⟨s'', a1, a2, a3, a4, a5⟩ := calleeA_ok _ _ _ hchk P _ hP hsz s t hst
  exact ⟨s'', a1, a2, by rw [a3, hκ], a4, a5⟩

/-- **入れ子の呼び先を、検査だけで**: 外側 `C`(検査 `calleeChkK`)の中の `bl` の行き先がすべて検査 `calleeChk` を通る内側の呼び先なら、
`bl` で `C` へ入ると戻り先に着き、`x0 = κCK`、記憶・スタックは元のまま -/
theorem calleeK_ok_chk (C : Array I2) (D : List (List RL)) (ar : Nat) (arIn : Nat → Nat) (idOf : Nat → Nat)
    (κ : Nat → FSt → SirZAsm.W) (hκ : ∀ id (f g : FSt), (∀ i, i < arIn id → f.r i = g.r i) → κ id f = κ id g)
    (P : Array I2) (b : Nat) (hchk : calleeChkK C D ar b idOf arIn = true)
    (hP : ∀ i < C.size, P.getD (b + i) I2.ret = C.getD i I2.ret) (hsz : b + C.size ≤ P.size)
    (T : Nat → Array I2 × List (List RL) × Nat)
    (hT : ∀ j t, C.getD j I2.ret = I2.bl t →
      calleeChk (T (Int.ofNat (b + j) + t).toNat).1 (T (Int.ofNat (b + j) + t).toNat).2.1 (T (Int.ofNat (b + j) + t).toNat).2.2 = true ∧
      (∀ i < (T (Int.ofNat (b + j) + t).toNat).1.size,
        P.getD ((Int.ofNat (b + j) + t).toNat + i) I2.ret = (T (Int.ofNat (b + j) + t).toNat).1.getD i I2.ret) ∧
      (Int.ofNat (b + j) + t).toNat + (T (Int.ofNat (b + j) + t).toNat).1.size ≤ P.size ∧
      ∀ f, κ (idOf (Int.ofNat (b + j) + t).toNat) f = κC (T (Int.ofNat (b + j) + t).toNat).1 (T (Int.ofNat (b + j) + t).toNat).2.2 f)
    (s : St) (t : Int) (hst : (step2 (.bl t) s).pc = b) :
    ∃ s'', Steps2 P (step2 (.bl t) s) s'' ∧ s''.pc = s.pc + 1 ∧ s''.r 0 = κCK C ar κ idOf b (liftF s) ∧
      s''.m = s.m ∧ s''.stk = s.stk :=
  calleeK_ok C D ar arIn idOf κ hκ P b (calleeChkK_sound _ _ _ _ _ _ hchk) hP hsz (innerOK_of_chk P C b κ idOf T hT) s t hst

/-- 前の `nested_example` を `calleeK_ok_chk` で(内側の契約の手書きなし) -/
theorem nested_example2 (s : St) (t : Int) (hst : (step2 (.bl t) s).pc = 0) :
    ∃ s'', Steps2 PNx (step2 (.bl t) s) s'' ∧ s''.pc = s.pc + 1 ∧ s''.r 0 = κCK cOut 1 κN idOfN 0 (liftF s) ∧
      s''.m = s.m ∧ s''.stk = s.stk := by
  refine calleeK_ok_chk cOut (autoDCK cOut 1) 1 arInN idOfN κN (fun _ f g h => by
      simp only [κN]; exact κC_argdep hLeaf 1 f g h)
    PNx 0 cOut_chk PNx_out (by simp [PNx, cOut, hLeaf_size]) (fun _ => (hLeaf, autoDC hLeaf 1, 1)) ?_ s t hst
  intro j t' hj
  have hjt : j = 1 ∧ t' = 4 := by
    rcases j with _ | _ | _ | _ | _ | j <;> simp [cOut, Array.getD_eq_getD_getElem?] at hj ⊢
    exact hj.symm
  obtain ⟨rfl, rfl⟩ := hjt
  refine ⟨hLeaf_chk, ?_, by simp [PNx, cOut, hLeaf_size], fun f => rfl⟩
  intro i hi
  have e : (Int.ofNat (0 + 1) + 4).toNat = 5 := by decide
  rw [e]; exact PN_leaf i hi

#print axioms nested_example2

end SirZBody
