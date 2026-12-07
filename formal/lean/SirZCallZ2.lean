import SirZCallZ
open SirZAsm SirZF SirZStkArg SirZBody SirZStk

/-!
# 表の置き場 `TblAt`(SirZCallZ2)

`callee_transport_K` の前提 `htbl`(実機の `sp1 + (c - A)` に `κ` の表がある)を `TblAt κ A sp1 m` と名づけ、
入口の `prologue`(局所の保存だけを書く)でも、本体の実機の走り `RHalts`(`T = sp1 + (WORLD - A) + 1` 未満しか書かない)でも
保たれることを示す。つまり表は入口で一度置けば、呼び先の出口まで残る。
-/
namespace SirZF

def TblAt (κ : Nat → FSt → SirZAsm.W) (A sp1 : Nat) (m : Mem) : Prop :=
  ∀ c, ORC ≤ c → m (sp1 + (c - A)) = tblF κ c

theorem tblAt_prologue (κ : Nat → FSt → SirZAsm.W) (A sp1 F : Nat) (hF16 : 16 ≤ F) (hF : F ≤ sp1) (e : FSt)
    (hea : (e.r 31).toNat = sp1) (hA : A ≤ WORLD) (h : TblAt κ A sp1 e.m) : TblAt κ A sp1 (prologue F e).m := by
  intro c hc
  have hsp := prologue_x29 F e (by omega)
  simp only [prologue, if_true] at hsp
  rw [hea] at hsp
  simp only [prologue, hsp]
  unfold ORC WORLD at *
  rw [if_neg (by omega), if_neg (by omega)]
  exact h c hc

theorem tblAt_rhalts (κ : Nat → FSt → SirZAsm.W) (A sp1 F : Nat) (hF : F ≤ sp1) (hAF : F ≤ A) (hW : A ≤ WORLD)
    (P : List Item) (hv : PV A F P) (hw : PW P) {s t : FSt} (hr : RHalts A sp1 F P s t)
    (h29 : (s.r 29).toNat = sp1 - F) (h : TblAt κ A sp1 s.m) : TblAt κ A sp1 t.m := by
  intro c hc
  have := RHalts_above A sp1 F hF hAF hW P hv hw hr h29 (sp1 + (c - A)) (by unfold ORC WORLD at *; omega)
  rw [this]; exact h c hc

end SirZF
