import SirZCallY
import SirZCallT
open SirZAsm SirZF SirZStkArg SirZBody SirZStk

/-!
# 本体の橋と `StkRel` の接続(SirZCallZ)

`body_real_recR_closed` の結論(昇格後の本体 `Q` の実機の走り `RHalts` が `x0 = v` で止まる)に、
`real_body_stkrel` を重ねる。呼び先を出た後(`epilogue Fb tb`)で、`x0 = v`・`x29`・`x30`・呼ぶ側の局所・
残りの `x29` の鎖(`StkRel`)がすべて揃う。
-/
namespace SirZF

theorem body_real_stkrel (A F F0 : Nat) (Fs : List Nat) (stk : List ((Nat → SirZAsm.W) × Nat)) (s : St) (e : FSt)
    (Q : List Item) (hv : PV A F Q) (hps : PS Q) (hw : PW Q)
    (hF16 : 16 ≤ F) (hF : F ≤ (e.r 31).toNat) (hFA : F ≤ A) (hW : A ≤ WORLD) (hF0A : F0 ≤ A)
    (hsp : (e.r 31).toNat + (WORLD - A) + 1 ≤ (e.r 29).toNat)
    (hlr : e.r 30 = BitVec.ofNat 64 s.lr)
    (hloc : ∀ k < F0, e.m ((e.r 29).toNat + k) = s.m k)
    (hSR : StkRel A e.m (e.r 29).toNat Fs stk)
    (v : SirZAsm.W)
    (hbody : ∃ tb, RHalts A (e.r 31).toNat F Q (prologue F e) tb ∧ tb.r 0 = v) :
    ∃ tb, tb.r 0 = v ∧ (epilogue F tb).r 29 = e.r 29 ∧ (epilogue F tb).r 30 = BitVec.ofNat 64 s.lr ∧
      (∀ k < F0, tb.m ((e.r 29).toNat + k) = s.m k) ∧ StkRel A tb.m (e.r 29).toNat Fs stk := by
  obtain ⟨tb, hr, h0⟩ := hbody
  obtain ⟨a, b, c, d⟩ := real_body_stkrel A F F0 Fs stk s e tb Q hv hps hw hF16 hF hFA hW hF0A hsp hlr hloc hSR hr
  exact ⟨tb, h0, a, b, c, d⟩

end SirZF
