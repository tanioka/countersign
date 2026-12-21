import SirZCallX
open SirZT SirZF SirZStkArg SirZBody

/-!
# 本体の橋を実機の呼び先へ(SirZCallY)

`body_bridge_recR_closed` の結論 `HaltsK (kapPhi (PhiMR rbody μ) ar) P f g` を、`callee_transport_K` で
昇格後の本体 `Q` の実機の走り `RHalts` に載せる。値は `encode (sem2 …)` のまま。
-/
namespace SirZF

/-- 入口 `prologue Fa ea` の抽象の見え方 `toAbs …` の `pc` は `ea.pc` のまま -/
theorem toAbs_prologue_pc (A sp1 Fa : Nat) (ea : FSt) : (toAbs A sp1 Fa (prologue Fa ea)).pc = ea.pc := rfl

/-- **値の橋を実機へ**: 本体の結論 `HaltsK (kapPhi Φ ar)` と、`callee_transport_K` の前提から、
昇格後の本体の実機の走り `RHalts` が、同じ値 `v` の `x0` で止まる。 -/
theorem body_to_real (Φ : Nat → List (Option Int) → Option Int) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8)
    (A sp1 Fa Fb : Nat) (hF16a : 16 ≤ Fa) (hF16b : 16 ≤ Fb) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1)
    (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P Q : List Item) (hok : promoteOK ws P Q = true) (hvP : PV A Fa P) (hvQ : PV A Fb Q)
    (hspP : SP P) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (hstrP : ∀ (p a k : Nat), P[p]? = some (Item.ins (FI.str a k)) → k < ORC)
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (p : Nat) (i : FI), Q[p]? = some (Item.ins i) → i.nb = true)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1) (hpa : ea.pc = 0) (hpb : eb.pc = 0)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv : ea.v = eb.v) (hio : ea.iovf = eb.iovf)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (htbl : ∀ c, ORC ≤ c → ea.m (sp1 + (c - A)) = tblF (kapPhi Φ ar) c)
    (g : FSt) (hh : HaltsK (kapPhi Φ ar) P (toAbs A sp1 Fa (prologue Fa ea)) g)
    (v : SirZT.W) (hg0 : g.r 0 = v) (hfresh : Fresh ws (.reg 0) = true) :
    ∃ tb, RHalts A sp1 Fb Q (prologue Fb eb) tb ∧ tb.r 0 = v :=
  callee_transport_K (kapPhi Φ ar) (argDep_of_A ar _ h8 (kapPhi_argDepA Φ ar)) A sp1 Fa Fb hF16a hF16b hFa hFb hAa hAb hW
    ws P Q hok hvP hvQ hspP hspQ hws hstrP DQ hDQ hDQ0 hnbQ ea eb hea heb hpa hpb hr hn hz hc hv hio hargs htbl g hh v hg0 hfresh

open SirZBody in
/-- **再帰・行つきの本体の正しさを実機へ**: `body_bridge_recR_closed` の前提と、昇格後の実機の入口の前提から、
昇格後の本体 `Q` を実機で走らせると、`x0` に `encode (sem2 …)` を入れて止まる。 -/
theorem body_real_recR_closed (nov : AOp → SirZT.E → SirZT.E → Bool) (rbody : Nat → Rows)
    (ar tgt : Nat → Nat) (μ : Nat → List (Option Int) → Nat) (nf K : Nat)
    (hLive : ∀ f vs, μ f vs < K → f < nf)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 (PhiMR rbody μ) ρ l = some a → sem2 (PhiMR rbody μ) ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (h8 : ∀ id, ar id ≤ 8) (P2 : Array I2)
    (hb : ∀ f, rowsLits2 (rbody f) ∧ rowsArOk ar (rbody f) ∧ (rbody f).maxVar ≤ ar f)
    (hterm : ∀ f vs, TermR (PhiMR rbody μ) (fun g ws => μ g ws < μ f vs) (envOf vs) (rbody f))
    (hP : ∀ f, f < nf → ∀ k x, (fcodeG (ar f) (fBodyR nov rbody ar tgt f))[k]? = some x → P2[tgt f + k]? = some x)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base d : Nat)
    (e : SirZT.E) (hl : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ base)
    (het : Term (PhiMR rbody μ) (fun g ws => μ g ws < K) ρ e)
    (p : Array IC) (hE : Embed P2 p) (hF : Fwd p)
    (hG : ∀ k x, (compileS2 nov base tgt 0 d e)[k]? = some x → P2[0 + k]? = some x)
    (hpsz : (compileS2 nov base tgt 0 d e).size = p.size)
    (hCR : ∀ f, p.size < tgt f)
    (hinj : ∀ f g, tgt f = tgt g → f = g)
    (hmap : ∀ j id t, p[j]? = some (IC.call id) → P2[j]? = some (I2.bl t) → (Int.ofNat j + t).toNat = tgt id)
    (s0 : St) (hs0 : s0.pc = 0) (hm : ∀ k < base, s0.m k = encode (ρ k))
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (A sp1 Fa Fb : Nat) (hF16a : 16 ≤ Fa) (hF16b : 16 ≤ Fb) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1)
    (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (Q : List Item) (hok : promoteOK ws P Q = true) (hvP : PV A Fa P) (hvQ : PV A Fb Q)
    (hspP : SP P) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (hstrP : ∀ (p a k : Nat), P[p]? = some (Item.ins (FI.str a k)) → k < ORC)
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (p : Nat) (i : FI), Q[p]? = some (Item.ins i) → i.nb = true)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1) (hpa : ea.pc = 0) (hpb : eb.pc = 0)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv' : ea.v = eb.v) (hio : ea.iovf = eb.iovf)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (htbl : ∀ c, ORC ≤ c → ea.m (sp1 + (c - A)) = tblF (kapPhi (PhiMR rbody μ) ar) c)
    (hrel : RelX s0 (toAbs A sp1 Fa (prologue Fa ea)))
    (hfresh : Fresh ws (.reg 0) = true) :
    ∃ tb, RHalts A sp1 Fb Q (prologue Fb eb) tb ∧ tb.r 0 = encode (sem2 (PhiMR rbody μ) ρ e) := by
  obtain ⟨g, hh, hg⟩ := body_bridge_recR_closed nov rbody ar tgt μ nf K hLive hnov hnov1 h8 P2 hb hterm hP ρ hρ hvs base d e hl har hv het
    p hE hF hG hpsz hCR hinj hmap s0 hs0 hm P hlab D hD hD0 (toAbs A sp1 Fa (prologue Fa ea)) hrel hpa
  exact body_to_real (PhiMR rbody μ) ar h8 A sp1 Fa Fb hF16a hF16b hFa hFb hAa hAb hW ws P Q hok hvP hvQ hspP hspQ hws hstrP
    DQ hDQ hDQ0 hnbQ ea eb hea heb hpa hpb hr hn hz hc hv' hio hargs htbl g hh _ hg hfresh

end SirZF
