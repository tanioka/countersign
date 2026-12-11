import SirZArgY
import SirZLoopW
open SirZAsm SirZArgS SirZF SirZStkArg SirZBody
namespace SirZBody

/-!
# `SirZLoopW` の `callN` 対応(項目 3・段階 4e(b)): 切片 5
`selftail_fn_ok_deep`・`selftail_rec_ok_deep` の複製(`…_deepS`): 値・実引数が `callN`(8 個まで・9 個以上)を含んでもよい。
自分への呼びは `ar self ≤ 8`(`har8`)に限る(9 個以上の自己呼びは `s.out` を帰納法の仮定に持ち込む必要があり未了)。
-/

theorem selftail_fn_ok_deepS (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (c : Cn) (v : SirZAsm.E) (as : List SirZAsm.E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2c ∧ v.arOkS ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2c ∧ x.arOkS ar ∧ x.maxVar ≤ as.length)
    (a : Nat)
    (hP : ∀ k x, (fcodeG as.length (loopCode nov tgt c v as (a + 1 + as.length)))[k]? = some x → P[a + k]? = some x) :
    ∀ k (vs : List (Option Int)) (s : St), s.pc = a → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) →
      LDom Φ Dom c v as k (envOf vs) →
      (hcall : ∀ f (vs : List (Option Int)) (s0 : St), ar f ≤ 8 → s0.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
        (∀ k (h : k < vs.length), s0.r k = encode vs[k]) →
        (∀ u : St, u.stk = s0.stk → ¬ StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length u) → Dom f vs →
        ∃ s', StepsS P (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length) s0 s' ∧ s'.pc = s0.lr ∧
          s'.r 0 = encode (Φ f vs) ∧ s'.m = s0.m ∧ s'.lr = s0.lr ∧ s'.stk = s0.stk) →
      (hcallB : ∀ f (vs : List (Option Int)) (s0 : St), 8 < ar f → s0.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
        (∀ k (h : k < vs.length), k < 8 → s0.r k = encode vs[k]) → (∀ j (h : 8 + j < vs.length), s0.out j = encode vs[8 + j]) →
        (∀ u : St, u.stk = s0.stk → ¬ StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length u) → Dom f vs →
        ∃ s', StepsS P (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length) s0 s' ∧ s'.pc = s0.lr ∧
          s'.r 0 = encode (Φ f vs) ∧ s'.m = s0.m ∧ s'.lr = s0.lr ∧ s'.stk = s0.stk) →
      ∃ s' m, PathS P (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length) m s s' ∧
        s'.pc = s.lr ∧ s'.r 0 = encode (LΦ Φ c v as k (envOf vs)) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro k vs s hs hlen hall hin hreg hD hcall hcallB
  have hsz : (loopCode nov tgt c v as (a + 1 + as.length)).size = (loopCode nov tgt c v as (a + 1 + as.length)).size := rfl
  refine fcodeG_ok_at_deepL as.length _ P a hP (envOf vs) (LΦ Φ c v as k (envOf vs)) _ (by omega) (by omega) s hs ?_ ?_
  · intro j hj
    have hj' : j < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
    have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
    rw [this]; exact hreg j hj'
  · intro sb hsb hstk hm hGB
    obtain ⟨u, hu, pu, ru, ku⟩ := loop_ok_deepS nov Φ Dom (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length)
      hΦ hnov1 hnov tgt ar P hcall hcallB c v as hc hcv hv has (a + 1 + as.length) hGB
      k (envOf vs) (envOf_inR_gen vs hin) (envOf_some vs) sb hD (by omega)
      (fun w hw h => by have := h.2; rw [hw, hstk] at this; simp at this; omega) hm
    obtain ⟨m, hm'⟩ := hu
    exact ⟨u, m, hm', by omega, ru, ku⟩

/-- **ループ形 + 自分への非末尾呼び(深さ版)**: `selftail_rec_ok` の結論を、`StopLen e |s.stk|`(`e` は `leave` の番地)に途中で当たらない `PathS` として。
他の関数への呼び `hcall0` は、各 `n` について `StopLen e n` の `StepsS` で与える。自分への呼びは、尺度 `μ` の強い帰納法の仮定を `PathS.mono` で外側の `Stp` に移す。 -/
theorem selftail_rec_ok_deepS (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2) (self : Nat) (Dom0 : Nat → List (Option Int) → Prop)
    (c : Cn) (v : SirZAsm.E) (as : List SirZAsm.E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2c ∧ v.arOkS ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2c ∧ x.arOkS ar ∧ x.maxVar ≤ as.length)
    (a : Nat) (htg : tgt self = a) (har : ar self = as.length) (har8 : as.length ≤ 8)
    (hP : ∀ k x, (fcodeG as.length (loopCode nov tgt c v as (a + 1 + as.length)))[k]? = some x → P[a + k]? = some x)
    (hcall0 : ∀ (n : Nat) f (vs : List (Option Int)) (s : St), f ≠ self → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) →
      (∀ u : St, u.stk = s.stk → ¬ StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) n u) → Dom0 f vs →
      ∃ s', StepsS P (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) n) s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (hcall0B : ∀ (n : Nat) f (vs : List (Option Int)) (s : St), 8 < ar f → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), k < 8 → s.r k = encode vs[k]) → (∀ j (h : 8 + j < vs.length), s.out j = encode vs[8 + j]) →
      (∀ u : St, u.stk = s.stk → ¬ StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) n u) → Dom0 f vs →
      ∃ s', StepsS P (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) n) s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (μ : List (Option Int) → Nat) (DomS : List (Option Int) → Prop) (K : List (Option Int) → Nat)
    (hdom : ∀ vs, DomS vs → LDom Φ (fun f ws => if f = self then DomS ws ∧ μ ws < μ vs else Dom0 f ws) c v as (K vs) (envOf vs))
    (hself : ∀ vs, DomS vs → Φ self vs = LΦ Φ c v as (K vs) (envOf vs)) :
    ∀ (vs : List (Option Int)) (s : St), s.pc = a → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) → DomS vs →
      ∃ s' m, PathS P (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length) m s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ self vs) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk := by
  suffices H : ∀ n (vs : List (Option Int)), μ vs = n → ∀ (s : St), s.pc = a → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) → DomS vs →
      ∃ s' m, PathS P (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length) m s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ self vs) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk from fun vs s => H (μ vs) vs rfl s
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro vs hμ s hs hlen hall hin hreg hD
    have key := selftail_fn_ok_deepS nov Φ (fun f ws => if f = self then DomS ws ∧ μ ws < μ vs else Dom0 f ws) hΦ hnov1 hnov tgt ar P
      c v as hc hcv hv has a hP (K vs) vs s hs hlen hall hin hreg (hdom vs hD)
      (fun f ws s0 hle hpc hl ha hr hreg0 hns0 hdm => by
        by_cases hf : f = self
        · subst hf
          simp only [if_true] at hdm
          obtain ⟨hdS, hlt⟩ := hdm
          obtain ⟨s', m, hp, h1, h2, h3, h4, h5⟩ := ih (μ ws) (by omega) ws rfl s0 (by rw [hpc, htg]) (by rw [hl, har]) ha hr hreg0 hdS
          have hlen' : s.stk.length < s0.stk.length := Nat.lt_of_not_ge (fun hcon =>
            hns0 { s0 with pc := (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) } rfl ⟨rfl, by simpa using hcon⟩)
          exact ⟨s', ⟨m, PathS.mono (fun u hu => ⟨hu.1, Nat.le_trans hu.2 (by omega)⟩) hp⟩, h1, h2, h3, h4, h5⟩
        · simp only [hf, if_false] at hdm
          exact hcall0 s.stk.length f ws s0 hf hpc hl ha hr hreg0 hns0 hdm)
      (fun f ws s0 hgt hpc hl ha hr hro hreg0 hns0 hdm => by
        have hf : f ≠ self := fun h => by subst h; omega
        simp only [hf, if_false] at hdm
        exact hcall0B s.stk.length f ws s0 hgt hpc hl ha hr hro hreg0 hns0 hdm)
    obtain ⟨s', m, hp, h1, h2, h3, h4, h5⟩ := key
    exact ⟨s', m, hp, h1, by rw [h2, hself vs hD], h3, h4, h5⟩

#print axioms SirZBody.selftail_rec_ok_deepS
end SirZBody
