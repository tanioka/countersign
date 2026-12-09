import SirZLoopN
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (14): ループの中の自分への非末尾呼び(SirZLoopO)

自分への末尾呼び(ループ)を持つ関数 `fcodeG as.length (loopCode …)` の本体が、さらに自分自身を非末尾で呼ぶ(`call self` が `v` や `as` の中にある)場合。
`loop_ok`・`selftail_fn_ok` は呼び先の契約 `hcall` を仮定するので、自分への呼びの契約はこの関数自身の結論である。そこで、引数の尺度 `μ` についての強い帰納法で、
自分への呼びの契約を、尺度が真に小さい引数についての帰結として与える(`Dom` を尺度つきにする)。
-/
namespace SirZBody

/-- **ループ形 + 自分への非末尾呼び**。`Φ self vs` は燃料 `K vs` の反復の意味 `LΦ`、停止の条件 `LDom` の自分への呼びは尺度が真に減る引数についてだけ許す。 -/
theorem selftail_rec_ok (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2) (self : Nat) (Dom0 : Nat → List (Option Int) → Prop)
    (hcall0 : ∀ f (vs : List (Option Int)) (s : St), f ≠ self → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom0 f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (v : SirZAsm.E) (as : List SirZAsm.E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2 ∧ v.arOk ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (a : Nat) (htg : tgt self = a) (har : ar self = as.length)
    (hP : ∀ k x, (fcodeG as.length (loopCode nov tgt c v as (a + 1 + as.length)))[k]? = some x → P[a + k]? = some x)
    (μ : List (Option Int) → Nat) (DomS : List (Option Int) → Prop) (K : List (Option Int) → Nat)
    (hdom : ∀ vs, DomS vs → LDom Φ (fun f ws => if f = self then DomS ws ∧ μ ws < μ vs else Dom0 f ws) c v as (K vs) (envOf vs))
    (hself : ∀ vs, DomS vs → Φ self vs = LΦ Φ c v as (K vs) (envOf vs)) :
    ∀ (vs : List (Option Int)) (s : St), s.pc = a → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) → DomS vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ self vs) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk := by
  suffices H : ∀ n (vs : List (Option Int)), μ vs = n → ∀ (s : St), s.pc = a → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) → DomS vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ self vs) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk from fun vs s => H (μ vs) vs rfl s
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro vs hμ s hs hlen hall hin hreg hD
    have key := selftail_fn_ok nov Φ (fun f ws => if f = self then DomS ws ∧ μ ws < μ vs else Dom0 f ws) hΦ hnov1 hnov tgt ar P
      (fun f ws s0 hpc hl ha hr hreg0 hdm => by
        by_cases hf : f = self
        · subst hf
          simp only [if_true] at hdm
          obtain ⟨hdS, hlt⟩ := hdm
          exact ih (μ ws) (by omega) ws rfl s0 (by rw [hpc, htg]) (by rw [hl, har]) ha hr hreg0 hdS
        · simp only [hf, if_false] at hdm
          exact hcall0 f ws s0 hf hpc hl ha hr hreg0 hdm)
      c v as hc hcv hv has a hP (K vs) vs s hs hlen hall hin hreg (hdom vs hD)
    rw [hself vs hD]; exact key

#print axioms selftail_rec_ok

end SirZBody
