import SirZCallM
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# `CompOk`(`Steps2`)から「最初に着く道」(`Path`)へ: 出口に自己ループを置いた列で走らせる

`CompOk` は出口 `e`(= 式のコードの終わり)に「着く」としか言わない。出口の命令を `jmp e`(自分自身へ)に替えた列 `P'` では、
出口に着いた状態は動かない(不動点)ので、`P'` で `CompOk` が作る出口は最初に着く状態に一致する。
`P'` と `P` は `e` 以外の番地で同じなので、その手前の道は `P` の `Path P e` になる。
-/
namespace SirZBody

/-- 出口 `e` を自己ループにした列 -/
def selfLoopAt (P : Array I2) (e : Nat) : Array I2 := P.setIfInBounds e (I2.jmp e)

theorem selfLoopAt_size (P : Array I2) (e : Nat) : (selfLoopAt P e).size = P.size := by
  simp [selfLoopAt]

theorem selfLoopAt_ne (P : Array I2) (e i : Nat) (h : i ≠ e) : (selfLoopAt P e)[i]? = P[i]? := by
  unfold selfLoopAt
  rw [Array.getElem?_setIfInBounds]
  simp [Ne.symm h]

/-- 出口にいる状態は、自己ループの列では動かない -/
theorem selfLoopAt_fixed (P : Array I2) (e : Nat) {u v : St} (hu : u.pc = e) (h : Steps2 (selfLoopAt P e) u v) : v = u := by
  induction h with
  | refl => rfl
  | step s s2 hlt h' ih =>
    have hge : (selfLoopAt P e)[s.pc] = I2.jmp e := by
      have h1 : (selfLoopAt P e)[s.pc]? = some (I2.jmp e) := by
        unfold selfLoopAt
        rw [Array.getElem?_setIfInBounds]
        have : e < P.size := by have := selfLoopAt_size P e; omega
        simp [hu, this]
      exact (Array.getElem?_eq_some_iff.mp h1).2
    have hs : step2 (selfLoopAt P e)[s.pc] s = s := by
      rw [hge]; simp [step2, hu]
      cases s; simp_all
    rw [hs] at ih
    exact ih hu

/-- `P'`(自己ループ)での、出口の手前の道は `P` の道 -/
theorem path_of_selfLoop {P : Array I2} {e : Nat} {s t : St} (h : Path (selfLoopAt P e) e s t) : Path P e s t := by
  induction h with
  | here s => exact Path.here s
  | go s t hn hlt _ ih =>
    have hlt' : s.pc < P.size := by have := selfLoopAt_size P e; omega
    refine Path.go s t hn hlt' ?_
    have h1 : (selfLoopAt P e)[s.pc]? = P[s.pc]? := selfLoopAt_ne P e s.pc hn
    have h2 : (selfLoopAt P e)[s.pc] = P[s.pc] := by
      have := Array.getElem?_eq_some_iff.mp (show (selfLoopAt P e)[s.pc]? = some P[s.pc] by rw [h1]; simp [hlt'])
      exact this.2
    rw [← h2]; exact ih

/-- 範囲 `[lo, hi)` で `P` と `P'` が同じなら、その範囲の中の走りは `P'` でも同じ -/
theorem RunIn.congr {P P' : Array I2} {lo hi : Nat} (hag : ∀ i, lo ≤ i → i < hi → P'[i]? = P[i]?) {s t : St}
    (h : RunIn P lo hi s t) : RunIn P' lo hi s t := by
  induction h with
  | refl s => exact RunIn.refl s
  | step s t h1 h2 hlt _ ih =>
    have e1 := hag s.pc h1 h2
    have hlt' : s.pc < P'.size := by
      have : P'[s.pc]? = some P[s.pc] := by rw [e1]; simp [hlt]
      exact (Array.getElem?_eq_some_iff.mp this).1
    refine RunIn.step s t h1 h2 hlt' ?_
    have h2' : P'[s.pc] = P[s.pc] := by
      have : P'[s.pc]? = some P[s.pc] := by rw [e1]; simp [hlt]
      exact (Array.getElem?_eq_some_iff.mp this).2
    rw [h2']; exact ih


/-- **`compileS2_ok` の出口を「最初に着く道」で**: 呼び先の契約を範囲つき(`RunIn`、出口 `e` を含まない範囲)で受ければ、
式のコードの出口 `e = a + |code|` に最初に着く道 `Path P e` ができる(結論の `x0`・枠・`stk` は `CompOk` と同じ) -/
theorem compileS2_path (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2) (lo hi : Nat → Nat)
    (hcallR : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', RunIn P (lo f) (hi f) s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (ex : SirZAsm.E) (hl : ex.lits2) (har : ex.arOk ar) (hv : ex.maxVar ≤ base) (a d : Nat)
    (hout : ∀ f, a + (compileS2 nov base tgt a d ex).size < lo f ∨ hi f ≤ a + (compileS2 nov base tgt a d ex).size)
    (s : St) (hs : s.pc = a) (hm : ∀ k < base, s.m k = encode (ρ k))
    (hG : ∀ k x, (compileS2 nov base tgt a d ex)[k]? = some x → P[a + k]? = some x) (hT : Term Φ Dom ρ ex) :
    ∃ s', Path P (a + (compileS2 nov base tgt a d ex).size) s s' ∧ s'.pc = a + (compileS2 nov base tgt a d ex).size ∧
      s'.r 0 = encode (sem2 Φ ρ ex) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  generalize he : a + (compileS2 nov base tgt a d ex).size = e at hout ⊢
  have hcall' : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 (selfLoopAt P e) s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
    intro f vs s hpc hlen hall hin hreg hD
    obtain ⟨s', hR, h2⟩ := hcallR f vs s hpc hlen hall hin hreg hD
    refine ⟨s', ?_, h2⟩
    exact (hR.congr (fun i h1 h2 => selfLoopAt_ne P e i (by rcases hout f with h | h <;> omega))).toSteps2
  have hG' : ∀ k x, (compileS2 nov base tgt a d ex)[k]? = some x → (selfLoopAt P e)[a + k]? = some x := by
    intro k x hk
    have hk' : k < (compileS2 nov base tgt a d ex).size := by
      cases Nat.lt_or_ge k (compileS2 nov base tgt a d ex).size with
      | inl h => exact h
      | inr h => simp [Array.getElem?_eq_none h] at hk
    rw [selfLoopAt_ne P e (a + k) (by omega)]
    exact hG k x hk
  obtain ⟨sc, h1, p1, r1, m1, k1⟩ := compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs base tgt ar (selfLoopAt P e) hcall' ex hl har hv a d
    s hs hm hG' hT
  rw [he] at p1
  obtain ⟨sf, hpath, hsf, hrest⟩ := steps2_first_hit h1 p1
  have heq : sc = sf := selfLoopAt_fixed P e hsf hrest
  subst heq
  exact ⟨sc, path_of_selfLoop hpath, p1, r1, m1, k1⟩

end SirZBody
