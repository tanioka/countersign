import SirZCallO
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# `SFact` から `CallContract`(`hsite` の引数の項を、走りの途中の状態の事実で置き替える)

`hsite` は「呼びの位置に着く状態が在る」ことまで要るが、`CompOkG` の `SFact` は「着いた状態では引数が正しい」を直接言う。
着かない呼び(引数に未定義があり `bl` を飛ばす道)も扱えるので、こちらが本筋。
-/
namespace SirZBody

theorem callContract_sfact (Φ : Nat → List (Option Int) → Option Int) (ar : Nat → Nat) (C : CCtx)
    (hCar : ∀ f, C.ar f = ar f) (P2 : Array I2) (p : Array IC) (s0 : St)
    (hSF : ∀ c, Path P2 p.size s0 c → c.pc < p.size → SFact P2 C c)
    (hid : ∀ j (h : j < p.size) id t, p[j] = .call id → P2[j]? = some (.bl t) → (Int.ofNat j + t).toNat = C.tgt id)
    (hinj : ∀ f g, C.tgt f = C.tgt g → f = g)
    (hcal : ∀ (c : St) t f (vs : List (Option Int)), c.pc < p.size → P2[c.pc]? = some (.bl t) →
      (Int.ofNat c.pc + t).toNat = C.tgt f → vs.length = C.ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), c.r k = encode vs[k]) → C.Dom f vs →
      ∃ s'', Path P2 p.size (step2 (.bl t) c) s'' ∧ s''.pc = c.pc + 1 ∧ s''.r 0 = encode (Φ f vs) ∧ s''.m = c.m) :
    CallContract (fun c => Path P2 p.size s0 c) (kapPhi Φ ar) P2 p := by
  intro j h id t hx ht s hI hpc
  have hlt : s.pc < p.size := by rw [hpc]; exact h
  have hbl : P2[s.pc]? = some (.bl t) := by rw [hpc]; exact ht
  obtain ⟨f, vs, hf, hlen, hall, hin, hreg, hD⟩ := hSF s hI hlt t hbl
  have hid' := hid j h id t hx ht
  have hfid : f = id := hinj _ _ (by rw [← hf, hpc]; exact hid')
  subst hfid
  obtain ⟨s'', h1, h2, h3, h4⟩ := hcal s t f vs hlt hbl hf hlen hall hin hreg hD
  refine ⟨s'', h1, by rw [h2, hpc], ?_, h4⟩
  rw [h3]
  unfold kapPhi
  congr 1
  congr 1
  apply List.ext_getElem
  · simp [hlen, hCar]
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_range]
    have hkv : k < vs.length := hk1
    have : (liftF s).r k = s.r k := rfl
    rw [this, hreg k hkv, decode_encode _ (hin _ (List.getElem_mem hkv))]

/-- 本体の走りが `PathG`(`GN 0 n`)で `n` に着くなら、`n` を踏まない最初に着く道の上の `n` 手前の状態はみな `SFact` -/
theorem sfact_of_pathG (P : Array I2) (C : CCtx) (n : Nat) (s0 t : St)
    (h : PathG P n (GN P C 0 n) s0 t) (ht : t.pc = n) (hCR : ∀ x, C.CR x → n < x) :
    ∀ c, Path P n s0 c → c.pc < n → SFact P C c := by
  intro c hc hlt
  rcases PathG.mem_prefix h ht c hc with rfl | hg
  · omega
  · rcases hg with ⟨_, _, hs⟩ | hcr
    · exact hs
    · have := hCR _ hcr; omega

/-- 呼び先が葉の `fcode` のとき、`callContract_sfact` の `hcal` が成り立つ(`Φ = leafΦ body`) -/
theorem hcal_leaf (nov : AOp → SirZAsm.E → SirZAsm.E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (body : Nat → SirZAsm.E) (ar : Nat → Nat) (C : CCtx) (hCar : ∀ f, C.ar f = ar f) (P2 : Array I2) (p : Array IC)
    (hb : ∀ f, (body f).lits ∧ (body f).maxVar ≤ ar f)
    (hP : ∀ f k x, (fcode nov (ar f) (body f))[k]? = some x → P2[C.tgt f + k]? = some x)
    (hgt : ∀ f, p.size < C.tgt f) :
    ∀ (c : St) t f (vs : List (Option Int)), c.pc < p.size → P2[c.pc]? = some (.bl t) →
      (Int.ofNat c.pc + t).toNat = C.tgt f → vs.length = C.ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), c.r k = encode vs[k]) → C.Dom f vs →
      ∃ s'', Path P2 p.size (step2 (.bl t) c) s'' ∧ s''.pc = c.pc + 1 ∧ s''.r 0 = encode (leafΦ body f vs) ∧ s''.m = c.m := by
  intro c t f vs _ _ hjt hlen hall hin hreg _
  exact callee_leaf_path nov hnov body ar C.tgt P2 hb hP p.size hgt f vs (by rw [← hCar]; exact hlen) hall hin c c.pc t hjt rfl
    (by
      intro k hk
      have hk' : k < vs.length := by rw [hlen, hCar]; exact hk
      have hg : vs.getD k none = vs[k] := by simp [List.getD, hk']
      rw [hg]; exact hreg k hk')

end SirZBody
