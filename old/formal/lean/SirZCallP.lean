import SirZCallO
open SirZAsm SirZF SirZStkArg SirZBody

/-! ## ⚠ 空虚な形(使わない)
`body_bridge_leaf`は、前提 `hP : ∀ f …`(全ての関数番号 `f` で本体が `tgt f` 番地にある)と `tgt` の単射性を併せると、有限の `P2` では同時に満たせず、**結論が空虚**になる(2026-12-08 に発見)。
修理済みの形は `SirZCallV`・`SirZCallY`(`f < nf` に限る)と、その実例 `SirZCallW5`〜`W10`(`fact_bridge_all`・`rec_real_chk`・`rec_real_chk2`)。
この定理を新しい橋の証明に使わないこと(個々の段の補題は正しく、使ってよい)。`DESIGN_OPT_PROOF.md` の「欠陥の発見(2026-12-08)」を参照。 -/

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

/-- **本体の橋(呼び先が葉の `fcode` のとき)**: 本体 `e` を `compileS2` したコードが `P2` の 0 番から置かれ、
呼び先が `fcode` で本体の後ろにあれば、実機の走りは `leafΦ body` を神託にした `HaltsK` で、`sem2` の値を `x0` に持って止まる。
`hsite` の引数の項は要らない(`CompOkG` の `SFact` が与える)。 -/
theorem body_bridge_leaf (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (body : Nat → SirZAsm.E)
    (hnov2 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 (leafΦ body) ρ l = some a → sem2 (leafΦ body) ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ar : Nat → Nat) (C : CCtx) (hCar : ∀ f, C.ar f = ar f)
    (hb : ∀ f, (body f).lits ∧ (body f).maxVar ≤ ar f) (h8 : ∀ id, ar id ≤ 8)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base d : Nat)
    (e : SirZAsm.E) (hl : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ base) (hT : Term (leafΦ body) C.Dom ρ e)
    (P2 : Array I2) (p : Array IC) (hE : Embed P2 p) (hF : Fwd p)
    (hG : ∀ k x, (compileS2 nov base C.tgt 0 d e)[k]? = some x → P2[0 + k]? = some x)
    (hpsz : (compileS2 nov base C.tgt 0 d e).size = p.size)
    (hP : ∀ f k x, (fcode nov (ar f) (body f))[k]? = some x → P2[C.tgt f + k]? = some x)
    (hgt : ∀ f, p.size < C.tgt f) (hinj : ∀ f g, C.tgt f = C.tgt g → f = g)
    (hmap : ∀ j id t, p[j]? = some (IC.call id) → P2[j]? = some (I2.bl t) → (Int.ofNat j + t).toNat = C.tgt id)
    (hCR : ∀ x, C.CR x → p.size < x)
    (hCRdef : ∀ x, C.CR x ↔ ∃ f, C.tgt f ≤ x ∧ x < C.tgt f + (fcode nov (ar f) (body f)).size)
    (s0 : St) (hs0 : s0.pc = 0) (hm : ∀ k < base, s0.m k = encode (ρ k))
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (f : FSt) (hrel : RelX s0 f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK (kapPhi (leafΦ body) ar) P f g ∧ g.r 0 = encode (sem2 (leafΦ body) ρ e) := by
  have hΦ := leafΦ_inR body (fun f => (hb f).1)
  have hCar' : C.ar = ar := funext hCar
  have hcall : HCallG (leafΦ body) C P2 := by
    intro f vs s hpc hlr hlen hall hin hreg _
    have hvs' : ∀ k, ∃ z, envOf vs k = some z := by
      intro k; unfold envOf
      cases h : vs[k]? with
      | none => exact ⟨0, rfl⟩
      | some v => cases v with
        | none => exact ⟨0, rfl⟩
        | some z => exact ⟨z, rfl⟩
    obtain ⟨s', hR, hpc', hr0, hm, hl', hk⟩ := fcode_runIn nov hnov (envOf vs) (envOf_inR_gen vs hin) hvs' (ar f) (body f)
      (hb f).1 (hb f).2 P2 (C.tgt f) (hP f) s hpc (by
        intro k hk
        have hk' : k < vs.length := by rw [hlen, hCar]; exact hk
        obtain ⟨z, hz⟩ := hall vs[k] (List.getElem_mem hk')
        have : envOf vs k = vs[k] := by simp [envOf, List.getElem?_eq_getElem hk', hz]
        rw [this]; exact hreg k hk')
    refine ⟨s', ?_, hpc', hr0, hm, hl', hk⟩
    refine RunIn.toPathG ?_ (fun c h1 h2 => (hCRdef c.pc).2 ⟨f, h1, h2⟩) hR
    rcases Nat.lt_or_ge s.lr (C.tgt f) with h1 | h1
    · exact Or.inl h1
    · rcases Nat.lt_or_ge s.lr (C.tgt f + (fcode nov (ar f) (body f)).size) with h2 | h2
      · exact absurd ((hCRdef _).2 ⟨f, h1, h2⟩) hlr
      · exact Or.inr h2
  have hok := compileS2_okG nov (leafΦ body) hΦ hnov2 ρ hρ hvs base C P2 hcall e hl (by rw [hCar']; exact har) hv 0 d
  obtain ⟨s', hpg, hpc, hr0, _, _⟩ := hok s0 (by rw [hs0]) hm (by simpa using hG) hT (by
    intro x hx; have := hCR x hx; omega)
  rw [hpsz] at hpg hpc
  simp only [Nat.zero_add] at hpg hpc
  have hSF := sfact_of_pathG P2 C p.size s0 s' hpg hpc hCR
  have hC := callContract_sfact (leafΦ body) ar C hCar P2 p s0 hSF
    (by
      intro j h id t hx ht
      exact hmap j id t (by rw [Array.getElem?_eq_getElem h]; rw [hx]) ht)
    hinj
    (hcal_leaf nov hnov body ar C hCar P2 p hb hP hgt)
  exact real_call_body_returns_path (kapPhi (leafΦ body) ar) ar h8 (kapPhi_argDepA _ _) P2 p hE hF s0 hC P hlab D hD hD0 hs0
    (encode (sem2 (leafΦ body) ρ e)) s' ⟨hpg.toPath, hpc, hr0⟩ f hrel hf0

end SirZBody
