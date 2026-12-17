import SirZCallU
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# 行の本体の再帰の呼び先の走り `hcallN_measR`(`hcallN_meas` の行版)
-/
namespace SirZBody

def fBodyR (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (rbody : Nat → Rows) (ar tgt : Nat → Nat) (f : Nat) : Array I2 :=
  compileR2 nov (ar f) tgt 0 (tgt f + 1 + ar f) (rbody f)

def fLenR (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (rbody : Nat → Rows) (ar tgt : Nat → Nat) (f : Nat) : Nat :=
  (fcodeG (ar f) (fBodyR nov rbody ar tgt f)).size

/-- 引数の尺度 `μ` で止まりを言う文脈: `Dom` は「尺度 `< k`」、`CR` は全関数の範囲 -/
def CtxMR (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (rbody : Nat → Rows) (ar tgt : Nat → Nat)
    (μ : Nat → List (Option Int) → Nat) (nf k : Nat) : CCtx where
  tgt := tgt
  ar := ar
  Dom := fun f vs => μ f vs < k
  CR := fun x => ∃ g, g < nf ∧ tgt g ≤ x ∧ x < tgt g + fLenR nov rbody ar tgt g

/-- **自分を呼んでもよい呼び先の走り**: 呼び先の本体は、引数が値のとき、自分の尺度より小さい尺度でしか呼ばない(`hterm`)。
`k` についての強い帰納法で、尺度 `< k` の呼びがすべて `HCallN` を満たす。 -/
theorem hcallN_measR (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (rbody : Nat → Rows) (ar tgt : Nat → Nat) (μ : Nat → List (Option Int) → Nat) (nf K : Nat)
    (hLive : ∀ f vs, μ f vs < K → f < nf) (P2 : Array I2)
    (hΦeq : ∀ f (vs : List (Option Int)), vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      Φ f vs = rowsSem2 Φ (envOf vs) (rbody f))
    (hb : ∀ f, rowsLits2 (rbody f) ∧ rowsArOk ar (rbody f) ∧ (rbody f).maxVar ≤ ar f)
    (hterm : ∀ f (vs : List (Option Int)), vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      TermR Φ (fun g ws => μ g ws < μ f vs) (envOf vs) (rbody f))
    (hP : ∀ f, f < nf → ∀ k x, (fcodeG (ar f) (fBodyR nov rbody ar tgt f))[k]? = some x → P2[tgt f + k]? = some x) :
    ∀ k, k ≤ K → HCallN Φ (CtxMR nov rbody ar tgt μ nf k) P2 := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hkK f vs s hpc hlen hall hin hreg hDom n hn
    have hlt : μ f vs < k := hDom
    have hfl : f < nf := hLive f vs (by omega)
    have hlen' : vs.length = ar f := hlen
    have hvs' : ∀ j, ∃ z, envOf vs j = some z := by
      intro j; unfold envOf
      cases h : vs[j]? with
      | none => exact ⟨0, rfl⟩
      | some v => cases v with
        | none => exact ⟨0, rfl⟩
        | some z => exact ⟨z, rfl⟩
    have hsz := fG_size (ar f) (fBodyR nov rbody ar tgt f)
    have hlenF : fLenR nov rbody ar tgt f = 1 + ar f + (fBodyR nov rbody ar tgt f).size + 2 := hsz
    have hCtx := ih (μ f vs) hlt (by omega)
    obtain ⟨hl, har, hv⟩ := hb f
    have hnr : n < tgt f ∨ tgt f + (fcodeG (ar f) (fBodyR nov rbody ar tgt f)).size ≤ n := by
      rcases Nat.lt_or_ge n (tgt f) with h1 | h1
      · exact Or.inl h1
      · rcases Nat.lt_or_ge n (tgt f + (fcodeG (ar f) (fBodyR nov rbody ar tgt f)).size) with h2 | h2
        · exact absurd rfl (hn { s with pc := n } ⟨f, hfl, h1, h2⟩)
        · exact Or.inr h2
    refine fcodeN_pathG (ar f) (fBodyR nov rbody ar tgt f) P2 (tgt f) (fun c => (CtxMR nov rbody ar tgt μ nf k).CR c.pc)
      (hP f hfl) (envOf vs) (Φ f vs) n hnr ?_ (fun c hc => hn c hc) ?_ s hpc ?_
    · intro c h1 h2
      exact ⟨f, hfl, h1, by simpa [fLenR] using h2⟩
    · intro t ht hm hGB
      have hok := compileR2_okN nov Φ hΦ hnov hnov1 (envOf vs) (envOf_inR_gen vs hin) hvs' (ar f) (CtxMR nov rbody ar tgt μ nf (μ f vs)) P2
        hCtx (rbody f) hl har hv (tgt f + 1 + ar f) 0
      have hsB : (compileR2 nov (ar f) (CtxMR nov rbody ar tgt μ nf (μ f vs)).tgt 0 (tgt f + 1 + ar f) (rbody f)).size = (fBodyR nov rbody ar tgt f).size := rfl
      obtain ⟨u, hpg, hupc, hur, hum, huk⟩ := hok t ht hm hGB (hterm f vs hlen' hall hin)
        (tgt f + 1 + ar f) (tgt f + 1 + ar f + (fBodyR nov rbody ar tgt f).size) n (Nat.le_refl _)
        (by rw [hsB]; omega) (by rw [hsB]; omega)
        (by
          intro c hc
          rcases hc with ⟨h1, h2, _⟩ | ⟨g, hgl, hg1, hg2⟩
          · exact hn c ⟨f, hfl, by have : (CtxMR nov rbody ar tgt μ nf (μ f vs)).tgt f = tgt f := rfl; omega, by
              show c.pc < tgt f + fLenR nov rbody ar tgt f
              omega⟩
          · exact hn c ⟨g, hgl, hg1, hg2⟩)
      refine ⟨u, ?_, hupc, ?_, huk⟩
      · refine hpg.mono ?_
        intro c hc
        rcases hc with ⟨h1, h2, _⟩ | ⟨g, hgl, hg1, hg2⟩
        · exact ⟨f, hfl, by have : (CtxMR nov rbody ar tgt μ nf (μ f vs)).tgt f = tgt f := rfl; omega, by
            show c.pc < tgt f + fLenR nov rbody ar tgt f
            omega⟩
        · exact ⟨g, hgl, hg1, hg2⟩
      · rw [hur, hΦeq f vs hlen' hall hin]
    · intro j hj
      have hj' : j < vs.length := by omega
      obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
      have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
      rw [this]; exact hreg j hj'


/-- 一般の 2 つの関数の表 `F`・`G` が、尺度 `< m` の呼びで一致するなら、`G` で止まる式の `sem2` は一致する -/
theorem sem2_congr_dom_both (F G : Nat → List (Option Int) → Option Int) (μ : Nat → List (Option Int) → Nat) (m : Nat)
    (hA : ∀ g ws, μ g ws < m → F g ws = G g ws) (ρ : Nat → Option Int) (e : SirZAsm.E) :
    (Term G (fun g ws => μ g ws < m) ρ e → sem2 F ρ e = sem2 G ρ e) ∧
    (TermA G (fun g ws => μ g ws < m) ρ e → semArgs F ρ e = semArgs G ρ e) := by
  induction e with
  | lit _ =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    intro _; rfl
  | var _ =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    intro _; rfl
  | op o l r ihl ihr =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace ihl := ihl.1
    replace ihr := ihr.1
    intro h; simp only [sem2]; rw [ihl h.1, ihr h.2]
  | neg e ih =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace ih := ih.1
    intro h; simp only [sem2]; rw [ih h]
  | cmp c l r ihl ihr =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace ihl := ihl.1
    replace ihr := ihr.1
    intro h; simp only [sem2]; rw [ihl h.1, ihr h.2]
  | call1 f a ih =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace ih := ih.1
    intro h
    simp only [sem2]
    rw [ih h.1]
    unfold callSem
    split
    · rename_i hall
      have hd := h.2 (by
        intro v hv; simp only [List.mem_singleton] at hv; subst hv
        have := List.all_eq_true.mp hall (sem2 G ρ a) (by simp)
        cases hx : sem2 G ρ a with
        | none => rw [hx] at this; simp at this
        | some z => exact ⟨z, rfl⟩)
      exact hA f _ hd
    · rfl
  | call2 f a b iha ihb =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro h
    simp only [sem2]
    rw [iha h.1, ihb h.2.1]
    unfold callSem
    split
    · rename_i hall
      have hd := h.2.2 (by
        intro v hv
        have := List.all_eq_true.mp hall v hv
        cases hx : v with
        | none => rw [hx] at this; simp at this
        | some z => exact ⟨z, rfl⟩)
      exact hA f _ hd
    · rfl
  | anil => exact ⟨fun h => by simp [Term] at h, fun _ => by simp [semArgs]⟩
  | acons x r ihx ihr =>
    refine ⟨fun h => by simp [Term] at h, fun h => ?_⟩
    simp only [semArgs]
    rw [ihx.1 h.1, ihr.2 h.2]
  | callN f args ih =>
    refine ⟨fun h => ?_, fun h => by simp [TermA] at h⟩
    obtain ⟨hAr, hD⟩ := h
    simp only [sem2]
    rw [ih.2 hAr]
    unfold callSem
    split
    · rename_i hall
      have hd := hD (by
        intro v hv
        have := List.all_eq_true.mp hall v hv
        cases hx : v with
        | none => rw [hx] at this; simp at this
        | some z => exact ⟨z, rfl⟩)
      exact hA f _ hd
    · rfl

theorem sem2_congr_dom (F G : Nat → List (Option Int) → Option Int) (μ : Nat → List (Option Int) → Nat) (m : Nat)
    (hA : ∀ g ws, μ g ws < m → F g ws = G g ws) (ρ : Nat → Option Int) :
    ∀ e : SirZAsm.E, Term G (fun g ws => μ g ws < m) ρ e → sem2 F ρ e = sem2 G ρ e :=
  fun e => (sem2_congr_dom_both F G μ m hA ρ e).1

theorem rowsSem2_congr_dom (F G : Nat → List (Option Int) → Option Int) (μ : Nat → List (Option Int) → Nat) (m : Nat)
    (hA : ∀ g ws, μ g ws < m → F g ws = G g ws) (ρ : Nat → Option Int) :
    ∀ R : Rows, TermR G (fun g ws => μ g ws < m) ρ R → rowsSem2 F ρ R = rowsSem2 G ρ R := by
  intro R
  induction R with
  | nil => intro _; rfl
  | dflt e => intro h; exact sem2_congr_dom F G μ m hA ρ e h
  | row c v rest ih =>
    intro h
    obtain ⟨h1, h2⟩ := h
    simp only [rowsSem2]
    by_cases hc : ctruth ρ c = true
    · simp only [hc, if_true]; exact sem2_congr_dom F G μ m hA ρ v (h1 hc)
    · have hcf : ctruth ρ c = false := by simpa using hc
      simp only [hcf]; simp; exact ih (h2 hcf)

/-- 燃料つきの関数の表(行の本体) -/
def PhiFR (rbody : Nat → Rows) : Nat → Nat → List (Option Int) → Option Int
  | 0 => fun _ _ => none
  | k + 1 => fun f vs => rowsSem2 (PhiFR rbody k) (envOf vs) (rbody f)

def PhiMR (rbody : Nat → Rows) (μ : Nat → List (Option Int) → Nat) : Nat → List (Option Int) → Option Int :=
  fun f vs => PhiFR rbody (μ f vs + 1) f vs

theorem phiMR_eq (rbody : Nat → Rows) (μ : Nat → List (Option Int) → Nat)
    (hterm : ∀ f vs, TermR (PhiMR rbody μ) (fun g ws => μ g ws < μ f vs) (envOf vs) (rbody f)) :
    ∀ f vs, PhiMR rbody μ f vs = rowsSem2 (PhiMR rbody μ) (envOf vs) (rbody f) := by
  have hA : ∀ k, ∀ g ws, μ g ws < k → PhiFR rbody k g ws = PhiMR rbody μ g ws := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro g ws hg
      cases k with
      | zero => omega
      | succ k =>
        have h1 : PhiMR rbody μ g ws = rowsSem2 (PhiFR rbody (μ g ws)) (envOf ws) (rbody g) := rfl
        have h2 : PhiFR rbody (k + 1) g ws = rowsSem2 (PhiFR rbody k) (envOf ws) (rbody g) := rfl
        rw [h2, h1]
        have e1 := rowsSem2_congr_dom (PhiFR rbody k) (PhiMR rbody μ) μ (μ g ws)
          (fun g' ws' hl => by
            have := ih k (by omega) g' ws' (by omega); exact this) (envOf ws) (rbody g) (hterm g ws)
        have e2 := rowsSem2_congr_dom (PhiFR rbody (μ g ws)) (PhiMR rbody μ) μ (μ g ws)
          (fun g' ws' hl => ih (μ g ws) (by omega) g' ws' hl) (envOf ws) (rbody g) (hterm g ws)
        rw [e1, e2]
  intro f vs
  have h1 : PhiMR rbody μ f vs = rowsSem2 (PhiFR rbody (μ f vs)) (envOf vs) (rbody f) := rfl
  rw [h1]
  exact rowsSem2_congr_dom (PhiFR rbody (μ f vs)) (PhiMR rbody μ) μ (μ f vs) (hA _) (envOf vs) (rbody f) (hterm f vs)

/-- **本体の橋(自分を呼んでもよい呼び先)**: 呼び先の本体は尺度の下がる呼びしかしない(`hterm`)。 -/
theorem body_bridge_recR (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (rbody : Nat → Rows) (ar tgt : Nat → Nat) (μ : Nat → List (Option Int) → Nat) (nf K : Nat)
    (hLive : ∀ f vs, μ f vs < K → f < nf)
    (h8 : ∀ id, ar id ≤ 8) (P2 : Array I2)
    (hΦeq : ∀ f (vs : List (Option Int)), vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      Φ f vs = rowsSem2 Φ (envOf vs) (rbody f))
    (hb : ∀ f, rowsLits2 (rbody f) ∧ rowsArOk ar (rbody f) ∧ (rbody f).maxVar ≤ ar f)
    (hterm : ∀ f (vs : List (Option Int)), vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      TermR Φ (fun g ws => μ g ws < μ f vs) (envOf vs) (rbody f))
    (hP : ∀ f, f < nf → ∀ k x, (fcodeG (ar f) (fBodyR nov rbody ar tgt f))[k]? = some x → P2[tgt f + k]? = some x)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base d : Nat)
    (e : SirZAsm.E) (hl : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ base)
    (het : Term Φ (fun g ws => μ g ws < K) ρ e)
    (p : Array IC) (hE : Embed P2 p) (hF : Fwd p)
    (hG : ∀ k x, (compileS2 nov base tgt 0 d e)[k]? = some x → P2[0 + k]? = some x)
    (hpsz : (compileS2 nov base tgt 0 d e).size = p.size)
    (hCR : ∀ f, p.size < tgt f)
    (hinj : ∀ f g, tgt f = tgt g → f = g)
    (hmap : ∀ j id t, p[j]? = some (IC.call id) → P2[j]? = some (I2.bl t) → (Int.ofNat j + t).toNat = tgt id)
    (s0 : St) (hs0 : s0.pc = 0) (hm : ∀ k < base, s0.m k = encode (ρ k))
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (f : FSt) (hrel : RelX s0 f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK (kapPhi Φ ar) P f g ∧ g.r 0 = encode (sem2 Φ ρ e) := by
  have hCRK : ∀ x, (CtxMR nov rbody ar tgt μ nf K).CR x → p.size < x := by
    intro x ⟨g, _, h1, _⟩
    have := hCR g
    have h2 : (CtxMR nov rbody ar tgt μ nf K).tgt g = tgt g := rfl
    omega
  have hcall := hcallN_measR nov Φ hΦ hnov hnov1 rbody ar tgt μ nf K hLive P2 hΦeq hb hterm hP K (Nat.le_refl _)
  have hok := compileS2_okN nov Φ hΦ hnov ρ hρ hvs base (CtxMR nov rbody ar tgt μ nf K) P2 hcall e hl har hv 0 d
  have hG' : ∀ k x, (compileS2 nov base (CtxMR nov rbody ar tgt μ nf K).tgt 0 d e)[k]? = some x → P2[0 + k]? = some x := hG
  have hpsz' : (compileS2 nov base (CtxMR nov rbody ar tgt μ nf K).tgt 0 d e).size = p.size := hpsz
  obtain ⟨s', hpg, hpc, hr0, _, _⟩ := hok s0 (by rw [hs0]) hm hG' het 0 p.size p.size (Nat.le_refl _)
    (by rw [hpsz']; omega) (Or.inr (by rw [hpsz']; omega))
    (by
      intro c hc
      rcases hc with ⟨_, h2, _⟩ | h
      · omega
      · have := hCRK _ h; omega)
  rw [hpsz'] at hpc
  simp only [Nat.zero_add] at hpg hpc
  have hSF := sfact_of_pathG P2 (CtxMR nov rbody ar tgt μ nf K) p.size s0 s' hpg hpc hCRK
  have hC := callContract_sfact Φ ar (CtxMR nov rbody ar tgt μ nf K) (fun _ => rfl) P2 p s0 hSF
    (by
      intro j h id t hx ht
      exact hmap j id t (by rw [Array.getElem?_eq_getElem h]; rw [hx]) ht)
    hinj
    (hcal_of_hcallN Φ (CtxMR nov rbody ar tgt μ nf K) P2 p hcall hCRK)
  exact real_call_body_returns_path (kapPhi Φ ar) ar h8 (kapPhi_argDepA _ _) P2 p hE hF s0 hC P hlab D hD hD0 hs0
    (encode (sem2 Φ ρ e)) s' ⟨hpg.toPath, hpc, hr0⟩ f hrel hf0

theorem rowsSem2_inR (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) : ∀ R : Rows, rowsLits2 R → InR (rowsSem2 Φ ρ R)
  | .nil, _ => by intro z hz; simp [rowsSem2] at hz
  | .dflt e, h => sem2_inR Φ hΦ ρ hρ e h
  | .row c v rest, h => by
    unfold rowsSem2
    by_cases hc : ctruth ρ c = true
    · rw [if_pos hc]; exact sem2_inR Φ hΦ ρ hρ v h.2.1
    · rw [if_neg hc]; exact rowsSem2_inR Φ hΦ ρ hρ rest h.2.2

theorem PhiFR_inR (rbody : Nat → Rows) (hl : ∀ f, rowsLits2 (rbody f)) :
    ∀ k f vs, (∀ v ∈ vs, InR v) → InR (PhiFR rbody k f vs) := by
  intro k
  induction k with
  | zero => intro f vs _; intro z hz; simp [PhiFR] at hz
  | succ k ih =>
    intro f vs hvs
    exact rowsSem2_inR _ ih _ (envOf_inR_gen vs hvs) _ (hl f)

theorem PhiMR_inR (rbody : Nat → Rows) (μ : Nat → List (Option Int) → Nat) (hl : ∀ f, rowsLits2 (rbody f)) :
    ∀ f vs, (∀ v ∈ vs, InR v) → InR (PhiMR rbody μ f vs) :=
  fun f vs h => PhiFR_inR rbody hl _ f vs h

/-- **閉じた形(行の本体・再帰あり)** -/
theorem body_bridge_recR_closed (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (rbody : Nat → Rows)
    (ar tgt : Nat → Nat) (μ : Nat → List (Option Int) → Nat) (nf K : Nat)
    (hLive : ∀ f vs, μ f vs < K → f < nf)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 (PhiMR rbody μ) ρ l = some a → sem2 (PhiMR rbody μ) ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (h8 : ∀ id, ar id ≤ 8) (P2 : Array I2)
    (hb : ∀ f, rowsLits2 (rbody f) ∧ rowsArOk ar (rbody f) ∧ (rbody f).maxVar ≤ ar f)
    (hterm : ∀ f vs, TermR (PhiMR rbody μ) (fun g ws => μ g ws < μ f vs) (envOf vs) (rbody f))
    (hP : ∀ f, f < nf → ∀ k x, (fcodeG (ar f) (fBodyR nov rbody ar tgt f))[k]? = some x → P2[tgt f + k]? = some x)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base d : Nat)
    (e : SirZAsm.E) (hl : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ base)
    (het : Term (PhiMR rbody μ) (fun g ws => μ g ws < K) ρ e)
    (p : Array IC) (hE : Embed P2 p) (hF : Fwd p)
    (hG : ∀ k x, (compileS2 nov base tgt 0 d e)[k]? = some x → P2[0 + k]? = some x)
    (hpsz : (compileS2 nov base tgt 0 d e).size = p.size)
    (hCR : ∀ f, p.size < tgt f)
    (hinj : ∀ f g, tgt f = tgt g → f = g)
    (hmap : ∀ j id t, p[j]? = some (IC.call id) → P2[j]? = some (I2.bl t) → (Int.ofNat j + t).toNat = tgt id)
    (s0 : St) (hs0 : s0.pc = 0) (hm : ∀ k < base, s0.m k = encode (ρ k))
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (f : FSt) (hrel : RelX s0 f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK (kapPhi (PhiMR rbody μ) ar) P f g ∧ g.r 0 = encode (sem2 (PhiMR rbody μ) ρ e) := by
  refine body_bridge_recR nov (PhiMR rbody μ) (fun f vs h => PhiMR_inR rbody μ (fun f => (hb f).1) f vs h) hnov hnov1 rbody ar tgt μ nf K hLive h8 P2
    (fun f vs _ _ _ => phiMR_eq rbody μ hterm f vs) hb (fun f vs _ _ _ => hterm f vs) hP ρ hρ hvs base d e hl har hv het p hE hF hG hpsz hCR hinj hmap s0 hs0 hm P hlab D hD hD0 f hrel hf0

end SirZBody
