import SirZCallQ
open SirZAsm SirZF SirZStkArg SirZBody

/-! ## ⚠ 空虚な形(使わない)
`body_bridge_dag`・`body_bridge_dag_closed`は、前提 `hP : ∀ f …`(全ての関数番号 `f` で本体が `tgt f` 番地にある)と `tgt` の単射性を併せると、有限の `P2` では同時に満たせず、**結論が空虚**になる(2026-12-08 に発見)。
修理済みの形は `SirZCallV`・`SirZCallY`(`f < nf` に限る)と、その実例 `SirZCallW5`〜`W10`(`fact_bridge_all`・`rec_real_chk`・`rec_real_chk2`)。
この定理を新しい橋の証明に使わないこと(個々の段の補題は正しく、使ってよい)。`DESIGN_OPT_PROOF.md` の「欠陥の発見(2026-12-08)」を参照。 -/

/-!
# 呼びを含む呼び先(`fcodeG`)の走りを `PathG` の形で(B2 の残り(1))

`fcodeG_ok_at` の `PathG` 版。`enter`・仮引数の `str`・`leave`・`ret` は範囲の走り(`RunIn`)として `PathG` にし、
本体 `B` の走りは呼び元から `PathG` で受ける(中の呼びの位置では `SFact` が言える)。
-/
namespace SirZBody

theorem fcodeG_pathG (n : Nat) (B : Array I2) (P : Array I2) (a : Nat) (G : St → Prop)
    (hG : ∀ k x, (fcodeG n B)[k]? = some x → P[a + k]? = some x)
    (R : Nat → Option Int) (res : Option Int) (nx : Nat)
    (hnx : nx < a ∨ a + (fcodeG n B).size ≤ nx)
    (hGr : ∀ c : St, a ≤ c.pc → c.pc < a + (fcodeG n B).size → G c)
    (hne : ∀ c, G c → c.pc ≠ nx)
    (hbody : ∀ s : St, s.pc = a + 1 + n → (∀ k < n, s.m k = encode (R k)) →
      (∀ k x, B[k]? = some x → P[a + 1 + n + k]? = some x) →
      ∃ s', PathG P (a + 1 + n + B.size) G s s' ∧ s'.pc = a + 1 + n + B.size ∧ s'.r 0 = encode res ∧ s'.stk = s.stk)
    (s : St) (hs : s.pc = a) (hr : ∀ k < n, s.r k = encode (R k)) :
    ∃ s', PathG P nx G s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode res ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk := by
  have hsz := fG_size n B
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s := ⟨_, rfl⟩
  have e1 : s1.pc = a + 1 := by simp [hs1, step2, hs]
  have e1r : s1.r = s.r := by simp [hs1, step2]
  have e1k : s1.stk = (s.m, s.lr) :: s.stk := by simp [hs1, step2]
  have e1l : s1.lr = s.lr := by simp [hs1, step2]
  have g1 : RunIn P a (a + (fcodeG n B).size) s s1 := by
    rw [hs1]; exact RunIn.go' I2.enter a hs (by simpa using hG 0 _ (fG_enter n B)) (Nat.le_refl _) (by omega) (RunIn.refl _)
  obtain ⟨t, ht, pt, rt, mt1, mt2, lt1, kt1⟩ := pstore_nostr_m n { s1 with pc := 0 } rfl
  have hst := RunIn.embed ht P (a + 1) (emb_hP _ _ _ (fun i hi => by
    have := hG _ _ (fG_stores n B i hi)
    simpa [Nat.add_assoc] using this))
  have hs1eq : ({ s1 with pc := 0 + (a + 1) } : St) = s1 := by cases s1; simp_all
  have hst' : RunIn P a (a + (fcodeG n B).size) s1 { t with pc := t.pc + (a + 1) } := by
    have := hst; simp only [hs1eq] at this ⊢
    exact this.mono (by omega) (by rw [pstore_size]; omega)
  have htpc : ({ t with pc := t.pc + (a + 1) } : St).pc = a + 1 + n := by simp [pt]; omega
  obtain ⟨u, hu, pu, ru, ku⟩ := hbody { t with pc := t.pc + (a + 1) } htpc (by
      intro k hk
      show t.m k = _
      rw [mt1 k hk]; show s1.r k = _; rw [e1r]; exact hr k hk)
    (fun k x hk => by
      have := hG _ _ (by
        have hlt : k < B.size := by
          cases Nat.lt_or_ge k B.size with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none h] at hk
        rw [fG_body n B k hlt]; simp [Array.getElem?_eq_getElem hlt] at hk; rw [hk])
      simpa [Nat.add_assoc] using this)
  have hstk : u.stk = (s.m, s.lr) :: s.stk := by simp [ku, kt1, e1k]
  have hu1pc : u.pc = a + ((1 + n) + B.size) := by rw [pu]; omega
  let u2 := step2 I2.leave u
  have hu2 : u2 = { u with pc := u.pc + 1, m := s.m, lr := s.lr, stk := s.stk } := by
    simp [u2, step2, hstk]
  have g3 : RunIn P a (a + (fcodeG n B).size) u u2 :=
    RunIn.go' I2.leave _ hu1pc (hG _ _ (fG_leave n B)) (by omega) (by omega) (RunIn.refl _)
  have hu2pc : u2.pc = a + ((1 + n) + B.size + 1) := by simp [hu2, hu1pc]; omega
  have g4 : RunIn P a (a + (fcodeG n B).size) u2 (step2 I2.ret u2) :=
    RunIn.go' I2.ret _ hu2pc (hG _ _ (fG_ret n B)) (by omega) (by omega) (RunIn.refl _)
  have p1 : PathG P nx G s { t with pc := t.pc + (a + 1) } :=
    ((g1.trans hst').toPathG hnx hGr)
  have p2 : PathG P nx G { t with pc := t.pc + (a + 1) } u := hu.lift hne
  have p3 : PathG P nx G u (step2 I2.ret u2) := (g3.trans g4).toPathG hnx hGr
  refine ⟨step2 I2.ret u2, p1.trans (by omega) (p2.trans (by omega) p3), ?_, ?_, ?_, ?_, ?_⟩
  · simp [step2, hu2]
  · simp [step2, hu2, ru]
  · simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]

/-- 呼びの先がどれも順位 `< k`(呼びを含む呼び先の呼びの DAG) -/
def callsLt (rk : Nat → Nat) (k : Nat) : SirZAsm.E → Prop
  | .lit _ => True
  | .var _ => True
  | .op _ l r => callsLt rk k l ∧ callsLt rk k r
  | .neg e => callsLt rk k e
  | .cmp _ l r => callsLt rk k l ∧ callsLt rk k r
  | .call1 f a => rk f < k ∧ callsLt rk k a
  | .call2 f a b => rk f < k ∧ callsLt rk k a ∧ callsLt rk k b
  | .anil => False
  | .acons _ _ => False
  | .callN _ _ => False

theorem term_of_callsLt (Φ : Nat → List (Option Int) → Option Int) (rk : Nat → Nat) (k : Nat) (ρ : Nat → Option Int) :
    ∀ e : SirZAsm.E, callsLt rk k e → Term Φ (fun f _ => rk f < k) ρ e := by
  intro e
  induction e with
  | lit _ => intro _; trivial
  | var _ => intro _; trivial
  | op _ l r ihl ihr => intro h; exact ⟨ihl h.1, ihr h.2⟩
  | neg e ih => intro h; exact ih h
  | cmp _ l r ihl ihr => intro h; exact ⟨ihl h.1, ihr h.2⟩
  | call1 f a ih => intro h; exact ⟨ih h.2, fun _ => h.1⟩
  | call2 f a b iha ihb => intro h; exact ⟨iha h.2.1, ihb h.2.2, fun _ => h.1⟩
  | anil => first | (intro hh; exact hh.elim) | (intro h; exact ⟨iha h.2.1, ihb h.2.2, fun _ => h.1⟩)
  | acons x1 x2 _ _ => first | (intro hh; exact hh.elim) | (intro h; exact ⟨iha h.2.1, ihb h.2.2, fun _ => h.1⟩)
  | callN f1 x1 _ => first | (intro hh; exact hh.elim) | (intro h; exact ⟨iha h.2.1, ihb h.2.2, fun _ => h.1⟩)

/-- 関数 `f` の本体のコード(仮引数の枠 `ar f` の後ろ、`tgt f + 1 + ar f` 番から) -/
def fBody (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (body : Nat → SirZAsm.E) (ar tgt : Nat → Nat) (f : Nat) : Array I2 :=
  compileS2 nov (ar f) tgt (tgt f + 1 + ar f) 0 (body f)

def fLen (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (body : Nat → SirZAsm.E) (ar tgt : Nat → Nat) (f : Nat) : Nat :=
  (fcodeG (ar f) (fBody nov body ar tgt f)).size

/-- 順位 `< k` の関数の範囲を `CR`、`Dom` を「順位 `< k`」にした文脈 -/
def CtxK (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (body : Nat → SirZAsm.E) (ar tgt rk : Nat → Nat) (k : Nat) : CCtx where
  tgt := tgt
  ar := ar
  Dom := fun f _ => rk f < k
  CR := fun x => ∃ g, rk g < k ∧ tgt g ≤ x ∧ x < tgt g + fLen nov body ar tgt g

theorem hcallG_rank (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (body : Nat → SirZAsm.E) (ar tgt rk : Nat → Nat) (P2 : Array I2)
    (hΦeq : ∀ f (vs : List (Option Int)), vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      Φ f vs = sem2 Φ (envOf vs) (body f))
    (hb : ∀ f, (body f).lits2 ∧ (body f).arOk ar ∧ (body f).maxVar ≤ ar f ∧ callsLt rk (rk f) (body f))
    (hP : ∀ f k x, (fcodeG (ar f) (fBody nov body ar tgt f))[k]? = some x → P2[tgt f + k]? = some x)
    (hdisj : ∀ f g, f ≠ g → tgt f + fLen nov body ar tgt f ≤ tgt g ∨ tgt g + fLen nov body ar tgt g ≤ tgt f) :
    ∀ k, HCallG Φ (CtxK nov body ar tgt rk k) P2 := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro f vs s hpc hlr hlen hall hin hreg hDom
    have hrk : rk f < k := hDom
    have hlen' : vs.length = ar f := hlen
    have hvs' : ∀ j, ∃ z, envOf vs j = some z := by
      intro j; unfold envOf
      cases h : vs[j]? with
      | none => exact ⟨0, rfl⟩
      | some v => cases v with
        | none => exact ⟨0, rfl⟩
        | some z => exact ⟨z, rfl⟩
    have hsz := fG_size (ar f) (fBody nov body ar tgt f)
    have hlenF : fLen nov body ar tgt f = 1 + ar f + (fBody nov body ar tgt f).size + 2 := hsz
    have hCtx := ih (rk f) hrk
    obtain ⟨hl, har, hv, hcl⟩ := hb f
    refine fcodeG_pathG (ar f) (fBody nov body ar tgt f) P2 (tgt f) (fun c => (CtxK nov body ar tgt rk k).CR c.pc)
      (hP f) (envOf vs) (Φ f vs) s.lr ?_ ?_ ?_ ?_ s hpc ?_
    · rcases Nat.lt_or_ge s.lr (tgt f) with h1 | h1
      · exact Or.inl h1
      · rcases Nat.lt_or_ge s.lr (tgt f + (fcodeG (ar f) (fBody nov body ar tgt f)).size) with h2 | h2
        · exact absurd ⟨f, hrk, h1, h2⟩ hlr
        · exact Or.inr h2
    · intro c h1 h2
      exact ⟨f, hrk, h1, by simpa [fLen] using h2⟩
    · intro c hc h; exact hlr (h ▸ hc)
    · intro t ht hm hGB
      have hok := compileS2_okG nov Φ hΦ hnov (envOf vs) (envOf_inR_gen vs hin) hvs' (ar f) (CtxK nov body ar tgt rk (rk f)) P2
        hCtx (body f) hl har hv (tgt f + 1 + ar f) 0
      obtain ⟨u, hpg, hupc, hur, hum, huk⟩ := hok t ht hm hGB
        (term_of_callsLt Φ rk (rk f) (envOf vs) (body f) hcl)
        (by
          intro x hx
          obtain ⟨g, hg, hg1, hg2⟩ := hx
          have hg : rk g < rk f := hg
          have hg1 : tgt g ≤ x := hg1
          have hg2 : x < tgt g + fLen nov body ar tgt g := hg2
          have hne : f ≠ g := by intro h; subst h; omega
          rcases hdisj f g hne with h | h
          · intro ⟨_, h4⟩
            have : (compileS2 nov (ar f) (CtxK nov body ar tgt rk (rk f)).tgt (tgt f + 1 + ar f) 0 (body f)).size = (fBody nov body ar tgt f).size := rfl
            have h5 : (CtxK nov body ar tgt rk (rk f)).tgt f = tgt f := rfl
            omega
          · intro ⟨h3, _⟩
            have h5 : (CtxK nov body ar tgt rk (rk f)).tgt f = tgt f := rfl
            omega)
      refine ⟨u, ?_, hupc, ?_, huk⟩
      · refine (hpg.mono ?_)
        intro c hc
        rcases hc with ⟨h1, h2, _⟩ | ⟨g, hg, hg1, hg2⟩
        · have h1 : tgt f + 1 + ar f ≤ c.pc := h1
          exact ⟨f, hrk, by omega, by
            have : (compileS2 nov (ar f) tgt (tgt f + 1 + ar f) 0 (body f)).size = (fBody nov body ar tgt f).size := rfl
            show c.pc < tgt f + fLen nov body ar tgt f
            have h2 : c.pc < tgt f + 1 + ar f + (compileS2 nov (ar f) tgt (tgt f + 1 + ar f) 0 (body f)).size := h2
            omega⟩
        · have hg : rk g < rk f := hg
          exact ⟨g, by omega, hg1, hg2⟩
      · rw [hur, hΦeq f vs hlen' hall hin]
    · intro j hj
      have hj' : j < vs.length := by omega
      obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
      have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
      rw [this]; exact hreg j hj'

/-- `HCallG`(呼び先の走り)から、`callContract_sfact` の `hcal` を作る(`Path` を `p.size` を踏まない形に) -/
theorem hcal_of_hcallG (Φ : Nat → List (Option Int) → Option Int) (C : CCtx) (P2 : Array I2) (p : Array IC)
    (hcall : HCallG Φ C P2) (hCR : ∀ x, C.CR x → p.size < x) :
    ∀ (c : St) t f (vs : List (Option Int)), c.pc < p.size → P2[c.pc]? = some (.bl t) →
      (Int.ofNat c.pc + t).toNat = C.tgt f → vs.length = C.ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), c.r k = encode vs[k]) → C.Dom f vs →
      ∃ s'', Path P2 p.size (step2 (.bl t) c) s'' ∧ s''.pc = c.pc + 1 ∧ s''.r 0 = encode (Φ f vs) ∧ s''.m = c.m := by
  intro c t f vs hlt hbl hjt hlen hall hin hreg hD
  obtain ⟨s'', hpg, hpc, hr0, hm, _, _⟩ := hcall f vs (step2 (.bl t) c) (by show (Int.ofNat c.pc + t).toNat = _; exact hjt)
    (by intro h; have := hCR _ h; have h2 : (step2 (.bl t) c).lr = c.pc + 1 := rfl; omega)
    hlen hall hin (by intro k hk; simpa [step2] using hreg k hk) hD
  refine ⟨s'', ?_, by rw [hpc]; rfl, hr0, by rw [hm]; simp [step2]⟩
  have hpg' : PathG P2 p.size (fun x => C.CR x.pc) (step2 (.bl t) c) s'' := by
    refine hpg.lift ?_
    intro x hx; have := hCR _ hx; omega
  exact hpg'.toPath

/-- **本体の橋(呼び先が呼びを含んでよい、呼びの DAG)**: 呼び先 `f` は `fcodeG`(仮引数の `str`・本体 `compileS2`・`leave`・`ret`)で、
本体は自分より順位の低い関数しか呼ばない。`Φ` は呼び先の本体の意味の方程式 `hΦeq` を満たす(再帰の無い呼びの DAG の不動点)。 -/
theorem body_bridge_dag (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (body : Nat → SirZAsm.E) (ar tgt rk : Nat → Nat) (K : Nat) (h8 : ∀ id, ar id ≤ 8) (P2 : Array I2)
    (hΦeq : ∀ f (vs : List (Option Int)), vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      Φ f vs = sem2 Φ (envOf vs) (body f))
    (hb : ∀ f, (body f).lits2 ∧ (body f).arOk ar ∧ (body f).maxVar ≤ ar f ∧ callsLt rk (rk f) (body f))
    (hP : ∀ f k x, (fcodeG (ar f) (fBody nov body ar tgt f))[k]? = some x → P2[tgt f + k]? = some x)
    (hdisj : ∀ f g, f ≠ g → tgt f + fLen nov body ar tgt f ≤ tgt g ∨ tgt g + fLen nov body ar tgt g ≤ tgt f)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base d : Nat)
    (e : SirZAsm.E) (hl : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ base) (hcl : callsLt rk K e)
    (p : Array IC) (hE : Embed P2 p) (hF : Fwd p)
    (hG : ∀ k x, (compileS2 nov base tgt 0 d e)[k]? = some x → P2[0 + k]? = some x)
    (hpsz : (compileS2 nov base tgt 0 d e).size = p.size)
    (hCR : ∀ f, rk f < K → p.size < tgt f)
    (hinj : ∀ f g, tgt f = tgt g → f = g)
    (hmap : ∀ j id t, p[j]? = some (IC.call id) → P2[j]? = some (I2.bl t) → (Int.ofNat j + t).toNat = tgt id)
    (s0 : St) (hs0 : s0.pc = 0) (hm : ∀ k < base, s0.m k = encode (ρ k))
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (f : FSt) (hrel : RelX s0 f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK (kapPhi Φ ar) P f g ∧ g.r 0 = encode (sem2 Φ ρ e) := by
  have hCRK : ∀ x, (CtxK nov body ar tgt rk K).CR x → p.size < x := by
    intro x ⟨g, hg, h1, _⟩
    have := hCR g hg
    have h2 : (CtxK nov body ar tgt rk K).tgt g = tgt g := rfl
    omega
  have hcall := hcallG_rank nov Φ hΦ hnov body ar tgt rk P2 hΦeq hb hP hdisj K
  have hok := compileS2_okG nov Φ hΦ hnov ρ hρ hvs base (CtxK nov body ar tgt rk K) P2 hcall e hl har hv 0 d
  have hG' : ∀ k x, (compileS2 nov base (CtxK nov body ar tgt rk K).tgt 0 d e)[k]? = some x → P2[0 + k]? = some x := hG
  have hpsz' : (compileS2 nov base (CtxK nov body ar tgt rk K).tgt 0 d e).size = p.size := hpsz
  obtain ⟨s', hpg, hpc, hr0, _, _⟩ := hok s0 (by rw [hs0]) hm hG'
    (term_of_callsLt Φ rk K ρ e hcl) (by
      intro x hx; have := hCRK x hx; rw [hpsz']; omega)
  rw [hpsz'] at hpg hpc
  simp only [Nat.zero_add] at hpg hpc
  have hSF := sfact_of_pathG P2 (CtxK nov body ar tgt rk K) p.size s0 s' hpg hpc hCRK
  have hC := callContract_sfact Φ ar (CtxK nov body ar tgt rk K) (fun _ => rfl) P2 p s0 hSF
    (by
      intro j h id t hx ht
      exact hmap j id t (by rw [Array.getElem?_eq_getElem h]; rw [hx]) ht)
    hinj
    (hcal_of_hcallG Φ (CtxK nov body ar tgt rk K) P2 p hcall hCRK)
  exact real_call_body_returns_path (kapPhi Φ ar) ar h8 (kapPhi_argDepA _ _) P2 p hE hF s0 hC P hlab D hD hD0 hs0
    (encode (sem2 Φ ρ e)) s' ⟨hpg.toPath, hpc, hr0⟩ f hrel hf0

/-- 順位でつくる関数の表: `k` 段まで(順位 `< k` の関数だけ定まり、他は `none`) -/
def PhiRk (body : Nat → SirZAsm.E) (rk : Nat → Nat) : Nat → Nat → List (Option Int) → Option Int
  | 0 => fun _ _ => none
  | k + 1 => fun f vs => if rk f = k then sem2 (PhiRk body rk k) (envOf vs) (body f) else PhiRk body rk k f vs

theorem sem2_congr_lt (Φ1 Φ2 : Nat → List (Option Int) → Option Int) (rk : Nat → Nat) (k : Nat)
    (h : ∀ g ws, rk g < k → Φ1 g ws = Φ2 g ws) (ρ : Nat → Option Int) :
    ∀ e : SirZAsm.E, callsLt rk k e → sem2 Φ1 ρ e = sem2 Φ2 ρ e := by
  intro e
  induction e with
  | lit _ => intro _; rfl
  | var _ => intro _; rfl
  | op o l r ihl ihr => intro hc; simp only [sem2]; rw [ihl hc.1, ihr hc.2]
  | neg e ih => intro hc; simp only [sem2]; rw [ih hc]
  | cmp c l r ihl ihr => intro hc; simp only [sem2]; rw [ihl hc.1, ihr hc.2]
  | call1 f a ih => intro hc; simp only [sem2]; rw [ih hc.2, show Φ1 f = Φ2 f from funext (fun ws => h f ws hc.1)]
  | call2 f a b iha ihb => intro hc; simp only [sem2]; rw [iha hc.2.1, ihb hc.2.2, show Φ1 f = Φ2 f from funext (fun ws => h f ws hc.1)]
  | anil => first | (intro hh; exact hh.elim) | (intro hc; simp only [sem2]; rw [iha hc.2.1, ihb hc.2.2, show Φ1 f = Φ2 f from funext (fun ws => h f ws hc.1)])
  | acons x1 x2 _ _ => first | (intro hh; exact hh.elim) | (intro hc; simp only [sem2]; rw [iha hc.2.1, ihb hc.2.2, show Φ1 f = Φ2 f from funext (fun ws => h f ws hc.1)])
  | callN f1 x1 _ => first | (intro hh; exact hh.elim) | (intro hc; simp only [sem2]; rw [iha hc.2.1, ihb hc.2.2, show Φ1 f = Φ2 f from funext (fun ws => h f ws hc.1)])

theorem PhiRk_stable (body : Nat → SirZAsm.E) (rk : Nat → Nat) (j : Nat) :
    ∀ k, j ≤ k → ∀ g ws, rk g < j → PhiRk body rk k g ws = PhiRk body rk j g ws := by
  intro k
  induction k with
  | zero => intro hjk g ws hg; omega
  | succ k ih =>
    intro hjk g ws hg
    by_cases hjk' : j = k + 1
    · rw [hjk']
    · have hne : rk g ≠ k := by omega
      show (if rk g = k then _ else _) = _
      rw [if_neg hne]
      exact ih (by omega) g ws hg

theorem PhiRk_eq (body : Nat → SirZAsm.E) (rk : Nat → Nat) (K : Nat)
    (hcl : ∀ f, callsLt rk (rk f) (body f)) (f : Nat) (hf : rk f < K) (vs : List (Option Int)) :
    PhiRk body rk K f vs = sem2 (PhiRk body rk K) (envOf vs) (body f) := by
  have h1 : PhiRk body rk K f vs = PhiRk body rk (rk f + 1) f vs := PhiRk_stable body rk (rk f + 1) K (by omega) f vs (by omega)
  have h2 : PhiRk body rk (rk f + 1) f vs = sem2 (PhiRk body rk (rk f)) (envOf vs) (body f) := by
    show (if rk f = rk f then _ else _) = _
    rw [if_pos rfl]
  rw [h1, h2]
  apply sem2_congr_lt _ _ rk (rk f) _ _ _ (hcl f)
  intro g ws hg
  rw [PhiRk_stable body rk (rk g + 1) K (by omega) g ws (by omega),
    PhiRk_stable body rk (rk g + 1) (rk f) (by omega) g ws (by omega)]

theorem PhiRk_inR (body : Nat → SirZAsm.E) (rk : Nat → Nat) (hl : ∀ f, (body f).lits2) :
    ∀ k f vs, (∀ v ∈ vs, InR v) → InR (PhiRk body rk k f vs) := by
  intro k
  induction k with
  | zero => intro f vs _; intro z hz; simp [PhiRk] at hz
  | succ k ih =>
    intro f vs hvs
    show InR (if rk f = k then _ else _)
    by_cases h : rk f = k
    · rw [if_pos h]; exact sem2_inR _ ih _ (envOf_inR_gen vs hvs) _ (hl f)
    · rw [if_neg h]; exact ih f vs hvs

/-- **閉じた形**: 関数の表は `PhiRk body rk K`(順位による定義)。`hΦ`・`hΦeq` は要らない。 -/
theorem body_bridge_dag_closed (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (body : Nat → SirZAsm.E) (ar tgt rk : Nat → Nat)
    (K : Nat) (hK : ∀ f, rk f < K)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 (PhiRk body rk K) ρ l = some a → sem2 (PhiRk body rk K) ρ r = some b → ∃ z, arithInt o a b = some z)
    (h8 : ∀ id, ar id ≤ 8) (P2 : Array I2)
    (hb : ∀ f, (body f).lits2 ∧ (body f).arOk ar ∧ (body f).maxVar ≤ ar f ∧ callsLt rk (rk f) (body f))
    (hP : ∀ f k x, (fcodeG (ar f) (fBody nov body ar tgt f))[k]? = some x → P2[tgt f + k]? = some x)
    (hdisj : ∀ f g, f ≠ g → tgt f + fLen nov body ar tgt f ≤ tgt g ∨ tgt g + fLen nov body ar tgt g ≤ tgt f)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base d : Nat)
    (e : SirZAsm.E) (hl : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ base) (hcl : callsLt rk K e)
    (p : Array IC) (hE : Embed P2 p) (hF : Fwd p)
    (hG : ∀ k x, (compileS2 nov base tgt 0 d e)[k]? = some x → P2[0 + k]? = some x)
    (hpsz : (compileS2 nov base tgt 0 d e).size = p.size)
    (hCR : ∀ f, p.size < tgt f)
    (hinj : ∀ f g, tgt f = tgt g → f = g)
    (hmap : ∀ j id t, p[j]? = some (IC.call id) → P2[j]? = some (I2.bl t) → (Int.ofNat j + t).toNat = tgt id)
    (s0 : St) (hs0 : s0.pc = 0) (hm : ∀ k < base, s0.m k = encode (ρ k))
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (f : FSt) (hrel : RelX s0 f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK (kapPhi (PhiRk body rk K) ar) P f g ∧ g.r 0 = encode (sem2 (PhiRk body rk K) ρ e) :=
  body_bridge_dag nov (PhiRk body rk K) (PhiRk_inR body rk (fun f => (hb f).1) K) hnov body ar tgt rk K h8 P2
    (fun f vs _ _ _ => PhiRk_eq body rk K (fun f => (hb f).2.2.2) f (hK f) vs) hb hP hdisj ρ hρ hvs base d e hl har hv hcl p hE hF hG hpsz
    (fun f _ => hCR f) hinj hmap s0 hs0 hm P hlab D hD hD0 f hrel hf0

end SirZBody
