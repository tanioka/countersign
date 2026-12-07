import SirZCallQ
open SirZAsm SirZF SirZStkArg SirZBody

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

end SirZBody
