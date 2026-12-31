import SirZT
open SirZT

/-!
# 枝(行)と再帰のある関数の翻訳の意味保存(SirZRowsG、2026-12-31)

値の行に呼びを含んでよい枝の並び `Rows` を本体に持つ関数の表について、枝の文脈の範囲を使う翻訳 `compileR2G` の保存を示す。
停止は燃料 `k` で言う(`DomRF body k`: 選ばれる行の値の呼びが、`k` 段の内で止まる)。自分・互いへの呼びも含む。
条件は呼びを含まない(`Cn.lits`)。自分への末尾呼びを今の処理系はループにするので、その形の出力は、ここの列ではない(`loopCode`)。
-/
namespace SirZBody

/-- 行の意味(値は呼びを含んでよい `sem2`、条件は呼びを含まない) -/
def rowsSem2 (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) : Rows → Option Int
  | .nil => none
  | .dflt e => sem2 Φ ρ e
  | .row c v rest => if ctruth ρ c then sem2 Φ ρ v else rowsSem2 Φ ρ rest

/-- 行の停止の条件: 選ばれる行の値だけが `Term` -/
def TermR (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (ρ : Nat → Option Int) :
    Rows → Prop
  | .nil => True
  | .dflt e => Term Φ Dom ρ e
  | .row c v rest => (ctruth ρ c = true → Term Φ Dom ρ v) ∧ (ctruth ρ c = false → TermR Φ Dom ρ rest)

def rowsLits2 : Rows → Prop
  | .nil => True
  | .dflt e => e.lits2
  | .row c v rest => c.lits ∧ v.lits2 ∧ rowsLits2 rest

def rowsArOk (ar : Nat → Nat) : Rows → Prop
  | .nil => True
  | .dflt e => e.arOk ar
  | .row _ v rest => v.arOk ar ∧ rowsArOk ar rest

/-- 行の本体の関数表を、燃料 `k` 段で展開した意味(燃料が尽きたら `none`) -/
def ΦRF (body : Nat → Rows) : Nat → Nat → List (Option Int) → Option Int
  | 0, _, _ => none
  | k + 1, f, vs => rowsSem2 (ΦRF body k) (envOf vs) (body f)

def DomRF (body : Nat → Rows) : Nat → Nat → List (Option Int) → Prop
  | 0, _, _ => False
  | k + 1, f, vs => TermR (ΦRF body k) (DomRF body k) (envOf vs) (body f)

theorem rowsSem2_in (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) : ∀ R, rowsLits2 R → InR (rowsSem2 Φ ρ R)
  | .nil, _ => InR_none
  | .dflt e, h => sem2_inR Φ hΦ ρ hρ e h
  | .row c v rest, h => by
      simp only [rowsSem2]; split
      · exact sem2_inR Φ hΦ ρ hρ v h.2.1
      · exact rowsSem2_in Φ hΦ ρ hρ rest h.2.2

theorem ΦRF_inR (body : Nat → Rows) (hb : ∀ f, rowsLits2 (body f)) :
    ∀ k f vs, (∀ v ∈ vs, InR v) → InR (ΦRF body k f vs) := by
  intro k
  induction k with
  | zero => intro f vs _; exact InR_none
  | succ k ih => intro f vs hv; exact rowsSem2_in _ ih _ (envOf_inR_gen vs hv) _ (hb f)

/-- 枝の文脈の範囲を使う行の翻訳(値の行に呼びを含んでよい)。`compileR` と同じ文脈の渡し方で、実際の `sign_asm.py` の出力と同じ列になる
    (`test_sirzt_lean.py` の「再帰の行つき関数」)。文脈の無い `compileR2`(`SirZCallU.lean`)は、呼びの前の `!_` の検査を余分に付ける -/
def compileR2G (base : Nat) (tgt : Nat → Nat) (d : Nat) : Ctx → Nat → Rows → Array I2
  | _, _, .nil => #[I2.base (I.movz 0)]
  | Γ, a, .dflt e => compileS2 (novG Γ) base tgt a d e
  | Γ, a, .row c v rest =>
      let cs := (compileC (novG Γ) base d 0 c).size
      let vs := (compileS2 (novG (condUpd Γ c true)) base tgt (a + cs) d v).size
      let rs := (compileR2G base tgt d (rowNext Γ c) (a + cs + vs + 1) rest).size
      (compileC (novG Γ) base d (cs + vs + 1) c).map I2.base ++ compileS2 (novG (condUpd Γ c true)) base tgt (a + cs) d v
        ++ #[I2.base (I.b (rs + 1))] ++ compileR2G base tgt d (rowNext Γ c) (a + cs + vs + 1) rest

/-- 範囲の分かる式は呼びを含まないので、2 つの意味は同じ -/
theorem rng_sem2 (Γ : Ctx) (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) :
    ∀ e : SirZT.E, (rng Γ e).isSome = true → sem2 Φ ρ e = sem ρ e := by
  intro e
  induction e with
  | lit _ => intro _; rfl
  | var _ => intro _; rfl
  | neg e ih =>
      intro h
      have : (rng Γ e).isSome = true := by cases h1 : rng Γ e <;> simp_all [rng]
      simp [sem2, sem, ih this]
  | op o l r ihl ihr =>
      intro h
      have h1 : (rng Γ l).isSome = true := by cases h1 : rng Γ l <;> cases o <;> simp_all [rng]
      have h2 : (rng Γ r).isSome = true := by cases h1 : rng Γ l <;> cases h2 : rng Γ r <;> cases o <;> simp_all [rng]
      simp [sem2, sem, ihl h1, ihr h2]
  | cmp _ _ _ _ _ => intro h; simp [rng] at h
  | call1 _ _ _ => intro h; simp [rng] at h
  | call2 _ _ _ _ _ => intro h; simp [rng] at h
  | anil => intro h; simp [rng] at h
  | acons _ _ _ _ => intro h; simp [rng] at h
  | callN _ _ _ => intro h; simp [rng] at h

theorem novG_sound2 (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) (Γ : Ctx) (hΓ : GSound ρ Γ) :
    ∀ o l r, novG Γ o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z := by
  intro o l r h a b ha hb
  have hs : (rng Γ (.op o l r)).isSome = true := by cases o <;> simp_all [novG]
  have h1 : (rng Γ l).isSome = true := by cases h1 : rng Γ l <;> cases o <;> simp_all [rng]
  have h2 : (rng Γ r).isSome = true := by cases h1 : rng Γ l <;> cases h2 : rng Γ r <;> cases o <;> simp_all [rng]
  rw [rng_sem2 Γ Φ ρ l h1] at ha; rw [rng_sem2 Γ Φ ρ r h2] at hb
  exact novG_sound ρ Γ hΓ o l r h a b ha hb

/-- 行の翻訳 `compileR2G` の保存(`compileS2_ok` の行版)。前提の範囲の文脈は「今の環境」に合えばよい -/
theorem compileR2G_ok (Φ : Nat → List (Option Int) → Option Int)
    (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat) (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk) (d : Nat) :
    ∀ (R : Rows) (Γ : Ctx) (a : Nat) (s : St), GSound ρ Γ → rowsLits2 R → rowsArOk ar R → R.maxVar ≤ base → s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (compileR2G base tgt d Γ a R)[k]? = some x → P[a + k]? = some x) → TermR Φ Dom ρ R →
      ∃ s', Steps2 P s s' ∧ s'.pc = a + (compileR2G base tgt d Γ a R).size ∧
        s'.r 0 = encode (rowsSem2 Φ ρ R) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro R
  induction R with
  | nil =>
      intro Γ a s _ _ _ _ hs _ hG _
      have hg : P[a]? = some (I2.base (I.movz 0)) := by simpa [compileR2G] using hG 0 _ (by simp [compileR2G])
      refine ⟨step2 (I2.base (I.movz 0)) s, Steps2.go' _ a hs hg (Steps2.refl _), ?_, ?_, ?_, ?_⟩
      · simp [step2, step, St.set, hs, compileR2G]
      · simp [step2, step, St.set, rowsSem2, encode]
      · intro j _; simp [step2, step, St.set]
      · simp [step2, step, St.set]
  | dflt e =>
      intro Γ a s hΓ hl har hv hs hm hG ht
      exact compileS2_ok_at (novG Γ) Φ Dom hΦ ρ (novG_sound2 Φ ρ Γ hΓ) hρ hvs base tgt ar P hcall e hl har (by simpa [Rows.maxVar] using hv) a d s hs hm hG ht
  | row c v rest ih =>
      intro Γ a s hΓ hl har hv hs hm hG ht
      obtain ⟨hlc, hlv, hlr⟩ := hl
      obtain ⟨hav, har'⟩ := har
      have hvc : c.maxVar ≤ base := by simp only [Rows.maxVar] at hv; omega
      have hvv : v.maxVar ≤ base := by simp only [Rows.maxVar] at hv; omega
      have hvr : rest.maxVar ≤ base := by simp only [Rows.maxVar] at hv; omega
      obtain ⟨Γv, hΓv⟩ : ∃ Γv, Γv = condUpd Γ c true := ⟨_, rfl⟩
      obtain ⟨Γn, hΓn⟩ : ∃ Γn, Γn = rowNext Γ c := ⟨_, rfl⟩
      obtain ⟨cs, hcs⟩ : ∃ cs, cs = (compileC (novG Γ) base d 0 c).size := ⟨_, rfl⟩
      obtain ⟨vsz, hvsz⟩ : ∃ vsz, vsz = (compileS2 (novG Γv) base tgt (a + cs) d v).size := ⟨_, rfl⟩
      obtain ⟨rsz, hrsz⟩ : ∃ rsz, rsz = (compileR2G base tgt d Γn (a + cs + vsz + 1) rest).size := ⟨_, rfl⟩
      have hdef : compileR2G base tgt d Γ a (.row c v rest) =
          (((compileC (novG Γ) base d (cs + vsz + 1) c).map I2.base ++ compileS2 (novG Γv) base tgt (a + cs) d v)
            ++ #[I2.base (I.b (rsz + 1))]) ++ compileR2G base tgt d Γn (a + cs + vsz + 1) rest := by
        subst hrsz hvsz hcs hΓv hΓn; rfl
      have hfo : (compileC (novG Γ) base d (cs + vsz + 1) c).size = cs := by rw [hcs]; exact compileC_size (novG Γ) base c d _ 0
      have hCm : ((compileC (novG Γ) base d (cs + vsz + 1) c).map I2.base).size = cs := by rw [Array.size_map, hfo]
      have htot : (compileR2G base tgt d Γ a (.row c v rest)).size = cs + vsz + 1 + rsz := by
        rw [hdef]; simp only [Array.size_append, Array.size_singleton, hCm]; rw [← hvsz, ← hrsz]
      obtain ⟨ht1, ht2⟩ := ht
      rw [hdef] at hG
      have hGC := place_left (place_left (place_left hG))
      have hGV : ∀ k x, (compileS2 (novG Γv) base tgt (a + cs) d v)[k]? = some x → P[(a + cs) + k]? = some x := by
        have := place_right (place_left (place_left hG)); rw [hCm] at this; exact this
      have hGB : P[a + cs + vsz]? = some (I2.base (I.b (rsz + 1))) := by
        have := place_right (place_left hG) 0 (I2.base (I.b (rsz + 1))) (by simp [hCm])
        simp only [Array.size_append, hCm, ← hvsz, Nat.add_zero] at this
        simpa [Nat.add_assoc] using this
      have hGR : ∀ k x, (compileR2G base tgt d Γn (a + cs + vsz + 1) rest)[k]? = some x → P[(a + cs + vsz + 1) + k]? = some x := by
        have := place_right hG
        simp only [Array.size_append, Array.size_singleton, hCm, ← hvsz] at this
        intro k x hk; have := this k x hk; simpa [Nat.add_assoc] using this
      obtain ⟨sC, hC, tC, fC, mC⟩ := compileC_ok (novG Γ) ρ (novG_sound ρ Γ hΓ) hρ hvs base c d (cs + vsz + 1) { s with pc := 0 } hlc hvc rfl hm
        (by rw [hfo]; omega)
      have hE := embed_at hC P a hs hGC
      have hlsC := Steps.ls_eq hC
      by_cases hct : ctruth ρ c = true
      · have pC := tC hct
        rw [hfo] at pC
        have hGv : GSound ρ Γv := by rw [hΓv]; exact condUpd_sound ρ hρ hvs Γ hΓ c hlc true hct
        obtain ⟨s2, h2, p2, r2, m2, k2⟩ := compileS2_ok_at (novG Γv) Φ Dom hΦ ρ (novG_sound2 Φ ρ Γv hGv) hρ hvs base tgt ar P hcall v hlv hav hvv (a + cs) d
          { sC with pc := sC.pc + a } (by simp only []; omega)
          (by intro k hk; show sC.m k = _; rw [mC k (by omega)]; exact hm k hk) hGV (ht1 hct)
        refine ⟨step2 (I2.base (I.b (rsz + 1))) s2, hE.trans (h2.trans (Steps2.go' _ (a + cs + vsz) (by omega) hGB (Steps2.refl _))), ?_, ?_, ?_, ?_⟩
        · rw [htot]; simp only [step2, step]; omega
        · simp only [step2, step, rowsSem2, hct, if_true]; exact r2
        · intro j hj; simp only [step2, step]; rw [m2 j hj]; exact mC j hj
        · simp only [step2, step]; rw [k2]; exact hlsC.2
      · have hcf : ctruth ρ c = false := by simpa using hct
        have pC := fC hcf
        have hGn : GSound ρ Γn := by rw [hΓn]; exact condUpd_sound ρ hρ hvs Γ hΓ c hlc false hcf
        obtain ⟨s2, h2, p2, r2, m2, k2⟩ := ih Γn (a + cs + vsz + 1) { sC with pc := sC.pc + a } hGn hlr har' hvr (by simp only []; omega)
          (by intro k hk; show sC.m k = _; rw [mC k (by omega)]; exact hm k hk) hGR (ht2 hcf)
        refine ⟨s2, hE.trans h2, by rw [p2, htot]; omega, ?_, ?_, ?_⟩
        · rw [r2]; simp [rowsSem2, hcf]
        · intro j hj; rw [m2 j hj]; exact mC j hj
        · rw [k2]; exact hlsC.2

/-- 行の本体の関数が `P` の `tgt f` 番目から置かれていれば、燃料内で止まる呼びはどれも正しく戻る(再帰・相互再帰を含む) -/
theorem hcall_fuelR
    (body : Nat → Rows) (ar tgt : Nat → Nat) (P : Array I2)
    (hb : ∀ f, rowsLits2 (body f) ∧ rowsArOk ar (body f) ∧ (body f).maxVar ≤ ar f)
    (hP : ∀ f k x, (fcodeG (ar f) (compileR2G (ar f) tgt 0 (fun _ => none) (tgt f + 1 + ar f) (body f)))[k]? = some x → P[tgt f + k]? = some x) :
    ∀ k f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) → DomRF body k f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (ΦRF body k f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro k
  induction k with
  | zero => intro f vs s _ _ _ _ _ hD; exact hD.elim
  | succ k ih =>
      intro f vs s hpc hlen hall hin hreg hD
      have hreg' : ∀ j < ar f, s.r j = encode (envOf vs j) := by
        intro j hj
        have hj' : j < vs.length := by omega
        obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
        have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
        rw [this]; exact hreg j hj'
      exact fcodeG_ok_at (ar f) _ P (tgt f) (hP f) (envOf vs) (rowsSem2 (ΦRF body k) (envOf vs) (body f))
        (fun s' hs' hm hGB => by
          obtain ⟨u, hu, pu, ru, _, ku⟩ := compileR2G_ok (ΦRF body k) (DomRF body k) (ΦRF_inR body (fun f => (hb f).1) k)
            (envOf vs) (envOf_inR_gen vs hin) (envOf_some vs) (ar f) tgt ar P ih 0 (body f) (fun _ => none) (tgt f + 1 + ar f) s' (by intro k lo hi h; cases h)
            (hb f).1 (hb f).2.1 (hb f).2.2 hs' hm hGB hD
          exact ⟨u, hu, pu, ru, ku⟩)
        s hpc hreg'

/-- 呼ぶ側の式 `e`: 関数の表が枝と再帰(相互再帰を含む)を持っていても、命令列は `sem2` の値を `x0` に残す。`e` の範囲の文脈 Γ も使ってよい -/
theorem compileS2_fuelR_ok (body : Nat → Rows) (ar tgt : Nat → Nat) (P : Array I2)
    (hb : ∀ f, rowsLits2 (body f) ∧ rowsArOk ar (body f) ∧ (body f).maxVar ≤ ar f)
    (hP : ∀ f k x, (fcodeG (ar f) (compileR2G (ar f) tgt 0 (fun _ => none) (tgt f + 1 + ar f) (body f)))[k]? = some x → P[tgt f + k]? = some x)
    (k : Nat) (ρ : Nat → Option Int) (hρ : ∀ j, InR (ρ j)) (hvs : ∀ j, ∃ z, ρ j = some z) (Γ : Ctx) (hΓ : GSound ρ Γ) (base : Nat)
    (e : SirZT.E) (he : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ base) (a d : Nat) :
    CompOk (novG Γ) (ΦRF body k) (DomRF body k) ρ base tgt P e a d :=
  compileS2_ok_at (novG Γ) _ _ (ΦRF_inR body (fun f => (hb f).1) k) ρ (novG_sound2 _ ρ Γ hΓ) hρ hvs base tgt ar P
    (hcall_fuelR body ar tgt P hb hP k) e he har hv a d

end SirZBody

#print axioms SirZBody.compileS2_fuelR_ok
