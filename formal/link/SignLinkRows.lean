/-
  枝(行)と呼び・再帰を 1 つにした橋。関数の本体は、値の行に呼びを含んでよい枝の並び `Rows`。
  1 行の本体(式)は、既定の行だけの並び `.dflt e` として含む。条件は呼びを含まない。引数は 1・2 個。
-/
import SignLinkCall
import SirZRowsG

namespace SignLink
open SignMath SignMath.Scope SirZT SirZBody

/-! ## 1. 設計者の側 -/

def trArms2 (n : Nat) : Rows → List (Expr Int n × Body Int n)
  | .row c v rest => (trC n c, .expr (trE2 n v)) :: trArms2 n rest
  | _ => []

def trDflt2 (n : Nat) : Rows → Option (Expr Int n)
  | .nil => none
  | .dflt e => some (trE2 n e)
  | .row _ _ rest => trDflt2 n rest

/-- 既定の行だけなら 1 行の本体、ほかは枝のブロック -/
def trR2 (n : Nat) : Rows → Body Int n
  | .dflt e => .expr (trE2 n e)
  | R => .cases (trArms2 n R) (trDflt2 n R)

def trPR (ar : Nat → Nat) (body : Nat → Rows) : Prog Int := fun f => ⟨ar f, bares 0 (ar f), trR2 (ar f) (body f)⟩

theorem trPR_at (ar : Nat → Nat) (body : Nat → Rows) (f m : Nat) (h : ar f = m) :
    trPR ar body f = ⟨m, bares 0 m, trR2 m (body f)⟩ := by subst h; rfl

/-- 選ばれる行の値だけに `TermH`(止まる・実引数の根に関数が残らない)を求める -/
def TermRH (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (ρ : Nat → Option Int) : Rows → Prop
  | .nil => True
  | .dflt e => TermH Φ Dom ρ e
  | .row c v rest => (ctruth ρ c = true → TermH Φ Dom ρ v) ∧ (ctruth ρ c = false → TermRH Φ Dom ρ rest)

def DomRH (body : Nat → Rows) : Nat → Nat → List (Option Int) → Prop
  | 0, _, _ => False
  | k + 1, f, vs => TermRH (ΦRF body k) (DomRH body k) (envOf vs) (body f)

theorem termRH_termR (Φ : Nat → List (Option Int) → Option Int) (D D' : Nat → List (Option Int) → Prop)
    (h : ∀ f vs, D f vs → D' f vs) (ρ : Nat → Option Int) : ∀ R, TermRH Φ D ρ R → TermR Φ D' ρ R
  | .nil, _ => trivial
  | .dflt e, t => termH_term Φ D D' h ρ e t
  | .row _ v rest, t => ⟨fun q => termH_term Φ D D' h ρ v (t.1 q), fun q => termRH_termR Φ D D' h ρ rest (t.2 q)⟩

theorem domRH_domRF (body : Nat → Rows) : ∀ k f vs, DomRH body k f vs → DomRF body k f vs
  | 0, _, _, h => h.elim
  | k + 1, _, _, h => termRH_termR _ _ _ (domRH_domRF body k) _ _ h

/-- 呼び先の本体が正しく評価できるなら(`hcall`)、呼びを含む式の答えも設計者の答えと同じ -/
theorem trE2_step (ar : Nat → Nat) (body : Nat → Rows) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hcall : ∀ f m, ar f = m → ∀ (fr : Frame Int m) vs, FrOk fr (envOf vs) → Dom f vs →
      ∃ o, EvalB (trPR ar body) fr (trR2 m (body f)) o ∧ o.join = up (Φ f vs))
    (n : Nat) (fr : Frame Int n) (ρ : Nat → Option Int) (hf : FrOk fr ρ) :
    ∀ e : E, e.lits2 → e.arOk ar → e.maxVar ≤ n → TermH Φ Dom ρ e →
      Eval (trPR ar body) fr (trE2 n e) (up (sem2 Φ ρ e)) ∧ (RootV Φ ρ e → RootOk (trPR ar body) fr (trE2 n e)) := by
  intro e
  induction e with
  | lit z =>
      intro hl _ _ _
      have h' : -M ≤ z ∧ z ≤ M := hl
      have h : sem2 Φ ρ (.lit z) = some z := by simp [sem2, clamp, h']
      rw [h]; exact ⟨Eval.lit z, fun _ => RootOk.lit z⟩
  | var j =>
      intro _ _ hv _
      have hj : j < n := hv
      obtain ⟨h1, z, hz⟩ := hf ⟨j, hj⟩
      have h : up (sem2 Φ ρ (.var j)) = some (fr.get ⟨j, hj⟩) := by
        simp only [sem2]; show up (ρ j) = _; rw [h1, hz]; rfl
      rw [h]; simp only [trE2, hj, dite_true]
      exact ⟨Eval.var _, fun _ => RootOk.var _⟩
  | op o l r il ir =>
      intro hl ha hv ht
      simp only [E.maxVar] at hv
      exact ⟨Eval.prim (il hl.1 ha.1 (by omega) ht.1).1 (ir hl.2 ha.2 (by omega) ht.2).1
        (by simp only [liftOp, low_up, sem2]), fun _ => RootOk.prim _ _ _⟩
  | neg e i =>
      intro hl ha hv ht
      exact ⟨Eval.prim (i hl ha hv ht).1 (Eval.lit 0) (by simp only [liftOp, low_up, sem2]), fun _ => RootOk.prim _ _ _⟩
  | cmp c l r il ir =>
      intro hl ha hv ht
      simp only [E.maxVar] at hv
      exact ⟨Eval.prim (il hl.1 ha.1 (by omega) ht.1).1 (ir hl.2 ha.2 (by omega) ht.2).1
        (by simp only [liftOp, low_up, sem2]), fun _ => RootOk.prim _ _ _⟩
  | call1 f a i =>
      intro hl ha hv ht
      have hF := trPR_at ar body f 1 ha.1
      obtain ⟨ea, ra⟩ := i hl ha.2 hv ht.1
      have hA : EvalArgs (trPR ar body) f fr [trE2 n a] [up (sem2 Φ ρ a)] := .cons ea (notSeq_up _) (ra ht.2.1) .nil
      have hD := ht.2.2
      constructor
      · simp only [sem2, trE2]
        cases h : sem2 Φ ρ a with
        | none => rw [h] at hA; exact short_as _ hF hA rfl
        | some z =>
            rw [h] at hA hD
            obtain ⟨o, ho, eo⟩ := hcall f 1 ha.1 ⟨[.atom z], rfl⟩ [some z] (fr1_ok z) (hD (by simp))
            have := call_as _ hF hA rfl ho
            rw [eo] at this; exact this
      · intro hr
        simp only [RootV] at hr
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hr
        rw [hz] at hA
        exact root_as _ hF hA (by simp) rfl
  | call2 f a b i j =>
      intro hl ha hv ht
      simp only [E.maxVar] at hv
      have hF := trPR_at ar body f 2 ha.1
      obtain ⟨ea, ra⟩ := i hl.1 ha.2.1 (by omega) ht.1
      obtain ⟨eb, rb⟩ := j hl.2 ha.2.2 (by omega) ht.2.1
      have hA : EvalArgs (trPR ar body) f fr [trE2 n a, trE2 n b] [up (sem2 Φ ρ a), up (sem2 Φ ρ b)] :=
        .cons ea (notSeq_up _) (ra ht.2.2.1) (.cons eb (notSeq_up _) (rb ht.2.2.2.1) .nil)
      have hD := ht.2.2.2.2
      constructor
      · simp only [sem2, trE2]
        cases h : sem2 Φ ρ a with
        | none =>
            rw [h] at hA
            cases h2 : sem2 Φ ρ b <;> (rw [h2] at hA; exact short_as _ hF hA rfl)
        | some z =>
            cases h2 : sem2 Φ ρ b with
            | none => rw [h, h2] at hA; exact short_as _ hF hA rfl
            | some y =>
              rw [h, h2] at hA hD
              obtain ⟨o, ho, eo⟩ := hcall f 2 ha.1 ⟨[.atom z, .atom y], rfl⟩ [some z, some y] (fr2_ok z y) (hD (by simp))
              have := call_as _ hF hA rfl ho
              rw [eo] at this; exact this
      · intro hr
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hr.1
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hr.2
        rw [hz, hy] at hA
        exact root_as _ hF hA (by simp) rfl
  | _ => intro hl; exact hl.elim

/-- 枝のブロックの答えの一致(値の行に呼びを含む) -/
theorem trArms2_eval (ar : Nat → Nat) (body : Nat → Rows) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hcall : ∀ f m, ar f = m → ∀ (fr : Frame Int m) vs, FrOk fr (envOf vs) → Dom f vs →
      ∃ o, EvalB (trPR ar body) fr (trR2 m (body f)) o ∧ o.join = up (Φ f vs))
    (n : Nat) (fr : Frame Int n) (ρ : Nat → Option Int) (hf : FrOk fr ρ) :
    ∀ R : Rows, rowsLits2 R → rowsArOk ar R → R.maxVar ≤ n → TermRH Φ Dom ρ R →
      ∃ o, EvalArms (trPR ar body) fr (trArms2 n R) (trDflt2 n R) o ∧ o.join = up (rowsSem2 Φ ρ R) := by
  intro R
  induction R with
  | nil => intro _ _ _ _; exact ⟨none, EvalArms.noDflt, rfl⟩
  | dflt e =>
      intro hl ha hv ht
      exact ⟨_, EvalArms.dflt (trE2_step ar body Φ Dom hcall n fr ρ hf e hl ha hv ht).1, rfl⟩
  | row c v rest ih =>
      intro hl ha hv ht
      simp only [Rows.maxVar] at hv
      obtain ⟨r, hc, tc⟩ := trC_eval (P := trPR ar body) hf c hl.1 (by omega)
      cases r with
      | none =>
          have h : ctruth ρ c = false := by rw [← tc]; rfl
          obtain ⟨o, ho, eo⟩ := ih hl.2.2 ha.2 (by omega) (ht.2 h)
          exact ⟨o, EvalArms.skip hc ho, by simp [rowsSem2, h, eo]⟩
      | some x =>
          have h : ctruth ρ c = true := by rw [← tc]; rfl
          exact ⟨_, EvalArms.pick hc (EvalB.expr (trE2_step ar body Φ Dom hcall n fr ρ hf v hl.2.1 ha.1 (by omega) (ht.1 h)).1),
            by simp [rowsSem2, h]⟩

/-- **橋 4(設計者の側)**: 燃料 `k` で止まる呼びの答えは、設計者の大きい歩みの答え(枝と再帰・相互再帰を含む) -/
theorem fnR_eval (ar : Nat → Nat) (body : Nat → Rows)
    (hb : ∀ f, rowsLits2 (body f) ∧ rowsArOk ar (body f) ∧ (body f).maxVar ≤ ar f) :
    ∀ k f m, ar f = m → ∀ (fr : Frame Int m) vs, FrOk fr (envOf vs) → DomRH body k f vs →
      ∃ o, EvalB (trPR ar body) fr (trR2 m (body f)) o ∧ o.join = up (ΦRF body k f vs) := by
  intro k
  induction k with
  | zero => intro f m _ fr vs _ hD; exact hD.elim
  | succ k ih =>
      intro f m hm fr vs hf hD
      obtain ⟨h1, h2, h3⟩ := hb f
      rw [hm] at h3
      simp only [DomRH] at hD
      simp only [ΦRF]
      cases hR : body f with
      | dflt e =>
          rw [hR] at h1 h2 h3 hD
          exact ⟨_, EvalB.expr (trE2_step ar body _ _ ih m fr (envOf vs) hf e h1 h2 h3 hD).1, rfl⟩
      | nil =>
          rw [hR] at h1 h2 h3 hD
          obtain ⟨o, ho, eo⟩ := trArms2_eval ar body _ _ ih m fr (envOf vs) hf _ h1 h2 h3 hD
          exact ⟨o, EvalB.cases ho, eo⟩
      | row c v rest =>
          rw [hR] at h1 h2 h3 hD
          obtain ⟨o, ho, eo⟩ := trArms2_eval ar body _ _ ih m fr (envOf vs) hf _ h1 h2 h3 hD
          exact ⟨o, EvalB.cases ho, eo⟩

/-! ## 2. 橋 -/

/-- **橋 4**: 枝と呼び(再帰・相互再帰を含む)のある関数の表を翻訳した命令列の答えは、設計者の大きい歩みの答え。
    翻訳 `compileR2G` は、`sign_asm.py` の出力(最適化・深さの検査なし)と乱数で照合してある(`test_sirzt_lean.py`) -/
theorem compileR2G_designer (ar tgt : Nat → Nat) (body : Nat → Rows) (P : Array I2)
    (hb : ∀ f, rowsLits2 (body f) ∧ rowsArOk ar (body f) ∧ (body f).maxVar ≤ ar f)
    (hP : ∀ f k x, (fcodeG (ar f) (compileR2G (ar f) tgt 0 (fun _ => none) (tgt f + 1 + ar f) (body f)))[k]? = some x → P[tgt f + k]? = some x)
    (k n : Nat) (fr : Frame Int n) (ρ : Nat → Option Int) (hf : FrOk fr ρ) (hρ : ∀ j, InR (ρ j)) (hvs : ∀ j, ∃ z, ρ j = some z)
    (Γ : Ctx) (hΓ : GSound ρ Γ) (e : E) (he : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ n) (ht : TermH (ΦRF body k) (DomRH body k) ρ e)
    (a d : Nat) (s : St) (hs : s.pc = a) (hm : ∀ j < n, s.m j = encode (ρ j))
    (hC : ∀ i x, (compileS2 (novG Γ) n tgt a d e)[i]? = some x → P[a + i]? = some x) :
    ∃ s' r, Steps2 P s s' ∧ s'.pc = a + (compileS2 (novG Γ) n tgt a d e).size ∧
      Eval (trPR ar body) fr (trE2 n e) r ∧ up (decode (s'.r 0)) = r := by
  have hin := ΦRF_inR body (fun f => (hb f).1) k
  obtain ⟨s', h, p, r, _, _⟩ := compileS2_fuelR_ok body ar tgt P hb hP k ρ hρ hvs Γ hΓ n e he har hv a d s hs hm hC
    (termH_term _ _ _ (domRH_domRF body k) _ _ ht)
  refine ⟨s', _, h, p, (trE2_step ar body _ _ (fnR_eval ar body hb k) n fr ρ hf e he har hv ht).1, ?_⟩
  rw [r, decode_encode _ (sem2_inR _ hin ρ hρ e he)]

/-! ## 3. 実例(前提が満たせることの確かめ) -/

/-- 関数 `f` に値 `v` を渡して呼ぶ命令列。`P0` は関数の表を置いた物、入口の列はその後ろ -/
theorem run1 (ar tgt : Nat → Nat) (body : Nat → Rows) (P0 : Array I2)
    (hb : ∀ f, rowsLits2 (body f) ∧ rowsArOk ar (body f) ∧ (body f).maxVar ≤ ar f)
    (hP0 : ∀ f k x, (fcodeG (ar f) (compileR2G (ar f) tgt 0 (fun _ => none) (tgt f + 1 + ar f) (body f)))[k]? = some x → P0[tgt f + k]? = some x)
    (k f : Nat) (v : Int) (h1 : ar f = 1) (hv : -M ≤ v ∧ v ≤ M) (hD : DomRH body k f [some v]) :
    ∃ s' r, Steps2 (P0 ++ compileS2 (novG fun _ => none) 0 tgt P0.size 0 (.call1 f (.lit v))) { st3 with pc := P0.size } s' ∧
      Eval (trPR ar body) (⟨[], rfl⟩ : Frame Int 0) (.call f [.lit v]) r ∧ up (decode (s'.r 0)) = r ∧ r = up (ΦRF body k f [some v]) := by
  have hf : FrOk (⟨[], rfl⟩ : Frame Int 0) (fun _ => some 0) := fun i => i.elim0
  have hs : ∀ Φ, sem2 Φ (fun _ => some 0) (.lit v) = some v := by intro Φ; simp [sem2, clamp, hv]
  have ht : TermH (ΦRF body k) (DomRH body k) (fun _ => some 0) (.call1 f (.lit v)) := by
    refine ⟨trivial, trivial, fun _ => ?_⟩; rw [hs]; exact hD
  have hl : (SirZT.E.call1 f (.lit v)).lits2 := hv
  have ha : (SirZT.E.call1 f (.lit v)).arOk ar := ⟨h1, trivial⟩
  obtain ⟨s', r, h, _, he, hr⟩ := compileR2G_designer ar tgt body (P0 ++ compileS2 (novG fun _ => none) 0 tgt P0.size 0 (.call1 f (.lit v))) hb
    (by intro g i x hx
        have hx' := hP0 g i x hx
        have hi : tgt g + i < P0.size := by
          rcases Nat.lt_or_ge (tgt g + i) P0.size with h | h
          · exact h
          · rw [Array.getElem?_eq_none h] at hx'; cases hx'
        rw [Array.getElem?_append_left hi]; exact hx')
    k 0 ⟨[], rfl⟩ (fun _ => some 0) hf (by intro j z h; cases h; unfold M; omega) (fun _ => ⟨0, rfl⟩)
    (fun _ => none) (Γ0_ok _) (.call1 f (.lit v)) hl ha (by simp [E.maxVar]) ht P0.size 0 { st3 with pc := P0.size } rfl (by intro j hj; omega)
    (by intro i x hx; rw [Array.getElem?_append_right (by omega)]; simpa using hx)
  have e2 := (trE2_step ar body _ _ (fnR_eval ar body hb k) 0 ⟨[], rfl⟩ (fun _ => some 0) hf _ hl ha (by simp [E.maxVar]) ht).1
  refine ⟨s', r, h, he, hr, ?_⟩
  rw [eval_det he _ e2]; simp only [sem2, clamp, hv, and_self, ite_true]; simp [callSem]

/-- 階乗: `fact : n ?` ⏎ `n > 0 : n * (fact (n - 1))` ⏎ `1` -/
def factB : Nat → Rows := fun _ => .row (.val (.cmp .gt (.var 0) (.lit 0)))
  (.op .mul (.var 0) (.call1 0 (.op .sub (.var 0) (.lit 1)))) (.dflt (.lit 1))
def factP : Array I2 := fcodeG 1 (compileR2G 1 (fun _ => 0) 0 (fun _ => none) 2 (factB 0))

/-- `fact 5` は、命令列でも設計者の意味でも 120 -/
theorem fact5 : ∃ s' r, Steps2 (factP ++ compileS2 (novG fun _ => none) 0 (fun _ => 0) factP.size 0 (.call1 0 (.lit 5))) { st3 with pc := factP.size } s' ∧
    Eval (trPR (fun _ => 1) factB) (⟨[], rfl⟩ : Frame Int 0) (.call 0 [.lit 5]) r ∧ up (decode (s'.r 0)) = r ∧ r = some (.atom 120) := by
  obtain ⟨s', r, h, he, hr, h2⟩ := run1 (fun _ => 1) (fun _ => 0) factB factP
    (by intro f; simp [factB, rowsLits2, rowsArOk, Rows.maxVar, Cn.maxVar, E.maxVar, E.lits2, E.arOk, Cn.lits, E.lits, M])
    (by intro f k x hx; rw [Nat.zero_add]; exact hx) 7 0 5 rfl (by unfold M; omega)
    (by simp [DomRH, TermRH, TermH, RootV, factB, ΦRF, rowsSem2, ctruth, sem, sem2, envOf, arith, arithInt, cmpSem, CmpOp.holds, clamp, M])
  have e : ΦRF factB 7 0 [some 5] = some 120 := by decide +kernel
  rw [e] at h2; exact ⟨s', r, h, he, hr, h2⟩

/-- 互いに呼び合う 2 つ: `even : n ?` ⏎ `n > 0 : odd (n - 1)` ⏎ `1` と `odd : n ?` ⏎ `n > 0 : even (n - 1)` ⏎ `0`(番号 0 と 1) -/
def eoB : Nat → Rows
  | 0 => .row (.val (.cmp .gt (.var 0) (.lit 0))) (.call1 1 (.op .sub (.var 0) (.lit 1))) (.dflt (.lit 1))
  | _ => .row (.val (.cmp .gt (.var 0) (.lit 0))) (.call1 0 (.op .sub (.var 0) (.lit 1))) (.dflt (.lit 0))

theorem eo_dom : DomRH eoB 6 0 [some 4] := by
  simp [DomRH, TermRH, TermH, RootV, eoB, ΦRF, rowsSem2, ctruth, sem, sem2, envOf, arith, arithInt, cmpSem, CmpOp.holds, clamp, M]
/-- 設計者の意味で `even 4` の本体の答えは 1 -/
theorem eo4 : ∃ o, EvalB (trPR (fun _ => 1) eoB) (⟨[.atom 4], rfl⟩ : Frame Int 1) (trR2 1 (eoB 0)) o ∧ o.join = some (.atom 1) := by
  obtain ⟨o, h, e⟩ := fnR_eval (fun _ => 1) eoB
    (by intro f; rcases f with _ | f <;> simp [eoB, rowsLits2, rowsArOk, Rows.maxVar, Cn.maxVar, E.maxVar, E.lits2, E.arOk, Cn.lits, E.lits, M])
    6 0 1 rfl ⟨[.atom 4], rfl⟩ [some 4] (fr1_ok 4) eo_dom
  exact ⟨o, h, by rw [e]; have : ΦRF eoB 6 0 [some 4] = some 1 := by decide +kernel
                  rw [this]; rfl⟩

/-- 選んだ枝の値が、再帰の答えの `!_` になる: `g : n ?` ⏎ `n > 0 : g (n - 1)` ⏎ `n = 0 : 1 / 0` ⏎ `9`。`g 2` は `!_`(9 へは進まない) -/
def gB : Nat → Rows := fun _ => .row (.val (.cmp .gt (.var 0) (.lit 0))) (.call1 0 (.op .sub (.var 0) (.lit 1)))
  (.row (.val (.cmp .eq (.var 0) (.lit 0))) (.op .div (.lit 1) (.lit 0)) (.dflt (.lit 9)))
def gP : Array I2 := fcodeG 1 (compileR2G 1 (fun _ => 0) 0 (fun _ => none) 2 (gB 0))
theorem g2 : ∃ s' r, Steps2 (gP ++ compileS2 (novG fun _ => none) 0 (fun _ => 0) gP.size 0 (.call1 0 (.lit 2))) { st3 with pc := gP.size } s' ∧
    Eval (trPR (fun _ => 1) gB) (⟨[], rfl⟩ : Frame Int 0) (.call 0 [.lit 2]) r ∧ up (decode (s'.r 0)) = r ∧ r = none := by
  obtain ⟨s', r, h, he, hr, h2⟩ := run1 (fun _ => 1) (fun _ => 0) gB gP
    (by intro f; simp [gB, rowsLits2, rowsArOk, Rows.maxVar, Cn.maxVar, E.maxVar, E.lits2, E.arOk, Cn.lits, E.lits, M])
    (by intro f k x hx; rw [Nat.zero_add]; exact hx) 4 0 2 rfl (by unfold M; omega)
    (by simp [DomRH, TermRH, TermH, RootV, gB, ΦRF, rowsSem2, ctruth, sem, sem2, envOf, arith, arithInt, cmpSem, CmpOp.holds, clamp, M])
  have e : ΦRF gB 4 0 [some 2] = none := by decide +kernel
  rw [e] at h2; exact ⟨s', r, h, he, hr, h2⟩

end SignLink

#print axioms SignLink.compileR2G_designer
#print axioms SignLink.fnR_eval
#print axioms SignLink.fact5
#print axioms SignLink.eo4
#print axioms SignLink.g2
