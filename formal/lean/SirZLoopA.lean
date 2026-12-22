import SirZCallW9
open SirZT SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (1): 後ろ向き分岐つきの命令列の、ラベル付き `Item` 列への写し(SirZLoopA)

`IC` は前向きの分岐しか持たない。自分への末尾呼びのループ(`I2.bk`、`sign_asm.py` の `b entry`)を扱うため、
`IC` を包む新しい型 `LC`(`ic x` と `back t`)を立て、`sim_oneGC` の 1 歩の対応を後ろ向きの場合へ広げる。既存の鎖は変えない。
-/
namespace SirZBody

theorem sim_oneGC1 (κ : Nat → FSt → SirZT.W) (hκ : ArgDep κ) (P : List Item) (x : IC) (s : St) (f : FSt)
    (hk : s.pc < (P.filter isNL).length) (hit : ItemOKC P s.pc (P.filter isNL)[s.pc]? x) (h : InvGK P s f) :
    ∃ f2, LStepsK κ P f f2 ∧ InvGK P (stepIC κ x s) f2 := by
  obtain ⟨hrx, hle, hnx, hnc⟩ := h
  have hlt : f.pc < P.length := by
    cases Nat.lt_or_ge f.pc P.length with
    | inl h => exact h
    | inr hc =>
      exfalso
      have : f.pc = P.length := by omega
      have h2 : nlcount P P.length = (P.filter isNL).length := by
        unfold nlcount; rw [List.take_length, List.countP_eq_length_filter]
      have h3 : nlcount P f.pc = (P.filter isNL).length := by rw [this]; exact h2
      omega
  obtain ⟨x0, hx0⟩ : ∃ x, P[f.pc]? = some x := ⟨P[f.pc], List.getElem?_eq_getElem hlt⟩
  have hx0nl : isNL x0 = true := by
    cases x0 with
    | lab l =>
      rw [nextNL_lab P f.pc l hx0] at hnx
      have := nextNL_ge_self P (f.pc + 1) hlt
      omega
    | _ => rfl
  have hfi := filter_index P f.pc x0 hx0 hx0nl
  rw [hnc] at hfi
  rw [hfi] at hit
  have hcnt : nlcount P (f.pc + 1) = s.pc + 1 := by rw [nlcount_succ P f.pc x0 hx0]; simp [hx0nl, hnc]
  have hle1 : f.pc + 1 ≤ P.length := hlt
  have fin : ∀ (g : FSt) (s2 : St), RelX s2 g → g.pc ≤ P.length → nlcount P g.pc = s2.pc →
      LStepsK κ P g { g with pc := nextNL P g.pc } ∧ InvGK P s2 { g with pc := nextNL P g.pc } := by
    intro g s2 hr hgl hnc2
    refine ⟨skip_labsK κ P g hgl, hr, nextNL_le_len P _, nextNL_idem P _, ?_⟩
    simp only [nlcount_nextNL]; exact hnc2
  cases x with
  | call id =>
    cases x0 with
    | ins i =>
      have hi : i = FI.call id := by simpa [ItemOKC] using hit
      subst hi
      have hf1 : lstepK κ P f = fstepK κ (FI.call id) f := by simp [lstepK, hx0]
      obtain ⟨hr2, hp2⟩ := stepIC_sim κ hκ (IC.call id) trivial s f hrx
      obtain ⟨hl, hI⟩ := fin (fstepK κ (FI.call id) f) (stepIC κ (IC.call id) s) hr2 (by simp only at hp2; rw [hp2]; exact hle1)
        (by simp only at hp2; rw [hp2, hcnt]; simp [stepIC, callV, St.flagsSub])
      exact ⟨_, (LStepsK.one hlt).trans (by rw [hf1]; exact hl), hI⟩
    | _ => simp [ItemOKC] at hit
  | base x =>
    by_cases hnb : nbI x = true
    · cases x0 with
      | ins i =>
        obtain ⟨_, hei⟩ := (by simpa [ItemOKC, hnb] using hit : nbI x = true ∧ emb x = i)
        subst hei
        have hn : ∀ id, emb x ≠ FI.call id := by intro id; cases x <;> simp [emb]
        have hf1 : lstepK κ P f = fstep (emb x) f := by simp [lstepK, hx0, fstepK_nocall κ _ hn]
        obtain ⟨hr2, hp2⟩ := nb_sim x hnb s f hrx
        have hstep : (step x s).pc = s.pc + 1 := step_pc_nb x hnb s
        obtain ⟨hl, hI⟩ := fin (fstep (emb x) f) (step x s) hr2 (by rw [hp2]; exact hle1) (by rw [hp2, hcnt, hstep])
        exact ⟨_, (LStepsK.one hlt).trans (by rw [hf1]; exact hl), hI⟩
      | _ =>
        revert hit hnb
        cases x <;> simp [ItemOKC, nbI]
    · cases x0 with
      | bcL c l =>
        cases x with
        | bc c' t =>
          obtain ⟨hc, hlbl⟩ : embC c' = c ∧ nlcount P (lidx P l) = s.pc + t := by simpa [ItemOKC] using hit
          subst hc
          have hch : (embC c').holds f = c'.holds s := by
            have := embC_holds c' s { f with pc := s.pc } (relx_rel s f hrx)
            rwa [fcond_pc] at this
          have hf1 : lstepK κ P f = (if (embC c').holds f then { f with pc := lidx P l } else { f with pc := f.pc + 1 }) := by
            simp [lstepK, lstep, hx0]
          rw [hch] at hf1
          by_cases hh : c'.holds s = true
          · rw [if_pos hh] at hf1
            obtain ⟨hl, hI⟩ := fin { f with pc := lidx P l } { s with pc := s.pc + t } hrx (lidx_le P l)
              (by simp [hlbl])
            have hs : stepIC κ (IC.base (I.bc c' t)) s = { s with pc := s.pc + t } := by simp [stepIC, step, hh]
            refine ⟨_, (LStepsK.one hlt).trans (by rw [hf1]; exact hl), ?_⟩
            rw [hs]; exact hI
          · have hh' : c'.holds s = false := by simpa using hh
            rw [if_neg (by simp [hh'])] at hf1
            obtain ⟨hl, hI⟩ := fin { f with pc := f.pc + 1 } { s with pc := s.pc + 1 } hrx hle1 (by simp [hcnt])
            have hs : stepIC κ (IC.base (I.bc c' t)) s = { s with pc := s.pc + 1 } := by simp [stepIC, step, hh']
            refine ⟨_, (LStepsK.one hlt).trans (by rw [hf1]; exact hl), ?_⟩
            rw [hs]; exact hI
        | _ => simp [ItemOKC] at hit
      | bL l =>
        cases x with
        | b t =>
          have hlbl : nlcount P (lidx P l) = s.pc + t := by simpa [ItemOKC] using hit
          have hf1 : lstepK κ P f = { f with pc := lidx P l } := by simp [lstepK, lstep, hx0]
          obtain ⟨hl, hI⟩ := fin { f with pc := lidx P l } { s with pc := s.pc + t } hrx (lidx_le P l) (by simp [hlbl])
          have hs : stepIC κ (IC.base (I.b t)) s = { s with pc := s.pc + t } := by simp [stepIC, step]
          refine ⟨_, (LStepsK.one hlt).trans (by rw [hf1]; exact hl), ?_⟩
          rw [hs]; exact hI
        | _ => simp [ItemOKC] at hit
      | ovL l =>
        cases x with
        | bvsC =>
          have hlbl : nlcount P (lidx P l) = s.pc + 2 := by simpa [ItemOKC] using hit
          have hf1 : lstepK κ P f = (if f.v then { f.ov with pc := lidx P l } else { f with pc := f.pc + 1 }) := by
            simp [lstepK, lstep, hx0]
          obtain ⟨xr, xm, xz, xn, xv, xi⟩ := hrx
          by_cases hh : s.v = true
          · rw [if_pos (xv.symm.trans hh)] at hf1
            have hs : stepIC κ (IC.base I.bvsC) s =
                { ((s.set 12 IOVF).set 13 (BitVec.ofInt 64 1)).set 0 NICHE with iovf := true, pc := s.pc + 2 } := by
              simp [stepIC, step, hh]
            have hr2 : RelX (stepIC κ (IC.base I.bvsC) s) { f.ov with pc := lidx P l } := by
              rw [hs]; refine ⟨?_, xm, xz, xn, xv, rfl⟩; simp [St.set, FSt.ov, FSt.set, xr]
            obtain ⟨hl, hI⟩ := fin { f.ov with pc := lidx P l } (stepIC κ (IC.base I.bvsC) s) hr2 (lidx_le P l)
              (by rw [hs]; simp [hlbl])
            exact ⟨_, (LStepsK.one hlt).trans (by rw [hf1]; exact hl), hI⟩
          · rw [if_neg (fun e => hh (xv.trans e))] at hf1
            obtain ⟨hl, hI⟩ := fin { f with pc := f.pc + 1 } { s with pc := s.pc + 1 } ⟨xr, xm, xz, xn, xv, xi⟩ hle1 (by simp [hcnt])
            have hs : stepIC κ (IC.base I.bvsC) s = { s with pc := s.pc + 1 } := by simp [stepIC, step, hh]
            refine ⟨_, (LStepsK.one hlt).trans (by rw [hf1]; exact hl), ?_⟩
            rw [hs]; exact hI
        | _ => simp [ItemOKC] at hit
      | ins i =>
        have : nbI x = true ∧ emb x = i := by simpa [ItemOKC] using hit
        exact absurd this.1 hnb
      | _ => simp [ItemOKC] at hit


inductive LC
  | ic (x : IC)
  | back (t : Nat)

def stepLC (κ : Nat → FSt → SirZT.W) : LC → St → St
  | .ic x, s => stepIC κ x s
  | .back t, s => { s with pc := s.pc - t }

inductive StepsLC (κ : Nat → FSt → SirZT.W) (q : Array LC) : St → St → Prop
  | refl (s) : StepsLC κ q s s
  | step (s s2) (h : s.pc < q.size) : StepsLC κ q (stepLC κ q[s.pc] s) s2 → StepsLC κ q s s2

def ItemOKL (P : List Item) (j : Nat) (it : Option Item) : LC → Prop
  | .ic x => ItemOKC P j it x
  | .back t => match it with
    | some (.bL l) => nlcount P (lidx P l) + t = j ∧ 1 ≤ t
    | _ => False

def LabOKL (P : List Item) (q : Array LC) : Prop :=
  (P.filter isNL).length = q.size ∧ ∀ j (hj : j < q.size), ItemOKL P j (P.filter isNL)[j]? q[j]

theorem sim_oneLC (κ : Nat → FSt → SirZT.W) (hκ : ArgDep κ) (P : List Item) (q : Array LC) (hP : LabOKL P q) (s : St) (f : FSt)
    (hk : s.pc < q.size) (h : InvGK P s f) :
    ∃ f2, LStepsK κ P f f2 ∧ InvGK P (stepLC κ q[s.pc] s) f2 := by
  obtain ⟨hlen, hitem⟩ := hP
  have hit := hitem s.pc hk
  generalize hx : q[s.pc] = x at hit
  cases x with
  | ic x' =>
    have := sim_oneGC1 κ hκ P x' s f (by omega) hit h
    simpa [stepLC] using this
  | back t =>
    obtain ⟨hrx, hle, hnx, hnc⟩ := h
    have hlt : f.pc < P.length := by
      cases Nat.lt_or_ge f.pc P.length with
      | inl h => exact h
      | inr hc =>
        exfalso
        have : f.pc = P.length := by omega
        have h2 : nlcount P P.length = (P.filter isNL).length := by
          unfold nlcount; rw [List.take_length, List.countP_eq_length_filter]
        have h3 : nlcount P f.pc = (P.filter isNL).length := by rw [this]; exact h2
        omega
    obtain ⟨x0, hx0⟩ : ∃ x, P[f.pc]? = some x := ⟨P[f.pc], List.getElem?_eq_getElem hlt⟩
    have hx0nl : isNL x0 = true := by
      cases x0 with
      | lab l =>
        rw [nextNL_lab P f.pc l hx0] at hnx
        have := nextNL_ge_self P (f.pc + 1) hlt
        omega
      | _ => rfl
    have hfi := filter_index P f.pc x0 hx0 hx0nl
    rw [hnc] at hfi
    rw [hfi] at hit
    cases x0 with
    | bL l =>
      obtain ⟨hlbl, ht1⟩ : nlcount P (lidx P l) + t = s.pc ∧ 1 ≤ t := by simpa [ItemOKL] using hit
      have hf1 : lstepK κ P f = { f with pc := lidx P l } := by simp [lstepK, lstep, hx0]
      have hs : stepLC κ (LC.back t) s = { s with pc := s.pc - t } := rfl
      have hr : RelX { s with pc := s.pc - t } { f with pc := lidx P l } := hrx
      refine ⟨{ f with pc := nextNL P (lidx P l) }, (LStepsK.one hlt).trans (by rw [hf1]; exact skip_labsK κ P _ (lidx_le P l)), ?_⟩
      rw [hs]
      refine ⟨hr, nextNL_le_len P _, nextNL_idem P _, ?_⟩
      simp only [nlcount_nextNL]
      show nlcount P (lidx P l) = s.pc - t
      omega
    | _ => simp [ItemOKL] at hit

theorem sim_stepsLC (κ : Nat → FSt → SirZT.W) (hκ : ArgDep κ) (P : List Item) (q : Array LC) (hP : LabOKL P q) (s s' : St)
    (hs : StepsLC κ q s s') : ∀ f, InvGK P s f → ∃ f', LStepsK κ P f f' ∧ InvGK P s' f' := by
  induction hs with
  | refl s => intro f h; exact ⟨f, LStepsK.refl _, h⟩
  | step s s3 hk _ ih =>
    intro f h
    obtain ⟨f2, hl2, hI2⟩ := sim_oneLC κ hκ P q hP s f hk h
    obtain ⟨f3, hl3, hI3⟩ := ih f2 hI2
    exact ⟨f3, hl2.trans hl3, hI3⟩

end SirZBody
