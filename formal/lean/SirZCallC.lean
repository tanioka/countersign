import SirZCallB
open SirZT SirZF SirZStkArg SirZBody

/-!
# B2 (1): 呼びを含む本体(`IC` の列)の、ラベル付き `Item` 列への写し

`body_haltsG` の `IC` 版。`IC.call id` は `Item.ins (FI.call id)` に対応し、実機側は神託 `κ` つきの `lstepK`/`HaltsK` で走る。
呼びのまとめた 1 歩 `callV` が `bl`〜`ret` の抽象になっていること(呼び先の契約)は、ここでは仮定のまま(B2b)。
-/
namespace SirZBody

inductive StepsIC (κ : Nat → FSt → SirZT.W) (p : Array IC) : St → St → Prop
  | refl (s) : StepsIC κ p s s
  | step (s s2) (h : s.pc < p.size) : StepsIC κ p (stepIC κ p[s.pc] s) s2 → StepsIC κ p s s2

inductive LStepsK (κ : Nat → FSt → SirZT.W) (P : List Item) : FSt → FSt → Prop
  | refl (f) : LStepsK κ P f f
  | step (f g) (h : f.pc < P.length) : LStepsK κ P (lstepK κ P f) g → LStepsK κ P f g

theorem LStepsK.trans {κ : Nat → FSt → SirZT.W} {P : List Item} {a b c : FSt} (h1 : LStepsK κ P a b) (h2 : LStepsK κ P b c) :
    LStepsK κ P a c := by
  induction h1 with
  | refl _ => exact h2
  | step f g h _ ih => exact LStepsK.step f c h (ih h2)

theorem LStepsK.one {κ : Nat → FSt → SirZT.W} {P : List Item} {f : FSt} (h : f.pc < P.length) : LStepsK κ P f (lstepK κ P f) :=
  LStepsK.step f _ h (LStepsK.refl _)

theorem lstepsK_haltsK (κ : Nat → FSt → SirZT.W) (P : List Item) (f g : FSt) (h : LStepsK κ P f g) (hg : P.length ≤ g.pc) :
    HaltsK κ P f g := by
  induction h with
  | refl f => exact HaltsK.stop f hg
  | step f g hlt _ ih => exact HaltsK.step f g hlt (ih hg)

theorem lstepK_lab (κ : Nat → FSt → SirZT.W) (P : List Item) (f : FSt) (l : Nat) (h : P[f.pc]? = some (.lab l)) :
    lstepK κ P f = lstep P f := by simp [lstepK, h]

theorem skip_labsK (κ : Nat → FSt → SirZT.W) (P : List Item) (f : FSt) (hq : f.pc ≤ P.length) :
    LStepsK κ P f { f with pc := nextNL P f.pc } := by
  have key : ∀ m : Nat, ∀ f : FSt, P.length - f.pc ≤ m → f.pc ≤ P.length → LStepsK κ P f { f with pc := nextNL P f.pc } := by
    intro m
    induction m with
    | zero =>
      intro f hm hq
      have e : nextNL P f.pc = f.pc := by
        rw [nextNL_ge P f.pc (by omega)]; omega
      rw [e]
      exact LStepsK.refl _
    | succ m ih =>
      intro f hm hq
      by_cases hlt : f.pc < P.length
      · obtain ⟨x, hx⟩ : ∃ x, P[f.pc]? = some x := ⟨P[f.pc], List.getElem?_eq_getElem hlt⟩
        cases x with
        | lab l =>
          have h1 : lstepK κ P f = { f with pc := f.pc + 1 } := by rw [lstepK_lab κ P f l hx]; simp [lstep, hx]
          have h2 := ih { f with pc := f.pc + 1 } (by simp; omega) (by simp; omega)
          rw [nextNL_lab P f.pc l hx]
          exact LStepsK.step f _ hlt (by rw [h1]; simpa using h2)
        | _ =>
          rw [nextNL_nl P f.pc _ hx (by simp [isNL])]
          exact LStepsK.refl _
      · have e : nextNL P f.pc = f.pc := by
          rw [nextNL_ge P f.pc (by omega)]; omega
        rw [e]
        exact LStepsK.refl _
  exact key _ f (Nat.le_refl _) hq

def ItemOKC (P : List Item) (j : Nat) : Option Item → IC → Prop
  | some (.ins i), .base x => nbI x = true ∧ emb x = i
  | some (.ins i), .call id => i = FI.call id
  | some (.bcL c l), .base (.bc c' t) => embC c' = c ∧ nlcount P (lidx P l) = j + t
  | some (.bL l), .base (.b t) => nlcount P (lidx P l) = j + t
  | some (.ovL l), .base .bvsC => nlcount P (lidx P l) = j + 2
  | _, _ => False

def LabOKC (P : List Item) (p : Array IC) : Prop :=
  (P.filter isNL).length = p.size ∧ ∀ j (hj : j < p.size), ItemOKC P j (P.filter isNL)[j]? p[j]

def InvGK (P : List Item) (s : St) (f : FSt) : Prop :=
  RelX s f ∧ f.pc ≤ P.length ∧ nextNL P f.pc = f.pc ∧ nlcount P f.pc = s.pc

theorem sim_oneGC (κ : Nat → FSt → SirZT.W) (hκ : ArgDep κ) (P : List Item) (p : Array IC) (hP : LabOKC P p) (s : St) (f : FSt)
    (hk : s.pc < p.size) (h : InvGK P s f) :
    ∃ f2, LStepsK κ P f f2 ∧ InvGK P (stepIC κ p[s.pc] s) f2 := by
  obtain ⟨hrx, hle, hnx, hnc⟩ := h
  obtain ⟨hlen, hitem⟩ := hP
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
  have hit := hitem s.pc hk
  rw [hfi] at hit
  have hcnt : nlcount P (f.pc + 1) = s.pc + 1 := by rw [nlcount_succ P f.pc x0 hx0]; simp [hx0nl, hnc]
  have hle1 : f.pc + 1 ≤ P.length := hlt
  generalize hx : p[s.pc] = x at hit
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
      try rw [hx]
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
        try rw [hx]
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
            try rw [hx]
            refine ⟨_, (LStepsK.one hlt).trans (by rw [hf1]; exact hl), ?_⟩
            rw [hs]; exact hI
          · have hh' : c'.holds s = false := by simpa using hh
            rw [if_neg (by simp [hh'])] at hf1
            obtain ⟨hl, hI⟩ := fin { f with pc := f.pc + 1 } { s with pc := s.pc + 1 } hrx hle1 (by simp [hcnt])
            have hs : stepIC κ (IC.base (I.bc c' t)) s = { s with pc := s.pc + 1 } := by simp [stepIC, step, hh']
            try rw [hx]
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
          try rw [hx]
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
            try rw [hx]
            exact ⟨_, (LStepsK.one hlt).trans (by rw [hf1]; exact hl), hI⟩
          · rw [if_neg (fun e => hh (xv.trans e))] at hf1
            obtain ⟨hl, hI⟩ := fin { f with pc := f.pc + 1 } { s with pc := s.pc + 1 } ⟨xr, xm, xz, xn, xv, xi⟩ hle1 (by simp [hcnt])
            have hs : stepIC κ (IC.base I.bvsC) s = { s with pc := s.pc + 1 } := by simp [stepIC, step, hh]
            try rw [hx]
            refine ⟨_, (LStepsK.one hlt).trans (by rw [hf1]; exact hl), ?_⟩
            rw [hs]; exact hI
        | _ => simp [ItemOKC] at hit
      | ins i =>
        have : nbI x = true ∧ emb x = i := by simpa [ItemOKC] using hit
        exact absurd this.1 hnb
      | _ => simp [ItemOKC] at hit

theorem sim_stepsGC (κ : Nat → FSt → SirZT.W) (hκ : ArgDep κ) (P : List Item) (p : Array IC) (hP : LabOKC P p) (s s' : St)
    (hs : StepsIC κ p s s') : ∀ f, InvGK P s f → ∃ f', LStepsK κ P f f' ∧ InvGK P s' f' := by
  induction hs with
  | refl s => intro f h; exact ⟨f, LStepsK.refl _, h⟩
  | step s s3 hk _ ih =>
    intro f h
    obtain ⟨f2, hl2, hI2⟩ := sim_oneGC κ hκ P p hP s f hk h
    obtain ⟨f3, hl3, hI3⟩ := ih f2 hI2
    exact ⟨f3, hl2.trans hl3, hI3⟩

theorem endGC (P : List Item) (p : Array IC) (hP : LabOKC P p) (s : St) (f : FSt) (h : InvGK P s f) (hend : p.size ≤ s.pc) :
    f.pc = P.length := by
  obtain ⟨_, hle, hnx, hnc⟩ := h
  have hlen := hP.1
  cases Nat.lt_or_ge f.pc P.length with
  | inr hc => omega
  | inl hlt =>
    exfalso
    obtain ⟨x, hx⟩ : ∃ x, P[f.pc]? = some x := ⟨P[f.pc], List.getElem?_eq_getElem hlt⟩
    have hnl : isNL x = true := by
      cases x with
      | lab l =>
        rw [nextNL_lab P f.pc l hx] at hnx
        have := nextNL_ge_self P (f.pc + 1) hlt
        omega
      | _ => rfl
    have h1 := nlcount_succ P f.pc x hx
    have h2 := nlcount_le P (f.pc + 1)
    simp [hnl] at h1
    omega

/-- **呼びを含む本体の橋**: `P` が `p`(`IC` の列)のラベル付け(`LabOKC`)なら、`St` 側の止まる実行(呼びは `callV` の 1 歩)は、
神託 `κ` つきの `P` の `HaltsK` に写り、レジスタ・枠・旗が合う -/
theorem body_haltsGC (κ : Nat → FSt → SirZT.W) (hκ : ArgDep κ) (P : List Item) (p : Array IC) (hP : LabOKC P p) (s s' : St)
    (hs : StepsIC κ p s s') (hs0 : s.pc = 0) (hend : p.size ≤ s'.pc) (f : FSt) (h : RelX s f) (hp : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ RelX s' g := by
  have hsk := skip_labsK κ P f (by omega)
  have hI : InvGK P s { f with pc := nextNL P f.pc } := by
    refine ⟨h, nextNL_le_len P _, ?_, ?_⟩
    · simp only; exact nextNL_idem P _
    · simp only; rw [nlcount_nextNL, hp, hs0]; simp [nlcount]
  obtain ⟨f', hl, hI'⟩ := sim_stepsGC κ hκ P p hP s s' hs _ hI
  refine ⟨f', lstepsK_haltsK κ P f f' (hsk.trans hl) ?_, hI'.1⟩
  rw [endGC P p hP s' f' hI' hend]; exact Nat.le_refl _

/-! ### B2 の 2: 呼び先の契約 -/

/-- 呼び先の契約(`call1_ok` の `hcall` が与える形): `bl` から `ret` まで走って、戻り先(`s.lr`)で、`x0 = v`・枠・`lr`・積んだフレームがそのまま -/
def CalleeRun (P : Array I2) (s s' : St) (v : SirZT.W) : Prop :=
  Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = v ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk

/-- 契約の下の本物の戻り状態 `s'` と、まとめた 1 歩 `callV v s` が合う所: `x0`、枠(世界の枠 `WORLD` 以外)、`lr`、`stk`。
(`x1〜x18`・旗・世界の枠は、本物の呼び先では不定 = 契約が言わない。それらを後のコードが読まないことは別に示す: B3 の生存解析) -/
def AgreeCall (s' t : St) : Prop :=
  s'.r 0 = t.r 0 ∧ (∀ k, k ≠ WORLD → s'.m k = t.m k) ∧ s'.lr = t.lr ∧ s'.stk = t.stk

theorem callV_contract (P : Array I2) (s s' : St) (v : SirZT.W) (h : CalleeRun P s s' v) :
    AgreeCall s' { callV v s with pc := s.lr, lr := s.lr } := by
  obtain ⟨_, _, hr0, hm, hlr, hstk⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [callV, St.flagsSub, hr0]
  · intro k hk; simp [callV, St.flagsSub, hm, hk]
  · simp [hlr]
  · simp [callV, St.flagsSub, hstk]

end SirZBody
#print axioms SirZBody.body_haltsGC
#print axioms SirZBody.callV_contract
