import SirZLoopA
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (2): 呼びのごみに依らないこと(SirZLoopB)

`SirZCallD` の生存解析 `DAC`・`AgreeD`・ごみを選べる実行 `StepsN` を、後ろ向き分岐 `back` つきの命令列 `LC` へ広げる。
-/
namespace SirZBody

def rdLC (ar : Nat → Nat) : LC → List RL
  | .ic x => rdIC ar x
  | .back _ => []

def wrLC : LC → List RL
  | .ic x => wrIC x
  | .back _ => []

def srcLC : LC → List RL → List RL
  | .ic x, D => srcIC x D
  | .back _, D => D

def succsLC : LC → Nat → List Nat
  | .ic x, j => succsIC x j
  | .back t, j => [j - t]

def slotOKLC : LC → Prop
  | .ic x => slotOKIC x
  | .back _ => True

def DACL (ar : Nat → Nat) (q : Array LC) (D : List (List RL)) : Prop :=
  D.length = q.size + 1 ∧ ∀ j (h : j < q.size),
    (∀ k ∈ rdLC ar q[j], k ∈ D.getD j []) ∧
    (∀ t ∈ succsLC q[j] j, ∀ k ∈ D.getD (min t q.size) [], k ∈ srcLC q[j] (D.getD j []) ∨ k ∈ wrLC q[j]) ∧ slotOKLC q[j]

def AgreeDL (q : Array LC) (D : List (List RL)) (s t : St) : Prop :=
  s.pc = t.pc ∧ (∀ k ∈ D.getD (min s.pc q.size) [], RegAt s t k) ∧ (∀ k, k ≠ WORLD → s.m k = t.m k)

/-- 1 歩(ごみを選べる): 普通の命令は `step`、呼びは `x0 = κ`・枠不変・`pc + 1` だけ、`back` は `pc` を戻すだけ -/
def StepLN (κ : Nat → FSt → SirZAsm.W) (q : Array LC) (s s2 : St) : Prop :=
  s.pc < q.size ∧ match q[s.pc]? with
    | some (.ic (.base x)) => s2 = step x s
    | some (.ic (.call id)) => s2.pc = s.pc + 1 ∧ s2.r 0 = κ id (liftF s) ∧ (∀ k, k ≠ WORLD → s2.m k = s.m k)
    | some (.back t) => s2 = { s with pc := s.pc - t }
    | none => False

inductive StepsLN (κ : Nat → FSt → SirZAsm.W) (q : Array LC) : St → St → Prop
  | stop (s) (h : q.size ≤ s.pc) : StepsLN κ q s s
  | step (s s2 s3) (h : StepLN κ q s s2) : StepsLN κ q s2 s3 → StepsLN κ q s s3

theorem stepLN_agree (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (hκ : ArgDepA ar κ) (q : Array LC) (D : List (List RL))
    (hD : DACL ar q D) (s t s2 t2 : St) (h : AgreeDL q D s t) (h1 : StepLN κ q s s2) (h2 : StepLN κ q t t2) :
    AgreeDL q D s2 t2 := by
  obtain ⟨hs, hx1⟩ := h1
  obtain ⟨ht, hx2⟩ := h2
  have hpc := h.1
  have hq : q[s.pc]? = some q[s.pc] := by simp [hs]
  have hq' : q[t.pc]? = some q[s.pc] := by rw [← hpc]; exact hq
  rw [hq] at hx1
  rw [hq'] at hx2
  obtain ⟨hpc', hr, hm⟩ := h
  obtain ⟨hlen, hall⟩ := hD
  obtain ⟨hrd, hsucc, hsl⟩ := hall s.pc hs
  have hmin : min s.pc q.size = s.pc := Nat.min_eq_left (Nat.le_of_lt hs)
  rw [hmin] at hr
  generalize hx : q[s.pc] = x at hx1 hx2 hrd hsucc hsl
  cases x with
  | back t0 =>
    simp only at hx1 hx2
    subst hx1; subst hx2
    refine ⟨by simp [hpc'], ?_, hm⟩
    intro k hk
    apply hr
    have := hsucc (s.pc - t0) (by simp [succsLC]) k hk
    simpa [srcLC, wrLC] using this
  | ic x =>
    cases x with
    | base x =>
      simp only at hx1 hx2
      have hk0 : ArgDepA ar (fun _ _ => (0 : SirZAsm.W)) := fun _ _ _ _ => rfl
      have := stepIC_agree1 (fun _ _ => (0 : SirZAsm.W)) ar hk0 (IC.base x) (D.getD s.pc []) (fun q' => D.getD (min q' q.size) [])
        s t hrd hsucc hsl hpc' hr hm
      simp only [stepIC] at this
      rw [hx1, hx2]; exact this
    | call id =>
      simp only at hx1 hx2
      obtain ⟨hp1, hr1, hm1⟩ := hx1
      obtain ⟨hp2, hr2, hm2⟩ := hx2
      have hv : κ id (liftF s) = κ id (liftF t) := hκ id _ _ (fun i hi => by
        have := hr (.r i) (hrd (.r i) (by simp [rdLC, rdIC, hi])); simpa [liftF, RegAt] using this)
      refine ⟨by rw [hp1, hp2, hpc'], ?_, fun k hk => by rw [hm1 k hk, hm2 k hk, hm k hk]⟩
      rw [hp1]
      intro k hk
      have hk2 := hsucc (s.pc + 1) (by simp [succsLC, succsIC]) k hk
      rcases hk2 with h1 | h1
      · simp [srcLC, srcIC] at h1
      · have hk0 : k = .r 0 := by simpa [wrLC, wrIC] using h1
        subst hk0
        simp [RegAt, hr1, hr2, hv]

theorem stepLC_isLN (κ : Nat → FSt → SirZAsm.W) (q : Array LC) (s : St) (hs : s.pc < q.size) :
    StepLN κ q s (stepLC κ q[s.pc] s) := by
  refine ⟨hs, ?_⟩
  have hq : q[s.pc]? = some q[s.pc] := by simp [hs]
  rw [hq]
  generalize q[s.pc] = x
  cases x with
  | back t => rfl
  | ic x =>
    cases x with
    | base x => rfl
    | call id =>
      refine ⟨by simp [stepLC, stepIC, callV, St.flagsSub], by simp [stepLC, stepIC, callV, St.flagsSub], ?_⟩
      intro k hk; simp [stepLC, stepIC, callV, St.flagsSub, hk]

theorem stepsLN_to_LC (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (hκ : ArgDepA ar κ) (q : Array LC) (D : List (List RL))
    (hD : DACL ar q D) (s s2 : St) (hs : StepsLN κ q s s2) :
    ∀ t, AgreeDL q D s t → ∃ t2, StepsLC κ q t t2 ∧ AgreeDL q D s2 t2 := by
  induction hs with
  | stop s h =>
    intro t hA
    exact ⟨t, StepsLC.refl t, hA⟩
  | step s s2 s3 hst _ ih =>
    intro t hA
    have ht : t.pc < q.size := by have := hA.1; have := hst.1; omega
    obtain ⟨t3, h3, hA3⟩ := ih (stepLC κ q[t.pc] t)
      (stepLN_agree κ ar hκ q D hD s t s2 _ hA hst (stepLC_isLN κ q t ht))
    exact ⟨t3, StepsLC.step t t3 ht h3, hA3⟩

theorem endLC (P : List Item) (q : Array LC) (hP : LabOKL P q) (s : St) (f : FSt) (h : InvGK P s f) (hend : q.size ≤ s.pc) :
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

/-- **ループ形の橋 (本体の写し)**: 呼びのごみを選べる実行 `StepsLN κ q s s2` が `x0 = v` で止まり(`DACL` の最後に `x0`)、`P` が `q` の
ラベル付け(`LabOKL`)なら、`P` の神託つきの忠実な実行が止まって `x0 = v` -/
theorem loop_body_returns (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (q : Array LC) (P : List Item) (hlab : LabOKL P q) (D : List (List RL)) (hD : DACL ar q D) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (s s2 : St) (v : SirZAsm.W) (hs : StepsLN κ q s s2) (hend : q.size ≤ s2.pc) (hv : s2.r 0 = v)
    (hs0 : s.pc = 0) (f : FSt) (hrel : RelX s f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v := by
  obtain ⟨t2, ht, hA⟩ := stepsLN_to_LC κ ar hκ q D hD s s2 hs s ⟨rfl, fun k _ => by cases k <;> rfl, fun _ _ => rfl⟩
  have hpc : q.size ≤ t2.pc := by have := hA.1; omega
  have hr0 : s2.r 0 = t2.r 0 := by
    obtain ⟨hp, hr, _⟩ := hA
    have hmin : min s2.pc q.size = q.size := Nat.min_eq_right hend
    rw [hmin] at hr
    exact hr _ hD0
  have hsk := skip_labsK κ P f (by omega)
  have hI : InvGK P s { f with pc := nextNL P f.pc } := by
    refine ⟨hrel, nextNL_le_len P _, ?_, ?_⟩
    · simp only; exact nextNL_idem P _
    · simp only; rw [nlcount_nextNL, hf0, hs0]; simp [nlcount]
  obtain ⟨f', hl, hI'⟩ := sim_stepsLC κ (argDep_of_A ar κ h8 hκ) P q hlab s t2 ht _ hI
  have hfe := endLC P q hlab t2 f' hI' hpc
  have hh : HaltsK κ P f f' := lstepsK_haltsK κ P f f' (hsk.trans hl) (by omega)
  refine ⟨f', hh, ?_⟩
  rw [← hv, hr0]; exact (congrFun hI'.1.1 0).symm

end SirZBody
