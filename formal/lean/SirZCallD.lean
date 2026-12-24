import SirZCallC
open SirZT SirZF SirZStkArg SirZBody

/-!
# B2 (2) の続き: 呼びの後の「ごみ」を後のコードが読まないことの検査(生存解析)

本物の呼び先は x1〜x18・旗を不定にする。`St` の 2 つの状態が「証明書 `D`(各位置で書き済みのレジスタ・旗の集合)の上で合う」とき、
1 歩進めても合うことを示す。旗は番号 1000(N)・1001(Z)・1002(V)として同じ集合に入れる。
-/
namespace SirZBody

/-- 場所: レジスタ、または旗 -/
inductive RL | r (k : Nat) | fn | fz | fv | fi deriving DecidableEq

def RegAt (s t : St) : RL → Prop
  | .r k => s.r k = t.r k
  | .fn => s.n = t.n
  | .fz => s.z = t.z
  | .fv => s.v = t.v
  | .fi => s.iovf = t.iovf

def FLAGS : List RL := [.fn, .fz, .fv]

/-- 命令が読むレジスタ・旗 -/
def rdI : I → List RL
  | .movz _ => [] | .mov _ a => [.r a] | .cmpR a b => [.r a, .r b] | .cmpI a _ => [.r a] | .cmpAsr a b _ => [.r a, .r b]
  | .adds _ a b => [.r a, .r b] | .subs _ a b => [.r a, .r b] | .mul _ a b => [.r a, .r b] | .smulh _ a b => [.r a, .r b]
  | .sdiv _ a b => [.r a, .r b] | .msub _ a b c => [.r a, .r b, .r c] | .csel _ a b _ => .r a :: .r b :: FLAGS
  | .bc _ _ => FLAGS | .b _ => [] | .movi _ _ => [] | .str a _ => [.r a] | .ldr _ _ => [] | .neg _ a => [.r a]
  | .ccmpVc a => .r a :: FLAGS | .ccmpEq a => .r a :: FLAGS | .bvsC => FLAGS | .adrpI => [] | .strF => [.r 13] | .minG => []

/-- 命令が書くレジスタ・旗 -/
def wrI : I → List RL
  | .movz d => [.r d] | .mov d _ => [.r d] | .cmpR _ _ => FLAGS | .cmpI _ _ => FLAGS | .cmpAsr _ _ _ => FLAGS
  | .adds d _ _ => .r d :: FLAGS | .subs d _ _ => .r d :: FLAGS | .mul d _ _ => [.r d] | .smulh d _ _ => [.r d]
  | .sdiv d _ _ => [.r d] | .msub d _ _ _ => [.r d] | .csel d _ _ _ => [.r d] | .bc _ _ => [] | .b _ => []
  | .movi d _ => [.r d] | .str _ _ => [] | .ldr d _ => [.r d] | .neg d _ => [.r d]
  -- `bvsC` は取られたときだけ書くので、必ず書く場所には入れない
  | .ccmpVc _ => FLAGS | .ccmpEq _ => FLAGS | .bvsC => [] | .adrpI => [.r 12] | .strF => [.fi] | .minG => [.r 12, .r 13]

/-- 枠を読み書きする番号は、世界の枠でない -/
def slotOKI : I → Prop
  | .str _ k => k ≠ WORLD | .ldr _ k => k ≠ WORLD | _ => True

theorem holds_agree (c : Cond) (s t : St) (hn : s.n = t.n) (hz : s.z = t.z) (hv : s.v = t.v) : c.holds s = c.holds t := by
  cases c <;> simp [Cond.holds, hn, hz, hv]

set_option maxHeartbeats 1600000 in
theorem step_agree (x : I) (hnb : nbI x = true) (Dp Dq : List RL) (hrd : ∀ k ∈ rdI x, k ∈ Dp)
    (hwr : ∀ k ∈ Dq, k ∈ Dp ∨ k ∈ wrI x) (hsl : slotOKI x) (s t : St) (hr : ∀ k ∈ Dp, RegAt s t k)
    (hm : ∀ k, k ≠ WORLD → s.m k = t.m k) (hpc : s.pc = t.pc) :
    (∀ k ∈ Dq, RegAt (step x s) (step x t) k) ∧ (∀ k, k ≠ WORLD → (step x s).m k = (step x t).m k) ∧
      (step x s).pc = (step x t).pc := by
  have R : ∀ k ∈ rdI x, RegAt s t k := fun k hk => hr k (hrd k hk)
  have key : ∀ k ∈ Dq, RegAt s t k ∨ k ∈ wrI x := fun k hk => (hwr k hk).imp (hr k) id
  simp only [RegAt] at R key
  cases x <;> simp [nbI, rdI, wrI, slotOKI, FLAGS] at hnb R key hsl <;>
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_⟩
  all_goals first
    | (have hk' := key k hk; (try (have hh := holds_agree ‹Cond› s t (by simp_all) (by simp_all) (by simp_all))); cases k <;> simp_all [RegAt, step, St.set, wrI, rdI, FLAGS, St.flagsSub] <;> (try split) <;> simp_all <;> (try (split <;> simp_all)))
    | (simp_all [step, hm k hk, hm]; done)
    | (simp [step, hpc]; done)
    | (simp only [step]; split <;> split <;> simp_all [St.flagsSub]; done)
    | (simp only [step]; split <;> simp_all [St.flagsSub])

/-! ### 呼びを含む本体 `IC` の列の上で -/

def rdIC (ar : Nat → Nat) : IC → List RL
  | .base i => rdI i
  | .call id => (List.range (ar id)).map RL.r

def wrIC : IC → List RL
  | .base i => wrI i
  | .call _ => [.r 0]

def slotOKIC : IC → Prop
  | .base i => slotOKI i
  | .call _ => True

/-- 命令を越えて残る書き済みの場所(呼びは `x0` 以外を不定にする: 契約は他を言わない) -/
def srcIC : IC → List RL → List RL
  | .base _, D => D
  | .call _, _ => []

def succsIC : IC → Nat → List Nat
  | .base (.bc _ t), j => [j + 1, j + t]
  | .base (.b t), j => [j + t]
  | .base .bvsC, j => [j + 1, j + 2]
  | _, j => [j + 1]

/-- 証明書 `D`(位置 `j` で書き済みの場所): 読む場所は書き済み、後続の書き済みは `D j` と書く場所に含まれる -/
def DAC (ar : Nat → Nat) (p : Array IC) (D : List (List RL)) : Prop :=
  D.length = p.size + 1 ∧ ∀ j (h : j < p.size),
    (∀ k ∈ rdIC ar p[j], k ∈ D.getD j []) ∧
    (∀ t ∈ succsIC p[j] j, ∀ k ∈ D.getD (min t p.size) [], k ∈ srcIC p[j] (D.getD j []) ∨ k ∈ wrIC p[j]) ∧ slotOKIC p[j]

/-- 2 つの状態の対応: `pc` が同じ、書き済みの場所が合い、枠は(世界の枠以外)合う -/
def AgreeD (p : Array IC) (D : List (List RL)) (s t : St) : Prop :=
  s.pc = t.pc ∧ (∀ k ∈ D.getD (min s.pc p.size) [], RegAt s t k) ∧ (∀ k, k ≠ WORLD → s.m k = t.m k)

/-- 呼びの結果は、呼び先の引数 x0〜x(ar-1) だけで決まる(世界の枠を見ない: 呼びを含む本体は純粋) -/
def ArgDepA (ar : Nat → Nat) (κ : Nat → FSt → SirZT.W) : Prop :=
  ∀ id (f g : FSt), (∀ i, i < ar id → f.r i = g.r i) → κ id f = κ id g

theorem stepIC_agree1 (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (hκ : ArgDepA ar κ) (x : IC) (Dj : List RL) (Dn : Nat → List RL)
    (s t : St) (hrd : ∀ k ∈ rdIC ar x, k ∈ Dj)
    (hsucc : ∀ q ∈ succsIC x s.pc, ∀ k ∈ Dn q, k ∈ srcIC x Dj ∨ k ∈ wrIC x) (hsl : slotOKIC x)
    (hpc : s.pc = t.pc) (hr : ∀ k ∈ Dj, RegAt s t k) (hm : ∀ k, k ≠ WORLD → s.m k = t.m k) :
    (stepIC κ x s).pc = (stepIC κ x t).pc ∧ (∀ k ∈ Dn (stepIC κ x s).pc, RegAt (stepIC κ x s) (stepIC κ x t) k) ∧
      (∀ k, k ≠ WORLD → (stepIC κ x s).m k = (stepIC κ x t).m k) := by
  cases x with
  | call id =>
    have hv : κ id (liftF s) = κ id (liftF t) := hκ id _ _ (fun i hi => by
      have := hr (.r i) (hrd (.r i) (by simp [rdIC, hi])); simpa [liftF, RegAt] using this)
    have hp : (stepIC κ (IC.call id) s).pc = s.pc + 1 := by simp [stepIC, callV, St.flagsSub]
    have hp' : (stepIC κ (IC.call id) t).pc = s.pc + 1 := by simp [stepIC, callV, St.flagsSub, hpc]
    refine ⟨by rw [hp, hp'], ?_, ?_⟩
    · rw [hp]
      intro k hk
      have hk2 := hsucc (s.pc + 1) (by simp [succsIC]) k hk
      rcases hk2 with h1 | h1
      · simp [srcIC] at h1
      · have hk0 : k = .r 0 := by simpa [wrIC] using h1
        subst hk0
        simp [RegAt, stepIC, callV, St.flagsSub, hv]
    · intro k hk; simp [stepIC, callV, St.flagsSub, hm k hk, hk]
  | base x =>
    by_cases hnb : nbI x = true
    · have hsl' : slotOKI x := hsl
      have hrd' : ∀ k ∈ rdI x, k ∈ Dj := hrd
      have hwr : ∀ k ∈ Dn (s.pc + 1), k ∈ Dj ∨ k ∈ wrI x := by
        intro k hk
        have := hsucc (s.pc + 1) (by cases x <;> simp_all [succsIC, nbI]) k hk
        simpa [wrIC, srcIC] using this
      obtain ⟨h1, h2, h3⟩ := step_agree x hnb _ _ hrd' hwr hsl' s t hr hm hpc
      have e1 : (step x s).pc = s.pc + 1 := step_pc_nb x hnb s
      refine ⟨h3, ?_, h2⟩
      show ∀ k ∈ Dn (step x s).pc, _
      rw [e1]; exact h1
    · cases x with
      | bc c' t0 =>
        have hfl : ∀ k ∈ FLAGS, k ∈ Dj := fun k hk => hrd k (by simp [rdIC, rdI, hk])
        have hn : s.n = t.n := by simpa [RegAt] using hr .fn (hfl _ (by simp [FLAGS]))
        have hz : s.z = t.z := by simpa [RegAt] using hr .fz (hfl _ (by simp [FLAGS]))
        have hv : s.v = t.v := by simpa [RegAt] using hr .fv (hfl _ (by simp [FLAGS]))
        have hh := holds_agree c' s t hn hz hv
        have key : ∀ q, (q = s.pc + 1 ∨ q = s.pc + t0) → ∀ k ∈ Dn (q), RegAt s t k := by
          intro q hq k hk
          apply hr
          have := hsucc q (by rcases hq with h | h <;> simp [succsIC, h]) k hk
          simpa [wrIC, wrI, srcIC] using this
        by_cases hc : c'.holds s = true
        · have hc' : c'.holds t = true := by rw [← hh]; exact hc
          simp only [stepIC, step, hc, hc', if_true]
          refine ⟨by simp [hpc], ?_, hm⟩
          intro k hk
          exact key _ (Or.inr rfl) k hk
        · have hc' : c'.holds t = false := by rw [← hh]; simpa using hc
          have hc2 : c'.holds s = false := by simpa using hc
          simp only [stepIC, step, hc2, hc', Bool.false_eq_true, if_false]
          exact ⟨by simp [hpc], by
            intro k hk
            exact key _ (Or.inl rfl) k (by simpa using hk), hm⟩
      | b t0 =>
        have key : ∀ k ∈ Dn (s.pc + t0), RegAt s t k := by
          intro k hk
          apply hr
          have := hsucc (s.pc + t0) (by simp [succsIC]) k hk
          simpa [wrIC, wrI, srcIC] using this
        simp only [stepIC, step]
        exact ⟨by simp [hpc], key, hm⟩
      | bvsC =>
        have hv : s.v = t.v := by simpa [RegAt] using hr .fv (hrd .fv (by simp [rdIC, rdI, FLAGS]))
        have key : ∀ q, (q = s.pc + 1 ∨ q = s.pc + 2) → ∀ k ∈ Dn q, RegAt s t k := by
          intro q hq k hk
          apply hr
          have := hsucc q (by rcases hq with h | h <;> simp [succsIC, h]) k hk
          simpa [wrIC, wrI, srcIC] using this
        by_cases hc : s.v = true
        · have hc' : t.v = true := by rw [← hv]; exact hc
          simp only [stepIC, step, hc, hc', if_true]
          refine ⟨by simp [hpc], ?_, fun k hk => by simp [St.set, hm k hk]⟩
          intro k hk
          have h0 := key _ (Or.inr rfl) k hk
          cases k with
          | r x => simp only [RegAt, St.set] at h0 ⊢; split <;> (try rfl); split <;> (try rfl); split <;> (try rfl); exact h0
          | fi => rfl
          | _ => simpa [RegAt, St.set] using h0
        · have hc' : t.v = false := by rw [← hv]; simpa using hc
          have hc2 : s.v = false := by simpa using hc
          simp only [stepIC, step, hc2, hc', Bool.false_eq_true, if_false]
          exact ⟨by simp [hpc], by
            intro k hk
            have h0 := key _ (Or.inl rfl) k (by simpa using hk)
            cases k <;> simpa [RegAt] using h0, hm⟩
      | _ => simp [nbI] at hnb

theorem stepIC_agree (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (hκ : ArgDepA ar κ) (p : Array IC) (D : List (List RL))
    (hD : DAC ar p D) (s t : St) (hs : s.pc < p.size) (h : AgreeD p D s t) :
    AgreeD p D (stepIC κ p[s.pc] s) (stepIC κ p[s.pc] t) := by
  obtain ⟨hpc, hr, hm⟩ := h
  obtain ⟨hlen, hall⟩ := hD
  obtain ⟨hrd, hsucc, hsl⟩ := hall s.pc hs
  have hmin : min s.pc p.size = s.pc := Nat.min_eq_left (Nat.le_of_lt hs)
  rw [hmin] at hr
  exact stepIC_agree1 κ ar hκ p[s.pc] (D.getD s.pc []) (fun q => D.getD (min q p.size) []) s t hrd hsucc hsl hpc hr hm

/-! ### ごみを選べる 1 歩(本物の呼び先)と、2 つの実行が合うこと -/

/-- 1 歩: 普通の命令は `step`。呼びは、`x0 = κ` ・枠(世界以外)不変・`pc + 1` だけを言う(他は本物の呼び先のごみ) -/
def StepN (κ : Nat → FSt → SirZT.W) (p : Array IC) (s s2 : St) : Prop :=
  s.pc < p.size ∧ match p[s.pc]? with
    | some (.base x) => s2 = step x s
    | some (.call id) => s2.pc = s.pc + 1 ∧ s2.r 0 = κ id (liftF s) ∧ (∀ k, k ≠ WORLD → s2.m k = s.m k)
    | none => False

inductive StepsN (κ : Nat → FSt → SirZT.W) (p : Array IC) : St → St → Prop
  | stop (s) (h : p.size ≤ s.pc) : StepsN κ p s s
  | step (s s2 s3) (h : StepN κ p s s2) : StepsN κ p s2 s3 → StepsN κ p s s3

theorem stepN_agree (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (hκ : ArgDepA ar κ) (p : Array IC) (D : List (List RL))
    (hD : DAC ar p D) (s t s2 t2 : St) (h : AgreeD p D s t) (h1 : StepN κ p s s2) (h2 : StepN κ p t t2) :
    AgreeD p D s2 t2 := by
  obtain ⟨hs, hx1⟩ := h1
  obtain ⟨ht, hx2⟩ := h2
  have hpc := h.1
  have hq : p[s.pc]? = some p[s.pc] := by simp [hs]
  have hq' : p[t.pc]? = some p[s.pc] := by rw [← hpc]; exact hq
  rw [hq] at hx1
  rw [hq'] at hx2
  generalize hx : p[s.pc] = x at hx1 hx2
  cases x with
  | base x =>
    simp only at hx1 hx2
    have hk0 : ArgDepA ar (fun _ _ => (0 : SirZT.W)) := fun _ _ _ _ => rfl
    have := stepIC_agree (fun _ _ => (0 : SirZT.W)) ar hk0 p D hD s t hs h
    rw [hx] at this
    simp only [stepIC] at this
    rw [hx1, hx2]; exact this
  | call id =>
    simp only at hx1 hx2
    obtain ⟨hp1, hr1, hm1⟩ := hx1
    obtain ⟨hp2, hr2, hm2⟩ := hx2
    obtain ⟨hpc', hr, hm⟩ := h
    obtain ⟨hlen, hall⟩ := hD
    obtain ⟨hrd, hsucc, hsl⟩ := hall s.pc hs
    rw [hx] at hrd hsucc
    have hmin : min s.pc p.size = s.pc := Nat.min_eq_left (Nat.le_of_lt hs)
    rw [hmin] at hr
    have hv : κ id (liftF s) = κ id (liftF t) := hκ id _ _ (fun i hi => by
      have := hr (.r i) (hrd (.r i) (by simp [rdIC, hi])); simpa [liftF, RegAt] using this)
    refine ⟨by rw [hp1, hp2, hpc'], ?_, fun k hk => by rw [hm1 k hk, hm2 k hk, hm k hk]⟩
    rw [hp1]
    intro k hk
    have hk2 := hsucc (s.pc + 1) (by simp [succsIC]) k hk
    rcases hk2 with h1 | h1
    · simp [srcIC] at h1
    · have hk0 : k = .r 0 := by simpa [wrIC] using h1
      subst hk0
      simp [RegAt, hr1, hr2, hv]

/-- 2 つの実行は、同じ `pc` の列をたどり、終わりで書き済みの場所(`D` の最後)が合う -/
theorem stepsN_agree (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (hκ : ArgDepA ar κ) (p : Array IC) (D : List (List RL))
    (hD : DAC ar p D) (s s' : St) (hs : StepsN κ p s s') :
    ∀ t t', StepsN κ p t t' → AgreeD p D s t → AgreeD p D s' t' := by
  induction hs with
  | stop s h =>
    intro t t' ht hA
    cases ht with
    | stop _ _ => exact hA
    | step _ t2 _ hst _ => exact absurd hst.1 (by have := hA.1; omega)
  | step s s2 s3 hst _ ih =>
    intro t t' ht hA
    cases ht with
    | stop _ h => exact absurd hst.1 (by have := hA.1; omega)
    | step _ t2 _ htt hrest =>
      exact ih t2 t' hrest (stepN_agree κ ar hκ p D hD s t s2 t2 hA hst htt)

/-- **ごみ非依存**: 呼びの後のごみに依らず、止まったとき `x0`(`D` の最後に入る)は同じ -/
theorem stepsN_r0 (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (hκ : ArgDepA ar κ) (p : Array IC) (D : List (List RL))
    (hD : DAC ar p D) (hD0 : .r 0 ∈ D.getD p.size []) (s s' t t' : St) (hs : StepsN κ p s s') (ht : StepsN κ p t t')
    (hA : AgreeD p D s t) (hend : p.size ≤ s'.pc) : s'.r 0 = t'.r 0 := by
  have := stepsN_agree κ ar hκ p D hD s s' hs t t' ht hA
  obtain ⟨hpc, hr, _⟩ := this
  have hmin : min s'.pc p.size = p.size := Nat.min_eq_right hend
  rw [hmin] at hr
  exact hr _ hD0

/-! ### 検査器 `dacb` と、証明書を作る `autoD`(Python は `dacb ar p (autoD ar p) = true` を `decide +kernel` の文にする) -/

instance : Inhabited IC := ⟨.call 0⟩

def slotOKb : IC → Bool
  | .base (.str _ k) => k != WORLD
  | .base (.ldr _ k) => k != WORLD
  | _ => true

def dacb (ar : Nat → Nat) (p : Array IC) (D : List (List RL)) : Bool :=
  (D.length == p.size + 1) && (List.range p.size).all (fun j =>
    match p[j]? with
    | none => false
    | some x => (rdIC ar x).all (fun k => (D.getD j []).contains k) &&
        (succsIC x j).all (fun t => (D.getD (min t p.size) []).all (fun k => (srcIC x (D.getD j [])).contains k || (wrIC x).contains k)) &&
        slotOKb x)

theorem dacb_sound (ar : Nat → Nat) (p : Array IC) (D : List (List RL)) (h : dacb ar p D = true) : DAC ar p D := by
  simp only [dacb, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hl, hj⟩ := h
  refine ⟨hl, fun j hjs => ?_⟩
  have := hj j hjs
  rw [Array.getElem?_eq_getElem hjs] at this
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨fun k hk => h1 k hk, fun t ht k hk => h2 t ht k hk, ?_⟩
  revert h3
  cases hx : p[j] with
  | call _ => simp [slotOKb, slotOKIC]
  | base i => cases i <;> simp [slotOKb, slotOKIC, slotOKI]

def allRegs : List RL := (List.range 32).map RL.r ++ FLAGS

def interL (a b : List RL) : List RL := a.filter (fun k => b.contains k)

/-- 前向きだけの分岐の上の「必ず書き済み」の解析: 入口は全レジスタ・旗(2 つの実行は入口で同じ状態)、合流は共通部分 -/
def autoD (p : Array IC) : List (List RL) :=
  let n := p.size
  let init : Array (Option (List RL)) := (Array.replicate (n + 1) none).set! 0 (some allRegs)
  let fin := (List.range n).foldl (fun acc j =>
    match acc[j]! with
    | none => acc
    | some Dj =>
      let x := p[j]!
      let out := srcIC x Dj ++ wrIC x
      (succsIC x j).foldl (fun acc t =>
        let t' := min t n
        match acc[t']! with
        | none => acc.set! t' (some out)
        | some d => acc.set! t' (some (interL d out))) acc) init
  fin.toList.map (fun o => o.getD [])

/-- 検査の実際の使い方: `x0` が最後に書き済み -/
def dacFinalb (ar : Nat → Nat) (p : Array IC) : Bool :=
  dacb ar p (autoD p) && ((autoD p).getD p.size []).contains (.r 0)

def toIC : I2 → Option IC
  | .base i => some (.base i)
  | .bl _ => some (.call 0)
  | _ => none

example : dacFinalb (fun _ => 2) #[.base (I.ldr 0 3), .base (I.str 0 4), .base (I.ldr 0 5), .base (I.mov 1 0), .call 0, .base (I.adds 0 0 1)] = false := by decide +kernel

end SirZBody
#print axioms SirZBody.dacb_sound
