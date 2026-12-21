import SirZLoopB
open SirZT SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (3): 本物の `I2` の実行を `StepsLN` に写す(SirZLoopC)

後ろ向き分岐があると `p.size - pc` の帰納法は使えない。代わりに、`n` 番地に最初に着くまでの道を歩数つきの `PathK` で持ち、
歩数についての強い帰納法で `StepsLN` を作る。
-/
namespace SirZBody

inductive PathK (P2 : Array I2) (n : Nat) : Nat → St → St → Prop
  | here (s) : PathK P2 n 0 s s
  | go (k s t) (hn : s.pc ≠ n) (hlt : s.pc < P2.size) : PathK P2 n k (step2 P2[s.pc] s) t → PathK P2 n (k + 1) s t

theorem PathK.toSteps2 {P2 : Array I2} {n k : Nat} {s t : St} (h : PathK P2 n k s t) : Steps2 P2 s t := by
  induction h with
  | here s => exact Steps2.refl s
  | go k s t hn hlt _ ih => exact Steps2.step s t hlt ih

theorem pathK_of_steps2_hit {P2 : Array I2} {n : Nat} {s s' : St} (h : Steps2 P2 s s') (hn : s'.pc = n) :
    ∃ k s'', PathK P2 n k s s'' ∧ s''.pc = n ∧ Steps2 P2 s'' s' := by
  induction h with
  | refl s => exact ⟨0, s, PathK.here s, hn, Steps2.refl s⟩
  | step s s2 hlt rest ih =>
    by_cases hs : s.pc = n
    · exact ⟨0, s, PathK.here s, hs, Steps2.step s s2 hlt rest⟩
    · obtain ⟨k, u, hp, hu, hr⟩ := ih hn
      exact ⟨k + 1, u, PathK.go k s u hs hlt hp, hu, hr⟩

/-- 同じ `u` から `n` 番地に最初に着く道 `t`(`k` 歩)と、別の状態 `t'` に着く道(`m` 歩)があれば、`m ≤ k` で `t'` から `t` への残りの道がある -/
theorem pathK_split {P2 : Array I2} {n : Nat} : ∀ (k m : Nat) (u t t' : St), PathK P2 n k u t → t.pc = n → PathK P2 n m u t' →
    m ≤ k ∧ PathK P2 n (k - m) t' t := by
  intro k
  induction k with
  | zero =>
    intro m u t t' h ht h'
    cases h with
    | here =>
      cases h' with
      | here => exact ⟨Nat.le_refl _, PathK.here _⟩
      | go _ _ _ hn _ _ => exact absurd ht hn
  | succ k ih =>
    intro m u t t' h ht h'
    cases h with
    | go _ _ _ hn hlt rest =>
      cases h' with
      | here => exact ⟨Nat.zero_le _, by simpa using PathK.go k u t hn hlt rest⟩
      | go m' _ _ _ _ rest' =>
        obtain ⟨h1, h2⟩ := ih m' _ t t' rest ht rest'
        exact ⟨by omega, by simpa [Nat.succ_sub_succ] using h2⟩

theorem holds_pc (c : Cond) (s : St) (p : Nat) : c.holds { s with pc := p } = c.holds s := by cases c <;> rfl

/-- 番地をずらしても `step` は同じ(分岐の飛び先は相対) -/
theorem step_shift (a : Nat) (x : I) (s : St) (h : a ≤ s.pc) :
    step x { s with pc := s.pc - a } = { step x s with pc := (step x s).pc - a } := by
  cases x <;> simp [step, St.set, St.flagsSub, holds_pc] <;> (try split) <;> (try simp) <;> (try omega)

/-- 状態の `pc` を本体の先頭 `a` から数え直す -/
def relS (a : Nat) (s : St) : St := { s with pc := s.pc - a }

/-- 後ろ向き分岐つきの本体 `q` が `P2` の `a` 番地から入っている: 普通の命令はそのまま、呼びは `bl t`、`back t` は `bk t` -/
def EmbedL (P2 : Array I2) (a : Nat) (q : Array LC) : Prop :=
  ∀ j (h : j < q.size), match q[j] with
    | .ic (.base i) => P2[a + j]? = some (.base i)
    | .ic (.call _) => ∃ t, P2[a + j]? = some (.bl t)
    | .back t => P2[a + j]? = some (.bk t)

/-- 分岐の飛び先は本体の中(前向きは終わりまで、後ろ向きは先頭まで) -/
def FwdL (q : Array LC) : Prop :=
  ∀ j (h : j < q.size), match q[j] with
    | .ic (.base (.bc _ t)) => 1 ≤ t ∧ j + t ≤ q.size
    | .ic (.base (.b t)) => 1 ≤ t ∧ j + t ≤ q.size
    | .ic (.base .bvsC) => j + 2 ≤ q.size
    | .back t => 1 ≤ t ∧ t ≤ j
    | _ => True

/-- 呼び先の契約(`PathK` 版): `a + j` 番地の `bl` から入ると、終わり `a + |q|` に着かずに、戻り先 `a + j + 1` に `x0 = κ`・枠不変で戻る -/
def CallContractL (Inv : St → Prop) (κ : Nat → FSt → SirZT.W) (P2 : Array I2) (a : Nat) (q : Array LC) : Prop :=
  ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2[a + j]? = some (.bl t) → ∀ s : St, Inv s → s.pc = a + j →
    ∃ m s'', PathK P2 (a + q.size) m (step2 (.bl t) s) s'' ∧ s''.pc = a + j + 1 ∧ s''.r 0 = κ id (liftF s) ∧ s''.m = s.m

/-- **構成(ループ形)**: 歩数 `k` で終わり `a + |q|` 番地に最初に着く道は、(`pc` を `a` から数え直した)ごみを選べる実行 `StepsLN` に写る -/
theorem real_run_loop (Inv : St → Prop) (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : FwdL q)
    (hC : CallContractL Inv κ P2 a q)
    (hIB : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.base x)) → Inv c → Inv (step x c))
    (hIK : ∀ (c : St) t, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.back t) → Inv c → Inv { c with pc := c.pc - t })
    (hIC : ∀ (c c'' : St) id t m, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.call id)) → P2[c.pc]? = some (I2.bl t) → Inv c →
      PathK P2 (a + q.size) m (step2 (.bl t) c) c'' → c''.pc = c.pc + 1 → c''.r 0 = κ id (liftF c) → c''.m = c.m → Inv c'')
    (sE : St) (hE0 : sE.pc = a + q.size) :
    ∀ k (s : St), Inv s → a ≤ s.pc → s.pc ≤ a + q.size → PathK P2 (a + q.size) k s sE → StepsLN κ q (relS a s) (relS a sE) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro s hI hge hle hp
    cases hp with
    | here => exact StepsLN.stop _ (by simp [relS]; omega)
    | go k' _ _ hn hlt rest =>
      have hs : s.pc - a < q.size := by omega
      have hEj := hE (s.pc - a) hs
      have hFj := hF (s.pc - a) hs
      have hq : ∀ x, q[s.pc - a] = x → q[s.pc - a]? = some x := fun x hx => by simp [hs, hx]
      have hpa : a + (s.pc - a) = s.pc := by omega
      generalize hx : q[s.pc - a] = x at hEj hFj
      cases x with
      | back t =>
        simp only [hpa] at hEj hFj
        have hget : P2[s.pc] = I2.bk t := (Array.getElem?_eq_some_iff.mp hEj).2
        rw [hget] at rest
        have hu : step2 (I2.bk t) s = { s with pc := s.pc - t } := rfl
        rw [hu] at rest
        have hI' := hIK s t hge hs (hq _ hx) hI
        have := ih k' (by omega) { s with pc := s.pc - t } hI' (by simp; omega) (by simp; omega) rest
        refine StepsLN.step (relS a s) _ _ ⟨by simp [relS]; exact hs, ?_⟩ this
        simp only [relS]
        rw [show s.pc - a = s.pc - a from rfl, hq _ hx]
        simp only
        congr 1
        omega
      | ic y =>
        cases y with
        | base x =>
          simp only [hpa] at hEj hFj
          have hpc := step_pc_fwd (s := ({ s with pc := s.pc - a } : St)) x q.size (by cases x <;> simpa using hFj) (by simp; omega)
          have hget : P2[s.pc] = I2.base x := (Array.getElem?_eq_some_iff.mp hEj).2
          rw [hget] at rest
          have hu : step2 (I2.base x) s = step x s := rfl
          rw [hu] at rest
          have hsh := step_shift a x s hge
          have hpc2 : (step x s).pc - a = (step x { s with pc := s.pc - a }).pc := by rw [hsh]
          have := ih k' (by omega) (step x s) (hIB s x hge hs (hq _ hx) hI) (by omega) (by simp at hpc; omega) rest
          refine StepsLN.step (relS a s) _ _ ⟨by simp [relS]; exact hs, ?_⟩ this
          simp only [relS]
          rw [hq _ hx]
          exact hsh.symm
        | call id =>
          simp only [hpa] at hEj hFj
          obtain ⟨t, ht⟩ := hEj
          have hget : P2[s.pc] = I2.bl t := (Array.getElem?_eq_some_iff.mp ht).2
          rw [hget] at rest
          obtain ⟨m, s'', h1, hp1, hr0, hm⟩ := hC (s.pc - a) hs id t hx (by rw [hpa]; exact ht) s hI (by omega)
          obtain ⟨hm1, hsp⟩ := pathK_split k' m _ sE s'' rest hE0 h1
          have hp1' : s''.pc = s.pc + 1 := by omega
          have hI'' := hIC s s'' id t m hge hs (hq _ hx) ht hI h1 hp1' hr0 hm
          have hkap : κ id (liftF (relS a s)) = κ id (liftF s) := hκ id _ _ (fun i _ => rfl)
          have hstep : StepLN κ q (relS a s) (relS a s'') := by
            refine ⟨by simp [relS]; exact hs, ?_⟩
            simp only [relS]
            rw [hq _ hx]
            refine ⟨by show s''.pc - a = s.pc - a + 1; omega, ?_, fun k hk => by show s''.m k = s.m k; rw [hm]⟩
            show s''.r 0 = κ id (liftF (relS a s))
            rw [hkap]; exact hr0
          have := ih (k' - m) (by omega) s'' hI'' (by omega) (by omega) hsp
          exact StepsLN.step _ _ _ hstep this

/-- **ループ形の本体の橋(到達可能性つき)**: 本体 `q` が `P2` の `a` 番地から入っていて、本物の `I2` の実行 `Steps2 P2 s0 s'`(入口 `s0.pc = a`)が
終わり `a + |q|` に着いて `x0 = v` なら、`q` のラベル付け `P` の神託つきの忠実な実行が止まって `x0 = v`。残る仮定は、到達可能な呼びの位置で
呼び先が契約どおりに戻ること。 -/
theorem real_loop_returns_reach (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : FwdL q) (s0 : St)
    (hC : CallContractL (fun c => Steps2 P2 s0 c) κ P2 a q) (hS : Stable P2 (a + q.size))
    (P : List Item) (hlab : LabOKL P q) (D : List (List RL)) (hD : DACL ar q D) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (hs0 : s0.pc = a) (v : SirZT.W) (s' : St) (hreal : Steps2 P2 s0 s' ∧ s'.pc = a + q.size ∧ s'.r 0 = v)
    (f : FSt) (hrel : RelX (relS a s0) f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v := by
  obtain ⟨k, s'', hp, hpc, hs''⟩ := pathK_of_steps2_hit hreal.1 hreal.2.1
  have hrun := real_run_loop (fun c => Steps2 P2 s0 c) κ ar hκ P2 a q hE hF hC ?_ ?_ ?_ s'' hpc k s0 (Steps2.refl s0) (by omega) (by omega) hp
  · have hv : s''.r 0 = v := by rw [← hreal.2.2]; exact (hS s'' s' hs'' hpc hreal.2.1).symm
    exact loop_body_returns κ ar h8 hκ q P hlab D hD hD0 (relS a s0) (relS a s'') v hrun (by simp [relS]; omega) hv
      (by simp [relS, hs0]) f hrel hf0
  · intro c x hge hlt hq hI
    have hEj := hE (c.pc - a) hlt
    have hx : q[c.pc - a] = LC.ic (IC.base x) := (Array.getElem?_eq_some_iff.mp hq).2
    rw [hx] at hEj
    simp only [show a + (c.pc - a) = c.pc by omega] at hEj
    exact hI.trans (Steps2.go' (.base x) c.pc rfl hEj (Steps2.refl _))
  · intro c t hge hlt hq hI
    have hEj := hE (c.pc - a) hlt
    have hx : q[c.pc - a] = LC.back t := (Array.getElem?_eq_some_iff.mp hq).2
    rw [hx] at hEj
    simp only [show a + (c.pc - a) = c.pc by omega] at hEj
    exact hI.trans (Steps2.go' (.bk t) c.pc rfl hEj (Steps2.refl _))
  · intro c c'' id t m hge hlt hq ht hI hp _ _ _
    exact hI.trans (Steps2.go' (.bl t) c.pc rfl ht hp.toSteps2)

end SirZBody
#print axioms SirZBody.real_loop_returns_reach
