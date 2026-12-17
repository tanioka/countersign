import SirZLoopE
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (S): 終わりの判定を深さ対応にする(SirZLoopS)

`PathK`(終わり番地 `n` に最初に着くまで)は `pc` だけで止まるので、自分への呼びの入れ子の走りが終わり番地を通ると壊れる。
ここでは止まる条件を一般の述語 `Stp` にした `PathS` を作り、`real_run_loop` と同じ組み立て(`real_run_loopS`)を示す。
`Stp s := s.pc = e ∧ s.stk = X0` と取れば、入れ子の走り(`stk` が `X0` より深い)は止まらない。
`Stp := (pc = n)` なら `PathK` と同じ(`pathS_iff_pathK`)。
-/
namespace SirZBody

inductive PathS (P2 : Array I2) (Stp : St → Prop) : Nat → St → St → Prop
  | here (s) : PathS P2 Stp 0 s s
  | go (k s t) (hn : ¬ Stp s) (hlt : s.pc < P2.size) : PathS P2 Stp k (step2 P2[s.pc] s) t → PathS P2 Stp (k + 1) s t

theorem PathS.toSteps2 {P2 : Array I2} {Stp : St → Prop} {k : Nat} {s t : St} (h : PathS P2 Stp k s t) : Steps2 P2 s t := by
  induction h with
  | here s => exact Steps2.refl s
  | go k s t hn hlt _ ih => exact Steps2.step s t hlt ih

theorem pathS_iff_pathK {P2 : Array I2} {n k : Nat} {s t : St} : PathS P2 (fun u => u.pc = n) k s t ↔ PathK P2 n k s t := by
  constructor
  · intro h; induction h with
    | here s => exact PathK.here s
    | go k s t hn hlt _ ih => exact PathK.go k s t hn hlt ih
  · intro h; induction h with
    | here s => exact PathS.here s
    | go k s t hn hlt _ ih => exact PathS.go k s t hn hlt ih

theorem pathS_of_steps2_hit {P2 : Array I2} {Stp : St → Prop} {s s' : St} (h : Steps2 P2 s s') (hn : Stp s') :
    ∃ k s'', PathS P2 Stp k s s'' ∧ Stp s'' ∧ Steps2 P2 s'' s' := by
  classical
  induction h with
  | refl s => exact ⟨0, s, PathS.here s, hn, Steps2.refl s⟩
  | step s s2 hlt rest ih =>
    by_cases hs : Stp s
    · exact ⟨0, s, PathS.here s, hs, Steps2.step s s2 hlt rest⟩
    · obtain ⟨k, u, hp, hu, hr⟩ := ih hn
      exact ⟨k + 1, u, PathS.go k s u hs hlt hp, hu, hr⟩

theorem pathS_split {P2 : Array I2} {Stp : St → Prop} : ∀ (k m : Nat) (u t t' : St), PathS P2 Stp k u t → Stp t → PathS P2 Stp m u t' →
    m ≤ k ∧ PathS P2 Stp (k - m) t' t := by
  intro k
  induction k with
  | zero =>
    intro m u t t' h ht h'
    cases h with
    | here =>
      cases h' with
      | here => exact ⟨Nat.le_refl _, PathS.here _⟩
      | go _ _ _ hn _ _ => exact absurd ht hn
  | succ k ih =>
    intro m u t t' h ht h'
    cases h with
    | go _ _ _ hn hlt rest =>
      cases h' with
      | here => exact ⟨Nat.zero_le _, by simpa using PathS.go k u t hn hlt rest⟩
      | go m' _ _ _ _ rest' =>
        obtain ⟨h1, h2⟩ := ih m' _ t t' rest ht rest'
        exact ⟨by omega, by simpa [Nat.succ_sub_succ] using h2⟩

/-- 呼び先の契約(`PathS` 版) -/
def CallContractS (Inv : St → Prop) (κ : Nat → FSt → SirZAsm.W) (P2 : Array I2) (a : Nat) (q : Array LC) (Stp : St → Prop) : Prop :=
  ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2[a + j]? = some (.bl t) → ∀ s : St, Inv s → s.pc = a + j →
    ∃ m s'', PathS P2 Stp m (step2 (.bl t) s) s'' ∧ s''.pc = a + j + 1 ∧ s''.r 0 = κ id (liftF s) ∧ s''.m = s.m ∧ s''.stk = s.stk

/-- **構成(ループ形)**: 歩数 `k` で終わり `a + |q|` 番地に最初に着く道は、(`pc` を `a` から数え直した)ごみを選べる実行 `StepsLN` に写る -/
theorem real_run_loopS (Stp : St → Prop) (Inv : St → Prop) (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : FwdL q)
    (hC : CallContractS Inv κ P2 a q Stp)
    (hIB : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.base x)) → Inv c → Inv (step x c))
    (hIK : ∀ (c : St) t, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.back t) → Inv c → Inv { c with pc := c.pc - t })
    (hIC : ∀ (c c'' : St) id t m, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.call id)) → P2[c.pc]? = some (I2.bl t) → Inv c →
      PathS P2 Stp m (step2 (.bl t) c) c'' → c''.pc = c.pc + 1 → c''.r 0 = κ id (liftF c) → c''.m = c.m → c''.stk = c.stk → Inv c'')
    (hStp : ∀ s, Inv s → s.pc = a + q.size → Stp s)
    (sE : St) (hE0 : sE.pc = a + q.size) (hSE : Stp sE) :
    ∀ k (s : St), Inv s → a ≤ s.pc → s.pc ≤ a + q.size → PathS P2 Stp k s sE → StepsLN κ q (relS a s) (relS a sE) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro s hI hge hle hp
    cases hp with
    | here => exact StepsLN.stop _ (by simp [relS]; omega)
    | go k' _ _ hn hlt rest =>
      have hne : s.pc ≠ a + q.size := fun h => hn (hStp s hI h)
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
          obtain ⟨m, s'', h1, hp1, hr0, hm, hk⟩ := hC (s.pc - a) hs id t hx (by rw [hpa]; exact ht) s hI (by omega)
          obtain ⟨hm1, hsp⟩ := pathS_split k' m _ sE s'' rest hSE h1
          have hp1' : s''.pc = s.pc + 1 := by omega
          have hI'' := hIC s s'' id t m hge hs (hq _ hx) ht hI h1 hp1' hr0 hm hk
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

/-- `PathK`(`n` 番地に着かない道)は、止まる条件が `n` 番地でだけ成り立つ `Stp` の `PathS` でもある -/
theorem PathK.toS {P2 : Array I2} {n : Nat} {Stp : St → Prop} (hS : ∀ u, Stp u → u.pc = n) {k : Nat} {s t : St}
    (h : PathK P2 n k s t) : PathS P2 Stp k s t := by
  induction h with
  | here s => exact PathS.here s
  | go k s t hn hlt _ ih => exact PathS.go k s t (fun h => hn (hS s h)) hlt ih

/-- 深さ対応の止まる条件: 終わり番地 `e` に、外側の枠のスタック `X0` で着く -/
def StopAt (e : Nat) (X0 : List ((Nat → SirZAsm.W) × Nat)) (s : St) : Prop := s.pc = e ∧ s.stk = X0

/-- **深さ対応の橋**: `real_loop_returns_reach` と同じ結論を、止まる条件 `StopAt (a+|q|) s0.stk` で。呼び先は終わり番地を(深いスタックで)通ってもよい。
本体の普通の命令がスタックに触れないこと(`hbs`)が追加の仮定。 -/
theorem real_loop_returns_reachS (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : FwdL q) (s0 : St)
    (hbs : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.base x)) → (step x c).stk = c.stk)
    (hC : CallContractS (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk) κ P2 a q (StopAt (a + q.size) s0.stk)) (hS : Stable P2 (a + q.size))
    (P : List Item) (hlab : LabOKL P q) (D : List (List RL)) (hD : DACL ar q D) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (hs0 : s0.pc = a) (v : SirZAsm.W) (s' : St) (hreal : Steps2 P2 s0 s' ∧ s'.pc = a + q.size ∧ s'.r 0 = v ∧ s'.stk = s0.stk)
    (f : FSt) (hrel : RelX (relS a s0) f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v := by
  obtain ⟨k, s'', hp, hpc, hs''⟩ := pathS_of_steps2_hit (Stp := StopAt (a + q.size) s0.stk) hreal.1 ⟨hreal.2.1, hreal.2.2.2⟩
  have hrun := real_run_loopS (StopAt (a + q.size) s0.stk) (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk) κ ar hκ P2 a q hE hF hC
    ?_ ?_ ?_ (fun c hc h => ⟨h, hc.2⟩) s'' hpc.1 hpc k s0 ⟨Steps2.refl s0, rfl⟩ (by omega) (by omega) hp
  · have hpc1 := hpc.1
    have hv : s''.r 0 = v := by rw [← hreal.2.2.1]; exact (hS s'' s' hs'' hpc.1 hreal.2.1).symm
    exact loop_body_returns κ ar h8 hκ q P hlab D hD hD0 (relS a s0) (relS a s'') v hrun (by simp [relS]; omega) hv
      (by simp [relS, hs0]) f hrel hf0
  · intro c x hge hlt hq hI
    have hEj := hE (c.pc - a) hlt
    have hx : q[c.pc - a] = LC.ic (IC.base x) := (Array.getElem?_eq_some_iff.mp hq).2
    rw [hx] at hEj
    simp only [show a + (c.pc - a) = c.pc by omega] at hEj
    exact ⟨hI.1.trans (Steps2.go' (.base x) c.pc rfl hEj (Steps2.refl _)), by rw [hbs c x hge hlt hq]; exact hI.2⟩
  · intro c t hge hlt hq hI
    have hEj := hE (c.pc - a) hlt
    have hx : q[c.pc - a] = LC.back t := (Array.getElem?_eq_some_iff.mp hq).2
    rw [hx] at hEj
    simp only [show a + (c.pc - a) = c.pc by omega] at hEj
    exact ⟨hI.1.trans (Steps2.go' (.bk t) c.pc rfl hEj (Steps2.refl _)), hI.2⟩
  · intro c c'' id t m hge hlt hq ht hI hp _ _ _ hk
    exact ⟨hI.1.trans (Steps2.go' (.bl t) c.pc rfl ht hp.toSteps2), by rw [hk]; exact hI.2⟩

/-- `Steps2` の道が途中で止まる条件 `Stp` に当たらない(当たるのは終点だけ)なら、`PathS` の道になる -/
theorem pathS_of_steps2_avoid {P2 : Array I2} {Stp : St → Prop} {s t : St} (h : Steps2 P2 s t)
    (H : ∀ u, Steps2 P2 s u → Steps2 P2 u t → Stp u → u = t) : ∃ k, PathS P2 Stp k s t := by
  classical
  induction h with
  | refl s => exact ⟨0, PathS.here s⟩
  | step s s2 hlt rest ih =>
    by_cases hs : Stp s
    · have := H s (Steps2.refl s) (Steps2.step s s2 hlt rest) hs
      subst this
      exact ⟨0, PathS.here _⟩
    · obtain ⟨k, hk⟩ := ih (fun u h1 h2 hu => H u (Steps2.step s u hlt h1) h2 hu)
      exact ⟨k + 1, PathS.go k s s2 hs hlt hk⟩

/-- **呼びの契約(`Steps2` 版 → `PathS` 版)**: 各呼びで、呼び先が `Steps2` で `x0 = κ`・枠不変・スタック不変で戻り先に戻り、
その道が `StopAt (a+|q|) X0` に途中で当たらない(深いスタックで終わり番地を通るのは構わない)なら `CallContractS`。 -/
theorem callContractS_of_steps2 (Inv : St → Prop) (κ : Nat → FSt → SirZAsm.W) (P2 : Array I2) (a : Nat) (q : Array LC)
    (X0 : List ((Nat → SirZAsm.W) × Nat))
    (hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2[a + j]? = some (.bl t) → ∀ s : St, Inv s → s.pc = a + j →
      ∃ s'', Steps2 P2 (step2 (.bl t) s) s'' ∧ s''.pc = a + j + 1 ∧ s''.r 0 = κ id (liftF s) ∧ s''.m = s.m ∧ s''.stk = s.stk)
    (hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2[a + j]? = some (.bl t) → ∀ s : St, Inv s → s.pc = a + j →
      ∀ s'', Steps2 P2 (step2 (.bl t) s) s'' → s''.pc = a + j + 1 →
      ∀ u, Steps2 P2 (step2 (.bl t) s) u → Steps2 P2 u s'' → StopAt (a + q.size) X0 u → u = s'') :
    CallContractS Inv κ P2 a q (StopAt (a + q.size) X0) := by
  intro j h id t hq hP s hI hpc
  obtain ⟨s'', h1, h2, h3, h4, h5⟩ := hcall j h id t hq hP s hI hpc
  obtain ⟨m, hm⟩ := pathS_of_steps2_avoid h1 (hav j h id t hq hP s hI hpc s'' h1 h2)
  exact ⟨m, s'', hm, h2, h3, h4, h5⟩

/-- 旧 `hav`(終わり番地に着かない)は、深さ対応の `hav` を含む: `pc = e` に着かないなら `StopAt e X0` にも着かない。
(旧 `hav` の形は「着くなら終点」なので、`StopAt` は `pc = e` を含意する分だけ弱い仮定で済む。) -/
theorem hav_of_hav_pc (P2 : Array I2) (e : Nat) (X0 : List ((Nat → SirZAsm.W) × Nat)) (s'' : St)
    (H : ∀ u : St, Steps2 P2 u s'' → u.pc = e → u = s'') :
    ∀ u : St, Steps2 P2 u s'' → StopAt e X0 u → u = s'' := fun u hu h => H u hu h.1

end SirZBody
#print axioms SirZBody.callContractS_of_steps2
