import SirZCallD
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# B2 の最終: 呼びを含む本体が「`P` は `F` を返す」を実機側(忠実な機械)で言う

呼びのごみを選べる実行 `StepsN`(本物の呼び先を契約で抽象したもの)の上で `x0 = v` で止まるなら、
決まったごみ(`callV`)の機械 `StepsIC` でも同じ `x0 = v` で止まり(生存解析 `DAC` の下)、それが
ラベル付きの `Item` 列の神託つきの実行 `HaltsK` に写る。
-/
namespace SirZBody

theorem stepIC_isN (κ : Nat → FSt → SirZAsm.W) (p : Array IC) (s : St) (hs : s.pc < p.size) :
    StepN κ p s (stepIC κ p[s.pc] s) := by
  refine ⟨hs, ?_⟩
  have hq : p[s.pc]? = some p[s.pc] := by simp [hs]
  rw [hq]
  generalize p[s.pc] = x
  cases x with
  | base x => rfl
  | call id =>
    refine ⟨by simp [stepIC, callV, St.flagsSub], by simp [stepIC, callV, St.flagsSub], ?_⟩
    intro k hk; simp [stepIC, callV, St.flagsSub, hk]

/-- ごみを選べる実行は、決まったごみの実行に写る(書き済みの場所は合う) -/
theorem stepsN_to_IC (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (hκ : ArgDepA ar κ) (p : Array IC) (D : List (List RL))
    (hD : DAC ar p D) (s s2 : St) (hs : StepsN κ p s s2) :
    ∀ t, AgreeD p D s t → ∃ t2, StepsIC κ p t t2 ∧ AgreeD p D s2 t2 := by
  induction hs with
  | stop s h =>
    intro t hA
    exact ⟨t, StepsIC.refl t, hA⟩
  | step s s2 s3 hst _ ih =>
    intro t hA
    have ht : t.pc < p.size := by have := hA.1; have := hst.1; omega
    obtain ⟨t3, h3, hA3⟩ := ih (stepIC κ p[t.pc] t)
      (stepN_agree κ ar hκ p D hD s t s2 _ hA hst (stepIC_isN κ p t ht))
    exact ⟨t3, StepsIC.step t t3 ht h3, hA3⟩

/-- 引数だけで決まる神託(x0〜x(ar-1)、`ar ≤ 8`)は、`ArgDep`(x0〜x7 と世界)でもある -/
theorem argDep_of_A (ar : Nat → Nat) (κ : Nat → FSt → SirZAsm.W) (h8 : ∀ id, ar id ≤ 8) (h : ArgDepA ar κ) : ArgDep κ :=
  fun id f g hr _ => h id f g (fun i hi => hr i (by have := h8 id; omega))

/-- **呼びを含む本体の橋(B2 の結論)**: 呼びのごみを選べる実行 `StepsN κ p s s2`(本物の `I2` の実行を呼び先の契約で抽象したもの)が
`x0 = v` で止まり、証明書 `D`(`DAC`)の最後に `x0` が入っているなら、`p` のラベル付け `P`(`LabOKC`)の、神託 `κ` つきの忠実な実行が、
`RelX` で対応する入口から止まり `x0 = v` を返す。 -/
theorem call_body_returns (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (p : Array IC) (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (s s2 : St) (v : SirZAsm.W) (hs : StepsN κ p s s2) (hend : p.size ≤ s2.pc) (hv : s2.r 0 = v)
    (hs0 : s.pc = 0) (f : FSt) (hrel : RelX s f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v := by
  obtain ⟨t2, ht, hA⟩ := stepsN_to_IC κ ar hκ p D hD s s2 hs s ⟨rfl, fun k _ => by cases k <;> rfl, fun _ _ => rfl⟩
  have hpc : p.size ≤ t2.pc := by have := hA.1; omega
  have hr0 : s2.r 0 = t2.r 0 := by
    obtain ⟨hp, hr, _⟩ := hA
    have hmin : min s2.pc p.size = p.size := Nat.min_eq_right hend
    rw [hmin] at hr
    exact hr _ hD0
  obtain ⟨g, hh, hrx⟩ := body_haltsGC κ (argDep_of_A ar κ h8 hκ) P p hlab s t2 ht hs0 hpc f hrel hf0
  exact ⟨g, hh, by rw [← hv, hr0]; exact (congrFun hrx.1 0).symm⟩

/-! ### 本物の `I2` の実行 → `StepsN`(構成) -/

/-- 本体 `p` が `I2` の列 `P2` の先頭(0 番から)に入っている: 普通の命令はそのまま、呼びは `bl t` -/
def Embed (P2 : Array I2) (p : Array IC) : Prop :=
  ∀ j (h : j < p.size), match p[j] with
    | .base i => P2[j]? = some (.base i)
    | .call _ => ∃ t, P2[j]? = some (.bl t)

/-- 分岐は前向き -/
def Fwd (p : Array IC) : Prop :=
  ∀ j (h : j < p.size), match p[j] with
    | .base (.bc _ t) => 1 ≤ t
    | .base (.b t) => 1 ≤ t
    | _ => True

/-- 呼び先の契約(`call1_ok` の `hcall` の形): 位置 `j` の `bl` から入ると、戻り先 `j + 1` に、`x0 = κ`・枠不変で戻る -/
def CallContract (κ : Nat → FSt → SirZAsm.W) (P2 : Array I2) (p : Array IC) : Prop :=
  ∀ j (h : j < p.size) id t, p[j] = .call id → P2[j]? = some (.bl t) → ∀ s : St, s.pc = j →
    ∃ s'', Steps2 P2 (step2 (.bl t) s) s'' ∧ s''.pc = j + 1 ∧ s''.r 0 = κ id (liftF s) ∧ s''.m = s.m

theorem step_pc_fwd (x : I) (hx : match x with | .bc _ t => 1 ≤ t | .b t => 1 ≤ t | _ => True) (s : St) :
    s.pc + 1 ≤ (step x s).pc := by
  cases x <;> simp [step, St.set, St.flagsSub] at hx ⊢ <;> (try omega)
  all_goals (split <;> simp <;> omega)

/-- **構成**: 呼び先の契約と前向きの分岐の下で、本物の `I2` の実行が本体を抜けるまで走り、同じ状態への
ごみを選べる実行 `StepsN` が同時にできる -/
theorem real_run_collapse (κ : Nat → FSt → SirZAsm.W) (P2 : Array I2) (p : Array IC) (hE : Embed P2 p) (hF : Fwd p)
    (hC : CallContract κ P2 p) :
    ∀ k (s : St), p.size - s.pc ≤ k → ∃ s3, Steps2 P2 s s3 ∧ StepsN κ p s s3 ∧ p.size ≤ s3.pc := by
  intro k
  induction k with
  | zero =>
    intro s hk
    exact ⟨s, Steps2.refl s, StepsN.stop s (by omega), by omega⟩
  | succ k ih =>
    intro s hk
    by_cases hs : s.pc < p.size
    · have hEj := hE s.pc hs
      have hFj := hF s.pc hs
      have hq : ∀ x, p[s.pc] = x → p[s.pc]? = some x := fun x hx => by simp [hs, hx]
      generalize hx : p[s.pc] = x at hEj hFj
      cases x with
      | base x =>
        simp only at hEj hFj
        have hpc := step_pc_fwd x (by cases x <;> simpa using hFj) s
        have hu : (step2 (.base x) s).pc = (step x s).pc := rfl
        obtain ⟨s3, h3, hN, hend⟩ := ih (step2 (.base x) s) (by omega)
        refine ⟨s3, Steps2.go' (.base x) s.pc rfl hEj h3, StepsN.step s _ s3 ⟨hs, ?_⟩ hN, hend⟩
        rw [hq _ hx]
        rfl
      | call id =>
        simp only at hEj hFj
        obtain ⟨t, ht⟩ := hEj
        obtain ⟨s'', h1, hp, hr0, hm⟩ := hC s.pc hs id t hx ht s rfl
        obtain ⟨s3, h3, hN, hend⟩ := ih s'' (by omega)
        refine ⟨s3, Steps2.go' (.bl t) s.pc rfl ht (h1.trans h3), StepsN.step s s'' s3 ⟨hs, ?_⟩ hN, hend⟩
        rw [hq _ hx]
        exact ⟨hp, hr0, fun k hk => by rw [hm]⟩
    · exact ⟨s, Steps2.refl s, StepsN.stop s (by omega), by omega⟩

/-- **呼びを含む関数本体の橋**: 本物の `I2` の本体 `P2`(先頭に `p`)が、呼び先の契約の下で、入口 `s`(`pc = 0`)から出口 `s'`(`pc = |p|`)まで
走って `x0 = v`(これは `CompOk` の結論の形)なら、ラベル付けした `P` の神託つきの忠実な実行が、`RelX` で対応する入口から止まって `x0 = v`。
`hdet` は出口の一意性(本物の実行が本体を抜ける状態は、`x0` について 1 つ。本体のあとのコードが本体の出口に戻って来ない、という仮定)。 -/
theorem real_call_body_returns (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (p : Array IC) (hE : Embed P2 p) (hF : Fwd p) (hC : CallContract κ P2 p)
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (s : St) (hs0 : s.pc = 0) (v : SirZAsm.W) (s' : St) (hreal : Steps2 P2 s s' ∧ s'.pc = p.size ∧ s'.r 0 = v)
    (hdet : ∀ s3 s', Steps2 P2 s s3 → p.size ≤ s3.pc → Steps2 P2 s s' → s'.pc = p.size → s'.r 0 = s3.r 0)
    (f : FSt) (hrel : RelX s f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v := by
  obtain ⟨s3, h3, hN, hend⟩ := real_run_collapse κ P2 p hE hF hC p.size s (by omega)
  have hv : s3.r 0 = v := by rw [← hreal.2.2]; exact (hdet s3 s' h3 hend hreal.1 hreal.2.1).symm
  exact call_body_returns κ ar h8 hκ p P hlab D hD hD0 s s3 v hN hend hv hs0 f hrel hf0

end SirZBody
#print axioms SirZBody.real_call_body_returns
