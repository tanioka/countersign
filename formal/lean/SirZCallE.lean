import SirZCallD
open SirZT SirZF SirZStkArg SirZBody

/-!
# B2 の最終: 呼びを含む本体が「`P` は `F` を返す」を実機側(忠実な機械)で言う

呼びのごみを選べる実行 `StepsN`(本物の呼び先を契約で抽象したもの)の上で `x0 = v` で止まるなら、
決まったごみ(`callV`)の機械 `StepsIC` でも同じ `x0 = v` で止まり(生存解析 `DAC` の下)、それが
ラベル付きの `Item` 列の神託つきの実行 `HaltsK` に写る。
-/
namespace SirZBody

theorem stepIC_isN (κ : Nat → FSt → SirZT.W) (p : Array IC) (s : St) (hs : s.pc < p.size) :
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
theorem stepsN_to_IC (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (hκ : ArgDepA ar κ) (p : Array IC) (D : List (List RL))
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
theorem argDep_of_A (ar : Nat → Nat) (κ : Nat → FSt → SirZT.W) (h8 : ∀ id, ar id ≤ 8) (h : ArgDepA ar κ) : ArgDep κ :=
  fun id f g hr _ => h id f g (fun i hi => hr i (by have := h8 id; omega))

/-- **呼びを含む本体の橋(B2 の結論)**: 呼びのごみを選べる実行 `StepsN κ p s s2`(本物の `I2` の実行を呼び先の契約で抽象したもの)が
`x0 = v` で止まり、証明書 `D`(`DAC`)の最後に `x0` が入っているなら、`p` のラベル付け `P`(`LabOKC`)の、神託 `κ` つきの忠実な実行が、
`RelX` で対応する入口から止まり `x0 = v` を返す。 -/
theorem call_body_returns (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (p : Array IC) (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (s s2 : St) (v : SirZT.W) (hs : StepsN κ p s s2) (hend : p.size ≤ s2.pc) (hv : s2.r 0 = v)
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

/-- 分岐は前向きで、飛び先は本体の終わり(`p.size`)まで -/
def Fwd (p : Array IC) : Prop :=
  ∀ j (h : j < p.size), match p[j] with
    | .base (.bc _ t) => 1 ≤ t ∧ j + t ≤ p.size
    | .base (.b t) => 1 ≤ t ∧ j + t ≤ p.size
    | .base .bvsC => j + 2 ≤ p.size
    | _ => True

/-- `n` 番地に着くまでの道: `s` から `t` へ、`t` の手前の状態はどれも `pc ≠ n`(`n` に着いたらそこが出口) -/
inductive Path (P2 : Array I2) (n : Nat) : St → St → Prop
  | here (s) : Path P2 n s s
  | go (s t) (hn : s.pc ≠ n) (hlt : s.pc < P2.size) : Path P2 n (step2 P2[s.pc] s) t → Path P2 n s t

theorem Path.trans {P2 : Array I2} {n : Nat} {s u t : St} (h1 : Path P2 n s u) (hu : u.pc ≠ n) (h2 : Path P2 n u t) :
    Path P2 n s t := by
  induction h1 with
  | here _ => exact h2
  | go s v hn hlt _ ih => exact Path.go s t hn hlt (ih hu h2)

/-- 出口の一意性: 同じ `s` から `n` 番地に最初に着く状態は 1 つ -/
theorem Path.det {P2 : Array I2} {n : Nat} {s t t' : St} (h : Path P2 n s t) (ht : t.pc = n) (h' : Path P2 n s t') (ht' : t'.pc = n) :
    t = t' := by
  induction h generalizing t' with
  | here s =>
    cases h' with
    | here _ => rfl
    | go _ _ hn _ _ => exact absurd ht hn
  | go s t hn hlt _ ih =>
    cases h' with
    | here _ => exact absurd ht' hn
    | go _ _ _ _ h2 => exact ih ht h2 ht'

/-- 呼び先の契約(`call1_ok` の `hcall` の形): 位置 `j` の `bl` から入ると、`n` 番地に着かずに、戻り先 `j + 1` に、`x0 = κ`・枠不変で戻る -/
def CallContract (Inv : St → Prop) (κ : Nat → FSt → SirZT.W) (P2 : Array I2) (p : Array IC) : Prop :=
  ∀ j (h : j < p.size) id t, p[j] = .call id → P2[j]? = some (.bl t) → ∀ s : St, Inv s → s.pc = j →
    ∃ s'', Path P2 p.size (step2 (.bl t) s) s'' ∧ s''.pc = j + 1 ∧ s''.r 0 = κ id (liftF s) ∧ s''.m = s.m

theorem step_pc_fwd (x : I) (n : Nat) (hx : match x with | .bc _ t => 1 ≤ t ∧ (s.pc + t ≤ n) | .b t => 1 ≤ t ∧ (s.pc + t ≤ n) | .bvsC => s.pc + 2 ≤ n | _ => True) (hn : s.pc + 1 ≤ n) :
    s.pc + 1 ≤ (step x s).pc ∧ (step x s).pc ≤ n := by
  cases x <;> simp [step, St.set, St.flagsSub] at hx ⊢ <;> (try omega)
  all_goals (split <;> simp <;> omega)

/-- **構成**: 呼び先の契約と前向きの分岐の下で、本物の `I2` の実行が本体の終わり(`pc = |p|`)に最初に着くまで走り、
同じ状態へのごみを選べる実行 `StepsN` が同時にできる -/
theorem real_run_collapse (Inv : St → Prop) (κ : Nat → FSt → SirZT.W) (P2 : Array I2) (p : Array IC) (hE : Embed P2 p) (hF : Fwd p)
    (hC : CallContract Inv κ P2 p)
    (hIB : ∀ (c : St) x, c.pc < p.size → p[c.pc]? = some (IC.base x) → Inv c → Inv (step x c))
    (hIC : ∀ (c c'' : St) id t, c.pc < p.size → p[c.pc]? = some (IC.call id) → P2[c.pc]? = some (I2.bl t) → Inv c →
      Path P2 p.size (step2 (.bl t) c) c'' → c''.pc = c.pc + 1 → c''.r 0 = κ id (liftF c) → c''.m = c.m → Inv c'') :
    ∀ k (s : St), Inv s → s.pc ≤ p.size → p.size - s.pc ≤ k → ∃ s3, Path P2 p.size s s3 ∧ StepsN κ p s s3 ∧ s3.pc = p.size := by
  intro k
  induction k with
  | zero =>
    intro s hI hle hk
    exact ⟨s, Path.here s, StepsN.stop s (by omega), by omega⟩
  | succ k ih =>
    intro s hI hle hk
    by_cases hs : s.pc < p.size
    · have hEj := hE s.pc hs
      have hFj := hF s.pc hs
      have hq : ∀ x, p[s.pc] = x → p[s.pc]? = some x := fun x hx => by simp [hs, hx]
      have hsz : s.pc < P2.size := by
        generalize p[s.pc] = x at hEj
        cases x with
        | base i => simp only at hEj; exact (Array.getElem?_eq_some_iff.mp hEj).1
        | call _ => obtain ⟨t, ht⟩ := hEj; exact (Array.getElem?_eq_some_iff.mp ht).1
      generalize hx : p[s.pc] = x at hEj hFj
      cases x with
      | base x =>
        simp only at hEj hFj
        have hpc := step_pc_fwd (s := s) x p.size (by cases x <;> simpa using hFj) hs
        have hu : (step2 (.base x) s).pc = (step x s).pc := rfl
        obtain ⟨s3, h3, hN, hend⟩ := ih (step2 (.base x) s) (hIB s x hs (hq _ hx) hI) (by omega) (by omega)
        have hget : P2[s.pc] = .base x := by
          have := Array.getElem?_eq_some_iff.mp hEj
          exact this.2
        refine ⟨s3, Path.go s s3 (by omega) hsz (by rw [hget]; exact h3), StepsN.step s _ s3 ⟨hs, ?_⟩ hN, hend⟩
        rw [hq _ hx]
        rfl
      | call id =>
        simp only at hEj hFj
        obtain ⟨t, ht⟩ := hEj
        obtain ⟨s'', h1, hp, hr0, hm⟩ := hC s.pc hs id t hx ht s hI rfl
        have hget : P2[s.pc] = .bl t := (Array.getElem?_eq_some_iff.mp ht).2
        have hstepN : StepN κ p s s'' := by
          refine ⟨hs, ?_⟩
          rw [hq _ hx]
          exact ⟨hp, hr0, fun k hk => by rw [hm]⟩
        by_cases hend : s''.pc = p.size
        · refine ⟨s'', Path.go s s'' (by omega) hsz (by rw [hget]; exact h1), StepsN.step s s'' s'' hstepN (StepsN.stop s'' (by omega)), hend⟩
        · obtain ⟨s3, h3, hN, hend3⟩ := ih s'' (hIC s s'' id t hs (hq _ hx) ht hI h1 hp hr0 hm) (by omega) (by omega)
          exact ⟨s3, Path.go s s3 (by omega) hsz (by rw [hget]; exact h1.trans hend h3), StepsN.step s s'' s3 hstepN hN, hend3⟩
    · exact ⟨s, Path.here s, StepsN.stop s (by omega), by omega⟩

/-- **呼びを含む関数本体の橋**: 本物の `I2` の本体 `P2`(先頭に `p`)が、呼び先の契約の下で、入口 `s`(`pc = 0`)から本体の終わり `|p|` に
最初に着く状態 `s'`(`CompOk` が作る出口)で `x0 = v` なら、ラベル付けした `P` の神託つきの忠実な実行が、`RelX` で対応する入口から止まって `x0 = v`。 -/
theorem real_call_body_returns (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (Inv : St → Prop) (P2 : Array I2) (p : Array IC) (hE : Embed P2 p) (hF : Fwd p) (hC : CallContract Inv κ P2 p)
    (hIB : ∀ (c : St) x, c.pc < p.size → p[c.pc]? = some (IC.base x) → Inv c → Inv (step x c))
    (hIC : ∀ (c c'' : St) id t, c.pc < p.size → p[c.pc]? = some (IC.call id) → P2[c.pc]? = some (I2.bl t) → Inv c →
      Path P2 p.size (step2 (.bl t) c) c'' → c''.pc = c.pc + 1 → c''.r 0 = κ id (liftF c) → c''.m = c.m → Inv c'')
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (s : St) (hI0 : Inv s) (hs0 : s.pc = 0) (v : SirZT.W) (s' : St) (hreal : Path P2 p.size s s' ∧ s'.pc = p.size ∧ s'.r 0 = v)
    (f : FSt) (hrel : RelX s f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v := by
  obtain ⟨s3, h3, hN, hend⟩ := real_run_collapse Inv κ P2 p hE hF hC hIB hIC p.size s hI0 (by omega) (by omega)
  have heq : s3 = s' := h3.det hend hreal.1 hreal.2.1
  have hv : s3.r 0 = v := by rw [heq]; exact hreal.2.2
  exact call_body_returns κ ar h8 hκ p P hlab D hD hD0 s s3 v hN (by omega) hv hs0 f hrel hf0

/-- 「着く」(`Steps2`)から「最初に着く」(`Path`)へ: `n` 番地に着く実行は、その手前に最初に着く状態を持つ -/
theorem steps2_first_hit {P2 : Array I2} {n : Nat} {s s' : St} (h : Steps2 P2 s s') (hn : s'.pc = n) :
    ∃ s'', Path P2 n s s'' ∧ s''.pc = n ∧ Steps2 P2 s'' s' := by
  induction h with
  | refl s => exact ⟨s, Path.here s, hn, Steps2.refl s⟩
  | step s s2 hlt rest ih =>
    by_cases hs : s.pc = n
    · exact ⟨s, Path.here s, hs, Steps2.step s s2 hlt rest⟩
    · obtain ⟨u, hp, hu, hr⟩ := ih hn
      exact ⟨u, Path.go s u hs hlt hp, hu, hr⟩

/-- 出口の後で `n` 番地に戻って来ても `x0` は変わらない(本体のあとのコードが本体の出口へ戻らない、または戻っても `x0` を保つ) -/
def Stable (P2 : Array I2) (n : Nat) : Prop :=
  ∀ u v : St, Steps2 P2 u v → u.pc = n → v.pc = n → v.r 0 = u.r 0

/-- **`CompOk` の結論の形で受ける版**: 出口 `s'` は「着く」(`Steps2`)だけでよい。`Stable` の下で、最初に着く出口の `x0` も `v` -/
theorem real_call_body_returns' (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (Inv : St → Prop) (P2 : Array I2) (p : Array IC) (hE : Embed P2 p) (hF : Fwd p) (hC : CallContract Inv κ P2 p) (hS : Stable P2 p.size)
    (hIB : ∀ (c : St) x, c.pc < p.size → p[c.pc]? = some (IC.base x) → Inv c → Inv (step x c))
    (hIC : ∀ (c c'' : St) id t, c.pc < p.size → p[c.pc]? = some (IC.call id) → P2[c.pc]? = some (I2.bl t) → Inv c →
      Path P2 p.size (step2 (.bl t) c) c'' → c''.pc = c.pc + 1 → c''.r 0 = κ id (liftF c) → c''.m = c.m → Inv c'')
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (s : St) (hI0 : Inv s) (hs0 : s.pc = 0) (v : SirZT.W) (s' : St) (hreal : Steps2 P2 s s' ∧ s'.pc = p.size ∧ s'.r 0 = v)
    (f : FSt) (hrel : RelX s f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v := by
  obtain ⟨s'', hp, hpc, hs''⟩ := steps2_first_hit hreal.1 hreal.2.1
  refine real_call_body_returns κ ar h8 hκ Inv P2 p hE hF hC hIB hIC P hlab D hD hD0 s hI0 hs0 v s'' ⟨hp, hpc, ?_⟩ f hrel hf0
  rw [← hreal.2.2]; exact (hS s'' s' hs'' hpc hreal.2.1).symm

/-- 「着く」の道が、`n` 番地へは終点でしか着かないなら、`Path` -/
theorem steps2_to_path {P2 : Array I2} {n : Nat} {s s' : St} (h : Steps2 P2 s s')
    (hav : ∀ u, Steps2 P2 s u → Steps2 P2 u s' → u.pc = n → u = s') : Path P2 n s s' := by
  induction h with
  | refl s => exact Path.here s
  | step s s2 hlt rest ih =>
    by_cases hs : s.pc = n
    · have := hav s (Steps2.refl s) (Steps2.step s s2 hlt rest) hs
      rw [← this]; exact Path.here s
    · refine Path.go s s2 hs hlt (ih ?_)
      intro u hu hu2 hun
      exact hav u (Steps2.step s u hlt hu) hu2 hun

/-- **`call1_ok` の `hcall` の形から `CallContract` を作る**: 呼び先の走りが `Steps2` で戻り先に `x0 = κ`・枠不変で戻り、
途中で本体の終わりの番地 `n` に(終点以外では)着かないなら良い。`Inv` は呼びの位置で成り立つ状態の条件(引数のレジスタが符号化された値、など) -/
theorem callContract_of_hcall (Inv : St → Prop) (κ : Nat → FSt → SirZT.W) (P2 : Array I2) (p : Array IC)
    (hcall : ∀ j (h : j < p.size) id t, p[j] = .call id → P2[j]? = some (.bl t) → ∀ s : St, Inv s → s.pc = j →
      ∃ s'', Steps2 P2 (step2 (.bl t) s) s'' ∧ s''.pc = j + 1 ∧ s''.r 0 = κ id (liftF s) ∧ s''.m = s.m ∧
        ∀ u, Steps2 P2 (step2 (.bl t) s) u → Steps2 P2 u s'' → u.pc = p.size → u = s'') :
    CallContract Inv κ P2 p := by
  intro j h id t hx ht s hI hpc
  obtain ⟨s'', h1, h2, h3, h4, h5⟩ := hcall j h id t hx ht s hI hpc
  exact ⟨s'', steps2_to_path h1 h5, h2, h3, h4⟩

/-- 関数 `Φ` の返す値を神託にする: 引数 x0〜x(ar-1) を復号して `Φ` に渡し、符号化して返す -/
def kapPhi (Φ : Nat → List (Option Int) → Option Int) (ar : Nat → Nat) (id : Nat) (f : FSt) : SirZT.W :=
  encode (Φ id ((List.range (ar id)).map (fun k => decode (f.r k))))

theorem kapPhi_argDepA (Φ : Nat → List (Option Int) → Option Int) (ar : Nat → Nat) : ArgDepA ar (kapPhi Φ ar) := by
  intro id f g h
  have hm : (List.range (ar id)).map (fun k => decode (f.r k)) = (List.range (ar id)).map (fun k => decode (g.r k)) := by
    apply List.map_congr_left
    intro k hk
    rw [h k (by simpa using hk)]
  unfold kapPhi
  rw [hm]

theorem Path.toSteps2 {P2 : Array I2} {n : Nat} {s t : St} (h : Path P2 n s t) : Steps2 P2 s t := by
  induction h with
  | here s => exact Steps2.refl s
  | go s t hn hlt _ ih => exact Steps2.step s t hlt ih

/-- **到達可能性を条件にした版**: `Inv` は「入口 `s0` から本物の実行で着く状態」。普通の命令・呼びの後の保存は自動で成り立つので、
残る仮定は「到達可能な呼びの位置の状態で、呼び先が契約どおりに戻ること」(`call1_ok` の `hcall` + 引数が符号化された値であること)だけ。 -/
theorem real_call_body_returns_reach (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (p : Array IC) (hE : Embed P2 p) (hF : Fwd p) (s0 : St)
    (hC : CallContract (fun c => Steps2 P2 s0 c) κ P2 p) (hS : Stable P2 p.size)
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (hs0 : s0.pc = 0) (v : SirZT.W) (s' : St) (hreal : Steps2 P2 s0 s' ∧ s'.pc = p.size ∧ s'.r 0 = v)
    (f : FSt) (hrel : RelX s0 f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v := by
  refine real_call_body_returns' κ ar h8 hκ (fun c => Steps2 P2 s0 c) P2 p hE hF hC hS ?_ ?_ P hlab D hD hD0 s0
    (Steps2.refl s0) hs0 v s' hreal f hrel hf0
  · intro c x hlt hq hI
    have hEj := hE c.pc hlt
    have hx : p[c.pc] = IC.base x := by
      have := Array.getElem?_eq_some_iff.mp hq
      exact this.2
    rw [hx] at hEj
    simp only at hEj
    exact hI.trans (Steps2.go' (.base x) c.pc rfl hEj (Steps2.refl _))
  · intro c c'' id t hlt hq ht hI hp _ _ _
    exact hI.trans (Steps2.go' (.bl t) c.pc rfl ht hp.toSteps2)

end SirZBody
#print axioms SirZBody.real_call_body_returns_reach
