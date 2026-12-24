import SirZPeep
open SirZT SirZF

/-!
# 生存解析の健全性(M2)

覗き穴の定理(`SirZPeep.lean`)は「レジスタ A だけが違う(`DEqEx A`)」までを示した。
A がこのあと読まれないなら、そのあとの実行で A の違いは観測に出ない。これを、
プログラム全体(分岐あり)の実行 `frun` に対して示す。

`a` が死んでいることは、pc の集合 `S` の証明書(`Cert`)で言う:
`S` の各 pc の命令は `a` を読まず、`a` を書くか、すべての行き先が `S` の中(か、プログラムの外で `a` が出力でない)。
`sign_peep.py` の `_dead_after` が辿る pc の集合がそのまま証明書になる(循環があっても、その上で読まれなければ良い)。
-/
namespace SirZF

/-- 実行(`SirZT.run` と同じ: pc が終わりに着いたら止まる) -/
def frun (p : Array FI) : Nat → FSt → FSt
  | 0, s => s
  | n + 1, s => if h : s.pc < p.size then frun p n (fstep p[s.pc] s) else s

/-- 命令 `i`(pc = k)の次の pc -/
def FI.Succ : FI → Nat → Nat → Prop
  | .bc _ t, k, k' => k' = k + t ∨ k' = k + 1
  | .b t, k, k' => k' = k + t
  | .bvsC, k, k' => k' = k + 2 ∨ k' = k + 1
  | _, k, k' => k' = k + 1

/-- 必ず書く(`bvsC` は旗しだいで書くので含めない) -/
def FI.mwr : FI → Nat → Bool
  | .bvsC, _ => false
  | .strF, _ => false
  | i, a => i.wr a

theorem fstep_succ (i : FI) (f : FSt) : i.Succ f.pc (fstep i f).pc := by
  cases i <;> simp [FI.Succ, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd]
  all_goals (try (split <;> simp))

/-- 旗と A 以外が同じなら、分岐の向きも同じ(pc が同じなら、次の pc も同じ) -/
theorem fstep_pc_eq (i : FI) (a : Nat) (f g : FSt) (h : DEqEx a f g) (hp : f.pc = g.pc) :
    (fstep i f).pc = (fstep i g).pc := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hc : ∀ c : FCond, c.holds f = c.holds g := by intro c; simp [FCond.holds, h3, h4, h5, h6]
  cases i <;> simp [fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd, hp, hc, h6]
  all_goals (try (split <;> simp))

/-- A を読まず A を書く命令は、A だけが違う 2 つの状態を同じ状態にする -/
theorem step_wr_eq (i : FI) (a : Nat) (hr : i.rd a = false) (hw : i.mwr a = true) (f g : FSt)
    (h : DEqEx a f g) (hp : f.pc = g.pc) : fstep i f = fstep i g := by
  have hnb : i ≠ .bvsC := by rintro rfl; simp [FI.mwr] at hw
  have hns : i ≠ .strF := by rintro rfl; simp [FI.mwr] at hw
  replace hw : i.wr a = true := by cases i <;> simp_all [FI.mwr]

  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hc : ∀ c : FCond, c.holds f = c.holds g := by intro c; simp [FCond.holds, h3, h4, h5, h6]
  cases i
  case bvsC => exact absurd rfl hnb
  case strF => exact absurd rfl hns
  case minG =>
    have hw' : a = 12 ∨ a = 13 := by simpa [FI.wr] using hw
    simp only [fstep, FSt.set]
    have hr' : (fun i => if i = 13 then MG13 else if i = 12 then MG12 else f.r i) = (fun i => if i = 13 then MG13 else if i = 12 then MG12 else g.r i) := by
      funext i
      by_cases e13 : i = 13
      · simp [e13]
      · by_cases e12 : i = 12
        · simp [e12]
        · simp [e13, e12, h1 i (by omega)]
    cases f; cases g; simp_all
  case call id =>
    have hr8 : 8 ≤ a := by simpa [FI.rd] using hr
    have ha19 : a < 19 := by simpa [FI.wr] using hw
    have hcm := callmix_eq id f g (fun k hk => h1 k (by omega)) (by rw [h2])
    have hr' : (fun x => if x < 19 then callmix id f + BitVec.ofNat 64 x else f.r x) = fun x => if x < 19 then callmix id g + BitVec.ofNat 64 x else g.r x := by
      funext x
      by_cases hl : x < 19
      · simp [hl, hcm]
      · simp [hl, h1 x (by omega)]
    simp [fstep, FSt.flagsSub, hcm, h2, h7, hp]
    funext x
    by_cases hl : x < 19
    · simp [hl]
    · simp [hl, h1 x (by omega)]
  all_goals (try simp only [FI.wr, FI.rd, beq_eq_false_iff_ne, ne_eq, Bool.or_eq_false_iff, beq_iff_eq] at hw hr)
  all_goals (try (exfalso; simp_all; done))
  all_goals (try obtain rfl := hw)
  all_goals (simp only [fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd, FSt.mk.injEq, h2, h3, h4, h5, h6, h7, hp, and_true, true_and])
  all_goals (try (simp_all))
  all_goals (try (funext x; split <;> simp_all))
  all_goals (try (refine ⟨?_, ?_⟩ <;> (try (funext x; split <;> simp_all))))

/-- 出力として観測するもの: 出力レジスタ(`L`)と枠 -/
def ObsEq (L : Nat → Prop) (f g : FSt) : Prop := (∀ x, L x → f.r x = g.r x) ∧ f.m = g.m

/-- 「`a` はこのあと読まれない」の証明書 `S`(pc の集合)。
`S` の各 pc の命令は `a` を読まず、`a` を書くか、すべての行き先が `S` の中(か、プログラムの外で `a` が出力でない)。 -/
def Cert (p : Array FI) (a : Nat) (L : Nat → Prop) (S : Nat → Prop) : Prop :=
  ∀ k, S k → ∃ h : k < p.size, p[k].rd a = false ∧
    (p[k].mwr a = true ∨ ∀ k', p[k].Succ k k' → S k' ∨ (p.size ≤ k' ∧ ¬ L a))

def LInv (p : Array FI) (a : Nat) (L : Nat → Prop) (S : Nat → Prop) (f g : FSt) : Prop :=
  f.pc = g.pc ∧ ((DEqEx a f g ∧ (S f.pc ∨ (p.size ≤ f.pc ∧ ¬ L a))) ∨ f = g)

theorem live_sound (p : Array FI) (a : Nat) (L S : Nat → Prop) (hc : Cert p a L S) :
    ∀ n f g, LInv p a L S f g → LInv p a L S (frun p n f) (frun p n g) := by
  intro n
  induction n with
  | zero => intro f g h; exact h
  | succ n ih =>
    intro f g h
    obtain ⟨hp, hcase⟩ := h
    simp only [frun]
    by_cases hlt : f.pc < p.size
    · have hlt' : g.pc < p.size := hp ▸ hlt
      simp only [hlt, hlt', dite_true]
      apply ih
      rcases hcase with ⟨hd, hS⟩ | heq
      · have hS' : S f.pc := by
          rcases hS with hS | ⟨hge, _⟩
          · exact hS
          · exact absurd hlt (by omega)
        obtain ⟨hk, hrd, hw⟩ := hc _ hS'
        have hpg : p[g.pc] = p[f.pc] := by simp [hp]
        rw [hpg]
        refine ⟨fstep_pc_eq _ a f g hd hp, ?_⟩
        rcases hw with hw | hw
        · right; exact step_wr_eq _ a hrd hw f g hd hp
        · left
          refine ⟨step_deqex _ a hrd f g hd, ?_⟩
          exact hw _ (fstep_succ _ f)
      · subst heq
        exact ⟨rfl, Or.inr rfl⟩
    · have hlt' : ¬ g.pc < p.size := hp ▸ hlt
      simp only [hlt, hlt', dite_false]
      exact ⟨hp, hcase⟩

/-- 止まったとき(pc がプログラムの外)、出力は同じ -/
theorem live_obs (p : Array FI) (a : Nat) (L S : Nat → Prop) (hc : Cert p a L S) (n : Nat) (f g : FSt)
    (h : LInv p a L S f g) (hend : p.size ≤ (frun p n f).pc) : ObsEq L (frun p n f) (frun p n g) := by
  obtain ⟨hp, hcase⟩ := live_sound p a L S hc n f g h
  rcases hcase with ⟨⟨h1, h2, _⟩, hS | ⟨_, hL⟩⟩ | heq
  · obtain ⟨hk, _⟩ := hc _ hS
    exact absurd hk (by omega)
  · refine ⟨fun x hx => h1 x ?_, h2⟩
    intro e; subst e; exact hL hx
  · rw [heq]; exact ⟨fun _ _ => rfl, rfl⟩

end SirZF
