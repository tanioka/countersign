import SirZLoopM
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (13): 呼び先の中の呼び(SirZLoopN)

`SirZLoopM` の一般の呼び先に、さらに別の呼び先への `bl` を許す。呼びの後に書き済みなのは `x0`(結果)だけ(他のレジスタ・旗は呼び先が壊す)。
内側の呼び先の契約(`bl` で入ると戻り先に着き、`x0 = κ id`、記憶・スタックは元のまま)を仮定し、標準の状態の走りは `bl` を神託 `κ` で 1 歩に置き換えて定義する(`stepK`)。
-/
namespace SirZBody

/-- 標準の走りの 1 歩: `bl` は神託で置き換える(`x0 = κ id`、他のレジスタ・旗は 0・偽、記憶・スタックは元のまま) -/
def stepK (κ : Nat → FSt → SirZAsm.W) (idOf : Nat → Nat) (b : Nat) : I2 → St → St
  | .bl t, s => { s with r := fun i => if i = 0 then κ (idOf (Int.ofNat (b + s.pc) + t).toNat) (liftF s) else 0,
                         n := false, z := false, v := false, pc := s.pc + 1 }
  | i, s => step2 i s

def execK (κ : Nat → FSt → SirZAsm.W) (idOf : Nat → Nat) (b : Nat) (C : Array I2) : Nat → St → St
  | 0, s => s
  | n + 1, s => execK κ idOf b C n (stepK κ idOf b (C.getD s.pc I2.ret) s)

theorem execK_step (κ : Nat → FSt → SirZAsm.W) (idOf : Nat → Nat) (b : Nat) (C : Array I2) (n : Nat) (s : St) :
    execK κ idOf b C (n + 1) s = execK κ idOf b C n (stepK κ idOf b (C.getD s.pc I2.ret) s) := rfl

/-- 呼び先のコードの検査の意味(呼びを許す版) -/
def CCK (C : Array I2) (D : List (List RL)) (ar : Nat) (b : Nat) (idOf : Nat → Nat) (arIn : Nat → Nat) : Prop :=
  3 ≤ C.size ∧ C.getD 0 I2.ret = I2.enter ∧ C.getD (C.size - 2) I2.ret = I2.leave ∧ C.getD (C.size - 1) I2.ret = I2.ret ∧
  (∀ k ∈ D.getD 0 [], ∃ i, i < ar ∧ k = RL.r i) ∧ RL.r 0 ∈ D.getD (C.size - 2) [] ∧ (∀ k ∈ D.getD 1 [], k ∈ D.getD 0 []) ∧
  ∀ j, 1 ≤ j → j < C.size - 2 →
    (∃ i, C.getD j I2.ret = I2.base i ∧ slotOKI i ∧ (∀ k ∈ rdI i, k ∈ D.getD j []) ∧
      ∀ t ∈ succs2 j i, j < t ∧ t ≤ C.size - 2 ∧ ∀ k ∈ D.getD t [], k ∈ D.getD j [] ∨ k ∈ wrI i) ∨
    (∃ t, C.getD j I2.ret = I2.bl t ∧
      (∀ i, i < arIn (idOf (Int.ofNat (b + j) + t).toNat) → RL.r i ∈ D.getD j []) ∧
      ∀ k ∈ D.getD (j + 1) [], k = RL.r 0)

/-- 走っている途中の対応(呼びを許す版: `lr` は呼びで壊れるので持たない) -/
def InvK (C : Array I2) (D : List (List RL)) (b : Nat) (X Y : List ((Nat → SirZAsm.W) × Nat)) (sn tn : St) : Prop :=
  1 ≤ tn.pc ∧ tn.pc ≤ C.size - 2 ∧ sn.pc = tn.pc + b ∧ (∀ k ∈ D.getD tn.pc [], RegAt sn tn k) ∧
  (∀ k, k ≠ WORLD → sn.m k = tn.m k) ∧ sn.stk = X ∧ tn.stk = Y

theorem inv_step_at (C : Array I2) (D : List (List RL)) (hc3 : 3 ≤ C.size) (P : Array I2) (b : Nat)
    (hP : ∀ i < C.size, P.getD (b + i) I2.ret = C.getD i I2.ret)
    (X : List ((Nat → SirZAsm.W) × Nat)) (L : Nat) (Y : List ((Nat → SirZAsm.W) × Nat)) (L' : Nat) (sn tn : St)
    (hI : Inv C D b X L Y L' sn tn) (hlt : tn.pc < C.size - 2)
    (hj : ∃ i, C.getD tn.pc I2.ret = I2.base i ∧ slotOKI i ∧ (∀ k ∈ rdI i, k ∈ D.getD tn.pc []) ∧
      ∀ t ∈ succs2 tn.pc i, tn.pc < t ∧ t ≤ C.size - 2 ∧ ∀ k ∈ D.getD t [], k ∈ D.getD tn.pc [] ∨ k ∈ wrI i) :
    ∃ i, P.getD sn.pc I2.ret = I2.base i ∧ C.getD tn.pc I2.ret = I2.base i ∧
      Inv C D b X L Y L' (step i sn) (step i tn) ∧ tn.pc < (step i tn).pc := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hI
  obtain ⟨i, hi, hsl, hrd, hsu⟩ := hj
  have hPi : P.getD sn.pc I2.ret = I2.base i := by
    rw [g3, Nat.add_comm]; rw [hP tn.pc (by omega)]; exact hi
  refine ⟨i, hPi, hi, ?_⟩
  have hfs := step_frame i sn
  have hft := step_frame i tn
  have hcases : nbI i = true ∨ (∃ c t, i = I.bc c t) ∨ (∃ t, i = I.b t) := by
    cases i <;> simp [nbI]
  rcases hcases with hnb | ⟨c, t, rfl⟩ | ⟨t, rfl⟩
  · have hs1 := hsu (tn.pc + 1) (by rw [succs_nb i hnb]; simp)
    obtain ⟨e1, e2, e3⟩ := hs1
    obtain ⟨r1, r2⟩ := ag_step i hnb (D.getD tn.pc []) (D.getD (tn.pc + 1) []) hrd e3 hsl sn tn g4 g5
    have p1 := step_pc_nb' i hnb sn
    have p2 := step_pc_nb' i hnb tn
    refine ⟨⟨by omega, by omega, by omega, (by rw [p2]; exact r1), r2, ?_, ?_, ?_, ?_⟩, by omega⟩
    · rw [hfs.1]; exact g6
    · rw [hfs.2]; exact g7
    · rw [hft.1]; exact g8
    · rw [hft.2]; exact g9
  · -- 条件分岐: 旗は書き済みなので両方が同じ側へ進む
    have hfl : ∀ k ∈ FLAGS, RegAt sn tn k := fun k hk => g4 k (hrd k (by simpa [rdI] using hk))
    have hn : sn.n = tn.n := hfl .fn (by simp [FLAGS])
    have hz : sn.z = tn.z := hfl .fz (by simp [FLAGS])
    have hv : sn.v = tn.v := hfl .fv (by simp [FLAGS])
    have hh := holds_agree c sn tn hn hz hv
    have s0 := hsu (tn.pc + 1) (by simp [succs2])
    have s1 := hsu (tn.pc + t) (by simp [succs2])
    by_cases hc : c.holds tn = true
    · have hc' : c.holds sn = true := by rw [hh]; exact hc
      obtain ⟨e1, e2, e3⟩ := s1
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [step, hc, hc'] <;> first | omega | skip
      all_goals first
        | exact fun k hk => by have := e3 k hk; simp [wrI] at this; exact g4 k this
        | exact g5 | exact g6 | exact g7 | exact g8 | exact g9
    · have hc' : ¬ c.holds sn = true := by rw [hh]; exact hc
      obtain ⟨e1, e2, e3⟩ := s0
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [step, hc, hc'] <;> first | omega | skip
      all_goals first
        | exact fun k hk => by have := e3 k hk; simp [wrI] at this; exact g4 k this
        | exact g5 | exact g6 | exact g7 | exact g8 | exact g9
  · have s1 := hsu (tn.pc + t) (by simp [succs2])
    obtain ⟨e1, e2, e3⟩ := s1
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [step] <;> first | omega | skip
    all_goals first
      | exact fun k hk => by have := e3 k hk; simp [wrI] at this; exact g4 k this
      | exact g5 | exact g6 | exact g7 | exact g8 | exact g9



/-- 呼び先の契約(内側): 呼びの位置 `j` の `bl t` に、どの状態 `s`(`pc = b + j`)から入っても、戻り先に着き `x0 = κ id`・記憶・スタックは元のまま -/
def InnerOK (P : Array I2) (C : Array I2) (b : Nat) (κ : Nat → FSt → SirZAsm.W) (idOf : Nat → Nat) : Prop :=
  ∀ j t, C.getD j I2.ret = I2.bl t → ∀ s : St, s.pc = b + j →
    ∃ s'', Steps2 P (step2 (.bl t) s) s'' ∧ s''.pc = s.pc + 1 ∧
      s''.r 0 = κ (idOf (Int.ofNat (b + j) + t).toNat) (liftF s) ∧ s''.m = s.m ∧ s''.stk = s.stk

theorem steps2_one' (P : Array I2) (s : St) (i : I2) (h : s.pc < P.size) (hi : P.getD s.pc I2.ret = i) :
    Steps2 P s (step2 i s) := steps2_one P s i h hi

/-- 1 歩(または内側の呼び 1 つ)の対応 -/
theorem invK_step (C : Array I2) (D : List (List RL)) (ar : Nat) (arIn : Nat → Nat) (b : Nat) (idOf : Nat → Nat)
    (κ : Nat → FSt → SirZAsm.W) (hκ : ∀ id (f g : FSt), (∀ i, i < arIn id → f.r i = g.r i) → κ id f = κ id g)
    (hcc : CCK C D ar b idOf arIn) (P : Array I2) (hP : ∀ i < C.size, P.getD (b + i) I2.ret = C.getD i I2.ret)
    (hsz : b + C.size ≤ P.size) (hin : InnerOK P C b κ idOf)
    (X Y : List ((Nat → SirZAsm.W) × Nat)) (sn tn : St) (hI : InvK C D b X Y sn tn) (hlt : tn.pc < C.size - 2) :
    ∃ sn', Steps2 P sn sn' ∧ InvK C D b X Y sn' (stepK κ idOf b (C.getD tn.pc I2.ret) tn) ∧
      tn.pc < (stepK κ idOf b (C.getD tn.pc I2.ret) tn).pc := by
  obtain ⟨h3, hc0, hcl, hcr, hd0, hdr, hd1, hbody⟩ := hcc
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hI
  rcases hbody tn.pc g1 hlt with hj | ⟨t, hbl, hrd, hD⟩
  · obtain ⟨i, hi, hsl, hrd, hsu⟩ := hj
    obtain ⟨i', hPi, hCi, hI', hgt⟩ := inv_step_at C D h3 P b hP X sn.lr Y tn.lr sn tn
      ⟨g1, g2, g3, g4, g5, g6, rfl, g7, rfl⟩ hlt ⟨i, hi, hsl, hrd, hsu⟩
    have : i' = i := by rw [hi] at hCi; exact (I2.base.inj hCi.symm)
    subst this
    refine ⟨step i' sn, steps2_one P sn _ (by omega) hPi, ?_, ?_⟩
    · rw [hi]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI'
      exact ⟨a1, a2, a3, a4, a5, a6, a8⟩
    · rw [hi]; exact hgt
  · -- 内側の呼び
    obtain ⟨s'', hst, hpc, hr0, hm, hstk⟩ := hin tn.pc t hbl sn (by omega)
    have hPb : P.getD sn.pc I2.ret = I2.bl t := by
      rw [g3, Nat.add_comm, hP tn.pc (by omega)]; exact hbl
    have h1 := steps2_one P sn _ (by omega) hPb
    have hag : κ (idOf (Int.ofNat (b + tn.pc) + t).toNat) (liftF sn) = κ (idOf (Int.ofNat (b + tn.pc) + t).toNat) (liftF tn) :=
      hκ _ _ _ (fun i hi => g4 (RL.r i) (hrd i hi))
    refine ⟨s'', h1.trans hst, ?_, ?_⟩
    · rw [hbl]
      refine ⟨by simp [stepK], by simp [stepK]; omega, by simp [stepK]; omega, ?_, ?_, ?_, ?_⟩
      · intro k hk
        have := hD k hk
        subst this
        simp only [RegAt, stepK]
        have := hr0
        rw [Nat.add_comm tn.pc b] at *
        rw [hr0, hag]; simp
      · intro k hk; rw [hm]; simp [stepK]; exact g5 k hk
      · rw [hstk]; exact g6
      · simp [stepK]; exact g7
    · rw [hbl]; simp [stepK]

/-- 到達: 実際の走りは `Steps2`、標準の走りは `execK` -/
theorem calleeK_reach (C : Array I2) (D : List (List RL)) (ar : Nat) (arIn : Nat → Nat) (b : Nat) (idOf : Nat → Nat)
    (κ : Nat → FSt → SirZAsm.W) (hκ : ∀ id (f g : FSt), (∀ i, i < arIn id → f.r i = g.r i) → κ id f = κ id g)
    (hcc : CCK C D ar b idOf arIn) (P : Array I2) (hP : ∀ i < C.size, P.getD (b + i) I2.ret = C.getD i I2.ret)
    (hsz : b + C.size ≤ P.size) (hin : InnerOK P C b κ idOf)
    (X Y : List ((Nat → SirZAsm.W) × Nat)) :
    ∀ k (sn tn : St), C.size - 2 - tn.pc ≤ k → InvK C D b X Y sn tn →
      ∃ n u, Steps2 P sn u ∧ InvK C D b X Y u (execK κ idOf b C n tn) ∧ (execK κ idOf b C n tn).pc = C.size - 2 ∧
        (∀ i < n, (execK κ idOf b C i tn).pc < C.size - 2) ∧ n + tn.pc ≤ C.size - 2 := by
  intro k
  induction k with
  | zero =>
    intro sn tn hk hI
    have h2 := hI.2.1
    exact ⟨0, sn, Steps2.refl _, hI, by show tn.pc = _; omega, fun i hi => absurd hi (by omega), by omega⟩
  | succ k ih =>
    intro sn tn hk hI
    by_cases hend : tn.pc = C.size - 2
    · exact ⟨0, sn, Steps2.refl _, hI, hend, fun i hi => absurd hi (by omega), by omega⟩
    · have hlt : tn.pc < C.size - 2 := by have := hI.2.1; omega
      obtain ⟨sn', hs, hI', hgt⟩ := invK_step C D ar arIn b idOf κ hκ hcc P hP hsz hin X Y sn tn hI hlt
      obtain ⟨n, u, hu, hn1, hn2, hn4, hn5⟩ := ih sn' _ (by omega) hI'
      refine ⟨n + 1, u, hs.trans hu, ?_, ?_, ?_, by omega⟩
      · rw [execK_step]; exact hn1
      · rw [execK_step]; exact hn2
      · intro j hj
        cases j with
        | zero => exact hlt
        | succ j => rw [execK_step]; exact hn4 j (by omega)

/-- `leave` の手前まで標準の走りをする(`bl` は神託) -/
def runLK (κ : Nat → FSt → SirZAsm.W) (idOf : Nat → Nat) (b : Nat) (C : Array I2) : Nat → St → St
  | 0, s => s
  | n + 1, s => if s.pc = C.size - 2 then s else runLK κ idOf b C n (stepK κ idOf b (C.getD s.pc I2.ret) s)

/-- 内側の呼びを許す呼び先の神託 -/
def κCK (C : Array I2) (ar : Nat) (κ : Nat → FSt → SirZAsm.W) (idOf : Nat → Nat) (b : Nat) (f : FSt) : SirZAsm.W :=
  (runLK κ idOf b C C.size (canon f.r ar)).r 0

theorem κCK_argdep (C : Array I2) (ar : Nat) (κ : Nat → FSt → SirZAsm.W) (idOf : Nat → Nat) (b : Nat) :
    ∀ (f g : FSt), (∀ i, i < ar → f.r i = g.r i) → κCK C ar κ idOf b f = κCK C ar κ idOf b g := by
  intro f g h
  have : canon f.r ar = canon g.r ar := by
    simp only [canon]; congr 1; funext i; by_cases hi : i < ar <;> simp [hi, h i]
  simp [κCK, this]

theorem runLK_exec (κ : Nat → FSt → SirZAsm.W) (idOf : Nat → Nat) (b : Nat) (C : Array I2) :
    ∀ n (t : St) (fuel : Nat), n ≤ fuel → (execK κ idOf b C n t).pc = C.size - 2 →
    (∀ i < n, (execK κ idOf b C i t).pc < C.size - 2) → runLK κ idOf b C fuel t = execK κ idOf b C n t := by
  intro n
  induction n with
  | zero =>
    intro t fuel _ h _
    cases fuel with
    | zero => rfl
    | succ f => show (if t.pc = C.size - 2 then t else _) = t; exact if_pos h
  | succ n ih =>
    intro t fuel hf h hlt
    cases fuel with
    | zero => omega
    | succ f =>
      have h0 : t.pc < C.size - 2 := hlt 0 (by omega)
      simp only [runLK, if_neg (show ¬ t.pc = C.size - 2 by omega)]
      rw [execK_step]
      exact ih _ f (by omega) (by rw [← execK_step]; exact h) (fun i hi => by
        have := hlt (i + 1) (by omega)
        rwa [execK_step] at this)

/-- **内側の呼びを許す呼び先**: 検査 `CCK` が通る呼び先 `C`(`P` の `b` 番地)へ `bl` で入った結果。戻り先に着き、`x0 = κCK`、記憶・スタックは元のまま -/
theorem calleeK_ok (C : Array I2) (D : List (List RL)) (ar : Nat) (arIn : Nat → Nat) (idOf : Nat → Nat)
    (κ : Nat → FSt → SirZAsm.W) (hκ : ∀ id (f g : FSt), (∀ i, i < arIn id → f.r i = g.r i) → κ id f = κ id g)
    (P : Array I2) (b : Nat) (hcc : CCK C D ar b idOf arIn)
    (hP : ∀ i < C.size, P.getD (b + i) I2.ret = C.getD i I2.ret) (hsz : b + C.size ≤ P.size) (hin : InnerOK P C b κ idOf)
    (s : St) (t : Int) (hst : (step2 (.bl t) s).pc = b) :
    ∃ s'', Steps2 P (step2 (.bl t) s) s'' ∧ s''.pc = s.pc + 1 ∧ s''.r 0 = κCK C ar κ idOf b (liftF s) ∧
      s''.m = s.m ∧ s''.stk = s.stk := by
  have hcc0 := hcc
  obtain ⟨h3, hc0, hcl, hcr, hd0, hdr, hd1, hbody⟩ := hcc
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = step2 (.bl t) s := ⟨_, rfl⟩
  have s0pc : s0.pc = b := by rw [hs0]; exact hst
  have s0r : s0.r = s.r := by simp [hs0, step2]
  have s0m : s0.m = s.m := by simp [hs0, step2]
  have s0k : s0.stk = s.stk := by simp [hs0, step2]
  have s0l : s0.lr = s.pc + 1 := by simp [hs0, step2]
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s0 := ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = canon s.r ar := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = step2 I2.enter t0 := ⟨_, rfl⟩
  have s1pc : s1.pc = b + 1 := by simp [hs1, step2, s0pc]
  have t1pc : t1.pc = 1 := by simp [ht1, step2, ht0, canon]
  have hI : InvK C D b ((s.m, s.pc + 1) :: s.stk) t1.stk s1 t1 := by
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, rfl⟩
    · intro k hk
      have hk0 := hd1 k (by rw [t1pc] at hk; exact hk)
      obtain ⟨i, hi, rfl⟩ := hd0 k hk0
      simp [RegAt, hs1, ht1, step2, s0r, ht0, canon, hi]
    · intro k _; simp [hs1, ht1, step2]
    · simp [hs1, step2, s0m, s0k, s0l]
  obtain ⟨n, u, g2, hn1, hn2, hn4, hn5⟩ :=
    calleeK_reach C D ar arIn b idOf κ hκ hcc0 P hP hsz hin _ _ C.size s1 t1 (by omega) hI
  have hPb : P.getD b I2.ret = I2.enter := by simpa using (hP 0 (by omega)).trans hc0
  have g1 : Steps2 P s0 s1 := by
    rw [hs1]; exact steps2_one P s0 I2.enter (by omega) (by rw [s0pc]; exact hPb)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := hn1
  have upc : u.pc = b + (C.size - 2) := by rw [u3, hn2]; omega
  have hPl : P.getD u.pc I2.ret = I2.leave := by rw [upc]; exact (hP (C.size - 2) (by omega)).trans hcl
  have g3 : Steps2 P u (step2 I2.leave u) := steps2_one P u _ (by omega) hPl
  obtain ⟨u2s, hu2s⟩ : ∃ u2s, u2s = step2 I2.leave u := ⟨_, rfl⟩
  have hu2 : u2s = { u with pc := u.pc + 1, m := s.m, lr := s.pc + 1, stk := s.stk } := by
    rw [hu2s]; simp [step2, u6]
  have u2pc : u2s.pc = b + (C.size - 1) := by rw [hu2]; simp [upc]; omega
  have hPr : P.getD u2s.pc I2.ret = I2.ret := by rw [u2pc]; exact (hP (C.size - 1) (by omega)).trans hcr
  have g4 : Steps2 P u2s (step2 I2.ret u2s) := steps2_one P u2s _ (by omega) hPr
  refine ⟨step2 I2.ret u2s, ?_, ?_, ?_, ?_, ?_⟩
  · have g3' : Steps2 P u u2s := by rw [hu2s]; exact g3
    rw [hs0] at g1; exact g1.trans (g2.trans (g3'.trans g4))
  · simp [step2, hu2]
  · have hr0 : u.r 0 = (execK κ idOf b C n t1).r 0 := u4 (RL.r 0) (by rw [hn2]; exact hdr)
    have hk : κCK C ar κ idOf b (liftF s) = (execK κ idOf b C n t1).r 0 := by
      have e1 : execK κ idOf b C (n + 1) t0 = execK κ idOf b C n t1 := by
        rw [execK_step]
        have : C.getD t0.pc I2.ret = I2.enter := by rw [ht0]; exact hc0
        rw [this, ht1]; rfl
      have e2 : runLK κ idOf b C C.size t0 = execK κ idOf b C (n + 1) t0 := by
        refine runLK_exec κ idOf b C (n + 1) t0 C.size (by omega) (by rw [e1]; exact hn2) (fun i hi => ?_)
        cases i with
        | zero => show t0.pc < C.size - 2; rw [ht0]; show 0 < C.size - 2; omega
        | succ j =>
          rw [execK_step]
          have : C.getD t0.pc I2.ret = I2.enter := by rw [ht0]; exact hc0
          rw [this]
          have e : stepK κ idOf b I2.enter t0 = t1 := by rw [ht1]; rfl
          rw [e]; exact hn4 j (by omega)
      have e3 : κCK C ar κ idOf b (liftF s) = (runLK κ idOf b C C.size t0).r 0 := by simp [κCK, liftF, ht0]
      rw [e3, e2, e1]
    rw [hk, ← hr0]; simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]

end SirZBody
