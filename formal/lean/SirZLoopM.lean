import SirZLoopL
open SirZT SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (12): 一般の呼び先(`x0` だけを読む前向き分岐のコード)の神託(SirZLoopM)

呼び先 `C`(`enter`・本体・`leave`・`ret`)が「入口で `x0` しか読まない前向き分岐だけの本体」であることを検査器 `calleeChk` で確かめれば、
実際の呼び出し状態(他のレジスタ・旗・記憶は何でもよい)から走った結果と、`x0` だけから作った標準の状態を走らせた結果が合う。
神託 `κC C f` は標準の状態を走らせた結果とし、`ArgDepA` は構成から出る。手書きの `pK_run`・`pG_run` を一般にしたもの。
-/
namespace SirZBody

/-- 1 歩は `pc` の値に依らない(`pc` 以外の欄) -/
theorem step_fields (i : I) (hnb : nbI i = true) (s : St) (x : Nat) :
    (step i { s with pc := x }).r = (step i s).r ∧ (step i { s with pc := x }).m = (step i s).m ∧
    (step i { s with pc := x }).n = (step i s).n ∧ (step i { s with pc := x }).z = (step i s).z ∧
    (step i { s with pc := x }).v = (step i s).v ∧ (step i { s with pc := x }).iovf = (step i s).iovf := by
  cases i
  case ccmpVc a => by_cases h1 : s.v = true <;> simp [step, h1, St.flagsSub]
  case ccmpEq a => by_cases h2 : s.z = true <;> simp [step, h2, St.flagsSub]
  all_goals first | (exfalso; simp [nbI] at hnb; done) | (simp [step, St.set, St.flagsSub, holds_pc])

/-- 分岐でない命令の 1 歩の一致(`pc` は別の値でよい) -/
theorem ag_step (i : I) (hnb : nbI i = true) (Dj Dq : List RL) (hrd : ∀ k ∈ rdI i, k ∈ Dj)
    (hwr : ∀ k ∈ Dq, k ∈ Dj ∨ k ∈ wrI i) (hsl : slotOKI i) (s t : St) (hr : ∀ k ∈ Dj, RegAt s t k)
    (hm : ∀ k, k ≠ WORLD → s.m k = t.m k) :
    (∀ k ∈ Dq, RegAt (step i s) (step i t) k) ∧ (∀ k, k ≠ WORLD → (step i s).m k = (step i t).m k) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := step_fields i hnb s t.pc
  have := step_agree i hnb Dj Dq hrd hwr hsl { s with pc := t.pc } t (fun k hk => by
    have := hr k hk; cases k <;> simpa [RegAt] using this) (fun k hk => by simpa using hm k hk) rfl
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have h := this.1 k hk
    cases k <;> simp_all [RegAt]
  · have h := this.2.1 k hk
    rw [← a2]; exact h

/-- 命令の行き先(`bc`・`b` は相対) -/
def succs2 (j : Nat) : I → List Nat
  | .bc _ t => [j + 1, j + t]
  | .b t => [j + t]
  | .bvsC => [j + 1, j + 2]
  | _ => [j + 1]

def slotB (i : I) : Bool := match i with
  | .str _ k => k != WORLD
  | .ldr _ k => k != WORLD
  | _ => true

/-- 呼び先のコードの検査の意味: `enter`・(前向き分岐だけの `I` の列)・`leave`・`ret`。入口で書き済みなのは `x0` だけ -/
def CC (C : Array I2) (D : List (List RL)) (ar : Nat) : Prop :=
  3 ≤ C.size ∧ C.getD 0 I2.ret = I2.enter ∧ C.getD (C.size - 2) I2.ret = I2.leave ∧ C.getD (C.size - 1) I2.ret = I2.ret ∧
  (∀ k ∈ D.getD 0 [], ∃ i, i < ar ∧ k = RL.r i) ∧ RL.r 0 ∈ D.getD (C.size - 2) [] ∧ (∀ k ∈ D.getD 1 [], k ∈ D.getD 0 []) ∧
  ∀ j, 1 ≤ j → j < C.size - 2 → ∃ i, C.getD j I2.ret = I2.base i ∧ slotOKI i ∧ (∀ k ∈ rdI i, k ∈ D.getD j []) ∧
    ∀ t ∈ succs2 j i, j < t ∧ t ≤ C.size - 2 ∧ ∀ k ∈ D.getD t [], k ∈ D.getD j [] ∨ k ∈ wrI i

def calleeChk (C : Array I2) (D : List (List RL)) (ar : Nat) : Bool :=
  decide (3 ≤ C.size) && decide (C.getD 0 I2.ret = I2.enter) && decide (C.getD (C.size - 2) I2.ret = I2.leave) &&
  decide (C.getD (C.size - 1) I2.ret = I2.ret) && (D.getD 0 []).all (fun k => (List.range ar).any (fun i => decide (k = RL.r i))) &&
  (D.getD (C.size - 2) []).contains (RL.r 0) && (D.getD 1 []).all (fun k => (D.getD 0 []).contains k) &&
  (List.range (C.size - 2)).all (fun j => decide (j = 0) ||
    match C.getD j I2.ret with
    | .base i => (rdI i).all (fun k => (D.getD j []).contains k) && slotB i &&
        (succs2 j i).all (fun t => decide (j < t) && decide (t ≤ C.size - 2) &&
          (D.getD t []).all (fun k => (D.getD j []).contains k || (wrI i).contains k))
    | _ => false)

theorem calleeChk_sound (C : Array I2) (D : List (List RL)) (ar : Nat) (h : calleeChk C D ar = true) : CC C D ar := by
  simp only [calleeChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem, List.mem_range] at h
  obtain ⟨hA, h8⟩ := h
  obtain ⟨hB, h7⟩ := hA
  obtain ⟨hC, h6⟩ := hB
  obtain ⟨hD, h5⟩ := hC
  obtain ⟨hE, h4⟩ := hD
  obtain ⟨hF, h3⟩ := hE
  obtain ⟨h1, h2⟩ := hF
  refine ⟨h1, h2, h3, h4, fun k hk => by have := h5 k hk; simpa using this, h6, fun k hk => h7 k hk, fun j hj1 hj2 => ?_⟩
  have := h8 j hj2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h0 | this
  · omega
  · revert this
    cases hx : C.getD j I2.ret with
    | base i =>
      intro this
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq, Bool.or_eq_true] at this
      obtain ⟨⟨a1, a2⟩, a3⟩ := this
      refine ⟨i, rfl, ?_, fun k hk => a1 k hk, fun t ht => ?_⟩
      · cases i <;> simp [slotB, slotOKI] at a2 ⊢ <;> exact a2
      · obtain ⟨⟨b1, b2⟩, b3⟩ := a3 t ht
        exact ⟨b1, b2, b3⟩
    | _ => intro this; simp at this

theorem step_frame (i : I) (s : St) : (step i s).stk = s.stk ∧ (step i s).lr = s.lr := by
  cases i <;> simp [step, St.set, St.flagsSub] <;> split <;> simp

theorem step_pc_nb' (i : I) (hnb : nbI i = true) (s : St) : (step i s).pc = s.pc + 1 := by
  cases i
  case ccmpVc a => by_cases h1 : s.v = true <;> simp [step, h1, St.flagsSub]
  case ccmpEq a => by_cases h2 : s.z = true <;> simp [step, h2, St.flagsSub]
  all_goals first | (exfalso; simp [nbI] at hnb; done) | (simp [step, St.set, St.flagsSub])

theorem succs_nb (i : I) (hnb : nbI i = true) (j : Nat) : succs2 j i = [j + 1] := by
  cases i <;> first | (exfalso; simp [nbI] at hnb; done) | (simp [succs2])

/-- 走っている途中の対応: 実際の状態 `sn`(`P` の `b` 番地から)と標準の状態 `tn`(`C` の 0 番地から) -/
def Inv (C : Array I2) (D : List (List RL)) (b : Nat) (X : List ((Nat → SirZT.W) × Nat)) (L : Nat)
    (Y : List ((Nat → SirZT.W) × Nat)) (L' : Nat) (sn tn : St) : Prop :=
  1 ≤ tn.pc ∧ tn.pc ≤ C.size - 2 ∧ sn.pc = tn.pc + b ∧ (∀ k ∈ D.getD tn.pc [], RegAt sn tn k) ∧
  (∀ k, k ≠ WORLD → sn.m k = tn.m k) ∧ sn.stk = X ∧ sn.lr = L ∧ tn.stk = Y ∧ tn.lr = L'

theorem inv_step (C : Array I2) (D : List (List RL)) (ar : Nat) (hcc : CC C D ar) (P : Array I2) (b : Nat)
    (hP : ∀ i < C.size, P.getD (b + i) I2.ret = C.getD i I2.ret)
    (X : List ((Nat → SirZT.W) × Nat)) (L : Nat) (Y : List ((Nat → SirZT.W) × Nat)) (L' : Nat) (sn tn : St)
    (hI : Inv C D b X L Y L' sn tn) (hlt : tn.pc < C.size - 2) :
    ∃ i, P.getD sn.pc I2.ret = I2.base i ∧ C.getD tn.pc I2.ret = I2.base i ∧
      Inv C D b X L Y L' (step i sn) (step i tn) ∧ tn.pc < (step i tn).pc := by
  obtain ⟨h3, hc0, hcl, hcr, hd0, hdr, hd1, hbody⟩ := hcc
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hI
  obtain ⟨i, hi, hsl, hrd, hsu⟩ := hbody tn.pc g1 hlt
  have hPi : P.getD sn.pc I2.ret = I2.base i := by
    rw [g3, Nat.add_comm]; rw [hP tn.pc (by omega)]; exact hi
  refine ⟨i, hPi, hi, ?_⟩
  have hfs := step_frame i sn
  have hft := step_frame i tn
  have hcases : nbI i = true ∨ (∃ c t, i = I.bc c t) ∨ (∃ t, i = I.b t) ∨ i = I.bvsC := by
    cases i <;> simp [nbI]
  rcases hcases with hnb | ⟨c, t, rfl⟩ | ⟨t, rfl⟩ | rfl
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
  · -- 溢れの冷たい道: V は書き済みなので両方が同じ側へ進む。取られれば両方が x0・x12・x13・印に同じ値を書く
    have hv : sn.v = tn.v := by simpa [RegAt] using g4 .fv (hrd .fv (by simp [rdI, FLAGS]))
    by_cases hc : tn.v = true
    · have hc' : sn.v = true := by rw [hv]; exact hc
      obtain ⟨e1, e2, e3⟩ := hsu (tn.pc + 2) (by simp [succs2])
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [step, hc, hc'] <;> first | omega | skip
      all_goals first
        | exact fun k hk => by
            have h0 := g4 k (by have := e3 k hk; simpa [wrI] using this)
            cases k <;> simp [RegAt, St.set] at h0 ⊢ <;> simp [h0]
        | exact g5 | exact g6 | exact g7 | exact g8 | exact g9
    · have hc' : ¬ sn.v = true := by rw [hv]; exact hc
      obtain ⟨e1, e2, e3⟩ := hsu (tn.pc + 1) (by simp [succs2])
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [step, hc, hc'] <;> first | omega | skip
      all_goals first
        | exact fun k hk => by
            have h0 := g4 k (by have := e3 k hk; simpa [wrI] using this)
            cases k <;> simp_all [RegAt]
        | exact g5 | exact g6 | exact g7 | exact g8 | exact g9

theorem callee_reach (C : Array I2) (D : List (List RL)) (ar : Nat) (hcc : CC C D ar) (P : Array I2) (b : Nat)
    (hP : ∀ i < C.size, P.getD (b + i) I2.ret = C.getD i I2.ret)
    (X : List ((Nat → SirZT.W) × Nat)) (L : Nat) (Y : List ((Nat → SirZT.W) × Nat)) (L' : Nat) :
    ∀ k (sn tn : St), C.size - 2 - tn.pc ≤ k → Inv C D b X L Y L' sn tn →
      ∃ n, Inv C D b X L Y L' (exec P n sn) (exec C n tn) ∧ (exec C n tn).pc = C.size - 2 ∧
        (∀ i < n, (exec P i sn).pc < b + C.size) ∧ (∀ i < n, (exec C i tn).pc < C.size - 2) ∧ n + tn.pc ≤ C.size - 2 := by
  intro k
  induction k with
  | zero =>
    intro sn tn hk hI
    have h2 := hI.2.1
    exact ⟨0, hI, by show tn.pc = _; omega, fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega), by omega⟩
  | succ k ih =>
    intro sn tn hk hI
    by_cases hend : tn.pc = C.size - 2
    · exact ⟨0, hI, hend, fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega), by omega⟩
    · have hlt : tn.pc < C.size - 2 := by have := hI.2.1; omega
      obtain ⟨i, hPi, hCi, hI', hgt⟩ := inv_step C D ar hcc P b hP X L Y L' sn tn hI hlt
      obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := ih (step i sn) (step i tn) (by omega) hI'
      refine ⟨n + 1, ?_, ?_, ?_, ?_, by omega⟩
      · rw [exec_step P n sn (I2.base i) hPi, exec_step C n tn (I2.base i) hCi]; exact hn1
      · rw [exec_step C n tn (I2.base i) hCi]; exact hn2
      · intro j hj
        cases j with
        | zero =>
          have h3 := hI.2.2.1; have h2 := hI.2.1; have := hcc.1
          show sn.pc < _; omega
        | succ j => rw [exec_step P j sn (I2.base i) hPi]; exact hn3 j (by omega)
      · intro j hj
        cases j with
        | zero => exact hlt
        | succ j => rw [exec_step C j tn (I2.base i) hCi]; exact hn4 j (by omega)

/-- 標準の入口の状態: `x0` だけを持つ(他のレジスタ・旗・記憶は 0・偽、積んだフレームも無い) -/
def canon (f : Nat → SirZT.W) (ar : Nat) : St :=
  { r := fun i => if i < ar then f i else 0, m := fun _ => 0, z := false, n := false, v := false, pc := 0, lr := 0, stk := [] }

/-- `leave` の手前(`pc = size - 2`)まで走らせる -/
def runL (C : Array I2) : Nat → St → St
  | 0, s => s
  | n + 1, s => if s.pc = C.size - 2 then s else runL C n (step2 (C.getD s.pc I2.ret) s)

/-- 一般の呼び先の神託: 標準の状態から `leave` の手前まで走らせたときの `x0`。`x0` だけの関数なので `ArgDepA` は構成から出る -/
def κC (C : Array I2) (ar : Nat) (f : FSt) : SirZT.W := (runL C C.size (canon f.r ar)).r 0

theorem κC_argdep (C : Array I2) (ar : Nat) : ∀ (f g : FSt), (∀ i, i < ar → f.r i = g.r i) → κC C ar f = κC C ar g := by
  intro f g h
  have : canon f.r ar = canon g.r ar := by
    simp only [canon]; congr 1; funext i; by_cases hi : i < ar <;> simp [hi, h i]
  simp [κC, this]

theorem runL_exec (C : Array I2) : ∀ n (t : St) (fuel : Nat), n ≤ fuel → (exec C n t).pc = C.size - 2 →
    (∀ i < n, (exec C i t).pc < C.size - 2) → runL C fuel t = exec C n t := by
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
      simp only [runL, if_neg (show ¬ t.pc = C.size - 2 by omega)]
      rw [exec_step C n t _ rfl]
      exact ih _ f (by omega) (by rw [← exec_step C n t _ rfl]; exact h) (fun i hi => by
        have := hlt (i + 1) (by omega)
        rwa [exec_step C i t _ rfl] at this)

theorem steps2_one (P : Array I2) (s : St) (i : I2) (h : s.pc < P.size) (hi : P.getD s.pc I2.ret = i) :
    Steps2 P s (step2 i s) := by
  have : P[s.pc] = i := by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h] using hi
  exact Steps2.go i h this (Steps2.refl _)

/-- **一般の呼び先**: 検査 `calleeChk` が通る呼び先 `C`(`P` の `b` 番地)へ `bl` で入った結果。戻り先に着き、`x0 = κC C`、記憶は元のまま。
他のレジスタ・旗・記憶は何でもよい。 -/
theorem calleeA_ok (C : Array I2) (D : List (List RL)) (ar : Nat) (hchk : calleeChk C D ar = true) (P : Array I2) (b : Nat)
    (hP : ∀ i < C.size, P.getD (b + i) I2.ret = C.getD i I2.ret) (hsz : b + C.size ≤ P.size)
    (s : St) (t : Int) (hst : (step2 (.bl t) s).pc = b) :
    ∃ s'', Steps2 P (step2 (.bl t) s) s'' ∧ s''.pc = s.pc + 1 ∧ s''.r 0 = κC C ar (liftF s) ∧ s''.m = s.m ∧ s''.stk = s.stk := by
  have hcc := calleeChk_sound C D ar hchk
  obtain ⟨h3, hc0, hcl, hcr, hd0, hdr, hd1, hbody⟩ := hcc
  have hcc' : CC C D ar := ⟨h3, hc0, hcl, hcr, hd0, hdr, hd1, hbody⟩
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
  have hI : Inv C D b ((s.m, s.pc + 1) :: s.stk) (s.pc + 1) t1.stk t1.lr s1 t1 := by
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · intro k hk
      have hk0 := hd1 k (by rw [t1pc] at hk; exact hk)
      obtain ⟨i, hi, rfl⟩ := hd0 k hk0
      simp [RegAt, hs1, ht1, step2, s0r, ht0, canon, hi]
    · intro k _; simp [hs1, ht1, step2]
    · simp [hs1, step2, s0m, s0k, s0l]
    · simp [hs1, step2, s0l]
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := callee_reach C D ar hcc' P b hP _ _ _ _ C.size s1 t1 (by omega) hI
  have hPb : P.getD b I2.ret = I2.enter := by simpa using (hP 0 (by omega)).trans hc0
  have g1 : Steps2 P s0 s1 := by
    rw [hs1]; exact steps2_one P s0 I2.enter (by omega) (by rw [s0pc]; exact hPb)
  have g2 : Steps2 P s1 (exec P n s1) := steps2_exec P n s1 (fun i hi => by have := hn3 i hi; omega)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := hn1
  obtain ⟨u, hu⟩ : ∃ u, u = exec P n s1 := ⟨_, rfl⟩
  rw [← hu] at g2 u3 u4 u5 u6 u7
  have upc : u.pc = b + (C.size - 2) := by rw [u3, hn2]; omega
  have hPl : P.getD u.pc I2.ret = I2.leave := by rw [upc]; exact (hP (C.size - 2) (by omega)).trans hcl
  have g3 : Steps2 P u (step2 I2.leave u) := steps2_one P u _ (by omega) hPl
  obtain ⟨u2s, hu2s⟩ : ∃ u2s, u2s = step2 I2.leave u := ⟨_, rfl⟩
  have hu2 : u2s = { u with pc := u.pc + 1, m := s.m, lr := s.pc + 1, stk := s.stk } := by
    rw [hu2s]; simp [step2, u6, u7]
  have u2pc : u2s.pc = b + (C.size - 1) := by rw [hu2]; simp [upc]; omega
  have hPr : P.getD u2s.pc I2.ret = I2.ret := by rw [u2pc]; exact (hP (C.size - 1) (by omega)).trans hcr
  have g4 : Steps2 P u2s (step2 I2.ret u2s) := steps2_one P u2s _ (by omega) hPr
  refine ⟨step2 I2.ret u2s, ?_, ?_, ?_, ?_, ?_⟩
  · have g3' : Steps2 P u u2s := by rw [hu2s]; exact g3
    rw [hs0] at g1; exact g1.trans (g2.trans (g3'.trans g4))
  · simp [step2, hu2]
  · have hr0 : u.r 0 = (exec C n t1).r 0 := u4 (RL.r 0) (by rw [hn2]; exact hdr)
    have hk : κC C ar (liftF s) = (exec C n t1).r 0 := by
      have e1 : exec C (n + 1) t0 = exec C n t1 := by
        rw [exec_step C n t0 I2.enter (by rw [ht0]; exact hc0), ← ht1]
      have e2 : runL C C.size t0 = exec C (n + 1) t0 := by
        refine runL_exec C (n + 1) t0 C.size (by omega) (by rw [e1]; exact hn2) (fun i hi => ?_)
        cases i with
        | zero => show t0.pc < C.size - 2; rw [ht0]; show 0 < C.size - 2; omega
        | succ j => rw [exec_step C j t0 I2.enter (by rw [ht0]; exact hc0), ← ht1]; exact hn4 j (by omega)
      have e3 : κC C ar (liftF s) = (runL C C.size t0).r 0 := by simp [κC, liftF, ht0]
      rw [e3, e2, e1]
    rw [hk, ← hr0]; simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]

/-- `fcG`(`p > 0`、11 命令)の証明書: 位置ごとの書き済みの場所 -/
def DG : List (List RL) :=
  [[.r 0], [.r 0], [.r 0], [.r 0, .r 9], [.r 0, .r 9, .r 10], [.r 0, .r 9, .r 10, .fn, .fz, .fv],
   [.r 0, .r 9, .r 10, .fn, .fz, .fv], [.r 0, .r 9, .r 10, .fn, .fz, .fv], [.r 0, .r 9, .r 10, .fn, .fz, .fv], [.r 0], [], []]

theorem fcG_chk : calleeChk fcG DG 1 = true := by decide +kernel

def κ6 : Nat → FSt → SirZT.W := fun _ f => κC fcG 1 f

def callPosOK6 (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call id)), some (.bl t) =>
        decide (id = 0) && decide (t = -((14 + j : Nat) : Int)) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

/-- **実例**: 分岐を持つ呼び先(`p > 0` なら `p`、でなければ niche。11 命令に `bc le`)を呼ぶ末尾呼びループ -/
theorem loop_example6 : ∃ g, HaltsK κ6 itemsEx5 f05 g ∧ g.r 0 = encode (LΦ Φ5 cEx vEx asEx5 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := ex5_reach
  have hs : (toLCs idOf5 14 bodyEx5).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idOf5 14 bodyEx5 with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsEx5 q = true := by
    have : (match toLCs idOf5 14 bodyEx5 with | some q => labOKbL itemsEx5 q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idOf5 14 bodyEx5 with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOK6 q bodyEx5 = true := by
    have : (match toLCs idOf5 14 bodyEx5 with | some q => callPosOK6 q bodyEx5 | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyEx5.size := by
    have : (match toLCs idOf5 14 bodyEx5 with | some q => decide (q.size = bodyEx5.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2Ex5.size = 14 + q.size := by rw [hsz, P2Ex5_size]
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyEx5[j]? = some (.bl t) ∧
      (id = 0 ∧ t = -((14 + j : Nat) : Int)) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyEx5[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, ⟨this.1.1, this.1.2⟩, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2Ex5 (14 + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex5[14 + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex5 s05 s → s.pc = 14 + j →
      ∃ s'', Steps2 P2Ex5 (step2 (.bl t) s) s'' ∧ s''.pc = 14 + j + 1 ∧ s''.r 0 = κ6 id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, ⟨_, ht⟩, _⟩ := hcp j h id he
    have hP' : P2Ex5[14 + j]? = some (.bl t') := by
      have hs' : (fcG ++ #[I2.ret, I2.ret, I2.ret]).size = 14 := by simp [fcG_size]
      simp only [P2Ex5, Array.getElem?_append, hs']
      rw [if_neg (by omega)]
      simpa using hb
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    have hst : (step2 (.bl t) s).pc = 0 := by
      show (Int.ofNat s.pc + t).toNat = 0
      rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
    obtain ⟨s'', a1, a2, a3, a4, -⟩ := calleeA_ok fcG DG 1 fcG_chk P2Ex5 0 (fun i hi => P2Ex5_getD_G i (by rw [fcG_size] at hi; exact hi)) (by rw [hP2, fcG_size]; omega) s t hst
    exact ⟨s'', a1, by rw [a2, hpc], by simpa [κ6] using a3, a4⟩
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex5[14 + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex5 s05 s → s.pc = 14 + j →
      ∀ s'', Steps2 P2Ex5 (step2 (.bl t) s) s'' → s''.pc = 14 + j + 1 →
      ∀ u, Steps2 P2Ex5 (step2 (.bl t) s) u → Steps2 P2Ex5 u s'' → u.pc = 14 + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2Ex5 14 q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk' κ6 (fun _ => 1) (fun _ => by decide)
    (fun id f g h => by simpa [κ6] using κC_argdep fcG 1 f g h) P2Ex5 14 q
    (embedL_of_toLCs idOf5 P2Ex5 bodyEx5 14 q hq hG_Ex5) hF s05 hcall hav hS itemsEx5 hL (autoDL q) hD.1 hD.2 (by simp [s05]) _ s'
    ⟨h1, by omega, h3⟩ f05 ?_ rfl
  simp [RelX, relS, s05, f05]

#print axioms loop_example6

/-- 呼び先のコードの証明書を自動で作る: 入口は `[x0]`、前向きだけの分岐の上で合流は共通部分(`autoD` の呼び先版) -/
def autoDC (C : Array I2) (ar : Nat) : List (List RL) :=
  let n := C.size - 2
  let init : Array (Option (List RL)) := (Array.replicate (C.size + 1) none).set! 0 (some ((List.range ar).map RL.r))
  let fin := (List.range n).foldl (fun acc j =>
    match acc[j]! with
    | none => acc
    | some Dj =>
      let (out, ts) := match C.getD j I2.ret with
        | .base i => (Dj ++ wrI i, succs2 j i)
        | _ => (Dj, [j + 1])
      ts.foldl (fun acc t =>
        let t' := min t n
        match acc[t']! with
        | none => acc.set! t' (some out)
        | some d => acc.set! t' (some (interL d out))) acc) init
  fin.toList.map (fun o => o.getD [])

theorem fcG_auto : calleeChk fcG (autoDC fcG 1) 1 = true := by decide +kernel

/-- 自動の証明書が、いろいろな形の呼び先(直線・分岐あり・入れ子)で検査を通る -/
example : calleeChk (fcode novR 1 (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.lit 1))) (autoDC (fcode novR 1 (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.lit 1))) 1) 1 = true := by decide +kernel
example : calleeChk (fcode novR 1 (SirZT.E.op .sub (SirZT.E.var 0) (SirZT.E.lit 1))) (autoDC (fcode novR 1 (SirZT.E.op .sub (SirZT.E.var 0) (SirZT.E.lit 1))) 1) 1 = true := by decide +kernel
example : calleeChk (fcode novR 1 (SirZT.E.op .add (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.lit 1)) (SirZT.E.lit 2))) (autoDC (fcode novR 1 (SirZT.E.op .add (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.lit 1)) (SirZT.E.lit 2))) 1) 1 = true := by decide +kernel
example : calleeChk (fcode novR 1 (SirZT.E.op .mul (SirZT.E.var 0) (SirZT.E.lit 2))) (autoDC (fcode novR 1 (SirZT.E.op .mul (SirZT.E.var 0) (SirZT.E.lit 2))) 1) 1 = true := by decide +kernel
example : calleeChk (fcode novR 1 (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.var 0))) (autoDC (fcode novR 1 (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.var 0))) 1) 1 = true := by decide +kernel
example : calleeChk (fcode novR 1 (SirZT.E.cmp .le (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.lit 1)) (SirZT.E.lit 5))) (autoDC (fcode novR 1 (SirZT.E.cmp .le (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.lit 1)) (SirZT.E.lit 5))) 1) 1 = true := by decide +kernel
/-- 2 引数の呼び先は、入口を `x0` だけとして検査すると通らず(`x1` を読む)、入口を `x0`・`x1` とすれば通る -/
example : calleeChk (fcode novR 2 (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.var 1))) (autoDC (fcode novR 2 (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.var 1))) 1) 1 = false := by decide +kernel
example : calleeChk (fcode novR 2 (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.var 1))) (autoDC (fcode novR 2 (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.var 1))) 2) 2 = true := by decide +kernel

/-- **実例(2 引数の呼び先)**: `g (x - 1) (f x y)`、`f p q = p + q`。呼び先は入口で `x0`・`x1` を読む -/
def fcP : Array I2 := fcode novR 2 (SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.var 1))
theorem fcP_size : fcP.size = 12 := by decide +kernel
theorem fcP_chk : calleeChk fcP (autoDC fcP 2) 2 = true := by decide +kernel

def asEx7 : List SirZT.E := [SirZT.E.op .sub (SirZT.E.var 0) (SirZT.E.lit 1), SirZT.E.call2 0 (SirZT.E.var 0) (SirZT.E.var 1)]
def tgt7 : Nat → Nat := fun _ => 0
def bodyP : SirZT.E := SirZT.E.op .add (SirZT.E.var 0) (SirZT.E.var 1)
def body7 : Nat → SirZT.E := fun _ => bodyP
def Φ7 : Nat → List (Option Int) → Option Int := leafΦ body7
def idOf7 : Nat → Nat := fun _ => 0
def κ7 : Nat → FSt → SirZT.W := fun _ f => κC fcP 2 f
def bodyEx7 : Array I2 := loopCode novR tgt7 cEx vEx asEx7 15
def P2Ex7 : Array I2 := fcP ++ #[I2.ret, I2.ret, I2.ret] ++ bodyEx7
def s07 : St := { r := fun _ => 0, m := fun j => encode (ρEx j), z := false, n := false, v := false, pc := 15, lr := 0, stk := [] }
def f07 : FSt := { r := s07.r, m := s07.m, n := false, z := false, c := false, v := false, pc := 0 }
def itemsEx7 : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 7, .ins (emb (I.ldr 0 1)), .bL 36, .lab 7, .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 14, .ins (emb (I.mov 0 9)), .lab 14, .ins (emb (I.str 0 2)), .ins (emb (I.ldr 0 0)), .ins (emb (I.str 0 3)), .ins (emb (I.ldr 0 1)), .ins (emb (I.str 0 4)), .ins (emb (I.ldr 0 3)), .ins (emb (I.ldr 1 4)), .ins (FI.call 0), .ins (emb (I.str 0 3)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 35, .ins (emb (I.ldr 9 3)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 35, .ins (emb (I.ldr 9 2)), .ins (emb (I.str 9 0)), .ins (emb (I.ldr 9 3)), .ins (emb (I.str 9 1)), .bL 1, .lab 35, .ins (emb (I.movz 0)), .lab 36]

theorem P2Ex7_size : P2Ex7.size = 15 + bodyEx7.size := by simp [P2Ex7, fcP_size]; omega

theorem P2Ex7_getD_G (i : Nat) (hi : i < 12) : P2Ex7.getD (0 + i) I2.ret = fcP.getD i I2.ret := by
  have hi' : i < fcP.size := by rw [fcP_size]; exact hi
  have e : P2Ex7[0 + i]? = fcP[i]? := by
    simp only [P2Ex7, Nat.zero_add]
    rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left hi']
  simp only [Array.getD_eq_getD_getElem?, e]

theorem hG_Ex7 : ∀ k x, bodyEx7[k]? = some x → P2Ex7[15 + k]? = some x := by
  intro k x h
  have hs : (fcP ++ #[I2.ret, I2.ret, I2.ret]).size = 15 := by simp [fcP_size]
  have e1 : P2Ex7[15 + k]? = bodyEx7[k]? := by
    simp only [P2Ex7, Array.getElem?_append, hs]
    rw [if_neg (by omega)]
    simp
  rw [e1]; exact h

theorem hb_7 : ∀ f : Nat, (body7 f).lits ∧ (body7 f).maxVar ≤ (fun _ => 2) f := by
  intro f; simp [body7, bodyP, E.lits, E.maxVar, M]

theorem hP_7 : ∀ (f : Nat) k x, (fcode novR ((fun _ => 2) f) (body7 f))[k]? = some x → P2Ex7[tgt7 f + k]? = some x := by
  intro f k x h
  simp only [body7, tgt7, Nat.zero_add] at h ⊢
  have hk : k < fcP.size := by
    have := (Array.getElem?_eq_some_iff.mp h).1; simpa [fcP, bodyP] using this
  have h' : fcP[k]? = some x := h
  simp only [P2Ex7]
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left hk]; exact h'

theorem ex7_ldom : LDom Φ7 (fun _ _ => True) cEx vEx asEx7 3 ρEx := by
  simp (config := {decide := true}) [LDom, vEx, asEx7, Term, ρEx, sem2, envOf, sem, arith, arithInt, clamp, Φ7, leafΦ, body7, bodyP, callSem, cmpSem, CmpOp.holds]

theorem ex7_reach : ∃ s', Steps2 P2Ex7 s07 s' ∧ s'.pc = 15 + bodyEx7.size ∧
    s'.r 0 = encode (LΦ Φ7 cEx vEx asEx7 3 ρEx) := by
  obtain ⟨s', h1, h2, h3, _⟩ := loop_ok novR Φ7 (fun _ _ => True)
    (leafΦ_inR body7 (fun f => (hb_7 f).1)) novR_sound (novR_sound2 _) tgt7 (fun _ => 2) P2Ex7
    (hcall_leaf novR (fun _ _ => True) novR_sound body7 (fun _ => 2) tgt7 P2Ex7 hb_7 hP_7)
    cEx vEx asEx7 (by simp [cEx, Cn.lits, E.lits, M]) (by simp [cEx, Cn.maxVar, E.maxVar, asEx7])
    (by simp [vEx, E.lits2, E.arOk, E.maxVar, asEx7])
    (by intro x hx; simp [asEx7] at hx; rcases hx with rfl | rfl <;> simp [E.lits2, E.arOk, E.maxVar, asEx7, M]) 15 hG_Ex7
    3 ρEx (fun j z hz => by simp [ρEx] at hz; subst hz; split <;> simp [M]) (fun j => ⟨_, rfl⟩) s07 ex7_ldom rfl
    (fun j hj => by simp [s07])
  exact ⟨s', h1, h2, h3⟩

def callPosOK7 (q : Array LC) (c : Array I2) : Bool :=
  (List.range q.size).all (fun j => match q[j]?, c[j]? with
    | some (.ic (.call id)), some (.bl t) =>
        decide (id = 0) && decide (t = -((15 + j : Nat) : Int)) && decide (j + 1 < q.size)
    | some (.ic (.call _)), _ => false
    | _, _ => true)

/-- **実例**: 分岐を持つ呼び先(`p > 0` なら `p`、でなければ niche。11 命令に `bc le`)を呼ぶ末尾呼びループ -/
theorem loop_example7 : ∃ g, HaltsK κ7 itemsEx7 f07 g ∧ g.r 0 = encode (LΦ Φ7 cEx vEx asEx7 3 ρEx) := by
  obtain ⟨s', h1, h2, h3⟩ := ex7_reach
  have hs : (toLCs idOf7 15 bodyEx7).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idOf7 15 bodyEx7 with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsEx7 q = true := by
    have : (match toLCs idOf7 15 bodyEx7 with | some q => labOKbL itemsEx7 q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 2) q = true := by
    have : (match toLCs idOf7 15 bodyEx7 with | some q => dacFinalbL (fun _ => 2) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hC : callPosOK7 q bodyEx7 = true := by
    have : (match toLCs idOf7 15 bodyEx7 with | some q => callPosOK7 q bodyEx7 | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyEx7.size := by
    have : (match toLCs idOf7 15 bodyEx7 with | some q => decide (q.size = bodyEx7.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  have hP2 : P2Ex7.size = 15 + q.size := by rw [hsz, P2Ex7_size]
  have hcp : ∀ j (h : j < q.size) id, q[j] = .ic (.call id) → ∃ t, bodyEx7[j]? = some (.bl t) ∧
      (id = 0 ∧ t = -((15 + j : Nat) : Int)) ∧ j + 1 < q.size := by
    intro j h id he
    have := (List.all_eq_true.mp hC) j (List.mem_range.mpr h)
    rw [Array.getElem?_eq_getElem h, he] at this
    cases hb : bodyEx7[j]? with
    | none => rw [hb] at this; simp at this
    | some x =>
      rw [hb] at this
      cases x <;> simp at this
      case bl t => exact ⟨t, rfl, ⟨this.1.1, this.1.2⟩, this.2⟩
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hS : Stable P2Ex7 (15 + q.size) := by
    intro u v huv hu hv
    cases huv with
    | refl => rfl
    | step _ _ hlt _ => exact absurd hlt (by omega)
  have hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex7[15 + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex7 s07 s → s.pc = 15 + j →
      ∃ s'', Steps2 P2Ex7 (step2 (.bl t) s) s'' ∧ s''.pc = 15 + j + 1 ∧ s''.r 0 = κ7 id (liftF s) ∧ s''.m = s.m := by
    intro j h id t he hP s _ hpc
    obtain ⟨t', hb, ⟨_, ht⟩, _⟩ := hcp j h id he
    have hP' : P2Ex7[15 + j]? = some (.bl t') := by
      have hs' : (fcP ++ #[I2.ret, I2.ret, I2.ret]).size = 15 := by simp [fcP_size]
      simp only [P2Ex7, Array.getElem?_append, hs']
      rw [if_neg (by omega)]
      simpa using hb
    have : t = t' := by rw [hP'] at hP; simpa using hP.symm
    subst this
    have hst : (step2 (.bl t) s).pc = 0 := by
      show (Int.ofNat s.pc + t).toNat = 0
      rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
    obtain ⟨s'', a1, a2, a3, a4, -⟩ := calleeA_ok fcP (autoDC fcP 2) 2 fcP_chk P2Ex7 0 (fun i hi => P2Ex7_getD_G i (by rw [fcP_size] at hi; exact hi)) (by rw [hP2, fcP_size]; omega) s t hst
    exact ⟨s'', a1, by rw [a2, hpc], by simpa [κ7] using a3, a4⟩
  have hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2Ex7[15 + j]? = some (.bl t) → ∀ s : St, Steps2 P2Ex7 s07 s → s.pc = 15 + j →
      ∀ s'', Steps2 P2Ex7 (step2 (.bl t) s) s'' → s''.pc = 15 + j + 1 →
      ∀ u, Steps2 P2Ex7 (step2 (.bl t) s) u → Steps2 P2Ex7 u s'' → u.pc = 15 + q.size → u = s'' := by
    intro j h id t he _ s _ _ s'' _ hpc2 u _ hu hupc
    obtain ⟨_, _, _, hj⟩ := hcp j h id he
    exact hav_of_size P2Ex7 15 q.size j hP2 hj s'' hpc2 u hu hupc
  refine loop_real_chk' κ7 (fun _ => 2) (fun _ => by decide)
    (fun id f g h => by simpa [κ7] using κC_argdep fcP 2 f g h) P2Ex7 15 q
    (embedL_of_toLCs idOf7 P2Ex7 bodyEx7 15 q hq hG_Ex7) hF s07 hcall hav hS itemsEx7 hL (autoDL q) hD.1 hD.2 (by simp [s07]) _ s'
    ⟨h1, by omega, h3⟩ f07 ?_ rfl
  simp [RelX, relS, s07, f07]

#print axioms loop_example7

end SirZBody
