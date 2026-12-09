import SirZLoopT
import SirZLoopM
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (U): 一般の呼び先の深さ版(SirZLoopU)

`calleeA_ok`(検査 `calleeChk` が通る呼び先へ `bl` で入って戻る)の走りを、`StopAt e s.stk` に途中で当たらない `PathS` の道として与える。
呼び先の本体の走りの状態はすべて、積んだ枠の分だけスタックが深い。入口 `b ≠ e`・`leave` の次の番地 `b + |C| - 1 ≠ e` が仮定。
-/
namespace SirZBody

/-- 呼び先の本体の走り(`exec`)は、各状態でスタックが `X` のままなので、`X` では止まらない `Stp` の `PathS` の道になる -/
theorem callee_path (C : Array I2) (D : List (List RL)) (ar : Nat) (hcc : CC C D ar) (P : Array I2) (b : Nat)
    (hP : ∀ i < C.size, P.getD (b + i) I2.ret = C.getD i I2.ret) (hsz : b + C.size ≤ P.size)
    (X : List ((Nat → SirZAsm.W) × Nat)) (L : Nat) (Y : List ((Nat → SirZAsm.W) × Nat)) (L' : Nat)
    (Stp : St → Prop) (hns : ∀ u : St, u.stk = X → ¬ Stp u) :
    ∀ n (sn tn : St), (∀ i < n, (exec C i tn).pc < C.size - 2) → Inv C D b X L Y L' sn tn →
      ∃ m, PathS P Stp m sn (exec P n sn) := by
  intro n
  induction n with
  | zero => intro sn tn _ _; exact ⟨0, PathS.here _⟩
  | succ n ih =>
    intro sn tn hlt hI
    have hlt0 : tn.pc < C.size - 2 := hlt 0 (by omega)
    obtain ⟨i, hPi, hCi, hI', hgt⟩ := inv_step C D ar hcc P b hP X L Y L' sn tn hI hlt0
    have hpc : sn.pc < P.size := by
      have h1 := hI.2.1; have h2 := hI.2.2.1; have := hcc.1; omega
    have hget : P[sn.pc] = I2.base i := by
      have : P.getD sn.pc I2.ret = P[sn.pc] := by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpc]
      rw [← this]; exact hPi
    obtain ⟨m, hm⟩ := ih (step i sn) (step i tn) (fun j hj => by
      have := hlt (j + 1) (by omega)
      rwa [exec_step C j tn (I2.base i) hCi] at this) hI'
    refine ⟨m + 1, PathS.go m sn _ (hns _ hI.2.2.2.2.2.1) hpc ?_⟩
    rw [hget, exec_step P n sn (I2.base i) hPi]
    exact hm

/-- **一般の呼び先(深さ版)**: `calleeA_ok` と同じ結論を、`StopAt e s.stk` に途中で当たらない `PathS` の道として。 -/
theorem calleeA_ok_deep (C : Array I2) (D : List (List RL)) (ar : Nat) (hchk : calleeChk C D ar = true) (P : Array I2) (b : Nat)
    (hP : ∀ i < C.size, P.getD (b + i) I2.ret = C.getD i I2.ret) (hsz : b + C.size ≤ P.size)
    (s : St) (t : Int) (hst : (step2 (.bl t) s).pc = b) (e : Nat) (he0 : e ≠ b) (he1 : e ≠ b + (C.size - 1)) :
    ∃ s'' m, PathS P (StopAt e s.stk) m (step2 (.bl t) s) s'' ∧ s''.pc = s.pc + 1 ∧ s''.r 0 = κC C ar (liftF s) ∧
      s''.m = s.m ∧ s''.stk = s.stk := by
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
  have hdeep : ∀ u : St, u.stk = (s.m, s.pc + 1) :: s.stk → ¬ StopAt e s.stk u := fun u hu h => by
    have h2 := h.2; rw [hu] at h2; exact cons_ne_self' _ _ h2
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := callee_reach C D ar hcc' P b hP _ _ _ _ C.size s1 t1 (by omega) hI
  obtain ⟨m1, hm1⟩ := callee_path C D ar hcc' P b hP hsz _ _ _ _ (StopAt e s.stk) hdeep n s1 t1 hn4 hI
  have hPb : P.getD b I2.ret = I2.enter := by simpa using (hP 0 (by omega)).trans hc0
  have hltb : s0.pc < P.size := by rw [s0pc]; omega
  have hgetb : P[s0.pc] = I2.enter := by
    have : P.getD s0.pc I2.ret = P[s0.pc] := by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltb]
    rw [← this, s0pc]; exact hPb
  have p1 : PathS P (StopAt e s.stk) (m1 + 1) s0 (exec P n s1) := by
    refine PathS.go m1 s0 _ (fun (h : StopAt e s.stk s0) => he0 (by rw [← s0pc]; exact h.1.symm)) hltb ?_
    rw [hgetb, ← hs1]; exact hm1
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := hn1
  obtain ⟨u, hu⟩ : ∃ u, u = exec P n s1 := ⟨_, rfl⟩
  rw [← hu] at p1 u3 u4 u5 u6 u7
  have upc : u.pc = b + (C.size - 2) := by rw [u3, hn2]; omega
  have hPl : P.getD u.pc I2.ret = I2.leave := by rw [upc]; exact (hP (C.size - 2) (by omega)).trans hcl
  obtain ⟨u2s, hu2s⟩ : ∃ u2s, u2s = step2 I2.leave u := ⟨_, rfl⟩
  have hu2 : u2s = { u with pc := u.pc + 1, m := s.m, lr := s.pc + 1, stk := s.stk } := by
    rw [hu2s]; simp [step2, u6, u7]
  have u2pc : u2s.pc = b + (C.size - 1) := by rw [hu2]; simp [upc]; omega
  have hPr : P.getD u2s.pc I2.ret = I2.ret := by rw [u2pc]; exact (hP (C.size - 1) (by omega)).trans hcr
  have hltu : u.pc < P.size := by rw [upc]; omega
  have hgetu : P[u.pc] = I2.leave := by
    have : P.getD u.pc I2.ret = P[u.pc] := by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltu]
    rw [← this]; exact hPl
  have hltr : u2s.pc < P.size := by rw [u2pc]; omega
  have hgetr : P[u2s.pc] = I2.ret := by
    have : P.getD u2s.pc I2.ret = P[u2s.pc] := by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltr]
    rw [← this]; exact hPr
  have p3 : PathS P (StopAt e s.stk) 2 u (step2 I2.ret u2s) := by
    refine PathS.go 1 u _ (hdeep u u6) hltu ?_
    rw [hgetu, ← hu2s]
    refine PathS.go 0 u2s _ (fun (h : StopAt e s.stk u2s) => he1 (by rw [← u2pc]; exact h.1.symm)) hltr ?_
    rw [hgetr]; exact PathS.here _
  refine ⟨step2 I2.ret u2s, (m1 + 1) + 2, by rw [← hs0]; exact p1.trans p3, ?_, ?_, ?_, ?_⟩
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

end SirZBody
#print axioms SirZBody.calleeA_ok_deep
