import SirZLoopS
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (T): 関数の骨組みの深さ版(SirZLoopT)

`fcodeG_ok_at`(`enter`・`str`・本体・`leave`・`ret`)の走りを、`StopAt e X0`(終わり番地 `e` にスタック `X0` で着く)に途中で当たらない
`PathS` の道として組み立てる。本体の走りは `PathS` で与えられる(自分への呼びを含む本体では、その中の呼びが `CallContractS` から来る)。
継ぎ目の状態は `enter` の直後〜本体の終わりまでスタックが `X0` より深く、`leave` の直後だけ `X0` に戻るが `pc` は `ret` の番地(`e` ではない)。
-/
namespace SirZBody

theorem PathS.trans {P2 : Array I2} {Stp : St → Prop} {k j : Nat} {s m t : St}
    (h1 : PathS P2 Stp k s m) (h2 : PathS P2 Stp j m t) : PathS P2 Stp (k + j) s t := by
  revert h2
  induction h1 with
  | here s => intro h2; simpa using h2
  | go k s t' hn hlt _ ih =>
    intro h2
    have := PathS.go (k + j) s t hn hlt (by simpa [Nat.add_assoc] using ih h2)
    simpa [Nat.add_right_comm, Nat.add_assoc] using this

/-- 呼びのない命令列 `q` の走り(スタックが `X` のまま)は、`P` に埋め込むと、スタックが `X` の状態では止まらない `Stp` の `PathS` の道になる -/
theorem PathS.embed {q : Array I} {Stp : St → Prop} (X : List ((Nat → SirZAsm.W) × Nat))
    (hns : ∀ u : St, u.stk = X → ¬ Stp u) {a b : St} (h : Steps q a b) (hX : a.stk = X)
    (P : Array I2) (k : Nat)
    (hP : ∀ i (hi : i < q.size), ∃ h : k + i < P.size, P[k + i] = I2.base q[i]) :
    ∃ m, PathS P Stp m { a with pc := a.pc + k } { b with pc := b.pc + k } := by
  induction h with
  | refl s => exact ⟨0, PathS.here _⟩
  | step s s2 h _ ih =>
      obtain ⟨hk, he⟩ := hP s.pc h
      have hk' : s.pc + k < P.size := by simpa [Nat.add_comm] using hk
      have e : P[s.pc + k]'hk' = I2.base q[s.pc] := by
        have : s.pc + k = k + s.pc := Nat.add_comm _ _
        simp only [this]; exact he
      have hX' : (step q[s.pc] s).stk = X := by rw [(step_ls _ _).2]; exact hX
      obtain ⟨m, hm⟩ := ih hX'
      refine ⟨m + 1, PathS.go m _ _ (hns _ (by simpa using hX)) hk' ?_⟩
      simp only [e, step2]
      rw [SirZAsm.step_shift]
      exact hm

theorem cons_ne_self' {α : Type} (x : α) (l : List α) : x :: l ≠ l := by
  intro h
  have := congrArg List.length h
  simp at this

/-- **関数の骨組みの深さ版**: `fcodeG_ok_at` と同じ組み立てを、`StopAt e s.stk` に途中で当たらない `PathS` の道として与える。
本体の走り(`hbody`)も同じ `Stp` の `PathS` で与える。入口 `a ≠ e` と `ret` の番地 `≠ e` が仮定。 -/
theorem fcodeG_ok_at_deep (n : Nat) (B : Array I2) (P : Array I2) (a : Nat)
    (hG : ∀ k x, (fcodeG n B)[k]? = some x → P[a + k]? = some x)
    (R : Nat → Option Int) (res : Option Int) (e : Nat) (he0 : e ≠ a) (he1 : e ≠ a + ((1 + n) + B.size + 1))
    (s : St) (hs : s.pc = a) (hr : ∀ k < n, s.r k = encode (R k))
    (hbody : ∀ sb : St, sb.pc = a + 1 + n → sb.stk = (s.m, s.lr) :: s.stk → (∀ k < n, sb.m k = encode (R k)) →
      (∀ k x, B[k]? = some x → P[a + 1 + n + k]? = some x) →
      ∃ s' m, PathS P (StopAt e s.stk) m sb s' ∧ s'.pc = a + 1 + n + B.size ∧ s'.r 0 = encode res ∧ s'.stk = sb.stk) :
    ∃ s' m, PathS P (StopAt e s.stk) m s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode res ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk := by
  have hdeep : ∀ u : St, u.stk = (s.m, s.lr) :: s.stk → ¬ StopAt e s.stk u := fun u hu h => by
    have h2 := h.2; rw [hu] at h2; exact cons_ne_self' _ _ h2
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s := ⟨_, rfl⟩
  have e1 : s1.pc = a + 1 := by simp [hs1, step2, hs]
  have e1r : s1.r = s.r := by simp [hs1, step2]
  have e1k : s1.stk = (s.m, s.lr) :: s.stk := by simp [hs1, step2]
  have hP0 : P[s.pc]? = some I2.enter := by rw [hs]; simpa using hG 0 _ (fG_enter n B)
  have hlt0 : s.pc < P.size := (Array.getElem?_eq_some_iff.mp hP0).1
  have hget0 : P[s.pc] = I2.enter := (Array.getElem?_eq_some_iff.mp hP0).2
  have p0 : PathS P (StopAt e s.stk) 1 s s1 := by
    refine PathS.go 0 s s1 (fun h => he0 (by rw [← hs]; exact h.1.symm)) hlt0 ?_
    rw [hget0, ← hs1]; exact PathS.here _
  obtain ⟨t, ht, pt, rt, mt1, mt2, lt1, kt1⟩ := pstore_nostr_m n { s1 with pc := 0 } rfl
  obtain ⟨m1, hst⟩ := PathS.embed (Stp := StopAt e s.stk) ((s.m, s.lr) :: s.stk)
    (fun u hu => hdeep u (by exact hu)) ht (by simp [e1k]) P (a + 1) (emb_hP _ _ _ (fun i hi => by
    have := hG _ _ (fG_stores n B i hi)
    simpa [Nat.add_assoc] using this))
  have hs1eq : ({ s1 with pc := 0 + (a + 1) } : St) = s1 := by cases s1; simp_all
  have hst' : PathS P (StopAt e s.stk) m1 s1 { t with pc := t.pc + (a + 1) } := by
    have := hst; simp only [hs1eq] at this ⊢; exact this
  have htpc : ({ t with pc := t.pc + (a + 1) } : St).pc = a + 1 + n := by simp [pt]; omega
  obtain ⟨u, m2, hu, pu, ru, ku⟩ := hbody { t with pc := t.pc + (a + 1) } htpc (by simp [kt1, e1k]) (by
      intro k hk
      show t.m k = _
      rw [mt1 k hk]; show s1.r k = _; rw [e1r]; exact hr k hk)
    (fun k x hk => by
      have := hG _ _ (by
        have hlt : k < B.size := by
          cases Nat.lt_or_ge k B.size with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none h] at hk
        rw [fG_body n B k hlt]; simp [Array.getElem?_eq_getElem hlt] at hk; rw [hk])
      simpa [Nat.add_assoc] using this)
  have hstk : u.stk = (s.m, s.lr) :: s.stk := by simp [ku, kt1, e1k]
  have hu1pc : u.pc = a + ((1 + n) + B.size) := by rw [pu]; omega
  let u2 := step2 I2.leave u
  have hu2 : u2 = { u with pc := u.pc + 1, m := s.m, lr := s.lr, stk := s.stk } := by
    simp [u2, step2, hstk]
  have hL := hG _ _ (fG_leave n B)
  have hltL : u.pc < P.size := by rw [hu1pc]; exact (Array.getElem?_eq_some_iff.mp hL).1
  have hgetL : P[u.pc] = I2.leave := by
    have := (Array.getElem?_eq_some_iff.mp hL).2; simpa [hu1pc] using this
  have hu2pc : u2.pc = a + ((1 + n) + B.size + 1) := by simp [hu2, hu1pc]; omega
  have hR := hG _ _ (fG_ret n B)
  have hltR : u2.pc < P.size := by rw [hu2pc]; exact (Array.getElem?_eq_some_iff.mp hR).1
  have hgetR : P[u2.pc] = I2.ret := by
    have := (Array.getElem?_eq_some_iff.mp hR).2; simpa [hu2pc] using this
  have p3 : PathS P (StopAt e s.stk) 2 u (step2 I2.ret u2) := by
    refine PathS.go 1 u _ (hdeep u hstk) hltL ?_
    rw [hgetL]
    refine PathS.go 0 (step2 I2.leave u) _ (fun h => he1 (by rw [← hu2pc]; exact h.1.symm)) hltR ?_
    rw [hgetR]; exact PathS.here _
  refine ⟨step2 I2.ret u2, 1 + (m1 + (m2 + 2)), p0.trans (hst'.trans (hu.trans p3)) , ?_, ?_, ?_, ?_, ?_⟩
  · simp [step2, hu2]
  · simp [step2, hu2, ru]
  · simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]

end SirZBody
#print axioms SirZBody.fcodeG_ok_at_deep
