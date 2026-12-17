import SirZArgT
open SirZAsm SirZArgS

/-!
# 9 個以上の引数を受け取る呼び先(項目 3・段階 4e(a))

呼び先がスタック引数を読む命令 `I2.ldo d j`(`ldr xd, [x29,#frame+8j]` = 呼び元の出力引数領域 `out j`)を足した(`SirZAsm`)。
呼び先の入口は `fcodeG 8 (ldoCode k ++ 本体)`: `enter`・`str x0..x7`・(`ldo x9, j; str x9, 枠(8+j)` を j < k について)・本体・`leave`・`ret`。
`fcodeG_ok_atO` は `fcodeG_ok_at` に「出力引数領域が入口から変わらない」を足した複製で、`calleeS_ok` が `hcallB` の形の結論を与える。
-/

/-- 9 個目以降のスタック引数を、枠の `8+j` に取り込む列: `ldo x9, j; str x9, (8+j)` -/
def ldoCode : Nat → Array I2
  | 0 => #[]
  | k + 1 => ldoCode k ++ #[I2.ldo 9 k, I2.base (I.str 9 (8 + k))]

theorem ldoCode_size (k : Nat) : (ldoCode k).size = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ldoCode, ih]; omega

theorem ldoCode_prefix (k i : Nat) (x : I2) (h : (ldoCode k)[i]? = some x) : (ldoCode (k + 1))[i]? = some x := by
  have : i < (ldoCode k).size := by
    cases Nat.lt_or_ge i (ldoCode k).size with
    | inl h => exact h
    | inr h' => simp [Array.getElem?_eq_none h'] at h
  simp only [ldoCode]; rw [Array.getElem?_append_left this]; exact h

theorem ldoCode_ok (P : Array I2) (b : Nat) (k : Nat)
    (hG : ∀ i x, (ldoCode k)[i]? = some x → P[b + i]? = some x) (s : St) (hs : s.pc = b) :
    ∃ t, Steps2 P s t ∧ t.pc = b + 2 * k ∧ (∀ i < k, t.m (8 + i) = s.out i) ∧
      (∀ j, (j < 8 ∨ 8 + k ≤ j) → t.m j = s.m j) ∧ t.out = s.out ∧ t.lr = s.lr ∧ t.stk = s.stk := by
  induction k with
  | zero => exact ⟨s, Steps2.refl _, by simp [hs], by simp, by simp, rfl, rfl, rfl⟩
  | succ k ih =>
      obtain ⟨t, ht, pt, m1, m2, o1, l1, k1⟩ := ih (fun i x h => hG i x (ldoCode_prefix k i x h))
      have g0 : (ldoCode (k + 1))[2 * k]? = some (I2.ldo 9 k) := by
        simp only [ldoCode]; rw [Array.getElem?_append_right (by rw [ldoCode_size]; omega)]
        rw [ldoCode_size]; simp
      have g1 : (ldoCode (k + 1))[2 * k + 1]? = some (I2.base (I.str 9 (8 + k))) := by
        simp only [ldoCode]; rw [Array.getElem?_append_right (by rw [ldoCode_size]; omega)]
        rw [ldoCode_size]; simp [show 2 * k + 1 - 2 * k = 1 by omega]
      let t1 := step2 (I2.ldo 9 k) t
      have p1 : t1.pc = b + 2 * k + 1 := by simp [t1, step2, pt]
      have r1 : t1.r 9 = t.out k := by simp [t1, step2]
      let t2 := step2 (I2.base (I.str 9 (8 + k))) t1
      have s1 : Steps2 P t t1 := Steps2.go' _ (b + 2 * k) pt (by simpa using hG _ _ g0) (Steps2.refl _)
      have s2 : Steps2 P t1 t2 := Steps2.go' _ (b + 2 * k + 1) p1 (by simpa [Nat.add_assoc] using hG _ _ g1) (Steps2.refl _)
      refine ⟨t2, ht.trans (s1.trans s2), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [t2, step2, step, t1, pt]; omega
      · intro i hi
        by_cases hik : i = k
        · subst hik; simp [t2, step2, step, t1, r1, o1]
        · simp [t2, step2, step, t1, hik]; exact m1 i (by omega)
      · intro j hj
        simp [t2, step2, step, t1, show j ≠ 8 + k by omega]; exact m2 j (by omega)
      · simp [t2, step2, step, t1, o1]
      · simp [t2, step2, step, t1, l1]
      · simp [t2, step2, step, t1, k1]

/-- `pstore_nostr_m` に「出力引数領域が変わらない」を足した複製 -/
theorem pstore_nostr_mo (n : Nat) (t : St) (ht : t.pc = 0) :
    ∃ t', Steps (pstore n) t t' ∧ t'.pc = n ∧ t'.r = t.r ∧ (∀ k < n, t'.m k = t.r k) ∧ (∀ j, n ≤ j → t'.m j = t.m j)
      ∧ t'.lr = t.lr ∧ t'.stk = t.stk ∧ t'.out = t.out := by
  induction n with
  | zero => exact ⟨t, Steps.refl t, ht, rfl, by simp, by simp, rfl, rfl, rfl⟩
  | succ n ih =>
      obtain ⟨t1, h1, p1, r1, m1, o1, l1, k1, u1⟩ := ih
      let t2 : St := step (I.str n n) { t1 with pc := 0 }
      have h2 : Steps (pstore n ++ #[I.str n n]) t { t2 with pc := (pstore n ++ #[I.str n n]).size } :=
        Steps.append' h1 (by rw [p1, pstore_size]) (single _ _ rfl) (by simp [t2, step])
      refine ⟨{ t2 with pc := (pstore n ++ #[I.str n n]).size }, by simpa [pstore] using h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [pstore_size]
      · simp [t2, step, r1]
      · intro k hk
        show t2.m k = _
        by_cases hkn : k = n
        · subst hkn; simp [t2, step, r1]
        · simp [t2, step, hkn]; rw [m1 k (by omega)]
      · intro j hj
        show t2.m j = _
        have : j ≠ n := by omega
        simp [t2, step, this]; exact o1 j (by omega)
      · simp [t2, step, l1]
      · simp [t2, step, k1]
      · simp [t2, step, u1]

/-- `fcodeG_ok_at` に出力引数領域 `o` が入口から本体まで変わらないことを足した複製 -/
theorem fcodeG_ok_atO (n : Nat) (B : Array I2) (P : Array I2) (a : Nat)
    (hG : ∀ k x, (fcodeG n B)[k]? = some x → P[a + k]? = some x)
    (R : Nat → Option Int) (res : Option Int) (o : Nat → W)
    (hbody : ∀ s : St, s.pc = a + 1 + n → s.out = o → (∀ k < n, s.m k = encode (R k)) →
      (∀ k x, B[k]? = some x → P[a + 1 + n + k]? = some x) →
      ∃ s', Steps2 P s s' ∧ s'.pc = a + 1 + n + B.size ∧ s'.r 0 = encode res ∧ s'.stk = s.stk)
    (s : St) (hs : s.pc = a) (ho : s.out = o) (hr : ∀ k < n, s.r k = encode (R k)) :
    ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode res ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk := by
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s := ⟨_, rfl⟩
  have e1 : s1.pc = a + 1 := by simp [hs1, step2, hs]
  have e1r : s1.r = s.r := by simp [hs1, step2]
  have e1k : s1.stk = (s.m, s.lr) :: s.stk := by simp [hs1, step2]
  have g1 : Steps2 P s s1 := by
    rw [hs1]; exact Steps2.go' I2.enter a hs (by simpa using hG 0 _ (fG_enter n B)) (Steps2.refl _)
  obtain ⟨t, ht, pt, rt, mt1, mt2, lt1, kt1, ut1⟩ := pstore_nostr_mo n { s1 with pc := 0 } rfl
  have hst := Steps2.embed ht P (a + 1) (emb_hP _ _ _ (fun i hi => by
    have := hG _ _ (fG_stores n B i hi)
    simpa [Nat.add_assoc] using this))
  have hs1eq : ({ s1 with pc := 0 + (a + 1) } : St) = s1 := by cases s1; simp_all
  have hst' : Steps2 P s1 { t with pc := t.pc + (a + 1) } := by
    have := hst; simp only [hs1eq] at this ⊢; exact this
  have htpc : ({ t with pc := t.pc + (a + 1) } : St).pc = a + 1 + n := by simp [pt]; omega
  obtain ⟨u, hu, pu, ru, ku⟩ := hbody { t with pc := t.pc + (a + 1) } htpc (by simp [ut1, hs1, step2, ho]) (by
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
  have g3 : Steps2 P u u2 :=
    Steps2.go' I2.leave _ hu1pc (hG _ _ (fG_leave n B)) (Steps2.refl _)
  have hu2pc : u2.pc = a + ((1 + n) + B.size + 1) := by simp [hu2, hu1pc]; omega
  have g4 : Steps2 P u2 (step2 I2.ret u2) :=
    Steps2.go' I2.ret _ hu2pc (hG _ _ (fG_ret n B)) (Steps2.refl _)
  refine ⟨step2 I2.ret u2, g1.trans (hst'.trans (hu.trans (g3.trans g4))), ?_, ?_, ?_, ?_, ?_⟩
  · simp [step2, hu2]
  · simp [step2, hu2, ru]
  · simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]

/-- 9 個以上の引数(`8 + k` 個)を受け取る呼び先の入口: `fcodeG 8 (ldoCode k ++ B)` が `hcallB` の形の結論を与える。
x0..x7 の値と `s.out j`(j < k)から、枠の `0..8+k-1` に引数がそろった状態で本体 `B` が始まる。 -/
theorem calleeS_ok (k : Nat) (B : Array I2) (P : Array I2) (a : Nat)
    (hG : ∀ i x, (fcodeG 8 (ldoCode k ++ B))[i]? = some x → P[a + i]? = some x)
    (R : Nat → Option Int) (res : Option Int)
    (hbody : ∀ t : St, t.pc = a + 1 + 8 + 2 * k → (∀ i < 8 + k, t.m i = encode (R i)) →
      (∀ i x, B[i]? = some x → P[a + 1 + 8 + 2 * k + i]? = some x) →
      ∃ s', Steps2 P t s' ∧ s'.pc = a + 1 + 8 + 2 * k + B.size ∧ s'.r 0 = encode res ∧ s'.stk = t.stk)
    (s : St) (hs : s.pc = a) (hr : ∀ i < 8, s.r i = encode (R i))
    (ho : ∀ j < k, s.out j = encode (R (8 + j))) :
    ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode res ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  refine fcodeG_ok_atO 8 (ldoCode k ++ B) P a hG R res s.out ?_ s hs rfl hr
  intro t ht hout hm hB
  have hsz : (ldoCode k).size = 2 * k := ldoCode_size k
  have hB' : ∀ i x, (ldoCode k)[i]? = some x → P[a + 1 + 8 + i]? = some x := fun i x h => by
    have hi : i < (ldoCode k).size := by
      cases Nat.lt_or_ge i (ldoCode k).size with
      | inl h => exact h
      | inr h' => simp [Array.getElem?_eq_none h'] at h
    have := hB i x (by rw [Array.getElem?_append_left hi]; exact h)
    simpa using this
  obtain ⟨t', ht', pt', m1, m2, o1, l1, k1⟩ := ldoCode_ok P (a + 1 + 8) k hB' t ht
  obtain ⟨u, hu, pu, ru, ku⟩ := hbody t' pt' (by
      intro i hi
      by_cases h8 : i < 8
      · rw [m2 i (Or.inl h8)]; exact hm i h8
      · have := m1 (i - 8) (by omega)
        rw [show 8 + (i - 8) = i by omega] at this
        rw [this, hout]
        have h2 := ho (i - 8) (by omega)
        rw [show 8 + (i - 8) = i by omega] at h2; exact h2)
    (fun i x h => by
      have := hB (2 * k + i) x (by rw [Array.getElem?_append_right (by rw [hsz]; omega), hsz]; simpa using h)
      simpa [Nat.add_assoc] using this)
  refine ⟨u, ht'.trans hu, ?_, ru, ?_⟩
  · rw [pu]; simp [hsz]; omega
  · rw [ku, k1]

/-- 9 引数の具体的な呼び先 `g a0 … a8 = a8`(本体 `ldr x0, [枠 8]` 1 命令)の入口 -/
def g9Body : Array I2 := #[I2.base (I.ldr 0 8)]
def g9Code : Array I2 := fcodeG 8 (ldoCode 1 ++ g9Body)

/-- **`hcallB` を満たす具体的な呼び先**(段階 4e(a)): 9 引数の `g` は、`x0..x7` と `s.out 0`(9 個目)がそろえば、`x0` に 9 個目を入れて戻る。
`hcallB` の結論(`Φ f vs = vs[8]`・`m`・`lr`・`stk` が変わらない)の形。 -/
theorem g9_hcallB (P : Array I2) (a : Nat) (hP : ∀ i x, g9Code[i]? = some x → P[a + i]? = some x)
    (vs : List (Option Int)) (s : St) (hs : s.pc = a) (hlen : vs.length = 9)
    (hr : ∀ k (h : k < vs.length), k < 8 → s.r k = encode vs[k])
    (ho : ∀ j (h : 8 + j < vs.length), s.out j = encode vs[8 + j]) :
    ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (vs.getD 8 none) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  refine calleeS_ok 1 g9Body P a hP (fun i => vs.getD i none) (vs.getD 8 none) ?_ s hs ?_ ?_
  · intro t ht hm hB
    have hg : P[a + 1 + 8 + 2 * 1 + 0]? = some (I2.base (I.ldr 0 8)) := hB 0 _ (by simp [g9Body])
    refine ⟨step2 (I2.base (I.ldr 0 8)) t, Steps2.go' _ _ ht (by simpa using hg) (Steps2.refl _), ?_, ?_, ?_⟩
    · simp [step2, step, St.set, ht, g9Body]
    · have := hm 8 (by omega); simp [step2, step, St.set, this]
    · simp [step2, step]
  · intro i hi
    have := hr i (by omega) hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < vs.length by omega)] using this
  · intro j hj
    have := ho j (by omega)
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 8 < vs.length by omega)] using this

/-- 前提が空虚でない: 実際に 9 個の値(1..9)で呼べて、`x0 = 9` で戻る(前提を満たす `s` が存在する) -/
theorem g9_nonvacuous :
    ∃ (vs : List (Option Int)) (s : St), s.pc = 0 ∧ vs.length = 9 ∧ (∀ k (h : k < vs.length), k < 8 → s.r k = encode vs[k]) ∧
      (∀ j (h : 8 + j < vs.length), s.out j = encode vs[8 + j]) ∧ vs.getD 8 none = some 9 := by
  refine ⟨(List.range 9).map (fun i : Nat => some ((i : Int) + 1)), { r := fun k => encode (some ((k : Int) + 1)), m := fun _ => 0, z := false, n := false, v := false, pc := 0, lr := 0, stk := [], out := fun _ => encode (some (9 : Int)) }, rfl, by simp, ?_, ?_, by simp⟩
  · intro k h hk; simp
  · intro j h; have : j = 0 := by simp at h; omega
    subst this; simp

#print axioms calleeS_ok
#print axioms g9_hcallB
#print axioms g9_nonvacuous
