/-!
# 割られる数の範囲が分かる時の、字面で割る割り算(sign_asm.py の div_range)

割られる数 n の大きさが N 以下と分かっている時、コンパイラ(`--rangediv`)は、2 の冪でない字面 d で割る所を

    smull t, n, M        -- N も M も 2^31 より小さい時(32 ビットどうしの積)。そうでなければ mul
    asr   t, t, #k
    lsr   u, n, #63      -- 割られる数が負になりうる時だけ: 負なら 1 を足す
    add   q, t, u
    neg   q, q           -- d < 0 のときだけ
    msub  r, q, d, n     -- 余り(`%`)のとき

で計算する。この並びが `n.tdiv d` と同じことを示す(余りと、割る数が負の時は DivMagic.lean の `rem_correct`・`seqQ_neg` と同じ形)。

* `Good d m k N`: 掛ける数 m とずらす量 k の条件(sign_asm.range_magic が、出す前に確かめる式)
* `seqR_correct`: 並びの答えは 0 へ丸めた商と同じ
* `prod_fits`: 積 n·m は 64 ビットに収まる(Int の計算と機械の計算が同じ)
-/
namespace RangeMagic

/-- 条件: 2^k < m·d、N·(m·d − 2^k) < 2^k(引き算を避けて書く)、N·m < 2^63 -/
def Good (d m k N : Nat) : Prop := 0 < d ∧ 2 ^ k < m * d ∧ N * (m * d) < (N + 1) * 2 ^ k ∧ N * m < 2 ^ 63

/-- a ≤ N なら a·m·d < (a + 1)·2^k -/
theorem amd_lt (d m k N a : Nat) (h : Good d m k N) (ha : a ≤ N) : a * m * d < (a + 1) * 2 ^ k := by
  obtain ⟨_, h1, h2, _⟩ := h
  obtain ⟨e, he⟩ : ∃ e, m * d = 2 ^ k + e := ⟨m * d - 2 ^ k, by omega⟩
  rw [Nat.mul_assoc, he, Nat.mul_add, Nat.add_mul, Nat.one_mul]
  rw [he, Nat.mul_add, Nat.add_mul, Nat.one_mul] at h2
  have : a * e ≤ N * e := Nat.mul_le_mul_right _ ha
  omega

/-- a + 1 ≤ (a / d + 1)·d -/
theorem succ_le (d a : Nat) (hd : 0 < d) : a + 1 ≤ (a / d + 1) * d := by
  have := Nat.div_add_mod a d; have := Nat.mod_lt a hd
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega

/-- (a/d)·2^k ≤ a·m < (a/d + 1)·2^k。a ≥ 1 なら左も真に小さい -/
theorem bounds (d m k N a : Nat) (h : Good d m k N) (ha : a ≤ N) :
    a / d * 2 ^ k ≤ a * m ∧ a * m < (a / d + 1) * 2 ^ k ∧ (1 ≤ a → a / d * 2 ^ k < a * m) := by
  have hd := h.1
  have q : a / d * d ≤ a := Nat.div_mul_le_self a d
  have up : a * m < (a / d + 1) * 2 ^ k := by
    have b : (a + 1) * 2 ^ k ≤ (a / d + 1) * d * 2 ^ k := Nat.mul_le_mul_right _ (succ_le d a hd)
    have c : a * m * d < (a / d + 1) * 2 ^ k * d := by
      rw [Nat.mul_right_comm (a / d + 1)]; exact Nat.lt_of_lt_of_le (amd_lt d m k N a h ha) b
    exact Nat.lt_of_mul_lt_mul_right c
  have lo : 1 ≤ a → a / d * 2 ^ k < a * m := by
    intro h1
    have b : a * 2 ^ k < a * (m * d) := Nat.mul_lt_mul_of_pos_left h.2.1 (by omega)
    have c : a / d * 2 ^ k * d < a * m * d := by
      rw [Nat.mul_right_comm, Nat.mul_assoc a]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ q) b
    exact Nat.lt_of_mul_lt_mul_right c
  refine ⟨?_, up, lo⟩
  by_cases h0 : a = 0
  · subst h0; simp
  · exact Nat.le_of_lt (lo (by omega))

/-- コンパイラの並び(割る数 d > 0 の商) -/
def seqR (m k : Nat) (n : Int) : Int := n * m / 2 ^ k + (if n < 0 then 1 else 0)

/-- **主定理**: 大きさが N 以下のどの n でも、並びの答えは 0 へ丸めた商と同じ -/
theorem seqR_correct (d m k N : Nat) (h : Good d m k N) (n : Int) (hn : n.natAbs ≤ N) : seqR m k n = n.tdiv d := by
  have hP : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  obtain ⟨lo0, hi, lo⟩ := bounds d m k N n.natAbs h hn
  unfold seqR
  by_cases h0 : 0 ≤ n
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    simp only [Int.natAbs_natCast] at lo0 hi
    have e : a * m / 2 ^ k = a / d :=
      Nat.div_eq_of_lt_le lo0 hi
    rw [hP, ← Int.natCast_mul, ← Int.natCast_ediv, e, ← Int.ofNat_tdiv]
    have : ¬ ((a : Int) < 0) := by omega
    simp only [this, ite_false]; omega
  · have e0 : n = -(n.natAbs : Int) := by omega
    have lo1 := lo (by omega)
    clear lo lo0
    generalize n.natAbs = a at e0 lo1 hi
    subst e0
    have h1 : -(a : Int) < 0 := by omega
    simp only [h1, ite_true]
    generalize hQ : a / d = Q at lo1 hi
    generalize hPn : 2 ^ k = P at lo1 hi hP
    have lo' : ((Q * P : Nat) : Int) < ((a * m : Nat) : Int) := Int.ofNat_lt.mpr lo1
    have hi' : ((a * m : Nat) : Int) < (((Q + 1) * P : Nat) : Int) := Int.ofNat_lt.mpr hi
    have e1 : (((Q + 1) * P : Nat) : Int) = ((Q * P : Nat) : Int) + (P : Int) := by
      rw [Nat.add_mul, Nat.one_mul, Int.natCast_add]
    have e2 : (P : Int) * (-(Q : Int) - 1) = -((Q * P : Nat) : Int) - (P : Int) := by
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one, Int.natCast_mul, Int.mul_comm]
    have e3 : -(a : Int) * (m : Int) = -((a * m : Nat) : Int) := by rw [Int.natCast_mul, Int.neg_mul]
    have e : -(a : Int) * m / 2 ^ k = -(Q : Int) - 1 := by
      rw [hP]
      have u := (Int.ediv_emod_unique (a := -(a : Int) * m) (b := (P : Int)) (q := -(Q : Int) - 1)
        (r := (((Q + 1) * P : Nat) : Int) - ((a * m : Nat) : Int)) (by omega)).2
      refine (u ⟨?_, ?_, ?_⟩).1
      · rw [e2, e3, e1]; omega
      · omega
      · omega
    rw [e, Int.neg_tdiv, ← Int.ofNat_tdiv, hQ]; omega

/-- 積 n·m は 64 ビットに収まる -/
theorem prod_fits (d m k N : Nat) (h : Good d m k N) (n : Int) (hn : n.natAbs ≤ N) :
    -2 ^ 63 < n * m ∧ n * m < 2 ^ 63 := by
  have a : n.natAbs * m ≤ N * m := Nat.mul_le_mul_right _ hn
  have b := h.2.2.2
  have c : (n * m).natAbs = n.natAbs * m := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  omega

/-! ## 例(コンパイラが選ぶ数と同じ) -/
example : Good 60 34953 21 40000 := by unfold Good; decide
example : Good 3600 37283 27 40000 := by unfold Good; decide

end RangeMagic
