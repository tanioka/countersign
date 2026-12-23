/-!
# 定数で割る割り算を、掛け算とずらしに置き換える(sign_asm.py の div_const)

Sign の Int の `/` は 0 へ丸める(`Int.tdiv`)。コンパイラは、2 の冪でない字面 d で割る所を、割り算の命令(`sdiv`)の代わりに

    smulh t, n, M        -- M: 掛ける数 m(⌈2^(64+s) / |d|⌉)を 64 ビットに置いた値
    add   t, t, n        -- m ≥ 2^63 のときだけ(レジスタでは負なので、n を足して戻す)
    asr   t, t, #s
    lsr   u, t, #63      -- 負なら 1 を足す(0 へ丸める)
    add   q, t, u
    neg   q, q           -- d < 0 のときだけ
    msub  r, q, d, n     -- 余り(`%`)のとき

で計算する。この並びが、値域 [-2^63, 2^63) のどの n でも `n.tdiv d`・`n.tmod d` と同じことを示す。

* `nat_pos`・`nat_neg`: 数の上の要(条件 `Good d m s` のもとで、⌊k·m / 2^(64+s)⌋ が k / d か、負の側で 1 つ上)
* `seqQ_correct`: 命令の並び(`smulh`・`add`・`asr`・符号の 1)が `n.tdiv d` と同じ(d > 0)
* `seqQ_neg`: 割る数が負なら `neg` で符号を返す
* `rem_correct`: 余りは `msub` で n − q·d = `n.tmod d`
* `hi_fits`・`q_fits`: 途中の値と答えが 64 ビットに収まる(Int の計算と機械の計算が同じ)
* `good_of`: 2^s < d ≤ 2^(s+1) で d が 2 の冪でなければ、m = ⌈2^(64+s) / d⌉ はいつも条件を満たし、m < 2^64(掛ける数はいつも見つかる)

命令の意味の置き方(信じる所): `smulh a b` = ⌊a·b / 2^64⌋(符号つきの 128 ビットの積の上の 64 ビット)、`asr a #s` = ⌊a / 2^s⌋。
コンパイラが選ぶ (m, s) が `Good` を満たすことは、sign_asm.div_magic_good(同じ式)で出す前に確かめ、test_div_magic.py でも確かめる。
-/
namespace DivMagic

/-- 掛ける数 m とずらす量 s が満たすべき条件(d は 2 以上): 2^(64+s) < m·d ≤ 2^(64+s) + 2^(s+1) -/
def Good (d m s : Nat) : Prop := 2 ≤ d ∧ 2 ^ (64 + s) < m * d ∧ m * d ≤ 2 ^ (64 + s) + 2 ^ (s + 1)

theorem P_eq (s : Nat) : 2 ^ (64 + s) = 2 ^ 63 * 2 ^ (s + 1) := by
  rw [← Nat.pow_add]; congr 1; omega

/-- k·m·d は (k + 1)·P を超えない(k ≤ 2^63)。k < 2^63 なら真に小さい -/
theorem kmd_le (d m s k : Nat) (h : Good d m s) (hk : k ≤ 2 ^ 63) : k * m * d ≤ (k + 1) * 2 ^ (64 + s) := by
  obtain ⟨_, _, hhi⟩ := h
  have h1 : k * m * d ≤ k * (2 ^ (64 + s) + 2 ^ (s + 1)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k hhi
  have h2 : k * 2 ^ (s + 1) ≤ 2 ^ 63 * 2 ^ (s + 1) := Nat.mul_le_mul_right _ hk
  rw [Nat.mul_add] at h1; rw [P_eq] at *; rw [Nat.add_mul, Nat.one_mul]; omega

theorem kmd_lt (d m s k : Nat) (h : Good d m s) (hk : k < 2 ^ 63) : k * m * d < (k + 1) * 2 ^ (64 + s) := by
  obtain ⟨_, _, hhi⟩ := h
  have h1 : k * m * d ≤ k * (2 ^ (64 + s) + 2 ^ (s + 1)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k hhi
  have hE : 0 < 2 ^ (s + 1) := Nat.two_pow_pos _
  have h2 : k * 2 ^ (s + 1) < 2 ^ 63 * 2 ^ (s + 1) := Nat.mul_lt_mul_of_pos_right hk hE
  rw [Nat.mul_add] at h1; rw [P_eq] at *; rw [Nat.add_mul, Nat.one_mul]; omega

/-- k + 1 ≤ (k / d + 1)·d -/
theorem succ_le (d k : Nat) (hd : 0 < d) : k + 1 ≤ (k / d + 1) * d := by
  have := Nat.div_add_mod k d; have := Nat.mod_lt k hd
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega

/-- 割られる数が 0 以上(k < 2^63): ⌊k·m / 2^(64+s)⌋ = ⌊k / d⌋ -/
theorem nat_pos (d m s k : Nat) (h : Good d m s) (hk : k < 2 ^ 63) : k * m / 2 ^ (64 + s) = k / d := by
  have hd : 0 < d := by have := h.1; omega
  have hP : 0 < 2 ^ (64 + s) := Nat.two_pow_pos _
  apply Nat.le_antisymm
  · -- k·m < (k/d + 1)·P
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hP]
    have a := kmd_lt d m s k h hk
    have b : (k + 1) * 2 ^ (64 + s) ≤ (k / d + 1) * d * 2 ^ (64 + s) := Nat.mul_le_mul_right _ (succ_le d k hd)
    have c : k * m * d < (k / d + 1) * 2 ^ (64 + s) * d := by
      rw [Nat.mul_right_comm (k / d + 1)]; exact Nat.lt_of_lt_of_le a b
    exact Nat.lt_of_mul_lt_mul_right c
  · -- (k/d)·P ≤ k·m
    rw [Nat.le_div_iff_mul_le hP]
    have a : k / d * d ≤ k := Nat.div_mul_le_self k d
    have b : k / d * 2 ^ (64 + s) * d ≤ k * m * d := by
      rw [Nat.mul_right_comm, Nat.mul_assoc k]
      exact Nat.le_trans (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_left k (Nat.le_of_lt h.2.1))
    exact Nat.le_of_mul_le_mul_right b hd

/-- 割られる数が負(-k、1 ≤ k ≤ 2^63): (k/d)·P < k·m ≤ (k/d + 1)·P -/
theorem nat_neg (d m s k : Nat) (h : Good d m s) (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ 63) :
    k / d * 2 ^ (64 + s) < k * m ∧ k * m ≤ (k / d + 1) * 2 ^ (64 + s) := by
  have hd : 0 < d := by have := h.1; omega
  constructor
  · have a : k / d * d ≤ k := Nat.div_mul_le_self k d
    have b : k * 2 ^ (64 + s) < k * (m * d) := Nat.mul_lt_mul_of_pos_left h.2.1 (by omega)
    have c : k / d * 2 ^ (64 + s) * d < k * m * d := by
      rw [Nat.mul_right_comm, Nat.mul_assoc k]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ a) b
    exact Nat.lt_of_mul_lt_mul_right c
  · have a := kmd_le d m s k h hk
    have b : (k + 1) * 2 ^ (64 + s) ≤ (k / d + 1) * d * 2 ^ (64 + s) := Nat.mul_le_mul_right _ (succ_le d k hd)
    have c : k * m * d ≤ (k / d + 1) * 2 ^ (64 + s) * d := by
      rw [Nat.mul_right_comm (k / d + 1)]; exact Nat.le_trans a b
    exact Nat.le_of_mul_le_mul_right c hd


/-! ## 命令の意味(64 ビットの値を、値域 [-2^63, 2^63) の Int で表す) -/

/-- 掛ける数 m(0 ≤ m < 2^64)を 64 ビットのレジスタに置いた値(2 の補数で読む。2^63 以上なら負) -/
def reg (m : Nat) : Int := if m < 2 ^ 63 then (m : Int) else (m : Int) - 2 ^ 64
/-- `smulh`: 符号つきの 128 ビットの積の上の 64 ビット = ⌊a·b / 2^64⌋ -/
def smulh (a b : Int) : Int := a * b / 2 ^ 64
/-- `asr #s`: 算術右シフト = ⌊a / 2^s⌋ -/
def asr (a : Int) (s : Nat) : Int := a / 2 ^ s
/-- `lsr t, q, #63` と `add q, q, t`: 負なら 1 を足す(0 へ丸める向きに直す) -/
def addSign (q : Int) : Int := if q < 0 then q + 1 else q

/-- コンパイラが出す並び(割る数 d > 0 の商):
    smulh t, n, M / (m ≥ 2^63 のとき)add t, t, n / asr t, t, #s / lsr u, t, #63 / add q, t, u -/
def seqQ (m s : Nat) (n : Int) : Int :=
  addSign (asr (if m < 2 ^ 63 then smulh n (reg m) else smulh n (reg m) + n) s)

/-- m ≥ 2^63 のときの「足す n」で、レジスタの負の値が m に戻る: 2 つの道とも ⌊n·m / 2^64⌋ -/
theorem hi_eq (m : Nat) (n : Int) :
    (if m < 2 ^ 63 then smulh n (reg m) else smulh n (reg m) + n) = n * m / 2 ^ 64 := by
  unfold smulh reg
  by_cases h : m < 2 ^ 63
  · simp [h]
  · simp only [h, ite_false]
    have : n * ((m : Int) - 2 ^ 64) = n * m + (-n) * 2 ^ 64 := by rw [Int.mul_sub, Int.neg_mul, Int.sub_eq_add_neg]
    rw [this, Int.add_mul_ediv_right _ _ (by decide)]; omega

/-- ずらしを 2 回に分けても同じ: ⌊⌊x / 2^64⌋ / 2^s⌋ = ⌊x / 2^(64+s)⌋ -/
theorem asr_hi (x : Int) (s : Nat) : asr (x / 2 ^ 64) s = x / 2 ^ (64 + s) := by
  unfold asr; rw [Int.ediv_ediv, Int.pow_add]; simp

theorem seqQ_eq (m s : Nat) (n : Int) : seqQ m s n = addSign (n * m / 2 ^ (64 + s)) := by
  unfold seqQ; rw [hi_eq, asr_hi]

/-- **主定理(商)**: 条件 Good d m s のもとで、値域のどの n でも、並びの答えは 0 へ丸めた商 n.tdiv d と同じ -/
theorem seqQ_correct (d m s : Nat) (h : Good d m s) (n : Int) (h1 : -2 ^ 63 ≤ n) (h2 : n < 2 ^ 63) :
    seqQ m s n = n.tdiv d := by
  rw [seqQ_eq]
  have hP : (2 : Int) ^ (64 + s) = ((2 ^ (64 + s) : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have hk : k < 2 ^ 63 := by omega
    have e : (k : Int) * m / 2 ^ (64 + s) = ((k / d : Nat) : Int) := by
      rw [hP, ← Int.natCast_mul, ← Int.natCast_ediv, nat_pos d m s k h hk]
    rw [e, ← Int.ofNat_tdiv]
    have : ¬ ((k / d : Nat) : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
    unfold addSign; simp only [this, ite_false]
  · have hk0 : ∃ k : Nat, n = -(k : Int) ∧ 1 ≤ k ∧ k ≤ 2 ^ 63 := ⟨n.natAbs, by omega, by omega, by omega⟩
    obtain ⟨k, rfl, hk1, hk⟩ := hk0
    obtain ⟨lo, hi⟩ := nat_neg d m s k h hk1 hk
    generalize hQ : k / d = Q at lo hi
    generalize hPn : 2 ^ (64 + s) = P at lo hi hP
    have hPpos : 0 < P := by rw [← hPn]; exact Nat.two_pow_pos _
    have lo' : ((Q * P : Nat) : Int) < ((k * m : Nat) : Int) := Int.ofNat_lt.mpr lo
    have hi' : ((k * m : Nat) : Int) ≤ (((Q + 1) * P : Nat) : Int) := Int.ofNat_le.mpr hi
    have e1 : (((Q + 1) * P : Nat) : Int) = ((Q * P : Nat) : Int) + (P : Int) := by
      rw [Nat.add_mul, Nat.one_mul, Int.natCast_add]
    have e2 : (P : Int) * (-(Q : Int) - 1) = -((Q * P : Nat) : Int) - (P : Int) := by
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one, Int.natCast_mul, Int.mul_comm]
    have e3 : -(k : Int) * (m : Int) = -((k * m : Nat) : Int) := by rw [Int.natCast_mul, Int.neg_mul]
    have e : -(k : Int) * m / 2 ^ (64 + s) = -(Q : Int) - 1 := by
      rw [hP]
      have u := (Int.ediv_emod_unique (a := -(k : Int) * m) (b := (P : Int)) (q := -(Q : Int) - 1)
        (r := (((Q + 1) * P : Nat) : Int) - ((k * m : Nat) : Int)) (by omega)).2
      refine (u ⟨?_, ?_, ?_⟩).1
      · rw [e2, e3, e1]; omega
      · omega
      · omega
    rw [e, Int.neg_tdiv, ← Int.ofNat_tdiv, hQ]
    have : -(Q : Int) - 1 < 0 := by omega
    unfold addSign; simp only [this, ite_true]; omega

/-- 割る数が負(-d)のときは、商の符号を返す(`neg`): -(seqQ) = n.tdiv (-d) -/
theorem seqQ_neg (d m s : Nat) (h : Good d m s) (n : Int) (h1 : -2 ^ 63 ≤ n) (h2 : n < 2 ^ 63) :
    -(seqQ m s n) = n.tdiv (-(d : Int)) := by
  rw [Int.tdiv_neg, seqQ_correct d m s h n h1 h2]

/-- **主定理(余り)**: 余りは msub で n - q·d(q は上の商、d は符号つきの割る数) = n.tmod d -/
theorem rem_correct (q n dd : Int) (hq : q = n.tdiv dd) : n - q * dd = n.tmod dd := by
  rw [Int.tmod_def, hq, Int.mul_comm]

/-! ## 途中の値が 64 ビットに収まる(溢れない)こと: Int の計算と機械の計算が同じになる -/

/-- 足した後(`add t, t, n`)の値 ⌊n·m / 2^64⌋ は値域の中(0 ≤ m < 2^64) -/
theorem hi_fits (m : Nat) (hm : m < 2 ^ 64) (n : Int) (h1 : -2 ^ 63 ≤ n) (h2 : n < 2 ^ 63) :
    -2 ^ 63 ≤ n * m / 2 ^ 64 ∧ n * m / 2 ^ 64 < 2 ^ 63 := by
  have hm' : (m : Int) < 2 ^ 64 := by omega
  have hP : (0 : Int) < 2 ^ 64 := by decide
  constructor
  · -- n·m ≥ min(n, 0)·2^64 ≥ -2^63·2^64
    apply (Int.le_ediv_iff_mul_le hP).2
    by_cases hn : 0 ≤ n
    · have : 0 ≤ n * m := Int.mul_nonneg hn (by omega)
      omega
    · have : n * 2 ^ 64 ≤ n * m := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
      have : -2 ^ 63 * 2 ^ 64 ≤ n * 2 ^ 64 := Int.mul_le_mul_of_nonneg_right h1 (by omega)
      omega
  · apply (Int.ediv_lt_iff_lt_mul hP).2
    by_cases hn : 0 ≤ n
    · have : n * m ≤ n * 2 ^ 64 := Int.mul_le_mul_of_nonneg_left (by omega) hn
      have : n * 2 ^ 64 < 2 ^ 63 * 2 ^ 64 := Int.mul_lt_mul_of_pos_right h2 hP
      omega
    · have : n * m ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega

/-- 商は |n| / 2 を超えない(d ≥ 2): 符号を返す `neg` も溢れない -/
theorem q_fits (d : Nat) (hd : 2 ≤ d) (n : Int) (h1 : -2 ^ 63 ≤ n) (h2 : n < 2 ^ 63) :
    -2 ^ 62 ≤ n.tdiv d ∧ n.tdiv d ≤ 2 ^ 62 := by
  have key : ∀ k : Nat, k ≤ 2 ^ 63 → k / d ≤ 2 ^ 62 := by
    intro k hk
    have : k / d ≤ k / 2 := Nat.div_le_div_left hd (by decide)
    have : k / 2 ≤ 2 ^ 62 := by omega
    omega
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [← Int.ofNat_tdiv]; have := key k (by omega); have := Int.natCast_nonneg (k / d); omega
  · have : n = -(n.natAbs : Int) := by omega
    rw [this, Int.neg_tdiv, ← Int.ofNat_tdiv]; have := key n.natAbs (by omega); have := Int.natCast_nonneg (n.natAbs / d); omega

/-! ## 掛ける数の選び方: 2^s < d ≤ 2^(s+1) なら、m = ⌈2^(64+s) / d⌉ はいつも条件を満たす(d が 2 の冪でなければ) -/

theorem good_of (d s : Nat) (hd1 : 2 ^ s < d) (hd2 : d ≤ 2 ^ (s + 1)) (hd3 : d ≤ 2 ^ 64)
    (hnd : ¬ d ∣ 2 ^ (64 + s)) :
    Good d ((2 ^ (64 + s) + d - 1) / d) s ∧ (2 ^ (64 + s) + d - 1) / d < 2 ^ 64 := by
  have hs : 1 ≤ 2 ^ s := Nat.two_pow_pos s
  have hd : 2 ≤ d := by omega
  generalize hm : (2 ^ (64 + s) + d - 1) / d = m
  have dm := Nat.div_add_mod (2 ^ (64 + s) + d - 1) d
  have rl := Nat.mod_lt (2 ^ (64 + s) + d - 1) (show 0 < d by omega)
  rw [hm] at dm
  have lo : 2 ^ (64 + s) ≤ m * d := by rw [Nat.mul_comm]; omega
  have ne : m * d ≠ 2 ^ (64 + s) := fun e => hnd ⟨m, by rw [← e, Nat.mul_comm]⟩
  have hi : m * d ≤ 2 ^ (64 + s) + d - 1 := by rw [Nat.mul_comm]; omega
  have g1 : 2 ^ (64 + s) < m * d := Nat.lt_of_le_of_ne lo (fun e => ne e.symm)
  have hP0 : 1 ≤ 2 ^ (64 + s) := Nat.two_pow_pos _
  have g2 : m * d ≤ 2 ^ (64 + s) + 2 ^ (s + 1) := by omega
  refine ⟨⟨hd, g1, g2⟩, ?_⟩
  -- m·d ≤ 2^64·2^s + d - 1 < 2^64·d
  have P : 2 ^ (64 + s) = 2 ^ 64 * 2 ^ s := Nat.pow_add 2 64 s
  have a : 2 ^ 64 * 2 ^ s + 2 ^ 64 ≤ 2 ^ 64 * d := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd1
  have b : m * d < 2 ^ 64 * d := by rw [P] at hi; omega
  exact Nat.lt_of_mul_lt_mul_right b

/-! ## 例: 掛ける数が 2^63 以上で「足す n」が要る数と、要らない数(コンパイラの表と同じ値) -/
example : Good 3 0xAAAAAAAAAAAAAAAB 1 := by unfold Good; decide
example : Good 7 0x4924924924924925 1 := by unfold Good; decide
example : Good 10 0x6666666666666667 2 := by unfold Good; decide

end DivMagic
