/-!
# 短い掛け算(sign_mul32.py)

* `mul_fits`: 32 ビットの符号つきの数どうしの積の大きさは 2^62 以下。だから 64 ビットで溢れず、最小値 -2^63 にも着かない
  (前の 5 つの命令なら `b.vs` は飛ばず、`smull` の答えは `mul` の答えと同じ)
* `const_fits`: 片方が小さい字面の時は、もう片方がもっと大きくても溢れない
* `rem_low`: 割られる数 n が 0 以上 2^31 未満なら、n − q·d(= 余り)は、2^32 を法とする計算で足りる。q と d は 32 ビットに収まらなくてよい
-/
namespace Mul32

theorem mul_fits (a b : Int) (ha : -2 ^ 31 ≤ a ∧ a < 2 ^ 31) (hb : -2 ^ 31 ≤ b ∧ b < 2 ^ 31) :
    -2 ^ 62 ≤ a * b ∧ a * b ≤ 2 ^ 62 := by
  have h : (a * b).natAbs ≤ 2 ^ 31 * 2 ^ 31 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  omega

/-- 字面 c との積: c の大きさが 2^p 以下で、a の大きさが 2^(62-p) 以下なら、積の大きさは 2^62 以下(溢れず、最小値にも着かない) -/
theorem const_fits (a c : Int) (p : Nat) (hp : p ≤ 62) (hc : c.natAbs ≤ 2 ^ p) (ha : a.natAbs ≤ 2 ^ (62 - p)) :
    -2 ^ 62 ≤ a * c ∧ a * c ≤ 2 ^ 62 := by
  have h : (a * c).natAbs ≤ 2 ^ (62 - p) * 2 ^ p := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hc
  rw [← Nat.pow_add, Nat.sub_add_cancel hp] at h
  omega

/-- 余りは 0 以上 2^31 未満 -/
theorem rem_range (n d : Int) (h0 : 0 ≤ n) (h1 : n < 2 ^ 31) : 0 ≤ n.tmod d ∧ n.tmod d < 2 ^ 31 := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have e : (a : Int).tmod d = ((a % d.natAbs : Nat) : Int) := by
    have k := Int.ofNat_tmod a d.natAbs
    have g := Int.natAbs_eq d
    generalize d.natAbs = m at k g ⊢
    rcases g with h | h
    · rw [h]; exact k.symm
    · rw [h, Int.tmod_neg]; exact k.symm
  have := Nat.mod_le a d.natAbs
  rw [e]; omega

/-- 機械の計算: n・q・d の下の 32 ビットだけから作った n − q·d の下の 32 ビットは、余りそのもの -/
theorem rem_low (n d : Int) (h0 : 0 ≤ n) (h1 : n < 2 ^ 31) :
    (n % 2 ^ 32 - n.tdiv d % 2 ^ 32 * (d % 2 ^ 32)) % 2 ^ 32 = n.tmod d := by
  have r := rem_range n d h0 h1
  have e : n - n.tdiv d * d = n.tmod d := by
    have := Int.mul_tdiv_add_tmod n d; rw [Int.mul_comm] at this; omega
  have c : (n % 2 ^ 32 - n.tdiv d % 2 ^ 32 * (d % 2 ^ 32)) % 2 ^ 32 = (n - n.tdiv d * d) % 2 ^ 32 := by
    rw [Int.sub_emod, ← Int.mul_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.sub_emod]
  rw [c, e]; exact Int.emod_eq_of_lt r.1 (by omega)

end Mul32
