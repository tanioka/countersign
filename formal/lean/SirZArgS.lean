import SirZArgN
open SirZAsm

/-!
# 引数 9 個以上の呼び(項目 3・段階 4a): スタック渡しの呼びの尾 `siteTailS` の定義

実機(AArch64)の引数レジスタは `x0..x7` の 8 個まで。9 個目以降は呼びの直前に `[sp, #8j]` へ書く(`I2.sto`)。
`siteTailS` は `siteTail` の一般化: 先頭 8 個は `loadCodeL` で `x0..x7` に読み、残り `n-8` 個は `stkCode`(`ldr x9, 枠; sto x9, j`)で
スタックに書き、`bl` する。見張り(`guardCode`)は **全引数** を見る。遅い字面(`lateN`)は添字 < 8 の引数だけ
(9 個目以降は枠に置いたものを `stkCode` が読むので、字面でも枠に評価して置く)。

ここでは **定義と、`n ≤ 8` なら既存の `siteTail` と同じコードになること**(`siteTailS_eq`)だけを示す。
まだ `compileS2` には載せていない(段階 4b)。
-/

namespace SirZArgS

theorem loadCodeL_congr (base d : Nat) (l1 l2 : Nat → Option Int) :
    ∀ n, (∀ k, k < n → l1 k = l2 k) → loadCodeL base d l1 n = loadCodeL base d l2 n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [loadCodeL]
    rw [ih (fun k hk => h k (by omega))]
    simp [loadI, h n (by omega)]

/-- 引数が 8 個以下なら、`siteTailS` は既存の `siteTail` と同じコード -/
theorem siteTailS_eq (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E)
    (h : as.length ≤ 8) : siteTailS nov base tgt a' d f as = siteTail nov base tgt a' d f as := by
  have h1 : min 8 as.length = as.length := by omega
  have h2 : as.length - 8 = 0 := by omega
  have hL : loadCodeL base d (lateAtS as) as.length = loadCodeL base d (lateAt as) as.length :=
    loadCodeL_congr base d _ _ _ (fun k hk => by simp [lateAtS]; intro h'; omega)
  have hT : tailILS nov base d as = tailIL nov base d as := by
    simp [tailILS, tailIL, h1, h2, hL]
  simp [siteTailS, siteTail, hT, h2, stkCode]

end SirZArgS
