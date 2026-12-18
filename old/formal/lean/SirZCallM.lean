import SirZCallL
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# 走りの途中の状態の分け方(`SitesOk` の合成の土台)

`step2` は決定的なので、同じ状態から出る 2 つの走り(`Steps2`)は一方が他方の先にある。
走り `s → s1 → s'` の途中の状態 `c` は、`s1` の手前か先。
-/
namespace SirZBody

theorem steps2_cmp {P : Array I2} {s a b : St} (h1 : Steps2 P s a) (h2 : Steps2 P s b) :
    Steps2 P a b ∨ Steps2 P b a := by
  induction h1 generalizing b with
  | refl _ => exact Or.inl h2
  | step s a hlt h' ih =>
    cases h2 with
    | refl => exact Or.inr (Steps2.step s a hlt h')
    | step _ _ _ h2' => exact ih h2'

/-- 途中の状態の分け方: `s → s1 → s'` の途中の `c`(`s` から着き、`s'` に着く)は、`s1` の手前か先 -/
theorem steps2_split_between {P : Array I2} {s s1 s' c : St} (h1 : Steps2 P s s1)
    (hc1 : Steps2 P s c) (hc2 : Steps2 P c s') :
    (Steps2 P s c ∧ Steps2 P c s1) ∨ (Steps2 P s1 c ∧ Steps2 P c s') := by
  rcases steps2_cmp h1 hc1 with h | h
  · exact Or.inr ⟨h, hc2⟩
  · exact Or.inl ⟨hc1, h⟩

end SirZBody
