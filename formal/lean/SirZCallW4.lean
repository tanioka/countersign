import SirZCallW3
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# 配置の前提を作り方から出す(SirZCallW4)

`body_bridge_recR_closed` の `hP`(関数 `f` の本体が `P2` の `tgt f` 番地から載っている)と
`hmap`(`bl` の飛び先が `tgt id`)は、全体の列 `P2` の配置の事実。`P2` を
「本体 ++ 関数の列(各関数を `tgt` の番地に)」として作れば、構成から出る。
-/
namespace SirZBody

/-- 前・本体・後ろと並べた列では、本体の各要素が `pre.size + k` 番地にある -/
theorem hP_of_append (pre code post : Array I2) (P2 : Array I2) (h : P2 = pre ++ code ++ post)
    (a : Nat) (ha : a = pre.size) : ∀ (k : Nat) (x : I2), code[k]? = some x → P2[a + k]? = some x := by
  intro k x hk
  subst h; subst ha
  obtain ⟨hk', _⟩ := Array.getElem?_eq_some_iff.mp hk
  rw [Array.append_assoc, Array.getElem?_append_right (by omega)]
  have e : pre.size + k - pre.size = k := by omega
  rw [e, Array.getElem?_append_left hk']
  exact hk

/-- 呼びの飛び先 `t` を `tgt id - j` として出した `bl` は `hmap` を満たす(`tgt id ≥ 0`) -/
theorem hmap_of_emit (j tgtId : Nat) : (Int.ofNat j + (Int.ofNat tgtId - Int.ofNat j)).toNat = tgtId := by
  have : Int.ofNat j + (Int.ofNat tgtId - Int.ofNat j) = Int.ofNat tgtId := by omega
  rw [this]; rfl

end SirZBody
