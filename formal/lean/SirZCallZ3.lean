import SirZCallZ2
open SirZAsm SirZF SirZStkArg SirZBody SirZStk

/-!
# 神託の橋の前提の判定器(SirZCallZ3)

`callee_transport_K` の `hnbQ`(昇格後の本体 `Q` の命令は分岐でなく、枠 `str` は表に触れない)と
`hstrP`(昇格前の `P` の枠 `str` は表に触れない)を、`decide +kernel` で検査できる判定器にする。
-/
namespace SirZF

def itemNbb : Item → Bool
  | .ins i => i.nb
  | _ => true

/-- 全命令が `FI.nb`(分岐でなく、`str` の番号が `ORC` 未満)。ラベル付きの分岐項目は対象外(`true`) -/
def nbCheck (P : List Item) : Bool := P.all itemNbb

theorem nbCheck_sound (P : List Item) (h : nbCheck P = true) :
    ∀ (p : Nat) (i : FI), P[p]? = some (Item.ins i) → i.nb = true := by
  intro p i hp
  have hm : Item.ins i ∈ P := List.mem_of_getElem? hp
  have := List.all_eq_true.mp h _ hm
  simpa [itemNbb] using this

def itemStrOrc : Item → Bool
  | .ins (.str _ k) => decide (k < ORC)
  | _ => true

/-- 全ての枠 `str` の番号が `ORC` 未満(`P` は分岐を含んでよい) -/
def strCheck (P : List Item) : Bool := P.all itemStrOrc

theorem strCheck_sound (P : List Item) (h : strCheck P = true) :
    ∀ (p a k : Nat), P[p]? = some (Item.ins (FI.str a k)) → k < ORC := by
  intro p a k hp
  have hm : Item.ins (FI.str a k) ∈ P := List.mem_of_getElem? hp
  have := List.all_eq_true.mp h _ hm
  simpa [itemStrOrc] using this

example : nbCheck [Item.ins (.ldr 0 3), Item.ins (.str 1 2)] = true := by decide +kernel
example : strCheck [Item.ins (.str 1 2), Item.ins (.b 4)] = true := by decide +kernel
example : nbCheck [Item.ins (.b 4)] = false := by decide +kernel
example : strCheck [Item.ins (.str 1 4000000)] = false := by decide +kernel

end SirZF
