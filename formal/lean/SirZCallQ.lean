import SirZCallP
open SirZT SirZF SirZStkArg SirZBody

/-!
# 呼びを含む本体の検査器 `labOKbC`(`LabOKC` の判定器)

`labOKb` の `IC` 版。実 asm の項目列 `P`(呼びは `.ins (FI.call id)`)と Lean の出力 `p`(`IC` の列)の対応を、
Python が `by decide +kernel` の文にして検査する。`body_bridge_leaf` の `hlab`・`hD`・`hD0` が空虚でないことの確認になる。
-/
namespace SirZBody

def itemOKbC (P : List Item) (j : Nat) : Option Item → IC → Bool
  | some (.ins i), .base x => nbI x && decide (emb x = i)
  | some (.ins i), .call id => decide (i = FI.call id)
  | some (.bcL c l), .base (.bc c' t) => decide (embC c' = c) && decide (nlcount P (lidx P l) = j + t)
  | some (.bL l), .base (.b t) => decide (nlcount P (lidx P l) = j + t)
  | some (.ovL l), .base .bvsC => decide (nlcount P (lidx P l) = j + 2)
  | _, _ => false

theorem itemOKbC_sound (P : List Item) (j : Nat) (o : Option Item) (x : IC) (h : itemOKbC P j o x = true) :
    ItemOKC P j o x := by
  cases o with
  | none => cases x <;> simp [itemOKbC] at h
  | some it =>
    cases it with
    | ins i =>
      cases x with
      | base x => simpa [itemOKbC, ItemOKC] using h
      | call id => simpa [itemOKbC, ItemOKC] using h
    | lab l => cases x <;> simp [itemOKbC] at h
    | bcL c l =>
      cases x with
      | base x => cases x <;> simp_all [itemOKbC, ItemOKC]
      | call id => simp [itemOKbC] at h
    | bL l =>
      cases x with
      | base x => cases x <;> simp_all [itemOKbC, ItemOKC]
      | call id => simp [itemOKbC] at h
    | tbzL nz r b l => cases x <;> simp [itemOKbC] at h
    | cbzL nz r l => cases x <;> simp [itemOKbC] at h
    | ovL l =>
      cases x with
      | base x => cases x <;> simp_all [itemOKbC, ItemOKC]
      | call id => simp [itemOKbC] at h

def labOKbC (P : List Item) (p : Array IC) : Bool :=
  decide ((P.filter isNL).length = p.size) &&
    (List.range p.size).all (fun j => match p[j]? with
      | some x => itemOKbC P j (P.filter isNL)[j]? x
      | none => false)

theorem labOKbC_sound (P : List Item) (p : Array IC) (h : labOKbC P p = true) : LabOKC P p := by
  simp only [labOKbC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have := h.2 j hj
  rw [Array.getElem?_eq_getElem hj] at this
  exact itemOKbC_sound _ _ _ _ this

/-- 空虚さの点検: 呼びを 1 つ含む例 -/
example : labOKbC [.ins (emb (I.movi 0 1)), .ins (FI.call 0), .ins (emb (I.movz 1))]
    #[IC.base (I.movi 0 1), IC.call 0, IC.base (I.movz 1)] = true := by decide +kernel

end SirZBody

namespace SirZBody
/-- 負の例: 呼びの場所に普通の命令があると通らない -/
example : labOKbC [.ins (emb (I.movi 0 1)), .ins (emb (I.movz 2)), .ins (emb (I.movz 1))]
    #[IC.base (I.movi 0 1), IC.call 0, IC.base (I.movz 1)] = false := by decide +kernel
end SirZBody
