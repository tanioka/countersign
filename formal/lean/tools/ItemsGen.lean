import SirZLoopF
open SirZT SirZF SirZStkArg SirZBody

namespace ItemsGen
instance : Inhabited LC := ⟨.back 0⟩
def showC : Cond → String
  | .ne => "ne" | .eq => "eq" | .vs => "vs" | .lt => "lt" | .ge => "ge" | .gt => "gt" | .le => "le"
def sI (n : Int) : String := if n < 0 then s!"({n})" else s!"{n}"
def showI : I → String
  | .movz d => s!"(I.movz {d})" | .mov d a => s!"(I.mov {d} {a})" | .cmpR a b => s!"(I.cmpR {a} {b})"
  | .cmpI a n => s!"(I.cmpI {a} {n})" | .cmpAsr a b sh => s!"(I.cmpAsr {a} {b} {sh})"
  | .adds d a b => s!"(I.adds {d} {a} {b})" | .subs d a b => s!"(I.subs {d} {a} {b})" | .mul d a b => s!"(I.mul {d} {a} {b})"
  | .smulh d a b => s!"(I.smulh {d} {a} {b})" | .sdiv d a b => s!"(I.sdiv {d} {a} {b})"
  | .msub d a b c => s!"(I.msub {d} {a} {b} {c})" | .csel d a b c => s!"(I.csel {d} {a} {b} Cond.{showC c})"
  | .bc c t => s!"(I.bc Cond.{showC c} {t})" | .b t => s!"(I.b {t})" | .movi d n => s!"(I.movi {d} {sI n})"
  | .str a k => s!"(I.str {a} {k})" | .ldr d k => s!"(I.ldr {d} {k})" | .neg d a => s!"(I.neg {d} {a})"
  | .ccmpVc a => s!"(I.ccmpVc {a})" | .ccmpEq a => s!"(I.ccmpEq {a})" | .bvsC => "I.bvsC" | .adrpI => "I.adrpI" | .strF => "I.strF"

def tgtOf (j : Nat) : LC → Option Nat
  | .ic (.base (.bc _ t)) => some (j + t) | .ic (.base (.b t)) => some (j + t)
  | .ic (.base .bvsC) => some (j + 2) | .back t => some (j - t) | _ => none

def item (j : Nat) : LC → String
  | .ic (.base (.bc c t)) => s!".bcL (embC .{showC c}) {j + t + 1}"
  | .ic (.base (.b t)) => s!".bL {j + t + 1}"
  | .ic (.base .bvsC) => s!".ovL {j + 3}"
  | .ic (.base x) => s!".ins (emb {showI x})"
  | .ic (.call id) => s!".ins (FI.call {id})"
  | .back t => s!".bL {j - t + 1}"

/-- 実の asm と同じ置き方(飛び先にだけラベル。`head` なら先頭にも)の項目列 -/
def items (q : Array LC) (head : Bool) : String := Id.run do
  let n := q.size
  let tg := (List.range n).filterMap (fun j => q[j]? >>= tgtOf j)
  let mut out : List String := []
  for j in List.range n do
    if tg.contains j || (head && j == 0) then out := out ++ [s!".lab {j + 1}"]
    out := out ++ [item j (q[j]!)]
  if tg.contains n then out := out ++ [s!".lab {n + 1}"]
  return "[" ++ ", ".intercalate out ++ "]"

end ItemsGen
