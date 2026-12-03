import SirZAsm
import SirZHeap

/-!
# L(リスト)を返す再帰の関数 `g` の組み立てコード(`gen_build`)の模型

`g : n ? n < 1 : 7 8 / (g (n - 1))~ 5` のように、深さが Int のカウンタで決まる L の再帰。文字列の `buildCode`(`gen_build_str`)と形が違う:
要る個数は最初に定数でまとめて数え(`mov x9,#k`)、要素は `mov x0,#c` + `blockT`(`ldr x9,[書く位置]; str x0,[x9]; add x9,x9,#8; str x9,[書く位置]`)で書く。
自分への直書きの呼びは `gCall`(文字列の `g` と同じ `intCall`)で、返った個数ぶん位置を進める(`addL`)。
-/

namespace SirZH
open SirZAsm

/-- L の組み立ての項: 定数の要素、自分への直書きの呼び(`cl` は呼びの中身) -/
inductive LIt
  | sc (c : Int)
  | call (cl : Array I3)

def LIt.wr (sh scur : Nat) : LIt → Array I3
  | .sc c => #[bb (I.movi 0 c)] ++ (blockT sh scur).toArray
  | .call cl => cl ++ #[bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)]

def lWr (sh scur : Nat) : List LIt → Array I3
  | [] => #[]
  | it :: r => it.wr sh scur ++ lWr sh scur r

def lHasCall : List LIt → Bool
  | [] => false
  | .call _ :: _ => true
  | _ :: r => lHasCall r

def lCap (cap : Nat) (items : List LIt) : Array I3 :=
  if lHasCall items then #[I3.subR 10 10 9, bb (I.str 10 cap)] else #[]

/-- `gen_build` の全体(要る個数 `k` を定数で置く → 入るか → 入るなら左から書く → `x0` = 先頭・`x1` = 個数、入らなければ `x0 = x1 = 0`) -/
def lBuild (sh tot scur sdest slim cap k : Nat) (items : List LIt) : Array I3 :=
  #[bb (I.movi 9 k), bb (I.str 9 tot)] ++
    (#[bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10,
        I3.bhi ((lWr sh scur items).size + (shiftBlk sh).size + 7 + (lCap cap items).size)] ++
    (lCap cap items ++ (#[bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ (lWr sh scur items ++
    (#[bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh ++
    #[bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)]))))))

/-- 底の枝: 定数 `cb` の並び -/
def lBase (sh : Nat) (cb : List Int) : Array I3 :=
  lBuild sh gTot gSc gSd gSl gCap cb.length (cb.map LIt.sc)

/-- 本体: 自己呼び + 定数 `ct` の並び -/
def lBodyC (sh : Nat) (ct : List Int) (t : Int) : Array I3 :=
  lBuild sh gTot gSc gSd gSl gCap ct.length (LIt.call (gCall t) :: ct.map LIt.sc)

def lBodyAll (sh : Nat) (cb ct : List Int) (t : Int) : Array I3 :=
  brGuard gN (lBase sh cb).size ++ (lBase sh cb ++ (#[bb (I.b ((lBodyC sh ct t).size + 1))] ++ lBodyC sh ct t))

/-- 関数全体(`enter`・前処理・枝の判定・底の枝・本体・`leave`・`ret`) -/
def lFrame (sh : Nat) (cb ct : List Int) (t : Int) : Array I3 := fnFrame gPre (lBodyAll sh cb ct t)

end SirZH
