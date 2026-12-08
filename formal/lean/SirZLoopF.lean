import SirZLoopE
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (5): 検査器つきの結論(SirZLoopF)

`loop_ok`(`SirZAsm`)の結論(`Steps2` で `a0 + |body|` に着き `x0 = encode …`)と、本体の出力 `c`(`I2` 列)の検査器の結果から、
実機 `HaltsK` が同じ値で止まることを出す。呼び先の契約は `Steps2` の形(`hcall`)と「道が終わりに途中で着かない」(`hav`)で与える。
-/
namespace SirZBody

theorem loop_real_chk (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 c : Array I2) (a : Nat) (q : Array LC) (hmap : c.mapM toLC = some q)
    (hG : ∀ (k : Nat) (x : I2), c[k]? = some x → P2[a + k]? = some x) (hF : fwdbL q = true) (s0 : St)
    (hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2[a + j]? = some (.bl t) → ∀ s : St, Steps2 P2 s0 s → s.pc = a + j →
      ∃ s'', Steps2 P2 (step2 (.bl t) s) s'' ∧ s''.pc = a + j + 1 ∧ s''.r 0 = κ id (liftF s) ∧ s''.m = s.m)
    (hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2[a + j]? = some (.bl t) → ∀ s : St, Steps2 P2 s0 s → s.pc = a + j →
      ∀ s'', Steps2 P2 (step2 (.bl t) s) s'' → s''.pc = a + j + 1 →
      ∀ u, Steps2 P2 (step2 (.bl t) s) u → Steps2 P2 u s'' → u.pc = a + q.size → u = s'')
    (hS : Stable P2 (a + q.size))
    (P : List Item) (hlab : labOKbL P q = true) (D : List (List RL)) (hD : dacbL ar q D = true) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (hs0 : s0.pc = a) (v : SirZAsm.W) (s' : St) (hreal : Steps2 P2 s0 s' ∧ s'.pc = a + q.size ∧ s'.r 0 = v)
    (f : FSt) (hrel : RelX (relS a s0) f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v :=
  real_loop_returns_reach κ ar h8 hκ P2 a q (embedL_of_mapM P2 c a q hmap hG) (fwdbL_sound q hF) s0
    (callContractL_of_steps2 _ κ P2 a q hcall hav) hS P (labOKbL_sound P q hlab) D (dacbL_sound ar q D hD) hD0 hs0 v s' hreal f hrel hf0

/-- ループ形の「必ず書き済み」の解析: 後ろ向き分岐があるので固定点まで回す(4 回で打ち切る。検査器 `dacbL` が確かめるので、足りなければ検査が落ちるだけ)。入口は全レジスタ・旗、合流は共通部分(縮む一方なので止まる) -/
def autoDL (q : Array LC) : List (List RL) :=
  let n := q.size
  let init : Array (Option (List RL)) := (Array.replicate (n + 1) none).set! 0 (some allRegs)
  let pass (acc : Array (Option (List RL))) := (List.range n).foldl (fun acc j =>
    match acc[j]! with
    | none => acc
    | some Dj =>
      let x := q[j]!
      let out := srcLC x Dj ++ wrLC x
      (succsLC x j).foldl (fun acc t =>
        let t' := min t n
        match acc[t']! with
        | none => acc.set! t' (some out)
        | some d => acc.set! t' (some (interL d out))) acc) acc
  let fin := (List.range 4).foldl (fun acc _ => pass acc) init
  fin.toList.map (fun o => o.getD [])

def dacFinalbL (ar : Nat → Nat) (q : Array LC) : Bool :=
  dacbL ar q (autoDL q) && ((autoDL q).getD q.size []).contains (.r 0)

theorem dacFinalbL_sound (ar : Nat → Nat) (q : Array LC) (h : dacFinalbL ar q = true) :
    DACL ar q (autoDL q) ∧ RL.r 0 ∈ (autoDL q).getD q.size [] := by
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨dacbL_sound ar q _ h.1, h.2⟩

example : (match (loopCode novR (fun _ => 0) (Cn.val (E.cmp .le (E.var 0) (E.lit 0))) (E.var 1)
    [E.op .sub (E.var 0) (E.lit 1), E.op .add (E.var 1) (E.var 0)] 3).mapM toLC with
    | some q => dacFinalbL (fun _ => 2) q | none => false) = true := by decide +kernel

#print axioms loop_real_chk

end SirZBody
