import SirZProg
open SirZAsm SirZF

/-!
# 橋 (1) の段階 B2 の土台: 呼びの神託 κ

`FI.call id` の出力は固定の混ぜ関数 `callmix id` だった。実際の呼び先 `id` が返す値で置き換えて
「`P` は `F` を返す」を呼びを含む本体でも言うために、`callmix` を任意の神託 `κ : Nat → FSt → W` に一般化する。
既存の定理は触らず、`κ := callmix` のとき元の `fstep`/`lstep`/`Halts` と一致することを示す(保守的な拡張)。
-/
namespace SirZF

/-- `call` の 1 歩を神託 `κ` で(`fstep` の `call` の場合と同じ形) -/
def callK (κ : Nat → FSt → W) (id : Nat) (s : FSt) : FSt :=
  let s' : FSt := { s with pc := s.pc + 1 }
  let t : FSt := { s' with r := fun x => if x < 19 then κ id s + BitVec.ofNat 64 x else s.r x }
  ({ t with m := fun k => if k = WORLD then κ id s * BitVec.ofNat 64 31 + 1 else s.m k }).flagsSub 0 0

def fstepK (κ : Nat → FSt → W) (i : FI) (f : FSt) : FSt :=
  match i with
  | .call id => callK κ id f
  | i => fstep i f

theorem fstepK_callmix (i : FI) (f : FSt) : fstepK callmix i f = fstep i f := by
  cases i <;> simp [fstepK, callK, fstep]

theorem fstepK_nocall (κ : Nat → FSt → W) (i : FI) (h : ∀ id, i ≠ .call id) (f : FSt) : fstepK κ i f = fstep i f := by
  cases i <;> first | rfl | exact absurd rfl (h _)

def lstepK (κ : Nat → FSt → W) (P : List Item) (f : FSt) : FSt :=
  match P[f.pc]? with
  | some (.ins i) => fstepK κ i f
  | _ => lstep P f

inductive HaltsK (κ : Nat → FSt → W) (P : List Item) : FSt → FSt → Prop
  | stop (f) (h : P.length ≤ f.pc) : HaltsK κ P f f
  | step (f f2) (h : f.pc < P.length) : HaltsK κ P (lstepK κ P f) f2 → HaltsK κ P f f2

theorem lstepK_callmix (P : List Item) (f : FSt) : lstepK callmix P f = lstep P f := by
  unfold lstepK
  cases hp : P[f.pc]? with
  | none => rfl
  | some it => cases it <;> simp [fstepK_callmix, lstep, hp]

/-- `κ := callmix` なら、神託つきの実行は元の実行と同じ -/
theorem haltsK_callmix {P : List Item} {f g : FSt} : HaltsK callmix P f g ↔ Halts P f g := by
  constructor
  · intro h
    induction h with
    | stop f h => exact Halts.stop f h
    | step f f2 h _ ih => exact Halts.step f f2 h (by rw [← lstepK_callmix]; exact ih)
  · intro h
    induction h with
    | stop f h => exact HaltsK.stop f h
    | step f f2 h _ ih => exact HaltsK.step f f2 h (by rw [lstepK_callmix]; exact ih)

/-- 呼びの結果は、引数 x0〜x7 と世界だけで決まる神託 -/
def ArgDep (κ : Nat → FSt → W) : Prop :=
  ∀ id (f g : FSt), (∀ i, i < 8 → f.r i = g.r i) → f.m WORLD = g.m WORLD → κ id f = κ id g

/-- `callmix` は引数・世界のほかに記憶の神託の表にも依る(表が等しい状態では引数だけで決まる) -/
theorem callmix_argDep_tbl (id : Nat) (f g : FSt) (h : ∀ i, i < 8 → f.r i = g.r i) (hw : f.m WORLD = g.m WORLD)
    (ht : ∀ k, ORC ≤ k → f.m k = g.m k) : callmix id f = callmix id g := by
  simp only [callmix, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega), hw]
  exact ht _ (by omega)

/-- 呼びの後の x0 は神託の値 -/
theorem callK_x0 (κ : Nat → FSt → W) (id : Nat) (f : FSt) : (callK κ id f).r 0 = κ id f := by
  simp [callK, FSt.flagsSub]

end SirZF
#print axioms SirZF.haltsK_callmix
