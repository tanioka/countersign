import SirZCallS
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# B3: 抽象の積んだ枠 `St.stk` と実機の `x29` の鎖の対応

`St.stk` は呼ぶ側の枠と戻り先 `(m0, l0)` の列。実機では各フレームの `[x29]` に呼ぶ側の `x29`、`[x29+8]` に戻り先 `x30` が
保存され、呼ぶ側の枠のスロット `k`(局所 `k < F0`)は `呼ぶ側の x29 + k` にある。`StkRel` はこの対応(鎖は高い番地へ進む)。
`enter` が `prologue` に対応して `StkRel` を保つこと(`enter_stkrel`)を示す。
-/
namespace SirZStk

/-- 鎖 `x29` から、`Fs`(各呼ぶ側の枠の大きさ)・`stk` の対応。鎖は `x29 + 16 ≤ 呼ぶ側の x29` と高くなる。 -/
def StkRel (A : Nat) (mem : Mem) : Nat → List Nat → List ((Nat → SirZAsm.W) × Nat) → Prop
  | _, [], [] => True
  | x29, F0 :: Fs, (m0, l0) :: rest =>
      mem (x29 + 8) = BitVec.ofNat 64 l0 ∧ x29 + 16 ≤ (mem x29).toNat ∧ F0 ≤ A ∧
      (∀ k < F0, mem ((mem x29).toNat + k) = m0 k) ∧ StkRel A mem (mem x29).toNat Fs rest
  | _, _, _ => False

/-- 記憶が `bound` 未満でしか変わらず、鎖が `bound` 以上なら `StkRel` は保たれる -/
theorem StkRel_congr (A : Nat) (mem mem' : Mem) (bound : Nat) (hsame : ∀ a, bound ≤ a → mem' a = mem a) :
    ∀ (Fs : List Nat) (stk : List ((Nat → SirZAsm.W) × Nat)) (x29 : Nat), bound ≤ x29 →
      StkRel A mem x29 Fs stk → StkRel A mem' x29 Fs stk := by
  intro Fs
  induction Fs with
  | nil => intro stk x29 _ h; cases stk <;> simpa [StkRel] using h
  | cons F0 Fs ih =>
    intro stk x29 hb h
    cases stk with
    | nil => exact absurd h (by simp [StkRel])
    | cons mk rest =>
      obtain ⟨m0, l0⟩ := mk
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have e0 : mem' x29 = mem x29 := hsame _ hb
      have e8 : mem' (x29 + 8) = mem (x29 + 8) := hsame _ (by omega)
      have hp : bound ≤ (mem x29).toNat := by omega
      refine ⟨by rw [e8]; exact h1, by rw [e0]; exact h2, h3, ?_, ?_⟩
      · intro k hk
        rw [e0, hsame _ (by omega)]; exact h4 k hk
      · rw [e0]; exact ih rest _ hp h5

/-- **`enter` は `prologue` に対応する**: 呼ぶ側の `x29`(`= (e.r 29).toNat`)の枠の局所 `k < F0`(`F0 ≤ A`)が実機の記憶と合い、
`x29 の鎖` が `stk` と合うとき、`prologue F` のあと新しい鎖(`x29' = sp1 - F`)は `(s.m, s.lr) :: stk` と合う。
新しい枠は呼ぶ側の枠より下(`x29' + 16 ≤ 呼ぶ側の x29`)にある。 -/
theorem enter_stkrel (A F F0 : Nat) (Fs : List Nat) (stk : List ((Nat → SirZAsm.W) × Nat)) (s : St) (e : FSt)
    (hF : F ≤ (e.r 31).toNat) (hF0A : F0 ≤ A)
    (hsep : ((e.r 31).toNat - F) + 16 ≤ (e.r 29).toNat)
    (hlr : e.r 30 = BitVec.ofNat 64 s.lr)
    (hloc : ∀ k < F0, e.m ((e.r 29).toNat + k) = s.m k)
    (hSR : StkRel A e.m (e.r 29).toNat Fs stk) :
    StkRel A (prologue F e).m ((prologue F e).r 29).toNat (F0 :: Fs) ((s.m, s.lr) :: stk) := by
  have hx : ((prologue F e).r 29).toNat = (e.r 31).toNat - F := prologue_x29 F e hF
  have h31 : ((e.r 31) - BitVec.ofNat 64 F).toNat = (e.r 31).toNat - F := by
    have := prologue_x29 F e hF
    simpa [prologue] using this
  rw [hx]
  have m0 : (prologue F e).m ((e.r 31).toNat - F) = e.r 29 := by
    simp only [prologue, h31]; simp
  have m8 : (prologue F e).m ((e.r 31).toNat - F + 8) = e.r 30 := by
    simp only [prologue, h31]
    rw [if_neg (by omega)]; simp
  have hsame : ∀ a, (e.r 31).toNat - F + 16 ≤ a → (prologue F e).m a = e.m a := by
    intro a ha
    simp only [prologue, h31]
    rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨by rw [m8, hlr], by rw [m0]; exact hsep, hF0A, ?_, ?_⟩
  · intro k hk
    rw [m0, hsame _ (by omega)]; exact hloc k hk
  · rw [m0]
    exact StkRel_congr A e.m _ ((e.r 31).toNat - F + 16) hsame Fs stk _ hsep hSR

/-- **`leave` は `epilogue` に対応する**: 鎖が `(m0, l0) :: rest` と合うとき、`epilogue` のあと `x29` は呼ぶ側の `x29`、`x30` は `l0`、
呼ぶ側の局所 `k < F0` は `m0 k`、残りの鎖は `rest` と合う(記憶は変わらない)。 -/
theorem leave_stkrel (A F F0 : Nat) (Fs : List Nat) (m0 : Nat → SirZAsm.W) (l0 : Nat) (rest : List ((Nat → SirZAsm.W) × Nat))
    (e : FSt) (hSR : StkRel A e.m (e.r 29).toNat (F0 :: Fs) ((m0, l0) :: rest)) :
    (epilogue F e).r 30 = BitVec.ofNat 64 l0 ∧
    (epilogue F e).m = e.m ∧
    (∀ k < F0, (epilogue F e).m (((epilogue F e).r 29).toNat + k) = m0 k) ∧
    StkRel A (epilogue F e).m ((epilogue F e).r 29).toNat Fs rest := by
  obtain ⟨h1, _, _, h4, h5⟩ := hSR
  have h29 : (epilogue F e).r 29 = e.m (e.r 29).toNat := by simp [epilogue]
  have h30 : (epilogue F e).r 30 = e.m ((e.r 29).toNat + 8) := by simp [epilogue]
  have hm : (epilogue F e).m = e.m := rfl
  refine ⟨by rw [h30]; exact h1, hm, ?_, ?_⟩
  · intro k hk; rw [hm, h29]; exact h4 k hk
  · rw [hm, h29]; exact h5

/-- **本体を走ったあとの出口**: 入口 `prologue F e` のあと本体が `sp1`(入口の `sp`)以上の番地を変えず、保存領域 `[x29']`・`[x29'+8]`
と `x29` を保ったまま状態 `t` に着いたなら、`epilogue F t` は呼ぶ側の `x29`・`x30 = s.lr`・局所 `s.m` を戻し、残りの鎖は `stk` と合う。 -/
theorem body_leave_stkrel (A F F0 : Nat) (Fs : List Nat) (stk : List ((Nat → SirZAsm.W) × Nat)) (s : St) (e t : FSt)
    (hF : F ≤ (e.r 31).toNat) (hF0A : F0 ≤ A)
    (hsp : (e.r 31).toNat ≤ (e.r 29).toNat)
    (hlr : e.r 30 = BitVec.ofNat 64 s.lr)
    (hloc : ∀ k < F0, e.m ((e.r 29).toNat + k) = s.m k)
    (hSR : StkRel A e.m (e.r 29).toNat Fs stk)
    (ht29 : t.r 29 = (prologue F e).r 29)
    (htm0 : t.m ((e.r 31).toNat - F) = e.r 29) (htm8 : t.m ((e.r 31).toNat - F + 8) = e.r 30)
    (htabove : ∀ a, (e.r 31).toNat ≤ a → t.m a = e.m a) (hF16 : 16 ≤ F) :
    (epilogue F t).r 29 = e.r 29 ∧ (epilogue F t).r 30 = BitVec.ofNat 64 s.lr ∧
    (∀ k < F0, t.m ((e.r 29).toNat + k) = s.m k) ∧ StkRel A t.m (e.r 29).toNat Fs stk := by
  have hsep : ((e.r 31).toNat - F) + 16 ≤ (e.r 29).toNat := by omega
  have hx : ((prologue F e).r 29).toNat = (e.r 31).toNat - F := prologue_x29 F e hF
  have hE := enter_stkrel A F F0 Fs stk s e hF hF0A hsep hlr hloc hSR
  rw [hx] at hE
  have ht29' : (t.r 29).toNat = (e.r 31).toNat - F := by rw [ht29]; exact hx
  have hT : StkRel A t.m (t.r 29).toNat (F0 :: Fs) ((s.m, s.lr) :: stk) := by
    rw [ht29']
    obtain ⟨_, _, h3, h4, h5⟩ := hE
    have hm0 := htm0
    have hm8 := htm8
    refine ⟨by rw [htm8, hlr], by rw [htm0]; exact hsep, h3, ?_, ?_⟩
    · intro k hk
      rw [htm0, htabove _ (by omega)]
      have := hloc k hk
      exact this
    · rw [htm0]
      exact StkRel_congr A e.m t.m (e.r 31).toNat (fun a ha => htabove a ha) Fs stk _ hsp hSR
  obtain ⟨b1, b2, b3, b4⟩ := leave_stkrel A F F0 Fs s.m s.lr stk t hT
  have h29 : (epilogue F t).r 29 = e.r 29 := by
    simp only [epilogue, if_true, ht29']; rw [htm0]
  refine ⟨h29, b1, ?_, ?_⟩
  · intro k hk
    have := b3 k hk
    rw [h29, b2] at this; exact this
  · have := b4
    rw [h29, b2] at this; exact this

end SirZStk
