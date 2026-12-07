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

/-- **本体を走ったあとの出口**: 入口 `prologue F e` のあと本体が `T`(`sp1 ≤ T ≤ 呼ぶ側の x29`)以上の番地を変えず、保存領域 `[x29']`・`[x29'+8]`
と `x29` を保ったまま状態 `t` に着いたなら、`epilogue F t` は呼ぶ側の `x29`・`x30 = s.lr`・局所 `s.m` を戻し、残りの鎖は `stk` と合う。 -/
theorem body_leave_stkrel (A F F0 : Nat) (Fs : List Nat) (stk : List ((Nat → SirZAsm.W) × Nat)) (s : St) (e t : FSt)
    (hF : F ≤ (e.r 31).toNat) (hF0A : F0 ≤ A)
    (T : Nat) (hT : (e.r 31).toNat ≤ T) (hsp : T ≤ (e.r 29).toNat)
    (hlr : e.r 30 = BitVec.ofNat 64 s.lr)
    (hloc : ∀ k < F0, e.m ((e.r 29).toNat + k) = s.m k)
    (hSR : StkRel A e.m (e.r 29).toNat Fs stk)
    (ht29 : t.r 29 = (prologue F e).r 29)
    (htm0 : t.m ((e.r 31).toNat - F) = e.r 29) (htm8 : t.m ((e.r 31).toNat - F + 8) = e.r 30)
    (htabove : ∀ a, T ≤ a → t.m a = e.m a) (hF16 : 16 ≤ F) :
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
      exact StkRel_congr A e.m t.m T (fun a ha => htabove a ha) Fs stk _ hsp hSR
  obtain ⟨b1, b2, b3, b4⟩ := leave_stkrel A F F0 Fs s.m s.lr stk t hT
  have h29 : (epilogue F t).r 29 = e.r 29 := by
    simp only [epilogue, if_true, ht29']; rw [htm0]
  refine ⟨h29, b1, ?_, ?_⟩
  · intro k hk
    have := b3 k hk
    rw [h29, b2] at this; exact this
  · have := b4
    rw [h29, b2] at this; exact this

/-! ## 本体の書き込みの範囲(`WORLD` の番地まで)

実機の 1 命令が書く番地は、局所の枠(`sp1` 未満)・積んだ引数のスロット(`sp1 + (n - A)`)・世界の枠(`sp1 + (WORLD - A)`)のどれか。
スロットの番号が `WORLD` 以下なら、`T = sp1 + (WORLD - A) + 1` 以上の番地は変わらない。 -/

/-- 書くスロットの番号が `WORLD` 以下 -/
def inW : FI → Prop
  | .str _ n => n ≤ WORLD
  | _ => True

theorem rfi_above (A sp1 F : Nat) (hF : F ≤ sp1) (hA : F ≤ A) (hW : A ≤ WORLD) (i : FI) (hn : inW i) (hs : slotsOK A F i)
    (s : FSt) (h29 : (s.r 29).toNat = sp1 - F) (a : Nat) (ha : sp1 + (WORLD - A) + 1 ≤ a) :
    (rfi A sp1 F i s).m a = s.m a := by
  by_cases hp : pureI i = true
  · rw [rfi_pure A sp1 F i hp, fstep_pure_keep i hp]
  · cases i with
    | ldr d n => rfl
    | str x n =>
      have hn' : n ≤ WORLD := hn
      simp only [rfi, realStr, h29]
      rw [if_neg]
      have hs' : n < F ∨ A ≤ n := hs
      unfold slotOff; split <;> omega
    | pld d p sz => rfl
    | pldx d p q sh sz => rfl
    | pst v p sz =>
      have hv : view A sp1 F WORLD = sp1 + (WORLD - A) := by unfold view; split <;> omega
      simp only [rfi, realPst, hv]
      rw [if_neg (by omega)]
    | call id =>
      have hv : view A sp1 F WORLD = sp1 + (WORLD - A) := by unfold view; split <;> omega
      simp only [rfi, realCall, FSt.flagsSub, hv]
      rw [if_neg (by omega)]
    | _ => exact absurd (by simp [pureI]) hp

def PW (P : List Item) : Prop := ∀ (p : Nat) (i : FI), P[p]? = some (Item.ins i) → inW i

theorem rlstep_above (A sp1 F : Nat) (hF : F ≤ sp1) (hA : F ≤ A) (hW : A ≤ WORLD) (P : List Item) (hv : PV A F P) (hw : PW P)
    (s : FSt) (h29 : (s.r 29).toNat = sp1 - F) (a : Nat) (ha : sp1 + (WORLD - A) + 1 ≤ a) :
    (rlstep A sp1 F P s).m a = s.m a := by
  unfold rlstep
  cases hP : P[s.pc]? with
  | none => have := (lstep_nonins P s s.m (fun i e => by rw [hP] at e; cases e)).2.1; simp only [hP]; rw [this]
  | some it =>
    cases it with
    | ins i => simp only [hP]; exact rfi_above A sp1 F hF hA hW i (hw s.pc i hP) (hv s.pc i hP).1 s h29 a ha
    | _ =>
      have := (lstep_nonins P s s.m (fun i e => by rw [hP] at e; cases e)).2.1
      simp only [hP]; rw [this]

theorem RHalts_above (A sp1 F : Nat) (hF : F ≤ sp1) (hA : F ≤ A) (hW : A ≤ WORLD) (P : List Item) (hv : PV A F P) (hw : PW P)
    {s t : FSt} (hr : RHalts A sp1 F P s t) (h29 : (s.r 29).toNat = sp1 - F) (a : Nat) (ha : sp1 + (WORLD - A) + 1 ≤ a) :
    t.m a = s.m a := by
  induction hr with
  | stop s _ => rfl
  | step s t _ _ ih =>
    have e29 := rlstep_r29 A sp1 F P hv s
    rw [ih (by rw [e29]; exact h29), rlstep_above A sp1 F hF hA hW P hv hw s h29 a ha]

/-- **実機の呼び先の本体の実行と鎖**: 入口 `prologue F e` から本体 `P` を実機で走らせて `t` に着いたなら、`epilogue F t` は呼ぶ側の `x29`・`x30 = s.lr`・
局所 `s.m` を戻し、残りの鎖は `stk` と合う。本体の書き込みが `T = sp1 + (WORLD - A) + 1` 未満に収まる(`PV`・`PS`・`PW`)ことと、`T ≤ 呼ぶ側の x29` が前提。 -/
theorem real_body_stkrel (A F F0 : Nat) (Fs : List Nat) (stk : List ((Nat → SirZAsm.W) × Nat)) (s : St) (e t : FSt)
    (P : List Item) (hv : PV A F P) (hps : PS P) (hw : PW P)
    (hF16 : 16 ≤ F) (hF : F ≤ (e.r 31).toNat) (hFA : F ≤ A) (hW : A ≤ WORLD) (hF0A : F0 ≤ A)
    (hsp : (e.r 31).toNat + (WORLD - A) + 1 ≤ (e.r 29).toNat)
    (hlr : e.r 30 = BitVec.ofNat 64 s.lr)
    (hloc : ∀ k < F0, e.m ((e.r 29).toNat + k) = s.m k)
    (hSR : StkRel A e.m (e.r 29).toNat Fs stk)
    (hr : RHalts A (e.r 31).toNat F P (prologue F e) t) :
    (epilogue F t).r 29 = e.r 29 ∧ (epilogue F t).r 30 = BitVec.ofNat 64 s.lr ∧
    (∀ k < F0, t.m ((e.r 29).toNat + k) = s.m k) ∧ StkRel A t.m (e.r 29).toNat Fs stk := by
  have hx : ((prologue F e).r 29).toNat = (e.r 31).toNat - F := prologue_x29 F e hF
  have h31 : ((e.r 31) - BitVec.ofNat 64 F).toNat = (e.r 31).toNat - F := by
    have := prologue_x29 F e hF
    simpa [prologue] using this
  have hm0 : (prologue F e).m ((e.r 31).toNat - F) = e.r 29 := by
    simp only [prologue, h31]; simp
  have hm8 : (prologue F e).m ((e.r 31).toNat - F + 8) = e.r 30 := by
    simp only [prologue, h31]
    rw [if_neg (by omega)]; simp
  have hI := RHalts_inv A (e.r 31).toNat F hF16 hF hFA hW P hv hps ((prologue F e).r 29) (e.r 29) (e.r 30) hx hr
    ⟨rfl, by rw [hm0], by rw [hm8]⟩
  obtain ⟨i29, i0, i1⟩ := hI
  have hsame : ∀ a, (e.r 31).toNat - F + 16 ≤ a → (prologue F e).m a = e.m a := by
    intro a ha
    simp only [prologue, h31]
    rw [if_neg (by omega), if_neg (by omega)]
  exact body_leave_stkrel A F F0 Fs stk s e t hF hF0A ((e.r 31).toNat + (WORLD - A) + 1) (by omega) hsp hlr hloc hSR
    i29 i0 i1
    (fun a ha => by
      rw [RHalts_above A (e.r 31).toNat F hF hFA hW P hv hw hr (by rw [hx]) a (by omega)]
      exact hsame a (by omega)) hF16

/-- `PW` の検査器(実際の関数の最適化後の `Q` について Python が `decide +kernel` の文にできる) -/
def inWb : FI → Bool
  | .str _ n => decide (n ≤ WORLD)
  | _ => true

def itemPWb : Item → Bool
  | .ins i => inWb i
  | _ => true

def pwCheck (P : List Item) : Bool := P.all itemPWb

theorem inWb_sound (i : FI) (h : inWb i = true) : inW i := by
  cases i <;> simp_all [inWb, inW]

theorem pwCheck_sound (P : List Item) (h : pwCheck P = true) : PW P := by
  intro p i hp
  have hm : Item.ins i ∈ P := List.mem_of_getElem? hp
  have := List.all_eq_true.mp h _ hm
  simp only [itemPWb] at this
  exact inWb_sound i this

/-- **葉の呼び先の本体の橋(実機・鎖つき)**: `leaf_realG` の結論(最適化後 `Q` が実機で止まり `x0 = v`)に、`epilogue` のあと呼ぶ側の `x29`・`x30`・局所が戻り、鎖が `stk` と合うことを足す。 -/
theorem leaf_real_stkrel (A sp1 Fa Fb : Nat) (hF16a : 16 ≤ Fa) (hF16b : 16 ≤ Fb) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1)
    (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P : List Item) (p : Array I) (hlab : LabOK P p) (Q : List Item) (hok : promoteOK ws (P) Q = true)
    (hvP : PV A Fa (P)) (hvQ : PV A Fb Q)
    (hspP : SP (P)) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (q : Nat) (i : FI), Q[q]? = some (Item.ins i) → i.nb = true)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1) (hpa : ea.pc = 0) (hpb : eb.pc = 0)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv : ea.v = eb.v)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (v : SirZAsm.W) (hspec : ∃ s', Steps p (stOf (toAbs A sp1 Fa (prologue Fa ea))) s' ∧ p.size ≤ s'.pc ∧ s'.r 0 = v)
    (hfresh : Fresh ws (.reg 0) = true)
    (F0 : Nat) (Fs : List Nat) (stk : List ((Nat → SirZAsm.W) × Nat)) (s : St) (hF0A : F0 ≤ A) (hQw : PW Q) (hQs : PS Q)
    (hsp : sp1 + (WORLD - A) + 1 ≤ (eb.r 29).toNat)
    (hlr : eb.r 30 = BitVec.ofNat 64 s.lr)
    (hloc : ∀ k < F0, eb.m ((eb.r 29).toNat + k) = s.m k)
    (hSR : StkRel A eb.m (eb.r 29).toNat Fs stk) :
    ∃ tb, RHalts A sp1 Fb Q (prologue Fb eb) tb ∧ tb.r 0 = v ∧
      (epilogue Fb tb).r 29 = eb.r 29 ∧ (epilogue Fb tb).r 30 = BitVec.ofNat 64 s.lr ∧
      (∀ k < F0, tb.m ((eb.r 29).toNat + k) = s.m k) ∧ StkRel A tb.m (eb.r 29).toNat Fs stk := by
  obtain ⟨tb, hrun, hx0⟩ := leaf_realG A sp1 Fa Fb hF16a hF16b hFa hFb hAa hAb hW ws P p hlab Q hok hvP hvQ hspP hspQ hws DQ hDQ hDQ0 hnbQ
    ea eb hea heb hpa hpb hr hn hz hc hv hargs v hspec hfresh
  have hsp' : (eb.r 31).toNat + (WORLD - A) + 1 ≤ (eb.r 29).toNat := by rw [heb]; exact hsp
  refine ⟨tb, hrun, hx0, ?_⟩
  exact real_body_stkrel A Fb F0 Fs stk s eb tb Q hvQ hQs hQw hF16b (by rw [heb]; exact hFb) hAb hW hF0A hsp' hlr hloc hSR (by rw [heb]; exact hrun)

end SirZStk
