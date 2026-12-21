import SirZCallW
open SirZT SirZF SirZStkArg SirZBody

/-!
# 神託の表と `HaltsK`(SirZCallX)

`callmix` は記憶 `m` の表(`ORC` 以上の番地)を読む。任意の `ArgDep κ` は、表を `κ` で埋めた状態
(`TblOf κ f`)なら `fstepK κ` が `fstep` と一致する。したがって `κ` を持ち回らずに、既存の `fstep` の結果
(`callee_transport` など)を `HaltsK κ` に使える。
-/
namespace SirZF

/-- `2^64` 進の数字 -/
abbrev BB : Nat := 2 ^ 64

/-- 番号 `n` から引数を取り出した仮の状態(x0〜x7 と世界) -/
def fakeOf (n : Nat) : FSt :=
  let aw := n % BB
  let n1 := n / BB
  let a7 := n1 % BB
  let n2 := n1 / BB
  let a6 := n2 % BB
  let n3 := n2 / BB
  let a5 := n3 % BB
  let n4 := n3 / BB
  let a4 := n4 % BB
  let n5 := n4 / BB
  let a3 := n5 % BB
  let n6 := n5 / BB
  let a2 := n6 % BB
  let n7 := n6 / BB
  let a1 := n7 % BB
  let n8 := n7 / BB
  let a0 := n8 % BB
  { r := fun i => if i = 0 then BitVec.ofNat 64 a0 else if i = 1 then BitVec.ofNat 64 a1 else if i = 2 then BitVec.ofNat 64 a2
      else if i = 3 then BitVec.ofNat 64 a3 else if i = 4 then BitVec.ofNat 64 a4 else if i = 5 then BitVec.ofNat 64 a5
      else if i = 6 then BitVec.ofNat 64 a6 else if i = 7 then BitVec.ofNat 64 a7 else 0
    m := fun k => if k = WORLD then BitVec.ofNat 64 aw else 0
    n := false, z := false, c := false, v := false, pc := 0 }

/-- 番号から呼びの関数番号 -/
def idOf (n : Nat) : Nat := n / BB / BB / BB / BB / BB / BB / BB / BB / BB

/-- `κ` の表: 番地 `ORC + n` の値 -/
def tblF (κ : Nat → FSt → SirZT.W) (c : Nat) : SirZT.W := κ (idOf (c - ORC)) (fakeOf (c - ORC))

/-- 状態 `f` の記憶が `κ` の表を持つ -/
def TblOf (κ : Nat → FSt → SirZT.W) (f : FSt) : Prop := ∀ c, ORC ≤ c → f.m c = tblF κ c

theorem enc_div_mod (x y : Nat) (hy : y < BB) : (x * BB + y) % BB = y ∧ (x * BB + y) / BB = x := by
  unfold BB at *; constructor <;> omega

theorem bv_lt (x : SirZT.W) : x.toNat < BB := x.isLt

/-- 番号から取り出した引数は、番号を作った引数に戻る -/
theorem fake_enc (id : Nat) (f : FSt) :
    idOf (encO id (f.r 0) (f.r 1) (f.r 2) (f.r 3) (f.r 4) (f.r 5) (f.r 6) (f.r 7) (f.m WORLD)) = id ∧
    (∀ i, i < 8 → (fakeOf (encO id (f.r 0) (f.r 1) (f.r 2) (f.r 3) (f.r 4) (f.r 5) (f.r 6) (f.r 7) (f.m WORLD))).r i = f.r i) ∧
    (fakeOf (encO id (f.r 0) (f.r 1) (f.r 2) (f.r 3) (f.r 4) (f.r 5) (f.r 6) (f.r 7) (f.m WORLD))).m WORLD = f.m WORLD := by
  have e : encO id (f.r 0) (f.r 1) (f.r 2) (f.r 3) (f.r 4) (f.r 5) (f.r 6) (f.r 7) (f.m WORLD) =
      ((((((((id * BB + (f.r 0).toNat) * BB + (f.r 1).toNat) * BB + (f.r 2).toNat) * BB + (f.r 3).toNat) * BB + (f.r 4).toNat) * BB
        + (f.r 5).toNat) * BB + (f.r 6).toNat) * BB + (f.r 7).toNat) * BB + (f.m WORLD).toNat := by
    simp [encO, BB]
  rw [e]
  -- 桁を 1 つずつ外す
  have step : ∀ (x : Nat) (y : SirZT.W), (x * BB + y.toNat) % BB = y.toNat ∧ (x * BB + y.toNat) / BB = x :=
    fun x y => enc_div_mod x y.toNat (bv_lt y)
  obtain ⟨m0, d0⟩ := step id (f.r 0)
  obtain ⟨m1, d1⟩ := step (id * BB + (f.r 0).toNat) (f.r 1)
  obtain ⟨m2, d2⟩ := step ((id * BB + (f.r 0).toNat) * BB + (f.r 1).toNat) (f.r 2)
  obtain ⟨m3, d3⟩ := step (((id * BB + (f.r 0).toNat) * BB + (f.r 1).toNat) * BB + (f.r 2).toNat) (f.r 3)
  obtain ⟨m4, d4⟩ := step ((((id * BB + (f.r 0).toNat) * BB + (f.r 1).toNat) * BB + (f.r 2).toNat) * BB + (f.r 3).toNat) (f.r 4)
  obtain ⟨m5, d5⟩ := step (((((id * BB + (f.r 0).toNat) * BB + (f.r 1).toNat) * BB + (f.r 2).toNat) * BB + (f.r 3).toNat) * BB + (f.r 4).toNat) (f.r 5)
  obtain ⟨m6, d6⟩ := step ((((((id * BB + (f.r 0).toNat) * BB + (f.r 1).toNat) * BB + (f.r 2).toNat) * BB + (f.r 3).toNat) * BB + (f.r 4).toNat) * BB + (f.r 5).toNat) (f.r 6)
  obtain ⟨m7, d7⟩ := step (((((((id * BB + (f.r 0).toNat) * BB + (f.r 1).toNat) * BB + (f.r 2).toNat) * BB + (f.r 3).toNat) * BB + (f.r 4).toNat) * BB + (f.r 5).toNat) * BB + (f.r 6).toNat) (f.r 7)
  obtain ⟨m8, d8⟩ := step ((((((((id * BB + (f.r 0).toNat) * BB + (f.r 1).toNat) * BB + (f.r 2).toNat) * BB + (f.r 3).toNat) * BB + (f.r 4).toNat) * BB + (f.r 5).toNat) * BB + (f.r 6).toNat) * BB + (f.r 7).toNat) (f.m WORLD)
  refine ⟨?_, ?_, ?_⟩
  · simp only [idOf, d8, d7, d6, d5, d4, d3, d2, d1, d0]
  · intro i hi
    simp only [fakeOf, m8, d8, m7, d7, m6, d6, m5, d5, m4, d4, m3, d3, m2, d2, m1, d1, m0, d0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [fakeOf, m8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp

/-- 表のある状態では、`callmix` は `κ` と一致する -/
theorem callmix_of_tbl (κ : Nat → FSt → SirZT.W) (hκ : ArgDep κ) (f : FSt) (hf : TblOf κ f) (id : Nat) :
    callmix id f = κ id f := by
  obtain ⟨h1, h2, h3⟩ := fake_enc id f
  have hc : callmix id f = tblF κ (ORC + encO id (f.r 0) (f.r 1) (f.r 2) (f.r 3) (f.r 4) (f.r 5) (f.r 6) (f.r 7) (f.m WORLD)) := by
    unfold callmix
    exact hf _ (by omega)
  rw [hc]
  unfold tblF
  simp only [Nat.add_sub_cancel_left, h1]
  exact hκ id _ _ (fun i hi => h2 i hi) h3

theorem fstepK_of_tbl (κ : Nat → FSt → SirZT.W) (hκ : ArgDep κ) (f : FSt) (hf : TblOf κ f) (i : FI) :
    fstepK κ i f = fstep i f := by
  cases i with
  | call id => simp [fstepK, callK, fstep, callmix_of_tbl κ hκ f hf id]
  | _ => rfl

theorem lstepK_of_tbl (κ : Nat → FSt → SirZT.W) (hκ : ArgDep κ) (P : List Item) (f : FSt) (hf : TblOf κ f) :
    lstepK κ P f = lstep P f := by
  unfold lstepK
  cases hp : P[f.pc]? with
  | none => rfl
  | some it => cases it <;> simp [fstepK_of_tbl κ hκ f hf, lstep, hp]

/-- 枠 `str` が表に触れない命令は、表の番地の記憶を変えない -/
theorem fstep_m_ge (i : FI) (hs : ∀ a k, i = FI.str a k → k < ORC) (f : FSt) :
    ∀ c, ORC ≤ c → (fstep i f).m c = f.m c := by
  intro c hc
  by_cases hb : i.nb = true
  · exact fstep_tbl i hb f c hc
  · cases i <;> simp [FI.nb] at hb <;> first | (have := hs _ _ rfl; omega) | (simp [fstep]; try (split <;> rfl)) | (simp [fstep])

theorem lstep_m_ge (P : List Item) (hP : ∀ (p a k : Nat), P[p]? = some (Item.ins (FI.str a k)) → k < ORC) (f : FSt) :
    ∀ c, ORC ≤ c → (lstep P f).m c = f.m c := by
  intro c hc
  unfold lstep
  cases hp : P[f.pc]? with
  | none => rfl
  | some it =>
    cases it with
    | ins i => exact fstep_m_ge i (fun a k h => hP f.pc a k (h ▸ hp)) f c hc
    | lab l => rfl
    | bcL cd l => simp only []; split <;> rfl
    | bL l => rfl
    | tbzL nz r b l => simp only []; split <;> rfl
    | cbzL nz r l => simp only []; split <;> rfl
    | ovL l => simp only []; split <;> rfl

/-- **`HaltsK κ` は表つきの `Halts`**: 表を `κ` で埋めた状態(`TblOf κ f`)から、`κ` つきの実行は元の実行と一致する -/
theorem haltsK_to_halts (κ : Nat → FSt → SirZT.W) (hκ : ArgDep κ) (P : List Item)
    (hP : ∀ (p a k : Nat), P[p]? = some (Item.ins (FI.str a k)) → k < ORC) {f g : FSt}
    (h : HaltsK κ P f g) (hf : TblOf κ f) : Halts P f g := by
  induction h with
  | stop f h => exact Halts.stop f h
  | step f f2 h _ ih =>
    rw [lstepK_of_tbl κ hκ P f hf] at ih
    exact Halts.step f f2 h (ih (fun c hc => by rw [lstep_m_ge P hP f c hc]; exact hf c hc))

theorem halts_to_haltsK (κ : Nat → FSt → SirZT.W) (hκ : ArgDep κ) (P : List Item)
    (hP : ∀ (p a k : Nat), P[p]? = some (Item.ins (FI.str a k)) → k < ORC) {f g : FSt}
    (h : Halts P f g) (hf : TblOf κ f) : HaltsK κ P f g := by
  induction h with
  | stop f h => exact HaltsK.stop f h
  | step f f2 h _ ih =>
    refine HaltsK.step f f2 h ?_
    rw [lstepK_of_tbl κ hκ P f hf]
    exact ih (fun c hc => by rw [lstep_m_ge P hP f c hc]; exact hf c hc)

/-- **値の橋(`κ` 版)**: `callee_transport` の前の実行を、呼びが神託 `κ` に答える実行 `HaltsK κ` にする。
`κ` は引数・世界だけに依る(`ArgDep`)。実機の引数領域(`sp1 + j`)に、`κ` の表を置く(`htbl`)。 -/
theorem callee_transport_K (κ : Nat → FSt → SirZT.W) (hκ : ArgDep κ)
    (A sp1 Fa Fb : Nat) (hF16a : 16 ≤ Fa) (hF16b : 16 ≤ Fb) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1)
    (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P Q : List Item) (hok : promoteOK ws P Q = true) (hvP : PV A Fa P) (hvQ : PV A Fb Q)
    (hspP : SP P) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (hstrP : ∀ (p a k : Nat), P[p]? = some (Item.ins (FI.str a k)) → k < ORC)
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (p : Nat) (i : FI), Q[p]? = some (Item.ins i) → i.nb = true)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1) (hpa : ea.pc = 0) (hpb : eb.pc = 0)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv : ea.v = eb.v) (hio : ea.iovf = eb.iovf)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (htbl : ∀ c, ORC ≤ c → ea.m (sp1 + (c - A)) = tblF κ c)
    (g : FSt) (hh : HaltsK κ P (toAbs A sp1 Fa (prologue Fa ea)) g)
    (v : SirZT.W) (hg0 : g.r 0 = v) (hfresh : Fresh ws (.reg 0) = true) :
    ∃ tb, RHalts A sp1 Fb Q (prologue Fb eb) tb ∧ tb.r 0 = v := by
  have hTbl : TblOf κ (toAbs A sp1 Fa (prologue Fa ea)) := by
    intro c hc'
    have hA : A ≤ c := by have := hW; unfold WORLD at this; unfold ORC at hc'; omega
    simp only [toAbs, absMem, view]
    have h1 : ¬ c < A := by omega
    simp only [h1, if_false]
    have hsp := prologue_x29 Fa ea (by omega)
    simp only [prologue, if_true] at hsp
    rw [hea] at hsp
    simp only [prologue, hsp]
    rw [if_neg (by omega), if_neg (by omega)]
    exact htbl c hc'
  exact callee_transport A sp1 Fa Fb hF16a hF16b hFa hFb hAa hAb hW ws P Q hok hvP hvQ hspP hspQ hws DQ hDQ hDQ0 hnbQ
    ea eb hea heb hpa hpb hr hn hz hc hv hio hargs g (haltsK_to_halts κ hκ P hstrP hh hTbl) v hg0 hfresh

end SirZF
