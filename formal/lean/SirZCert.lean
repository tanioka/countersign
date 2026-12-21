import SirZSym
open SirZT SirZF

/-!
# 生存の証明書の検査器 `certB`

`WCert`(`SirZProg.lean`)は pc の集合 `S` についての命題。`S` が有限のリストなら、各要素の検査は
計算でできる。`certB` が通れば `WCert` が成り立つ(`certB_sound`)。
`Lb` は「プログラムの外に出たときに出力として観測されるレジスタ」。
-/
namespace SirZF

def Item.succs (P : List Item) : Item → Nat → List Nat
  | .ins _, k => [k + 1]
  | .lab _, k => [k + 1]
  | .bcL _ l, k => [lidx P l, k + 1]
  | .bL l, k => [lidx P l]
  | .cbzL _ _ l, k => [lidx P l, k + 1]
  | .tbzL _ _ _ l, k => [lidx P l, k + 1]
  | .ovL l, k => [lidx P l, k + 1]

theorem succs_iff (P : List Item) (it : Item) (k k' : Nat) : it.Succ P k k' ↔ k' ∈ it.succs P k := by
  cases it <;> simp [Item.Succ, Item.succs]

/-- 位置つきの全称(項目・その位置の事実・次の位置の事実 を 1 回なめる。`Fs.getD` の引き直しを避ける) -/
def allIdx2 {β : Type} (g : Nat → Item → β → β → Bool) (d : β) : Nat → List Item → List β → Bool
  | _, [], _ => true
  | k, x :: xs, fs => g k x (fs.headD d) (fs.tail.headD d) && allIdx2 g d (k + 1) xs fs.tail

theorem allIdx2_get {β : Type} (g : Nat → Item → β → β → Bool) (d : β) : ∀ (xs : List Item) (fs : List β) (j : Nat),
    allIdx2 g d j xs fs = true → ∀ k it, xs[k]? = some it → g (j + k) it (fs.getD k d) (fs.getD (k + 1) d) = true := by
  intro xs
  induction xs with
  | nil => intro fs j _ k it h; simp at h
  | cons x xs ih =>
    intro fs j h k it hk
    simp only [allIdx2, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp at hk; subst hk
      cases fs with
      | nil => simpa using h.1
      | cons f fs => cases fs <;> simpa using h.1
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have := ih fs.tail (j + 1) h.2 k it hk
      rw [show j + 1 + k = j + (k + 1) by omega] at this
      cases fs with
      | nil => simpa using this
      | cons f fs => simpa using this

theorem ite_getD {β : Type} (Fs : List β) (d : β) (k s : Nat) :
    (if s == k + 1 then Fs.getD (k + 1) d else Fs.getD s d) = Fs.getD s d := by
  by_cases h : s = k + 1
  · subst h; simp
  · simp [h]

def certB (pre post : List Item) (W : List FI) (a : Nat) (Lb : Nat → Bool) (Tb : List Bool) : Bool :=
  let P := pre ++ (W.map Item.ins ++ post)
  let n0 := pre.length
  let m := W.length
  let n := P.length
  let inS := fun k => decide (k < n) && !Tb.getD k false
  allIdx2 (fun k it Tk Tn =>
    Tk ||
    ((decide (k < n0) || k == n0 || decide (n0 + m ≤ k)) &&
    (if k == n0 then inS (n0 + m) || (decide (n ≤ n0 + m) && !Lb a)
     else !it.rd a && (it.wr a || (it.succs P k).all (fun k' =>
       (decide (k' < n) && !(if k' == k + 1 then Tn else Tb.getD k' false)) || (decide (n ≤ k') && !Lb a)))))) false 0 P Tb

/-- `Tb` は「`a` が死んでいると言えない pc」の印(長さ n の Bool 列)。`S` = プログラム内の pc で印の無いもの -/
theorem certB_sound (pre post : List Item) (W : List FI) (a : Nat) (Lb : Nat → Bool) (Tb : List Bool)
    (h : certB pre post W a Lb Tb = true) :
    WCert pre post W a (fun x => Lb x = true) (fun k => k < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k false = false) := by
  intro k hk
  obtain ⟨it, hg⟩ : ∃ it, (pre ++ (W.map Item.ins ++ post))[k]? = some it := ⟨_, List.getElem?_eq_getElem hk.1⟩
  have h1 := allIdx2_get _ _ _ _ 0 h k it hg
  simp only [Nat.zero_add, ite_getD] at h1
  have hkT : Tb.getD k false = false := hk.2
  simp only [hkT, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  obtain ⟨hpos, hrest⟩ := h1
  have hinS : ∀ k', (k' < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k' false = false) →
      k' < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k' false = false := fun k' hk' => hk'
  refine ⟨hk.1, ?_, ?_, ?_⟩
  · rcases hpos with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro hk0
    try dsimp only at hrest
    rw [if_pos hk0] at hrest
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hrest
    rcases hrest with h2 | ⟨h2, h3⟩
    · exact Or.inl (hinS _ h2)
    · exact Or.inr ⟨h2, by simp [h3]⟩
  · intro hk0
    try dsimp only at hrest
    rw [if_neg hk0] at hrest
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hrd, hw⟩ := hrest
    refine ⟨it, hg, hrd, ?_⟩
    rcases hw with hw | hw
    · exact Or.inl hw
    · right
      intro k' hk'
      have := List.all_eq_true.mp hw k' ((succs_iff _ it k k').mp hk')
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      rcases this with h2 | ⟨h2, h3⟩
      · exact Or.inl (hinS _ h2)
      · exact Or.inr ⟨h2, by simp [h3]⟩

def wfB (l : List Item) : Bool := l.all Item.wf

/-- 窓 1 つの置き換えの検査(記号実行 + 証明書)。通れば、置き換え前の実行が止まるなら、置き換え後も止まり出力は同じ -/
def peepOK (pre post : List Item) (W W' : List FI) (a : Nat) (Lb : Nat → Bool) (Tb : List Bool) : Bool :=
  wfB pre && wfB post && W.all FI.nb && W'.all FI.nb && decide (0 < W.length) &&
    winOK a W W' && !Tb.getD pre.length false && certB pre post W a Lb Tb

theorem peep_valid (pre post : List Item) (W W' : List FI) (a : Nat) (Lb : Nat → Bool) (Tb : List Bool)
    (h : peepOK pre post W W' a Lb Tb = true) :
    ∀ n f, f.pc = 0 → (pre ++ (W.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W.map Item.ins ++ post)) n f).pc →
      ∃ n', (pre ++ (W'.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W'.map Item.ins ++ post)) n' f).pc ∧
        ObsEq (fun x => Lb x = true) (lrun (pre ++ (W.map Item.ins ++ post)) n f) (lrun (pre ++ (W'.map Item.ins ++ post)) n' f) := by
  simp only [peepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hpre, hpost⟩, hW⟩, hW'⟩, hm⟩, hwin⟩, hS0⟩, hcert⟩ := h
  have hpre' : ∀ it ∈ pre, it.wf = true := fun it hit => List.all_eq_true.mp hpre it hit
  have hpost' : ∀ it ∈ post, it.wf = true := fun it hit => List.all_eq_true.mp hpost it hit
  have hW1 : ∀ i ∈ W, i.nb = true := fun i hi => List.all_eq_true.mp hW i hi
  have hW1' : ∀ i ∈ W', i.nb = true := fun i hi => List.all_eq_true.mp hW' i hi
  have hc := certB_sound pre post W a Lb Tb hcert
  intro n f hf hend
  have hR : WRel pre post W W' a (fun x => Lb x = true) (fun k => k < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k false = false) f f := by
    refine ⟨?_, Or.inl (by omega), Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [hf, phi_pre _ _ _ _ (by omega)]
  exact window_sound pre post W W' a (fun x => Lb x = true) (fun k => k < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k false = false) (fun _ => True) (fun _ => True) (fun _ _ => trivial) (fun _ _ _ => trivial) hpre' hpost' hW1 hW1' hm
    (fun f g _ => winOK_sound a W W' hW1 hW1' hwin f g) hc (⟨by simp only [List.length_append, List.length_map]; omega, by simpa using hS0⟩) n f f trivial hR hend

/-- 逆向き: 置き換え後が止まるなら置き換え前も止まり、出力は同じ -/
theorem peep_valid_rev (pre post : List Item) (W W' : List FI) (a : Nat) (Lb : Nat → Bool) (Tb : List Bool)
    (h : peepOK pre post W W' a Lb Tb = true) :
    ∀ n' f, f.pc = 0 → (pre ++ (W'.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W'.map Item.ins ++ post)) n' f).pc →
      ∃ n, (pre ++ (W.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W.map Item.ins ++ post)) n f).pc ∧
        ObsEq (fun x => Lb x = true) (lrun (pre ++ (W.map Item.ins ++ post)) n f) (lrun (pre ++ (W'.map Item.ins ++ post)) n' f) := by
  simp only [peepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hpre, hpost⟩, hW⟩, hW'⟩, hm⟩, hwin⟩, hS0⟩, hcert⟩ := h
  have hpre' : ∀ it ∈ pre, it.wf = true := fun it hit => List.all_eq_true.mp hpre it hit
  have hpost' : ∀ it ∈ post, it.wf = true := fun it hit => List.all_eq_true.mp hpost it hit
  have hW1 : ∀ i ∈ W, i.nb = true := fun i hi => List.all_eq_true.mp hW i hi
  have hW1' : ∀ i ∈ W', i.nb = true := fun i hi => List.all_eq_true.mp hW' i hi
  have hc := certB_sound pre post W a Lb Tb hcert
  intro n' f hf hend
  have hR : WRel pre post W W' a (fun x => Lb x = true) (fun k => k < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k false = false) f f := by
    refine ⟨?_, Or.inl (by omega), Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [hf, phi_pre _ _ _ _ (by omega)]
  exact window_sound_rev pre post W W' a (fun x => Lb x = true) (fun k => k < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k false = false) (fun _ => True) (fun _ => True) (fun _ _ => trivial) (fun _ _ _ => trivial) hpre' hpost' hW1 hW1' hm
    (fun f g _ => winOK_sound a W W' hW1 hW1' hwin f g) hc (⟨by simp only [List.length_append, List.length_map]; omega, by simpa using hS0⟩) n' f f trivial hR hend

/-! ## 合流点をまたぐ事実の不変量 `invOK`

事実 `(x, j)` は「レジスタ x の値 = 枠 j の値」。各 pc に事実の並び `Fs[pc]` を付け、各辺(後続)で保たれることを検査する。
`str x j` の後は `(x, j)`、`ldr d j` の後は `(d, j)`、`mov d y` は y の事実を写す。書き込まれたレジスタ・書かれた枠の事実は消す。
窓の入口の pc で成り立つ事実は、窓の検査 `winOKF` に渡せる。 -/

abbrev Fact := Nat × Nat

/-- 被演算子 `o` が `i` の書くレジスタか -/
def opdW (i : FI) (o : Nat) : Bool := decide (CB2 ≤ o) && decide (o < CB3) && i.wr (o - CB2)
/-- 事実の第 2 成分が参照するレジスタを命令 `i` が書くか -/
def refsW (i : FI) (j : Nat) : Bool :=
  (decide (j < CB3) && opdW i j) || (decide (CB3 ≤ j) && (opdW i (expA j) || opdW i (expB j)))
/-- 事実の第 2 成分が参照する枠に `st` が書くか -/
def refsS (st : Option Nat) (j : Nat) : Bool := (st == some j) || (decide (CB3 ≤ j) && (st == some (expA j) || st == some (expB j)))

def keptF (i : FI) (fs : List Fact) : List Fact :=
  fs.filter (fun p => !i.wr p.1 && !refsS i.store p.2 && !refsW i p.2 && (decide (p.1 < SL) || i.store != some (p.1 - SL)))

/-- 被演算子の候補: レジスタ `x` そのもの(`d ≠ x`)と、`x` の事実の第 2 成分(`d` を参照しないもの) -/
def opdTerms (fs : List Fact) (d x : Nat) : List Nat :=
  (if d == x then [] else [CB2 + x]) ++ (fs.filter (fun p => p.1 == x && decide (p.2 < CB3) && !refsReg p.2 d)).map (fun p => p.2)

def expF2 (op d a b : Nat) (fs : List Fact) : List Fact :=
  if d < SL ∧ a < SL ∧ b < SL then
    (opdTerms fs d a).flatMap (fun j1 => (opdTerms fs d b).map (fun j2 => (d, expCode op j1 j2)))
  else []

/-- 事実 `(x, CB2 + z)` は「レジスタ x = レジスタ z」。`mov d y` の後は d と y の同値類をつなぐ。
事実 `(SL + k, c)`(`c` は定数)は「枠 k = 定数」。`str` は定数を持つレジスタの値を枠に移し、`ldr` は枠の定数をレジスタに移す(avail の置き換えの検証) -/
def extraF : FI → List Fact → List Fact
  | .str x j, fs =>
    if j < CB ∧ x < SL then
      (x, j) :: (fs.filter (fun p => p.1 == x && decide (CB2 ≤ p.2) && decide (p.2 < CB3) && decide (p.2 - CB2 < SL))).map (fun p => (p.2 - CB2, j)) ++
        (fs.filter (fun p => p.1 == x && decide (p.2 < CB2))).map (fun p => (SL + j, p.2))
    else []
  | .ldr d j, fs =>
    if j < CB ∧ d < SL then
      (d, j) :: (fs.filter (fun p => p.1 == SL + j && decide (p.2 < CB2))).map (fun p => (d, p.2))
    else []
  | .movi d n, _ => if d < SL then [(d, CB + (BitVec.ofInt 64 n).toNat)] else []
  | .mov d y, fs =>
    if d == y || !decide (d < SL) || !decide (y < SL) then [] else
      [(d, CB2 + y), (y, CB2 + d)] ++ (fs.filter (fun p => p.1 == y && (decide (p.2 < CB3) || !refsReg p.2 d))).map (fun p => (d, p.2)) ++
        (fs.filter (fun p => decide (CB2 ≤ p.2) && decide (p.2 < CB3) && p.2 - CB2 == y && p.1 != d && decide (p.1 < SL))).flatMap (fun p => [(p.1, CB2 + d), (d, CB2 + p.1)])
  | .add d a b, fs => expF2 0 d a b fs
  | .sub d a b, fs => expF2 1 d a b fs
  | .mul d a b, fs => expF2 2 d a b fs
  | .smulh d a b, fs => expF2 3 d a b fs
  | _, _ => []

def outF (i : FI) (fs : List Fact) : List Fact := extraF i fs ++ keptF i fs

theorem fstep_m_at (i : FI) (f : FSt) (k : Nat) (h : (i.store != some k) = true) : (fstep i f).m k = f.m k := by
  cases i <;> simp_all [FI.store, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd]
  all_goals (try (intro e; exact absurd e.symm ‹_›))
  all_goals (try split <;> simp_all)

theorem fstep_m_none (i : FI) (f : FSt) (h : i.store = none) : (fstep i f).m = f.m := by
  funext k
  exact fstep_m_at i f k (by simp [h])

theorem fv_lt2 (f : FSt) (j : Nat) (h : j < CB2) : f.fv j = f.fv0 j := fv_lt f j (by have := cb2_lt; omega)

theorem fv0_frame (f f' : FSt) (d o : Nat) (hm : f'.m = f.m) (hr : ∀ y, y ≠ d → f'.r y = f.r y) (ho : o < CB3)
    (hn : opdR o d = false) : f'.fv0 o = f.fv0 o := by
  unfold FSt.fv0
  by_cases h1 : o < CB
  · simp [h1, hm]
  · by_cases h2 : o < CB2
    · simp [h1, h2]
    · simp only [h1, h2, ite_false]
      apply hr
      intro e
      have : opdR o d = true := by simp [opdR, e, ho, show CB2 ≤ o by omega]
      rw [this] at hn; exact absurd hn (by simp)

theorem fv0_kept (i : FI) (f : FSt) (o : Nat) (ho : o < CB3) (hw : opdW i o = false) (hs : (i.store != some o) = true) :
    (fstep i f).fv0 o = f.fv0 o := by
  unfold FSt.fv0
  by_cases h1 : o < CB
  · simp only [h1, ite_true]; exact fstep_m_at i f o hs
  · by_cases h2 : o < CB2
    · simp [h1, h2]
    · simp only [h1, h2, ite_false]
      apply fstep_r_frame
      cases h6 : i.wr (o - CB2) with
      | false => rfl
      | true =>
        have : opdW i o = true := by simp [opdW, h6, ho, show CB2 ≤ o by omega]
        rw [this] at hw; exact absurd hw (by simp)

theorem opdTerms_mem (fs : List Fact) (d x j : Nat) (hx : x < SL) (h : j ∈ opdTerms fs d x) :
    (j = CB2 + x ∧ d ≠ x) ∨ (∃ q ∈ fs, q.1 = x ∧ q.2 = j ∧ j < CB3 ∧ refsReg j d = false) := by
  unfold opdTerms at h
  rcases List.mem_append.mp h with h | h
  · left
    by_cases hd : d == x
    · simp [hd] at h
    · simp only [hd, Bool.false_eq_true, ite_false, List.mem_singleton] at h
      exact ⟨h, by simpa using hd⟩
  · right
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hq2
    exact ⟨q, hq1, hq2.1.1, rfl, hq2.1.2, hq2.2⟩

theorem opd_val (fs : List Fact) (f f' : FSt) (d x o : Nat) (hm : f'.m = f.m) (hr : ∀ y, y ≠ d → f'.r y = f.r y)
    (hx : x < SL) (h : ∀ q ∈ fs, f.fl q.1 = f.fv q.2) (ho : o ∈ opdTerms fs d x) : f'.fv0 o = f.r x ∧ o < CB3 := by
  have hxb : x < 18446744073709551616 := by unfold SL at hx; omega
  rcases opdTerms_mem fs d x o hx ho with ⟨h1, h2⟩ | ⟨q, hq, hq1, hq2, hq3, hq4⟩
  · subst h1
    have hlt : CB2 + x < CB3 := by unfold CB3; omega
    refine ⟨?_, hlt⟩
    have e1 : f'.fv0 (CB2 + x) = f'.r x := by rw [← fv_lt _ _ hlt, fv_reg _ _ hxb]
    rw [e1]; exact hr x (Ne.symm h2)
  · subst hq2
    have e := h q hq
    rw [hq1, fl_reg _ _ hx, fv_lt _ _ hq3] at e
    have hn : opdR q.2 d = false := by
      cases h6 : opdR q.2 d with
      | false => rfl
      | true =>
        have : refsReg q.2 d = true := by simp [refsReg, hq3, h6]
        rw [this] at hq4; exact absurd hq4 (by simp)
    exact ⟨by rw [fv0_frame f f' d _ hm hr hq3 hn]; exact e.symm, hq3⟩

theorem expF2_sound (fs : List Fact) (op d a b : Nat) (f f' : FSt) (hm : f'.m = f.m)
    (hr : ∀ x, f'.r x = if x = d then opEval op (f.r a) (f.r b) else f.r x)
    (h : ∀ q ∈ fs, f.fl q.1 = f.fv q.2) (p : Fact) (hp : p ∈ expF2 op d a b fs) : f'.fl p.1 = f'.fv p.2 := by
  unfold expF2 at hp
  by_cases hc : d < SL ∧ a < SL ∧ b < SL
  · rw [if_pos hc] at hp
    obtain ⟨j1, hj1, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j2, hj2, rfl⟩ := List.mem_map.mp hp
    have hr' : ∀ y, y ≠ d → f'.r y = f.r y := fun y hy => by rw [hr]; simp [hy]
    obtain ⟨v1, l1⟩ := opd_val fs f f' d a j1 hm hr' hc.2.1 h hj1
    obtain ⟨v2, l2⟩ := opd_val fs f f' d b j2 hm hr' hc.2.2 h hj2
    simp only [fl_reg _ _ hc.1]
    rw [fv_exp _ _ _ _ (by rw [K_eq]; exact l1) (by rw [K_eq]; exact l2), v1, v2, hr]
    simp
  · simp [hc] at hp

theorem outF_sound (i : FI) (fs : List Fact) (f : FSt) (h : ∀ q ∈ fs, f.fl q.1 = f.fv q.2) :
    ∀ p ∈ outF i fs, (fstep i f).fl p.1 = (fstep i f).fv p.2 := by
  intro p hp
  simp only [outF, List.mem_append] at hp
  rcases hp with hp | hp
  · cases i <;> simp only [extraF, List.not_mem_nil] at hp
    case mov d y =>
      have hm := fstep_m_none (FI.mov d y) f rfl
      have hr : ∀ x, (fstep (FI.mov d y) f).r x = if x = d then f.r y else f.r x := by
        intro x; simp [fstep, SirZF.FSt.set]
      by_cases hdy' : d = y
      · simp [hdy'] at hp
      by_cases hdl : d < SL
      · by_cases hyl : y < SL
        · have hgb : (d == y || !decide (d < SL) || !decide (y < SL)) = false := by simp [hdy', hdl, hyl]
          simp only [hgb, Bool.false_eq_true, ite_false] at hp
          rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_append.mp hp with hp | hp
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              have hbd : ∀ z, z < SL → z < 18446744073709551616 := fun z hz => by unfold SL at hz; omega
              rcases hp with hp | hp <;> subst hp <;> simp only [fl_reg _ _ hdl, fl_reg _ _ hyl, fv_reg _ _ (hbd _ hyl), fv_reg _ _ (hbd _ hdl), hr] <;> simp [hdy', Ne.symm hdy']
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hq, hqy⟩ := List.mem_filter.mp hq
              have hqy' : q.1 = y := by simp at hqy; exact hqy.1
              have e := h q hq
              rw [hqy', fl_reg _ _ hyl] at e
              simp only [fl_reg _ _ hdl, hr, if_true]
              by_cases c1 : q.2 < CB
              · rw [fv_slot _ _ c1]; rw [fv_slot _ _ c1] at e; rw [hm]; exact e
              · by_cases c2 : q.2 < CB2
                · have : (fstep (FI.mov d y) f).fv q.2 = f.fv q.2 := by rw [fv_lt2 _ _ c2, fv_lt2 _ _ c2]; simp [FSt.fv0, c1, c2]
                  rw [this]; exact e
                · by_cases c3' : q.2 < CB3
                  · obtain ⟨z, hz⟩ : ∃ z, q.2 = CB2 + z := ⟨q.2 - CB2, by omega⟩
                    have hzb : z < 18446744073709551616 := by unfold CB3 at c3'; omega
                    rw [hz, fv_reg _ _ hzb, hr]; rw [hz, fv_reg _ _ hzb] at e
                    by_cases c3 : z = d
                    · simp [c3]
                    · simp only [c3, ite_false]; exact e
                  · have hrf : refsReg q.2 d = false := by
                      simp at hqy; rcases hqy.2 with h5 | h5
                      · exact absurd h5 c3'
                      · exact h5
                    have h4 := refsReg_exp d q.2 hrf (by omega)
                    have hr' : ∀ y', y' ≠ d → (fstep (FI.mov d y) f).r y' = f.r y' := fun y' hy => by rw [hr]; simp [hy]
                    have n1 : opdR (expA q.2) d = false := h4.1
                    have n2 : opdR (expB q.2) d = false := h4.2
                    have hfv : (fstep (FI.mov d y) f).fv q.2 = f.fv q.2 := by
                      simp only [FSt.fv, c3', ite_false]
                      rw [fv0_frame f _ d _ hm hr' (expA_lt _) n1, fv0_frame f _ d _ hm hr' (expB_lt _) n2]
                    rw [hfv]; exact e
          · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp
            obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hq2
            obtain ⟨⟨⟨⟨hq3, hq3'⟩, hq4⟩, hq5⟩, hq6⟩ := hq2
            have e := h q hq1
            obtain ⟨z, hz⟩ : ∃ z, q.2 = CB2 + z := ⟨q.2 - CB2, by omega⟩
            have hzy : z = y := by omega
            have hbd : ∀ z, z < SL → z < 18446744073709551616 := fun z hz => by unfold SL at hz; omega
            rw [hz, fv_reg _ _ (hbd _ (hzy ▸ hyl)), hzy, fl_reg _ _ hq6] at e
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
            rcases hpq with hpq | hpq <;> subst hpq <;> simp only [fl_reg _ _ hq6, fl_reg _ _ hdl, fv_reg _ _ (hbd _ hq6), fv_reg _ _ (hbd _ hdl), hr] <;> simp [hq5, Ne.symm hq5, e]

        · simp [hyl] at hp
      · simp [hdl] at hp
    case ldr d j =>
      by_cases hj : j < CB ∧ d < SL
      · simp only [hj, and_self, ite_true, List.mem_cons, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        have hm := fstep_m_none (FI.ldr d j) f rfl
        rcases hp with hp | ⟨q, ⟨hq1, hq2⟩, rfl⟩
        · subst hp
          rw [fl_reg _ _ hj.2, fv_slot _ _ hj.1, hm]; simp [fstep, FSt.set]
        · have e := h q hq1
          obtain ⟨hq3, hq5⟩ := hq2
          rw [hq3, fl_slot] at e
          have hc : (fstep (FI.ldr d j) f).fv q.2 = f.fv q.2 := by
            rw [fv_lt2 _ _ hq5, fv_lt2 _ _ hq5]
            by_cases c1 : q.2 < CB
            · simp [FSt.fv0, c1, hm]
            · simp [FSt.fv0, c1, hq5]
          rw [fl_reg _ _ hj.2, hc]
          simp [fstep, FSt.set, e]
      · simp [hj] at hp
    case str x j =>
      by_cases hj : j < CB ∧ x < SL
      · simp only [hj, and_self, ite_true, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        rcases hp with (hp | ⟨q, ⟨hq1, hq2⟩, rfl⟩) | ⟨q, ⟨hq1, hq2⟩, rfl⟩
        · subst hp
          rw [fl_reg _ _ hj.2, fv_slot _ _ hj.1]; simp [fstep]
        · have e := h q hq1
          obtain ⟨⟨⟨hq3, hq4⟩, hq4'⟩, hq5⟩ := hq2
          have hz : q.2 = CB2 + (q.2 - CB2) := by omega
          have hzb : q.2 - CB2 < 18446744073709551616 := by unfold CB3 at hq4'; omega
          rw [hz, fv_reg _ _ hzb, hq3, fl_reg _ _ hj.2] at e
          rw [fl_reg _ _ hq5, fv_slot _ _ hj.1]
          simp [fstep, e]
        · have e := h q hq1
          obtain ⟨hq3, hq5⟩ := hq2
          rw [hq3, fl_reg _ _ hj.2] at e
          by_cases c1 : q.2 < CB
          · rw [fl_slot, fv_slot _ _ c1]
            rw [fv_slot _ _ c1] at e
            by_cases hqj : q.2 = j
            · simp [fstep, hqj]
            · simp [fstep, hqj, e]
          · have hc : (fstep (FI.str x j) f).fv q.2 = f.fv q.2 := by rw [fv_lt2 _ _ hq5, fv_lt2 _ _ hq5]; simp [FSt.fv0, c1, hq5]
            rw [fl_slot, hc, ← e]
            simp [fstep]
      · simp [hj] at hp
    case movi d n =>
      by_cases hd : d < SL
      · simp only [hd, ite_true, List.mem_singleton] at hp; subst hp
        have hm := fstep_m_none (FI.movi d n) f rfl
        have hn : ¬ (CB + (BitVec.ofInt 64 n).toNat < CB) := by omega
        have hn2 : CB + (BitVec.ofInt 64 n).toNat < CB2 := by
          have := (BitVec.ofInt 64 n).isLt
          unfold CB2; omega
        have e : (fstep (FI.movi d n) f).r d = BitVec.ofInt 64 n := by simp [fstep, FSt.set]
        have e2 : FSt.fv (fstep (FI.movi d n) f) (CB + (BitVec.ofInt 64 n).toNat) = BitVec.ofNat 64 (BitVec.ofInt 64 n).toNat := by
          rw [fv_lt2 _ _ hn2]; unfold FSt.fv0; rw [if_neg hn, if_pos hn2]; simp
        show (fstep (FI.movi d n) f).fl d = FSt.fv (fstep (FI.movi d n) f) (CB + (BitVec.ofInt 64 n).toNat)
        rw [fl_reg _ _ hd, e, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · simp [hd] at hp
    case add d a b => exact expF2_sound fs 0 d a b f _ (fstep_m_none (FI.add d a b) f rfl) (fun x => by simp [fstep, SirZF.FSt.set, opEval]) h p hp
    case sub d a b => exact expF2_sound fs 1 d a b f _ (fstep_m_none (FI.sub d a b) f rfl) (fun x => by simp [fstep, SirZF.FSt.set, opEval]) h p hp
    case mul d a b => exact expF2_sound fs 2 d a b f _ (fstep_m_none (FI.mul d a b) f rfl) (fun x => by simp [fstep, SirZF.FSt.set, opEval]) h p hp
    case smulh d a b => exact expF2_sound fs 3 d a b f _ (fstep_m_none (FI.smulh d a b) f rfl) (fun x => by simp [fstep, SirZF.FSt.set, opEval]) h p hp
  · simp only [keptF, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hq, ⟨⟨hw, hs⟩, hw2⟩, hw4⟩ := hp
    have hw2' : refsW i p.2 = false := by simpa using hw2
    have hfv : (fstep i f).fv p.2 = f.fv p.2 := by
      by_cases hc3 : p.2 < CB3
      · rw [fv_lt _ _ hc3, fv_lt _ _ hc3]
        have h7 : opdW i p.2 = false := by
          cases h : opdW i p.2 with
          | false => rfl
          | true => simp [refsW, hc3, h] at hw2'
        have hs1 : (i.store != some p.2) = true := by
          cases h6 : (i.store == some p.2) with
          | true => simp [refsS, h6] at hs
          | false => simp [bne, h6]
        exact fv0_kept i f p.2 hc3 h7 hs1
      · have hge : decide (CB3 ≤ p.2) = true := by simp; omega
        have hA : opdW i (expA p.2) = false := by
          cases h : opdW i (expA p.2) with
          | false => rfl
          | true => simp [refsW, hc3, h, hge] at hw2'
        have hB : opdW i (expB p.2) = false := by
          cases h : opdW i (expB p.2) with
          | false => rfl
          | true => simp [refsW, hc3, h, hge] at hw2'
        have sA : (i.store != some (expA p.2)) = true := by
          cases h6 : (i.store == some (expA p.2)) with
          | true => simp [refsS, h6, hge] at hs
          | false => simp [bne, h6]
        have sB : (i.store != some (expB p.2)) = true := by
          cases h6 : (i.store == some (expB p.2)) with
          | true => simp [refsS, h6, hge] at hs
          | false => simp [bne, h6]
        simp only [FSt.fv, hc3, ite_false]
        rw [fv0_kept i f _ (expA_lt _) hA sA, fv0_kept i f _ (expB_lt _) hB sB]
    have hfl : (fstep i f).fl p.1 = f.fl p.1 := by
      by_cases hs1 : p.1 < SL
      · rw [fl_reg _ _ hs1, fl_reg _ _ hs1]; exact fstep_r_frame i f p.1 hw
      · have hk : (i.store != some (p.1 - SL)) = true := by
          rcases hw4 with h1 | h1
          · exact absurd h1 hs1
          · exact h1
        have hp1 : p.1 = SL + (p.1 - SL) := by omega
        rw [hp1, fl_slot, fl_slot]; exact fstep_m_at i f _ hk
    rw [hfl, hfv]
    exact h p hq

def itemOut : Item → List Fact → List Fact
  | .ins i, fs => outF i fs
  | .ovL _, _ => []
  | _, fs => fs

def invOK (P : List Item) (Fs : List (List Fact)) : Bool :=
  (Fs.getD 0 []).isEmpty &&
  allIdx2 (fun k it Fk Fn =>
    let o := itemOut it Fk
    (it.succs P k).all (fun s => !decide (s < P.length) ||
      (if s == k + 1 then Fn else Fs.getD s []).all (fun p => o.contains p))) [] 0 P Fs

def InvF (P : List Item) (Fs : List (List Fact)) (f : FSt) : Prop :=
  f.pc < P.length → ∀ p ∈ Fs.getD f.pc [], f.fl p.1 = f.fv p.2

theorem invF_step (P : List Item) (Fs : List (List Fact)) (hwf : ∀ it ∈ P, it.wf = true) (h : invOK P Fs = true) :
    ∀ f, InvF P Fs f → InvF P Fs (lstep P f) := by
  intro f hf
  by_cases hl : f.pc < P.length
  · obtain ⟨it, hit⟩ : ∃ it, P[f.pc]? = some it := ⟨_, List.getElem?_eq_getElem hl⟩
    have hk := allIdx2_get _ _ _ _ _ (Bool.and_eq_true_iff.mp h).2 f.pc it hit
    simp only [Nat.zero_add] at hk
    try dsimp only at hk
    simp only [ite_getD] at hk
    have hfk := hf hl
    intro hl2
    have hsucc : (lstep P f).pc ∈ it.succs P f.pc := by
      cases it with
      | ins i =>
        have hnb : i.nb = true := by have := hwf _ (List.mem_of_getElem? hit); simpa [Item.wf] using this
        simp [lstep, hit, Item.succs, fstep_pc_nb i f hnb]
      | lab l => simp [lstep, hit, Item.succs]
      | bcL c l => unfold lstep; rw [hit]; simp only [Item.succs]; split <;> simp
      | cbzL nz r l => unfold lstep; rw [hit]; simp only [Item.succs]; split <;> simp
      | tbzL nz r b l => unfold lstep; rw [hit]; simp only [Item.succs]; split <;> simp
      | ovL l => unfold lstep; rw [hit]; simp only [Item.succs]; split <;> simp
      | bL l => simp [lstep, hit, Item.succs]
    have h1 := List.all_eq_true.mp hk _ hsucc
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    rcases h1 with h1 | h1
    · exact absurd hl2 h1
    · intro p hp
      have hp' := List.contains_iff_mem.mp (List.all_eq_true.mp h1 p hp)
      cases it with
      | ins i =>
        simp only [itemOut] at hp'
        have := outF_sound i _ f hfk p hp'
        simp only [lstep, hit]
        exact this
      | lab l => simp only [itemOut] at hp'; simp only [lstep, hit]; exact hfk p hp'
      | bcL c l =>
        simp only [itemOut] at hp'
        unfold lstep; rw [hit]; simp only []; split <;> exact hfk p hp'
      | cbzL nz r l =>
        simp only [itemOut] at hp'
        unfold lstep; rw [hit]; simp only []; split <;> exact hfk p hp'
      | tbzL nz r b l =>
        simp only [itemOut] at hp'
        unfold lstep; rw [hit]; simp only []; split <;> exact hfk p hp'
      | ovL l => simp [itemOut] at hp'
      | bL l => simp only [itemOut] at hp'; simp only [lstep, hit]; exact hfk p hp'
  · have : lstep P f = f := by
      have : P[f.pc]? = none := List.getElem?_eq_none (by omega)
      simp [lstep, this]
    rw [this]; exact hf

/-- 事実つきの窓の置き換えの検査。`Fs` は各 pc の事実(`invOK` で検査)、窓の入口の事実を窓の検査に使う -/
def peepOKI (pre post : List Item) (W W' : List FI) (a : Nat) (Lb : Nat → Bool) (Tb : List Bool) (Fs : List (List Fact)) : Bool :=
  wfB pre && wfB post && W.all FI.nb && W'.all FI.nb && decide (0 < W.length) &&
    winOKF ((Fs.getD pre.length []).filter (fun p => p.1 != a && !refsReg p.2 a)) a W W' && !Tb.getD pre.length false &&
    certB pre post W a Lb Tb && invOK (pre ++ (W.map Item.ins ++ post)) Fs

theorem peepI_valid (pre post : List Item) (W W' : List FI) (a : Nat) (Lb : Nat → Bool) (Tb : List Bool) (Fs : List (List Fact))
    (h : peepOKI pre post W W' a Lb Tb Fs = true) :
    ∀ n f, f.pc = 0 → (pre ++ (W.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W.map Item.ins ++ post)) n f).pc →
      ∃ n', (pre ++ (W'.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W'.map Item.ins ++ post)) n' f).pc ∧
        ObsEq (fun x => Lb x = true) (lrun (pre ++ (W.map Item.ins ++ post)) n f) (lrun (pre ++ (W'.map Item.ins ++ post)) n' f) := by
  simp only [peepOKI, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpre, hpost⟩, hW⟩, hW'⟩, hm⟩, hwin⟩, hS0⟩, hcert⟩, hinv⟩ := h
  have hpre' : ∀ it ∈ pre, it.wf = true := fun it hit => List.all_eq_true.mp hpre it hit
  have hpost' : ∀ it ∈ post, it.wf = true := fun it hit => List.all_eq_true.mp hpost it hit
  have hW1 : ∀ i ∈ W, i.nb = true := fun i hi => List.all_eq_true.mp hW i hi
  have hW1' : ∀ i ∈ W', i.nb = true := fun i hi => List.all_eq_true.mp hW' i hi
  have hc := certB_sound pre post W a Lb Tb hcert
  have hwfP : ∀ it ∈ (pre ++ (W.map Item.ins ++ post)), it.wf = true := by
    intro it hit
    simp only [List.mem_append, List.mem_map] at hit
    rcases hit with h1 | ⟨i, hi, rfl⟩ | h1
    · exact hpre' it h1
    · exact hW1 i hi
    · exact hpost' it h1
  have hlen : (pre ++ (W.map Item.ins ++ post)).length = pre.length + W.length + post.length := by simp; omega
  intro n f hf hend
  have hR : WRel pre post W W' a (fun x => Lb x = true) (fun k => k < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k false = false) f f := by
    refine ⟨?_, Or.inl (by omega), Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [hf, phi_pre _ _ _ _ (by omega)]
  have hI0 : InvF (pre ++ (W.map Item.ins ++ post)) Fs f := by
    intro _ p hp
    have := (Bool.and_eq_true_iff.mp hinv).1
    simp only [hf, List.isEmpty_iff] at this hp
    rw [this] at hp; simp at hp
  exact window_sound pre post W W' a (fun x => Lb x = true) (fun k => k < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k false = false)
    (InvF (pre ++ (W.map Item.ins ++ post)) Fs) (fun f => ∀ p ∈ Fs.getD pre.length [], f.fl p.1 = f.fv p.2)
    (invF_step _ Fs hwfP hinv)
    (fun f hI hpc => hI (by omega) |> fun h => by rw [hpc] at h; exact h)
    hpre' hpost' hW1 hW1' hm
    (fun f g hΦ hd => winOKF_sound _ a W W' hW1 hW1' hwin f g
      (fun p hp => by
        have := List.mem_filter.mp hp
        have h2 := this.2
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
        exact ⟨h2.1, by simpa using h2.2, hΦ p this.1⟩) hd)
    hc (⟨by simp only [List.length_append, List.length_map]; omega, by simpa using hS0⟩) n f f hI0 hR hend

/-- 逆向き: 置き換え後が止まるなら置き換え前も止まり、出力は同じ -/
theorem peepI_valid_rev (pre post : List Item) (W W' : List FI) (a : Nat) (Lb : Nat → Bool) (Tb : List Bool) (Fs : List (List Fact))
    (h : peepOKI pre post W W' a Lb Tb Fs = true) :
    ∀ n' f, f.pc = 0 → (pre ++ (W'.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W'.map Item.ins ++ post)) n' f).pc →
      ∃ n, (pre ++ (W.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W.map Item.ins ++ post)) n f).pc ∧
        ObsEq (fun x => Lb x = true) (lrun (pre ++ (W.map Item.ins ++ post)) n f) (lrun (pre ++ (W'.map Item.ins ++ post)) n' f) := by
  simp only [peepOKI, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpre, hpost⟩, hW⟩, hW'⟩, hm⟩, hwin⟩, hS0⟩, hcert⟩, hinv⟩ := h
  have hpre' : ∀ it ∈ pre, it.wf = true := fun it hit => List.all_eq_true.mp hpre it hit
  have hpost' : ∀ it ∈ post, it.wf = true := fun it hit => List.all_eq_true.mp hpost it hit
  have hW1 : ∀ i ∈ W, i.nb = true := fun i hi => List.all_eq_true.mp hW i hi
  have hW1' : ∀ i ∈ W', i.nb = true := fun i hi => List.all_eq_true.mp hW' i hi
  have hc := certB_sound pre post W a Lb Tb hcert
  have hwfP : ∀ it ∈ (pre ++ (W.map Item.ins ++ post)), it.wf = true := by
    intro it hit
    simp only [List.mem_append, List.mem_map] at hit
    rcases hit with h1 | ⟨i, hi, rfl⟩ | h1
    · exact hpre' it h1
    · exact hW1 i hi
    · exact hpost' it h1
  have hlen : (pre ++ (W.map Item.ins ++ post)).length = pre.length + W.length + post.length := by simp; omega
  intro n' f hf hend
  have hR : WRel pre post W W' a (fun x => Lb x = true) (fun k => k < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k false = false) f f := by
    refine ⟨?_, Or.inl (by omega), Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [hf, phi_pre _ _ _ _ (by omega)]
  have hI0 : InvF (pre ++ (W.map Item.ins ++ post)) Fs f := by
    intro _ p hp
    have := (Bool.and_eq_true_iff.mp hinv).1
    simp only [hf, List.isEmpty_iff] at this hp
    rw [this] at hp; simp at hp
  exact window_sound_rev pre post W W' a (fun x => Lb x = true) (fun k => k < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k false = false)
    (InvF (pre ++ (W.map Item.ins ++ post)) Fs) (fun f => ∀ p ∈ Fs.getD pre.length [], f.fl p.1 = f.fv p.2)
    (invF_step _ Fs hwfP hinv)
    (fun f hI hpc => hI (by omega) |> fun h => by rw [hpc] at h; exact h)
    hpre' hpost' hW1 hW1' hm
    (fun f g hΦ hd => winOKF_sound _ a W W' hW1 hW1' hwin f g
      (fun p hp => by
        have := List.mem_filter.mp hp
        have h2 := this.2
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
        exact ⟨h2.1, by simpa using h2.2, hΦ p this.1⟩) hd)
    hc (⟨by simp only [List.length_append, List.length_map]; omega, by simpa using hS0⟩) n' f f hI0 hR hend

/-! ## 例 -/

-- 直線: mov x9,#5; sub x0,x1,x9  →  sub x0,x1,#5(x9 は出力でない)
example : peepOK [] [] [FI.movi 9 5, FI.sub 0 1 9] [FI.subI 0 1 (BitVec.ofInt 64 5)] 9 (fun x => decide (x < 9)) [false, true] = true := by decide

-- ループ(ラベルと後ろからの分岐): L0: mov x9,#1; subs x0,x0,x9; b.ne L0  →  L0: subs x0,x0,#1; b.ne L0
example : peepOK [Item.lab 0] [Item.bcL FCond.ne 0] [FI.movi 9 1, FI.subs 0 0 9] [FI.subsI 0 0 (BitVec.ofInt 64 1)] 9
    (fun x => decide (x < 9)) [false, false, true, false] = true := by decide

-- x9 が出力(L に入る)なら通らない
example : peepOK [] [] [FI.movi 9 5, FI.sub 0 1 9] [FI.subI 0 1 (BitVec.ofInt 64 5)] 9 (fun x => decide (x < 10)) [false, true] = false := by decide


-- P1: str x1,[k]; mov x9,#5; ldr x2,[k]  →  str x1,[k]; mov x9,#5; mov x2,x1(窓に `str` を含める)
example : peepOK [] [] [FI.str 1 3, FI.movi 9 5, FI.ldr 2 3] [FI.str 1 3, FI.movi 9 5, FI.mov 2 1] 9 (fun x => decide (x < 9)) [false, true, true] = true := by decide
-- 窓の途中で別の値を書いたら通らない
example : peepOK [] [] [FI.str 1 3, FI.str 4 3, FI.ldr 2 3] [FI.str 1 3, FI.str 4 3, FI.mov 2 1] 9 (fun x => decide (x < 9)) [false, true, true] = false := by decide

-- 合流点をまたぐ事実: str x0,[24]; mov x9,#1; L5: ldr x0,[24] を消す(x0 = 枠 24 が入口で成り立つ)
example : peepOKI [Item.ins (FI.str 0 24), Item.ins (FI.movi 9 1), Item.lab 5] [] [FI.ldr 0 24] [] 9 (fun x => decide (x < 9)) [true, true, true, false]
    [[], [(0, 24)], [(0, 24)], [(0, 24)]] = true := by decide
-- 事実が成り立たない(間に x0 を書く)なら通らない
example : peepOKI [Item.ins (FI.str 0 24), Item.ins (FI.movi 0 1), Item.lab 5] [] [FI.ldr 0 24] [] 9 (fun x => decide (x < 9)) [true, true, true, false]
    [[], [(0, 24)], [(0, 24)], [(0, 24)]] = false := by decide

end SirZF
