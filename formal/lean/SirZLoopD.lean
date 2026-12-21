import SirZLoopC
open SirZT SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (3): 検査器と写し(SirZLoopD)

`I2` の本体(`bk` を含む)を `LC` に写す `toLC` と、`EmbedL`・`LabOKL`・`DACL`・`FwdL` の判定器(Python が `decide +kernel` の文にする)。
-/
namespace SirZBody

def toLC : I2 → Option LC
  | .base i => some (.ic (.base i))
  | .bl _ => some (.ic (.call 0))
  | .bk t => some (.back t)
  | _ => none

theorem list_mapM_toLC (l : List I2) : ∀ (q : List LC), l.mapM toLC = some q →
    l.length = q.length ∧ ∀ j (h1 : j < l.length) (h2 : j < q.length), toLC l[j] = some q[j] := by
  induction l with
  | nil => intro q h; simp [List.mapM_nil] at h; subst h; simp
  | cons x xs ih =>
    intro q h
    simp only [List.mapM_cons] at h
    cases hx : toLC x with
    | none => rw [hx] at h; simp at h
    | some y =>
      rw [hx] at h
      cases hxs : xs.mapM toLC with
      | none => rw [hxs] at h; simp at h
      | some ys =>
        rw [hxs] at h
        simp at h
        subst h
        obtain ⟨hl, hj⟩ := ih ys hxs
        refine ⟨by simp [hl], ?_⟩
        intro j h1 h2
        cases j with
        | zero => simpa using hx
        | succ j => simpa using hj j (by simpa using h1) (by simpa using h2)

/-- 本体の出力 `c` を `toLC` で写した `q` は、`c` が `P2` の `a` 番地からに載っていれば `EmbedL P2 a q` -/
theorem embedL_of_mapM (P2 c : Array I2) (a : Nat) (q : Array LC) (h : c.mapM toLC = some q)
    (hG : ∀ (k : Nat) (x : I2), c[k]? = some x → P2[a + k]? = some x) : EmbedL P2 a q := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hq : c.toList.mapM toLC with
  | none => rw [hq] at h; simp at h
  | some q0 =>
    rw [hq] at h
    simp at h
    subst h
    obtain ⟨hl, hj⟩ := list_mapM_toLC c.toList q0 hq
    intro j hj'
    have hjq : j < q0.length := by simpa using hj'
    have hjc : j < c.toList.length := by omega
    have e := hj j hjc hjq
    have hc : c.toList[j] = c[j]'(by simpa using hjc) := by simp
    rw [hc] at e
    have hpj : (q0.toArray)[j] = q0[j] := by simp
    rw [hpj]
    have hcj : c[j]? = some (c[j]'(by simpa using hjc)) := by simp
    have hP := hG j _ hcj
    cases hq' : c[j]'(by simpa using hjc) with
    | base i =>
      rw [hq'] at e hP
      simp [toLC] at e
      rw [← e]; exact hP
    | bl t =>
      rw [hq'] at e hP
      simp [toLC] at e
      rw [← e]; exact ⟨t, hP⟩
    | bk t =>
      rw [hq'] at e hP
      simp [toLC] at e
      rw [← e]; exact hP
    | _ => rw [hq'] at e; simp [toLC] at e

/-! ### 判定器 -/

def itemOKbL (P : List Item) (j : Nat) (o : Option Item) : LC → Bool
  | .ic x => itemOKbC P j o x
  | .back t => match o with
    | some (.bL l) => decide (nlcount P (lidx P l) + t = j) && decide (1 ≤ t)
    | _ => false

theorem itemOKbL_sound (P : List Item) (j : Nat) (o : Option Item) (x : LC) (h : itemOKbL P j o x = true) :
    ItemOKL P j o x := by
  cases x with
  | ic x => exact itemOKbC_sound P j o x h
  | back t =>
    cases o with
    | none => simp [itemOKbL] at h
    | some it =>
      cases it <;> simp_all [itemOKbL, ItemOKL]

def labOKbL (P : List Item) (q : Array LC) : Bool :=
  decide ((P.filter isNL).length = q.size) &&
    (List.range q.size).all (fun j => match q[j]? with
      | some x => itemOKbL P j (P.filter isNL)[j]? x
      | none => false)

theorem labOKbL_sound (P : List Item) (q : Array LC) (h : labOKbL P q = true) : LabOKL P q := by
  simp only [labOKbL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have := h.2 j hj
  rw [Array.getElem?_eq_getElem hj] at this
  exact itemOKbL_sound _ _ _ _ this

instance : Inhabited LC := ⟨.ic (.call 0)⟩

def slotOKbL : LC → Bool
  | .ic x => slotOKb x
  | .back _ => true

def dacbL (ar : Nat → Nat) (q : Array LC) (D : List (List RL)) : Bool :=
  (D.length == q.size + 1) && (List.range q.size).all (fun j =>
    match q[j]? with
    | none => false
    | some x => (rdLC ar x).all (fun k => (D.getD j []).contains k) &&
        (succsLC x j).all (fun t => (D.getD (min t q.size) []).all (fun k => (srcLC x (D.getD j [])).contains k || (wrLC x).contains k)) &&
        slotOKbL x)

theorem dacbL_sound (ar : Nat → Nat) (q : Array LC) (D : List (List RL)) (h : dacbL ar q D = true) : DACL ar q D := by
  simp only [dacbL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hl, hj⟩ := h
  refine ⟨hl, fun j hjs => ?_⟩
  have := hj j hjs
  rw [Array.getElem?_eq_getElem hjs] at this
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨fun k hk => h1 k hk, fun t ht k hk => h2 t ht k hk, ?_⟩
  revert h3
  cases hx : q[j] with
  | ic x =>
    cases x with
    | call _ => simp [slotOKbL, slotOKb, slotOKLC, slotOKIC]
    | base i => cases i <;> simp [slotOKbL, slotOKb, slotOKLC, slotOKIC, slotOKI]
  | back _ => simp [slotOKbL, slotOKLC]

def fwdbL (q : Array LC) : Bool :=
  (List.range q.size).all (fun j => match q[j]? with
    | some (.ic (.base (.bc _ t))) => decide (1 ≤ t) && decide (j + t ≤ q.size)
    | some (.ic (.base (.b t))) => decide (1 ≤ t) && decide (j + t ≤ q.size)
    | some (.ic (.base .bvsC)) => decide (j + 2 ≤ q.size)
    | some (.back t) => decide (1 ≤ t) && decide (t ≤ j)
    | _ => true)

theorem fwdbL_sound (q : Array LC) (h : fwdbL q = true) : FwdL q := by
  simp only [fwdbL, List.all_eq_true, List.mem_range] at h
  intro j hj
  have := h j hj
  rw [Array.getElem?_eq_getElem hj] at this
  revert this
  cases hx : q[j] with
  | back t => simp
  | ic x =>
    cases x with
    | call _ => simp
    | base i => cases i <;> simp

/-- 空虚さの点検: 1 命令のループ本体(`x1 -= 1`、`cbnz` 相当ではなく単純に後ろへ戻る形) -/
example : fwdbL #[.ic (.base (I.movi 0 1)), .back 1] = true := by decide +kernel

end SirZBody
