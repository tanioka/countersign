import SirZSwap
import SirZProg
open SirZAsm SirZF

/-!
# M5 第二段: promote(枠スロット → レジスタ)の一般の定理(1 つの網)

`DESIGN_OPT_PROOF.md` の M5。枠スロット `k` をレジスタ `r` に移す変換 `P' = P.map (rwItem r k)`
(`str x,[k]` → `mov r,x`、`ldr x,[k]` → `mov x,r`)の意味保存を、1 つの網について lockstep で示す。
関係 `PRel`: pc が等しい・`r` と `m k` 以外の場所が等しい・`S pc` なら `r` の値 = `m k`。
証明書は pc の集合 `S`(網が生きている pc)。検査 `itemOK` は Bool。
-/

def rwItem (r k : Nat) : Item → Item
  | .ins (.str a k') => if k' = k then .ins (.mov r a) else .ins (.str a k')
  | .ins (.ldr d k') => if k' = k then .ins (.mov d r) else .ins (.ldr d k')
  | it => it

/-- 命令が `reg r`・`mem k` を読みも書きもしない -/
def clean (r k : Nat) (i : FI) : Bool := (i.rdL ++ i.wrL).all (fun l => l != .reg r && l != .mem k)

def succs (P : List Item) (p : Nat) : Item → List Nat
  | .bcL _ l => [p + 1, lidx P l]
  | .tbzL _ _ _ l => [p + 1, lidx P l]
  | .cbzL _ _ l => [p + 1, lidx P l]
  | .bL l => [lidx P l]
  | _ => [p + 1]

def edgesOK (S : Nat → Bool) (P : List Item) (p : Nat) (it : Item) : Bool :=
  (succs P p it).all (fun q => !S q || S p)

def itemOK (r k : Nat) (S : Nat → Bool) (P : List Item) (p : Nat) (it : Item) : Bool :=
  match it with
  | .ins (.str a k') => if k' = k then a != r else clean r k (.str a k') && edgesOK S P p it
  | .ins (.ldr d k') => if k' = k then d != r && S p else clean r k (.ldr d k') && edgesOK S P p it
  | .ins i => i.nb && clean r k i && edgesOK S P p it
  | .lab _ => edgesOK S P p it
  | .bcL _ _ => edgesOK S P p it
  | .bL _ => edgesOK S P p it
  | .tbzL _ x _ _ => x != r && edgesOK S P p it
  | .cbzL _ x _ => x != r && edgesOK S P p it

def PRel (r k : Nat) (S : Nat → Bool) (s s' : FSt) : Prop :=
  s.pc = s'.pc ∧ (∀ l, l ≠ .reg r → l ≠ .mem k → s.get l = s'.get l) ∧ (S s.pc = true → s'.r r = s.m k)

theorem clean_ne (r k : Nat) (i : FI) (h : clean r k i = true) : ∀ l ∈ i.rdL ++ i.wrL, l ≠ .reg r ∧ l ≠ .mem k := by
  intro l hl
  simp only [clean, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h l hl

theorem plain_rel (r k : Nat) (S : Nat → Bool) (i : FI) (hnb : i.nb = true) (hc : clean r k i = true)
    (s s' : FSt) (h : PRel r k S s s') (he : S (s.pc + 1) = true → S s.pc = true) :
    PRel r k S (fstep i s) (fstep i s') := by
  obtain ⟨hpc, hg, hS⟩ := h
  have hcl := clean_ne r k i hc
  have hp1 := fstep_pc i hnb s
  have hp2 := fstep_pc i hnb s'
  have hr : ∀ l ∈ i.rdL, s.get l = s'.get l := fun l hl =>
    hg l (hcl l (List.mem_append_left _ hl)).1 (hcl l (List.mem_append_left _ hl)).2
  have hw := fstep_reads i hnb s s' hr
  refine ⟨by rw [hp1, hp2, hpc], ?_, ?_⟩
  · intro l h1 h2
    by_cases hl : l ∈ i.wrL
    · exact hw l hl
    · rw [fstep_frame i hnb s l hl, fstep_frame i hnb s' l hl]; exact hg l h1 h2
  · intro hS1
    rw [hp1] at hS1
    have := hS (he hS1)
    have a1 := fstep_frame i hnb s' (.reg r) (fun hh => (hcl _ (List.mem_append_right _ hh)).1 rfl)
    have a2 := fstep_frame i hnb s (.mem k) (fun hh => (hcl _ (List.mem_append_right _ hh)).2 rfl)
    simp only [FSt.get] at a1 a2
    rw [a1, a2, this]

theorem rw_ins (r k : Nat) (i : FI) : ∃ j, rwItem r k (.ins i) = .ins j := by
  cases i <;> simp only [rwItem] <;> (try split) <;> exact ⟨_, rfl⟩

theorem isLab_rw (r k l : Nat) (it : Item) : (rwItem r k it).isLab l = it.isLab l := by
  cases it with
  | ins i => obtain ⟨j, hj⟩ := rw_ins r k i; rw [hj]; rfl
  | _ => rfl

theorem lidx_rw (r k : Nat) (P : List Item) (l : Nat) : lidx (P.map (rwItem r k)) l = lidx P l := by
  unfold lidx
  induction P with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.findIdx_cons, isLab_rw, ih]

theorem jump_rel (r k : Nat) (S : Nat → Bool) (f f' : FSt) (h : PRel r k S f f') (q : Nat)
    (he : S q = true → S f.pc = true) : PRel r k S { f with pc := q } { f' with pc := q } := by
  obtain ⟨hpc, hg, hS⟩ := h
  refine ⟨rfl, ?_, ?_⟩
  · intro l h1 h2; have := hg l h1 h2; cases l <;> simpa [FSt.get] using this
  · intro hq; simpa using hS (he hq)

theorem edge_of (S : Nat → Bool) (P : List Item) (p : Nat) (it : Item) (h : edgesOK S P p it = true) :
    ∀ q ∈ succs P p it, S q = true → S p = true := by
  intro q hq hSq
  simp only [edgesOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h q hq with h | h
  · rw [hSq] at h; exact absurd h (by simp)
  · exact h

theorem step_rel (r k : Nat) (S : Nat → Bool) (P : List Item)
    (hP : ∀ p (h : p < P.length), itemOK r k S P p P[p] = true)
    (f f' : FSt) (h : PRel r k S f f') (hlt : f.pc < P.length) :
    PRel r k S (lstep P f) (lstep (P.map (rwItem r k)) f') := by
  have hpc := h.1
  have hit := hP f.pc hlt
  have e1 : P[f.pc]? = some P[f.pc] := List.getElem?_eq_getElem hlt
  have e2 : (P.map (rwItem r k))[f'.pc]? = some (rwItem r k P[f.pc]) := by
    rw [← hpc]; simp [List.getElem?_map, e1]
  unfold lstep
  rw [e1, e2]
  generalize P[f.pc] = it at hit ⊢
  obtain ⟨hpc, hg, hS⟩ := h
  have hgr : ∀ x, x ≠ r → f.r x = f'.r x := fun x hx => hg (.reg x) (by simpa using hx) (by simp)
  have hgm : ∀ x, x ≠ k → f.m x = f'.m x := fun x hx => hg (.mem x) (by simp) (by simpa using hx)
  have hgf : f.n = f'.n ∧ f.z = f'.z ∧ f.c = f'.c ∧ f.v = f'.v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact bflag _ _ (hg .fN (by simp) (by simp))
    · exact bflag _ _ (hg .fZ (by simp) (by simp))
    · exact bflag _ _ (hg .fC (by simp) (by simp))
    · exact bflag _ _ (hg .fV (by simp) (by simp))
  have h0 : PRel r k S f f' := ⟨hpc, hg, hS⟩
  cases it with
  | ins i =>
    cases i with
    | str a k' =>
      by_cases hk : k' = k
      · subst hk
        simp only [rwItem, itemOK, ite_true, bne_iff_ne, ne_eq] at hit ⊢
        simp only [fstep]
        refine ⟨by simp [hpc, FSt.set], ?_, ?_⟩
        · intro l h1 h2
          cases l with
          | reg x => have : x ≠ r := by simpa using h1
                     simp [FSt.get, FSt.set, this, hgr x this]
          | mem x => have : x ≠ k' := by simpa using h2
                     simp [FSt.get, FSt.set, this, hgm x this]
          | fN => simp [FSt.get, FSt.set, hgf.1]
          | fZ => simp [FSt.get, FSt.set, hgf.2.1]
          | fC => simp [FSt.get, FSt.set, hgf.2.2.1]
          | fV => simp [FSt.get, FSt.set, hgf.2.2.2]
        · intro _
          simp [FSt.set, hgr a hit]
      · simp only [rwItem, hk, ite_false, itemOK, Bool.and_eq_true] at hit ⊢
        have := plain_rel r k S (.str a k') rfl hit.1 f f' h0 (edge_of S P f.pc _ hit.2 _ (by simp [succs]))
        simpa [lstep, e1, e2, hpc] using this
    | ldr d k' =>
      by_cases hk : k' = k
      · subst hk
        simp only [rwItem, itemOK, ite_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hit ⊢
        simp only [fstep]
        refine ⟨by simp [hpc, FSt.set], ?_, ?_⟩
        · intro l h1 h2
          cases l with
          | reg x =>
            by_cases hx : x = d
            · subst hx; have := hS hit.2; simp [FSt.get, FSt.set, this]
            · have : x ≠ r := by simpa using h1
              simp [FSt.get, FSt.set, hx, hgr x this]
          | mem x => have : x ≠ k' := by simpa using h2
                     simp [FSt.get, FSt.set, this, hgm x this]
          | fN => simp [FSt.get, FSt.set, hgf.1]
          | fZ => simp [FSt.get, FSt.set, hgf.2.1]
          | fC => simp [FSt.get, FSt.set, hgf.2.2.1]
          | fV => simp [FSt.get, FSt.set, hgf.2.2.2]
        · intro _
          have := hS hit.2
          simp [FSt.set, this, hit.1]
      · simp only [rwItem, hk, ite_false, itemOK, Bool.and_eq_true] at hit ⊢
        have := plain_rel r k S (.ldr d k') rfl hit.1 f f' h0 (edge_of S P f.pc _ hit.2 _ (by simp [succs]))
        simpa [lstep, e1, e2, hpc] using this
    | _ =>
      all_goals
        simp only [rwItem, itemOK, Bool.and_eq_true] at hit ⊢
        have := plain_rel r k S _ hit.1.1 hit.1.2 f f' h0 (edge_of S P f.pc _ hit.2 _ (by simp [succs]))
        simpa [lstep, e1, e2, hpc] using this
  | lab l =>
    simp only [rwItem, itemOK] at hit ⊢
    rw [← hpc]
    exact jump_rel r k S f f' h0 _ (edge_of S P f.pc _ hit _ (by simp [succs]))
  | bcL c l =>
    simp only [rwItem, itemOK] at hit ⊢
    have hc : c.holds f = c.holds f' := holds_congr c f f' (fun x hx => by
      have : x = .fN ∨ x = .fZ ∨ x = .fC ∨ x = .fV := by cases c <;> simp [FCond.rdL] at hx <;> grind
      have hn : x ≠ .reg r ∧ x ≠ .mem k := by rcases this with h|h|h|h <;> simp [h]
      exact hg x hn.1 hn.2)
    rw [lidx_rw, ← hpc, ← hc]
    have he := edge_of S P f.pc _ hit
    split
    · exact jump_rel r k S f f' h0 (lidx P l) (he _ (by simp [succs]))
    · exact jump_rel r k S f f' h0 (f.pc + 1) (he _ (by simp [succs]))
  | bL l =>
    simp only [rwItem, itemOK] at hit ⊢
    rw [lidx_rw]
    exact jump_rel r k S f f' h0 _ (edge_of S P f.pc _ hit _ (by simp [succs]))
  | tbzL nz x b l =>
    simp only [rwItem, itemOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hit ⊢
    rw [lidx_rw, ← hgr x hit.1, ← hpc]
    have he := edge_of S P f.pc _ hit.2
    split
    · exact jump_rel r k S f f' h0 (lidx P l) (he _ (by simp [succs]))
    · exact jump_rel r k S f f' h0 (f.pc + 1) (he _ (by simp [succs]))
  | cbzL nz x l =>
    simp only [rwItem, itemOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hit ⊢
    rw [lidx_rw, ← hgr x hit.1, ← hpc]
    have he := edge_of S P f.pc _ hit.2
    split
    · exact jump_rel r k S f f' h0 (lidx P l) (he _ (by simp [succs]))
    · exact jump_rel r k S f f' h0 (f.pc + 1) (he _ (by simp [succs]))

theorem lrun_rel (r k : Nat) (S : Nat → Bool) (P : List Item)
    (hP : ∀ p (h : p < P.length), itemOK r k S P p P[p] = true) :
    ∀ n f f', PRel r k S f f' → PRel r k S (lrun P n f) (lrun (P.map (rwItem r k)) n f') := by
  intro n
  induction n with
  | zero => intro f f' h; exact h
  | succ n ih =>
    intro f f' h
    simp only [lrun, List.length_map]
    by_cases hlt : f.pc < P.length
    · have e : f'.pc < P.length := h.1 ▸ hlt
      rw [if_pos hlt, if_pos e]
      exact ih _ _ (step_rel r k S P hP f f' h hlt)
    · have e : ¬ f'.pc < P.length := h.1 ▸ hlt
      rw [if_neg hlt, if_neg e]; exact h

/-- 止まる実行の対応: `P` が `f` から `g` で止まるなら、`P'` も `f'` から(`r`・`m k` を除いて等しい)状態で止まる -/
theorem halts_rel (r k : Nat) (S : Nat → Bool) (P : List Item)
    (hP : ∀ p (h : p < P.length), itemOK r k S P p P[p] = true)
    (f g : FSt) (hh : Halts P f g) :
    ∀ f', PRel r k S f f' → ∃ g', Halts (P.map (rwItem r k)) f' g' ∧ PRel r k S g g' := by
  induction hh with
  | stop f h =>
    intro f' hr
    exact ⟨f', Halts.stop f' (by simpa [List.length_map, ← hr.1] using h), hr⟩
  | step f f2 h _ ih =>
    intro f' hr
    obtain ⟨g', hg', hg⟩ := ih _ (step_rel r k S P hP f f' hr h)
    exact ⟨g', Halts.step f' _ (by simpa [List.length_map, ← hr.1] using h) hg', hg⟩

/-- 主定理(1 つの網): 検査が通れば、`promote` した `P'` は `P` と同じ終わり方をする(`r` と `m k` を除いて) -/
theorem promote_valid (r k : Nat) (S : Nat → Bool) (P : List Item)
    (hP : ∀ p (h : p < P.length), itemOK r k S P p P[p] = true) (h0 : S 0 = false)
    (f g : FSt) (hh : Halts P f g) (hf : f.pc = 0) :
    ∃ g', Halts (P.map (rwItem r k)) f g' ∧ g.pc = g'.pc ∧ ∀ l, l ≠ .reg r → l ≠ .mem k → g.get l = g'.get l := by
  have hr : PRel r k S f f := ⟨rfl, fun _ _ _ => rfl, fun h => by rw [hf] at h; rw [h0] at h; exact absurd h (by simp)⟩
  obtain ⟨g', hg', e1, e2, _⟩ := halts_rel r k S P hP f g hh f hr
  exact ⟨g', hg', e1, e2⟩

/-- 検査を pc の一覧に対して行う Bool 版(`decide +kernel` で通せる) -/
def promoteOK (r k : Nat) (Sl : List Nat) (P : List Item) : Bool :=
  !(Sl.contains 0) && (List.range P.length).all (fun p =>
    match P[p]? with
    | some it => itemOK r k (fun q => Sl.contains q) P p it
    | none => true)

theorem promoteOK_sound (r k : Nat) (Sl : List Nat) (P : List Item) (h : promoteOK r k Sl P = true) :
    (∀ p (hp : p < P.length), itemOK r k (fun q => Sl.contains q) P p P[p] = true) ∧ (fun q => Sl.contains q) 0 = false := by
  simp only [promoteOK, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h
  refine ⟨fun p hp => ?_, h.1⟩
  have := h.2 p hp
  simpa [List.getElem?_eq_getElem hp] using this

-- 動作の確認: x1 を枠 5 に退避して x2 に戻す → x19 経由
example : promoteOK 19 5 [1] [.ins (.str 1 5), .ins (.ldr 2 5)] = true := by decide +kernel
-- 網の外で x19 を使う命令があると落ちる
example : promoteOK 19 5 [1] [.ins (.str 1 5), .ins (.movz 19), .ins (.ldr 2 5)] = false := by decide +kernel
-- 網の入口(str)が無いまま ldr だけ S に入れると落ちる(S 0 も禁止)
example : promoteOK 19 5 [0, 1] [.ins (.ldr 2 5), .ins (.ldr 3 5)] = false := by decide +kernel
