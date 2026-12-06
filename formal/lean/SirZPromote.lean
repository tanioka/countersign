import SirZSwap
import SirZProg
open SirZAsm SirZF

/-!
# M5 第二段: promote(枠スロット → レジスタ)の一般の定理

`DESIGN_OPT_PROOF.md` の M5。枠スロット `k` をレジスタ `r` に移す変換(網 `Web`)の意味保存を lockstep で示す。
変換 `rwItem ws`: `str x,[k]` → `mov r,x`、`ldr x,[k]` → `mov x,r`(`ws` の網ごと)。
複数の網があってよく、**同じレジスタを共有してもよい**(`promote` の色塗りは干渉しない網に同じレジスタを割り当てる)。
関係 `PRel`: pc が等しい・どの網のレジスタ・スロットでもない場所が等しい・網 `w` について `w.S pc` なら `r` の値 = `m k`。
証明書は網ごとの pc の集合 `w.S`。検査 `itemOK` は Bool。
-/

structure Web where
  k : Nat
  r : Nat
  S : List Nat
  deriving DecidableEq

def Web.has (w : Web) (q : Nat) : Bool := w.S.contains q

def webOf (ws : List Web) (k : Nat) : Option Web := ws.find? (fun w => w.k == k)

def rwItem (ws : List Web) : Item → Item
  | .ins (.str a k') => match webOf ws k' with
    | some w => .ins (.mov w.r a)
    | none => .ins (.str a k')
  | .ins (.ldr d k') => match webOf ws k' with
    | some w => .ins (.mov d w.r)
    | none => .ins (.ldr d k')
  | it => it

/-- 場所が、どの網のレジスタでもスロットでもない -/
def Fresh (ws : List Web) (l : Loc) : Bool := ws.all (fun w => l != .reg w.r && l != .mem w.k)
def regFree (ws : List Web) (x : Nat) : Bool := ws.all (fun w => x != w.r)
def clean (ws : List Web) (i : FI) : Bool := (i.rdL ++ i.wrL).all (Fresh ws)

def succs (P : List Item) (p : Nat) : Item → List Nat
  | .bcL _ l => [p + 1, lidx P l]
  | .tbzL _ _ _ l => [p + 1, lidx P l]
  | .cbzL _ _ l => [p + 1, lidx P l]
  | .bL l => [lidx P l]
  | _ => [p + 1]

def edge1 (w : Web) (P : List Item) (p : Nat) (it : Item) : Bool :=
  (succs P p it).all (fun q => !w.has q || w.has p)
def edgesOK (ws : List Web) (P : List Item) (p : Nat) (it : Item) : Bool := ws.all (fun w => edge1 w P p it)

def itemOK (ws : List Web) (P : List Item) (p : Nat) (it : Item) : Bool :=
  match it with
  | .ins (.str a k') => match webOf ws k' with
    | some w => regFree ws a && ws.all (fun w' => w'.k == w.k || (edge1 w' P p it && (w'.r != w.r || !w'.has (p + 1))))
    | none => clean ws (.str a k') && edgesOK ws P p it
  | .ins (.ldr d k') => match webOf ws k' with
    | some w => regFree ws d && w.has p && edgesOK ws P p it
    | none => clean ws (.ldr d k') && edgesOK ws P p it
  | .ins i => i.nb && clean ws i && edgesOK ws P p it
  | .lab _ => edgesOK ws P p it
  | .bcL _ _ => edgesOK ws P p it
  | .bL _ => edgesOK ws P p it
  | .tbzL _ x _ _ => regFree ws x && edgesOK ws P p it
  | .cbzL _ x _ => regFree ws x && edgesOK ws P p it

def PRel (ws : List Web) (s s' : FSt) : Prop :=
  s.pc = s'.pc ∧ (∀ l, Fresh ws l = true → s.get l = s'.get l) ∧ (∀ w ∈ ws, w.has s.pc = true → s'.r w.r = s.m w.k)

theorem fresh_ne (ws : List Web) (l : Loc) (h : Fresh ws l = true) : ∀ w ∈ ws, l ≠ .reg w.r ∧ l ≠ .mem w.k := by
  intro w hw
  simp only [Fresh, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h w hw

theorem fresh_of (ws : List Web) (l : Loc) (h : ∀ w ∈ ws, l ≠ .reg w.r ∧ l ≠ .mem w.k) : Fresh ws l = true := by
  simp only [Fresh, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact h

theorem regFree_ne (ws : List Web) (x : Nat) (h : regFree ws x = true) : ∀ w ∈ ws, x ≠ w.r := by
  intro w hw
  simp only [regFree, List.all_eq_true, bne_iff_ne, ne_eq] at h
  exact h w hw

theorem clean_fresh (ws : List Web) (i : FI) (h : clean ws i = true) : ∀ l ∈ i.rdL ++ i.wrL, Fresh ws l = true := by
  intro l hl
  simp only [clean, List.all_eq_true] at h
  exact h l hl

theorem plain_rel (ws : List Web) (i : FI) (hnb : i.nb = true) (hc : clean ws i = true)
    (s s' : FSt) (h : PRel ws s s') (he : ∀ w ∈ ws, w.has (s.pc + 1) = true → w.has s.pc = true) :
    PRel ws (fstep i s) (fstep i s') := by
  obtain ⟨hpc, hg, hS⟩ := h
  have hcl := clean_fresh ws i hc
  have hp1 := fstep_pc i hnb s
  have hp2 := fstep_pc i hnb s'
  have hr : ∀ l ∈ i.rdL, s.get l = s'.get l := fun l hl => hg l (hcl l (List.mem_append_left _ hl))
  have hw := fstep_reads i hnb s s' hr
  refine ⟨by rw [hp1, hp2, hpc], ?_, ?_⟩
  · intro l h1
    by_cases hl : l ∈ i.wrL
    · exact hw l hl
    · rw [fstep_frame i hnb s l hl, fstep_frame i hnb s' l hl]; exact hg l h1
  · intro w hw' hS1
    rw [hp1] at hS1
    have := hS w hw' (he w hw' hS1)
    have a1 := fstep_frame i hnb s' (.reg w.r) (fun hh => (fresh_ne ws _ (hcl _ (List.mem_append_right _ hh)) w hw').1 rfl)
    have a2 := fstep_frame i hnb s (.mem w.k) (fun hh => (fresh_ne ws _ (hcl _ (List.mem_append_right _ hh)) w hw').2 rfl)
    simp only [FSt.get] at a1 a2
    rw [a1, a2, this]

theorem rw_ins (ws : List Web) (i : FI) : ∃ j, rwItem ws (.ins i) = .ins j := by
  cases i <;> simp only [rwItem] <;> (try split) <;> exact ⟨_, rfl⟩

theorem isLab_rw (ws : List Web) (l : Nat) (it : Item) : (rwItem ws it).isLab l = it.isLab l := by
  cases it with
  | ins i => obtain ⟨j, hj⟩ := rw_ins ws i; rw [hj]; rfl
  | _ => rfl

theorem lidx_rw (ws : List Web) (P : List Item) (l : Nat) : lidx (P.map (rwItem ws)) l = lidx P l := by
  unfold lidx
  induction P with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.findIdx_cons, isLab_rw, ih]

theorem jump_rel (ws : List Web) (f f' : FSt) (h : PRel ws f f') (q : Nat)
    (he : ∀ w ∈ ws, w.has q = true → w.has f.pc = true) : PRel ws { f with pc := q } { f' with pc := q } := by
  obtain ⟨hpc, hg, hS⟩ := h
  refine ⟨rfl, ?_, ?_⟩
  · intro l h1; have := hg l h1; cases l <;> simpa [FSt.get] using this
  · intro w hw hq; simpa using hS w hw (he w hw hq)

theorem edge_of (ws : List Web) (P : List Item) (p : Nat) (it : Item) (h : edgesOK ws P p it = true) :
    ∀ w ∈ ws, ∀ q ∈ succs P p it, w.has q = true → w.has p = true := by
  intro w hw q hq hSq
  simp only [edgesOK, edge1, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h w hw q hq with h | h
  · rw [hSq] at h; exact absurd h (by simp)
  · exact h

theorem webOf_some (ws : List Web) (k : Nat) (w : Web) (h : webOf ws k = some w) : w ∈ ws ∧ w.k = k := by
  unfold webOf at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem step_rel (ws : List Web) (hk : ∀ w ∈ ws, ∀ w' ∈ ws, w.k = w'.k → w' = w) (P : List Item)
    (hP : ∀ p (h : p < P.length), itemOK ws P p P[p] = true)
    (f f' : FSt) (h : PRel ws f f') (hlt : f.pc < P.length) :
    PRel ws (lstep P f) (lstep (P.map (rwItem ws)) f') := by
  have hpc := h.1
  have hit := hP f.pc hlt
  have e1 : P[f.pc]? = some P[f.pc] := List.getElem?_eq_getElem hlt
  have e2 : (P.map (rwItem ws))[f'.pc]? = some (rwItem ws P[f.pc]) := by
    rw [← hpc]; simp [List.getElem?_map, e1]
  unfold lstep
  rw [e1, e2]
  generalize P[f.pc] = it at hit ⊢
  obtain ⟨hpc, hg, hS⟩ := h
  have h0 : PRel ws f f' := ⟨hpc, hg, hS⟩
  have hgr : ∀ x, (∀ w ∈ ws, x ≠ w.r) → f.r x = f'.r x := fun x hx =>
    hg (.reg x) (fresh_of ws _ (fun w hw => ⟨by simpa using hx w hw, by simp⟩))
  have hgm : ∀ x, (∀ w ∈ ws, x ≠ w.k) → f.m x = f'.m x := fun x hx =>
    hg (.mem x) (fresh_of ws _ (fun w hw => ⟨by simp, by simpa using hx w hw⟩))
  have hgf : f.n = f'.n ∧ f.z = f'.z ∧ f.c = f'.c ∧ f.v = f'.v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact bflag _ _ (hg .fN (fresh_of ws _ (fun w _ => by simp)))
    · exact bflag _ _ (hg .fZ (fresh_of ws _ (fun w _ => by simp)))
    · exact bflag _ _ (hg .fC (fresh_of ws _ (fun w _ => by simp)))
    · exact bflag _ _ (hg .fV (fresh_of ws _ (fun w _ => by simp)))
  cases it with
  | ins i =>
    cases i with
    | str a k' =>
      cases hwo : webOf ws k' with
      | none =>
        simp only [rwItem, hwo, itemOK, Bool.and_eq_true] at hit ⊢
        have := plain_rel ws (.str a k') rfl hit.1 f f' h0 (fun w hw => edge_of ws P f.pc _ hit.2 w hw _ (by simp [succs]))
        simpa [lstep, e1, e2, hpc] using this
      | some w =>
        obtain ⟨hw, hwk⟩ := webOf_some ws k' w hwo
        simp only [rwItem, hwo, itemOK, Bool.and_eq_true] at hit ⊢
        have ha := regFree_ne ws a hit.1
        simp only [fstep]
        refine ⟨by simp [hpc, FSt.set], ?_, ?_⟩
        · intro l h1
          have hn := fresh_ne ws l h1 w hw
          cases l with
          | reg x => simp [FSt.get, FSt.set, (by simpa using hn.1 : x ≠ w.r), hgr x (fun w2 h2 => by simpa using (fresh_ne ws _ h1 w2 h2).1)]
          | mem x => simp [FSt.get, FSt.set, (by rw [← hwk]; simpa using hn.2 : x ≠ k'), hgm x (fun w2 h2 => by simpa using (fresh_ne ws _ h1 w2 h2).2)]
          | fN => simp [FSt.get, FSt.set, hgf.1]
          | fZ => simp [FSt.get, FSt.set, hgf.2.1]
          | fC => simp [FSt.get, FSt.set, hgf.2.2.1]
          | fV => simp [FSt.get, FSt.set, hgf.2.2.2]
        · intro w' hw' hq
          have hq' : w'.has (f.pc + 1) = true := hq
          have hi := (List.all_eq_true.mp hit.2) w' hw'
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hi
          by_cases hkw : w'.k = w.k
          · have := hk w hw w' hw' hkw.symm
            subst this
            simp [FSt.set, hgr a ha, hwk]
          · have hi2 : edge1 w' P f.pc (Item.ins (FI.str a k')) = true ∧ (¬ w'.r = w.r ∨ w'.has (f.pc + 1) = false) := by
              rcases hi with h | h
              · exact absurd h hkw
              · exact ⟨by simpa using h.1, by simpa using h.2⟩
            have hrr : w'.r ≠ w.r := by
              rcases hi2.2 with h | h
              · exact h
              · rw [hq'] at h; exact absurd h (by simp)
            have hed : w'.has f.pc = true := by
              simp only [edge1, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hi2
              rcases hi2.1 (f.pc + 1) (by simp [succs]) with h | h
              · rw [hq'] at h; exact absurd h (by simp)
              · exact h
            have hkk : w'.k ≠ k' := by rw [← hwk]; exact hkw
            simp [FSt.set, hrr, hkk, hS w' hw' hed]
    | ldr d k' =>
      cases hwo : webOf ws k' with
      | none =>
        simp only [rwItem, hwo, itemOK, Bool.and_eq_true] at hit ⊢
        have := plain_rel ws (.ldr d k') rfl hit.1 f f' h0 (fun w hw => edge_of ws P f.pc _ hit.2 w hw _ (by simp [succs]))
        simpa [lstep, e1, e2, hpc] using this
      | some w =>
        obtain ⟨hw, hwk⟩ := webOf_some ws k' w hwo
        simp only [rwItem, hwo, itemOK, Bool.and_eq_true] at hit ⊢
        have hd := regFree_ne ws d hit.1.1
        have hvw := hS w hw hit.1.2
        simp only [fstep]
        refine ⟨by simp [hpc, FSt.set], ?_, ?_⟩
        · intro l h1
          cases l with
          | reg x =>
            by_cases hx : x = d
            · subst hx; simp [FSt.get, FSt.set, hvw, hwk]
            · simp [FSt.get, FSt.set, hx, hgr x (fun w2 h2 => by simpa using (fresh_ne ws _ h1 w2 h2).1)]
          | mem x => simp [FSt.get, FSt.set, hgm x (fun w2 h2 => by simpa using (fresh_ne ws _ h1 w2 h2).2)]
          | fN => simp [FSt.get, FSt.set, hgf.1]
          | fZ => simp [FSt.get, FSt.set, hgf.2.1]
          | fC => simp [FSt.get, FSt.set, hgf.2.2.1]
          | fV => simp [FSt.get, FSt.set, hgf.2.2.2]
        · intro w' hw' hq
          have hq' : w'.has (f.pc + 1) = true := hq
          have hed := edge_of ws P f.pc _ hit.2 w' hw' (f.pc + 1) (by simp [succs]) hq'
          have := hd w' hw'
          have hne : w'.r ≠ d := fun hh => this hh.symm
          simp [FSt.set, hne, hS w' hw' hed]
    | _ =>
      all_goals
        simp only [rwItem, itemOK, Bool.and_eq_true] at hit ⊢
        have := plain_rel ws _ hit.1.1 hit.1.2 f f' h0 (fun w hw => edge_of ws P f.pc _ hit.2 w hw _ (by simp [succs]))
        simpa [lstep, e1, e2, hpc] using this
  | lab l =>
    simp only [rwItem, itemOK] at hit ⊢
    rw [← hpc]
    exact jump_rel ws f f' h0 _ (fun w hw => edge_of ws P f.pc _ hit w hw _ (by simp [succs]))
  | bcL c l =>
    simp only [rwItem, itemOK] at hit ⊢
    have hc : c.holds f = c.holds f' := holds_congr c f f' (fun x hx => by
      have : x = .fN ∨ x = .fZ ∨ x = .fC ∨ x = .fV := by cases c <;> simp [FCond.rdL] at hx <;> grind
      exact hg x (fresh_of ws _ (fun w _ => by rcases this with h|h|h|h <;> simp [h])))
    rw [lidx_rw, ← hpc, ← hc]
    have he := edge_of ws P f.pc _ hit
    split
    · exact jump_rel ws f f' h0 (lidx P l) (fun w hw => he w hw _ (by simp [succs]))
    · exact jump_rel ws f f' h0 (f.pc + 1) (fun w hw => he w hw _ (by simp [succs]))
  | bL l =>
    simp only [rwItem, itemOK] at hit ⊢
    rw [lidx_rw]
    exact jump_rel ws f f' h0 _ (fun w hw => edge_of ws P f.pc _ hit w hw _ (by simp [succs]))
  | tbzL nz x b l =>
    simp only [rwItem, itemOK, Bool.and_eq_true] at hit ⊢
    rw [lidx_rw, ← hgr x (regFree_ne ws x hit.1), ← hpc]
    have he := edge_of ws P f.pc _ hit.2
    split
    · exact jump_rel ws f f' h0 (lidx P l) (fun w hw => he w hw _ (by simp [succs]))
    · exact jump_rel ws f f' h0 (f.pc + 1) (fun w hw => he w hw _ (by simp [succs]))
  | cbzL nz x l =>
    simp only [rwItem, itemOK, Bool.and_eq_true] at hit ⊢
    rw [lidx_rw, ← hgr x (regFree_ne ws x hit.1), ← hpc]
    have he := edge_of ws P f.pc _ hit.2
    split
    · exact jump_rel ws f f' h0 (lidx P l) (fun w hw => he w hw _ (by simp [succs]))
    · exact jump_rel ws f f' h0 (f.pc + 1) (fun w hw => he w hw _ (by simp [succs]))

theorem lrun_rel (ws : List Web) (hk : ∀ w ∈ ws, ∀ w' ∈ ws, w.k = w'.k → w' = w) (P : List Item)
    (hP : ∀ p (h : p < P.length), itemOK ws P p P[p] = true) :
    ∀ n f f', PRel ws f f' → PRel ws (lrun P n f) (lrun (P.map (rwItem ws)) n f') := by
  intro n
  induction n with
  | zero => intro f f' h; exact h
  | succ n ih =>
    intro f f' h
    simp only [lrun, List.length_map]
    by_cases hlt : f.pc < P.length
    · have e : f'.pc < P.length := h.1 ▸ hlt
      rw [if_pos hlt, if_pos e]
      exact ih _ _ (step_rel ws hk P hP f f' h hlt)
    · have e : ¬ f'.pc < P.length := h.1 ▸ hlt
      rw [if_neg hlt, if_neg e]; exact h

/-- 止まる実行の対応 -/
theorem halts_rel (ws : List Web) (hk : ∀ w ∈ ws, ∀ w' ∈ ws, w.k = w'.k → w' = w) (P : List Item)
    (hP : ∀ p (h : p < P.length), itemOK ws P p P[p] = true)
    (f g : FSt) (hh : Halts P f g) :
    ∀ f', PRel ws f f' → ∃ g', Halts (P.map (rwItem ws)) f' g' ∧ PRel ws g g' := by
  induction hh with
  | stop f h =>
    intro f' hr
    exact ⟨f', Halts.stop f' (by simpa [List.length_map, ← hr.1] using h), hr⟩
  | step f f2 h _ ih =>
    intro f' hr
    obtain ⟨g', hg', hg⟩ := ih _ (step_rel ws hk P hP f f' hr h)
    exact ⟨g', Halts.step f' _ (by simpa [List.length_map, ← hr.1] using h) hg', hg⟩

/-- 検査(Bool): 網の `k` が互いに異なる・入口の pc は網の外・全命令が `itemOK` -/
def promoteOK (ws : List Web) (P : List Item) : Bool :=
  ws.all (fun w => ws.all (fun w' => w.k != w'.k || w' == w)) && ws.all (fun w => !w.has 0) &&
  (List.range P.length).all (fun p => match P[p]? with | some it => itemOK ws P p it | none => true)

/-- 主定理: 検査が通れば、`promote` した `P.map (rwItem ws)` は `P` と同じ終わり方をし、
終了状態は網のレジスタ・スロット以外で等しい(複数の網・レジスタの共有を含む) -/
theorem promote_valid (ws : List Web) (P : List Item) (h : promoteOK ws P = true)
    (f g : FSt) (hh : Halts P f g) (hf : f.pc = 0) :
    ∃ g', Halts (P.map (rwItem ws)) f g' ∧ g.pc = g'.pc ∧ ∀ l, Fresh ws l = true → g.get l = g'.get l := by
  simp only [promoteOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨hd, h0⟩, hP⟩ := h
  have hk : ∀ w ∈ ws, ∀ w' ∈ ws, w.k = w'.k → w' = w := by
    intro w hw w' hw' e
    have := hd w hw w' hw'
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd e h
    · exact h
  have hP' : ∀ p (hp : p < P.length), itemOK ws P p P[p] = true := by
    intro p hp
    have := hP p hp
    simpa [List.getElem?_eq_getElem hp] using this
  have hr : PRel ws f f := ⟨rfl, fun _ _ => rfl, fun w hw hh => by rw [hf] at hh; rw [h0 w hw] at hh; exact absurd hh (by simp)⟩
  obtain ⟨g', hg', e1, e2, _⟩ := halts_rel ws hk P hP' f g hh f hr
  exact ⟨g', hg', e1, e2⟩

-- 動作の確認: x1 を枠 5 に退避して x2 に戻す → x19 経由
example : promoteOK [⟨5, 19, [1]⟩] [.ins (.str 1 5), .ins (.ldr 2 5)] = true := by decide +kernel
-- 網の外で x19 を使う命令があると落ちる
example : promoteOK [⟨5, 19, [1]⟩] [.ins (.str 1 5), .ins (.movz 19), .ins (.ldr 2 5)] = false := by decide +kernel
-- S に入口(pc 0)を入れると落ちる
example : promoteOK [⟨5, 19, [0, 1]⟩] [.ins (.ldr 2 5), .ins (.ldr 3 5)] = false := by decide +kernel
-- 2 つの網が 1 つのレジスタを共有(ldr 5 → str 6 のとき、前の網は S の中にあるが後ろの網の入口で終わる)
example : promoteOK [⟨5, 19, [1]⟩, ⟨6, 19, [3]⟩]
    [.ins (.str 1 5), .ins (.ldr 2 5), .ins (.str 2 6), .ins (.ldr 3 6)] = true := by decide +kernel
-- 共有しているのに、後ろの網の入口で前の網がまだ生きていると落ちる
example : promoteOK [⟨5, 19, [1, 2, 3]⟩, ⟨6, 19, [3]⟩]
    [.ins (.str 1 5), .ins (.ldr 2 5), .ins (.str 2 6), .ins (.ldr 3 6)] = false := by decide +kernel
