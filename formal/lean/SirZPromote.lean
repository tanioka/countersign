import SirZSwap
import SirZProg
open SirZT SirZF

/-!
# M5 第二段: promote(枠スロット → レジスタ)の一般の定理

`DESIGN_OPT_PROOF.md` の M5。枠スロット `k` をレジスタ `r` に移す変換(網 `Web`)の意味保存を lockstep で示す。
変換 `rwItem ws`: `str x,[k]` → `mov r,x`、`ldr x,[k]` → `mov x,r`(`ws` の網ごと)。
複数の網があってよく、**同じレジスタを共有してもよい**(`promote` の色塗りは干渉しない網に同じレジスタを割り当てる)。
関係 `PRel`: pc が等しい・どの網のレジスタ・スロットでもない場所が等しい・網 `w` について `w.S pc` なら `r` の値 = `m k`。
証明書は網ごとの pc の集合 `w.S`。検査 `itemOK` は Bool。
-/

deriving instance DecidableEq for Item

structure Web where
  k : Nat
  r : Nat
  S : List (Nat × Nat)      -- 区間 [a, b) の並び(pc の集合)
  M : List (Nat × Nat) -- 枠 `m k` が元の列と変換後の列で等しい pc(網に入らない `str`/`ldr` が枠を読み書きする区間)
  E : List (Nat × Nat) -- レジスタ `r` が元の列と変換後の列で等しい pc(入口の保存・出口の復元のため)
  pcs : List Nat      -- この網に属する `str`・`ldr` の pc(同じスロットが複数の網に分かれてよい)
  deriving DecidableEq

def inR (R : List (Nat × Nat)) (q : Nat) : Bool := R.any (fun ab => decide (ab.1 ≤ q) && decide (q < ab.2))

def Web.has (w : Web) (q : Nat) : Bool := inR w.S q
def Web.hasM (w : Web) (q : Nat) : Bool := inR w.M q
def Web.hasE (w : Web) (q : Nat) : Bool := inR w.E q

def webAt (ws : List Web) (p k : Nat) : Option Web := ws.find? (fun w => w.k == k && w.pcs.contains p)

def rwItem (ws : List Web) (p : Nat) : Item → Item
  | .ins (.str a k') => match webAt ws p k' with
    | some w => .ins (.mov w.r a)
    | none => .ins (.str a k')
  | .ins (.ldr d k') => match webAt ws p k' with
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
  | .ovL l => [p + 1, lidx P l]
  | .bL l => [lidx P l]
  | _ => [p + 1]

def edgeS (w : Web) (P : List Item) (p : Nat) (it : Item) : Bool :=
  (succs P p it).all (fun q => !w.has q || w.has p)
def edgeM (w : Web) (P : List Item) (p : Nat) (it : Item) : Bool :=
  (succs P p it).all (fun q => !w.hasM q || w.hasM p)
def edgeE (w : Web) (P : List Item) (p : Nat) (it : Item) : Bool :=
  (succs P p it).all (fun q => !w.hasE q || w.hasE p)
def edge1 (w : Web) (P : List Item) (p : Nat) (it : Item) : Bool := edgeS w P p it && (edgeM w P p it && edgeE w P p it)
def edgesOK (ws : List Web) (P : List Item) (p : Nat) (it : Item) : Bool := ws.all (fun w => edge1 w P p it)

/-- 網に属する `str x,[k_w]`(→ `mov r,x`)の検査 -/
def strOK (ws : List Web) (P : List Item) (p : Nat) (it : Item) (w : Web) (a : Nat) : Bool :=
  regFree ws a && ws.all (fun w' =>
    (w' == w || (edgeS w' P p it && ((w'.r != w.r && w'.k != w.k) || !w'.has (p + 1)))) &&
    (if w'.k == w.k then !w'.hasM (p + 1) else edgeM w' P p it) &&
    (if w'.r == w.r then !w'.hasE (p + 1) else edgeE w' P p it))

def itemOK (ws : List Web) (P : List Item) (p : Nat) (it : Item) : Bool :=
  match it with
  | .ins (.str a k') => match webAt ws p k' with
    | some w => strOK ws P p it w a
    | none => if ws.any (fun w => w.k == k') then
        -- 網に入らない `str` が、網のあるスロットを書く: 枠は両方で同じ値になる(同じスロットの網の S は次で切れる)
        (regFree ws a || ws.any (fun w => w.r == a && w.hasE p)) &&
          ws.all (fun w' => if w'.k == k' then (!w'.has (p + 1) && edgeE w' P p it) else edge1 w' P p it)
      else clean ws (.str a k') && edgesOK ws P p it
  | .ins (.ldr d k') => match webAt ws p k' with
    | some w => regFree ws d && w.has p && edgesOK ws P p it
    | none => if ws.any (fun w => w.k == k') then
        -- 網に入らない `ldr`: そのスロットの枠が両方で等しい区間(M)でだけ読める
        -- 復元(`ldr r,[N]`): `r` が網のレジスタでもよい。そのレジスタを使う網の S は次で切れ、E は次から入ってよい
        ws.all (fun w' => (w'.k != k' || w'.hasM p) && edgeM w' P p it &&
          (if w'.r == d then !w'.has (p + 1) else (edgeS w' P p it && edgeE w' P p it)))
      else clean ws (.ldr d k') && edgesOK ws P p it
  | .ins i => i.nb && clean ws i && edgesOK ws P p it
  | .lab _ => edgesOK ws P p it
  | .bcL _ _ => edgesOK ws P p it
  | .bL _ => edgesOK ws P p it
  | .tbzL _ x _ _ => regFree ws x && edgesOK ws P p it
  | .cbzL _ x _ => regFree ws x && edgesOK ws P p it
  | .ovL _ => regFree ws 0 && regFree ws 12 && regFree ws 13 && edgesOK ws P p it

/-- 辺 `p → q` の条件: `q` が網の S・M に入るなら `p` も入る -/
def Edge (ws : List Web) (p q : Nat) : Prop :=
  ∀ w ∈ ws, (w.has q = true → w.has p = true) ∧ (w.hasM q = true → w.hasM p = true) ∧ (w.hasE q = true → w.hasE p = true)

def PRel (ws : List Web) (s s' : FSt) : Prop :=
  s.pc = s'.pc ∧ (∀ l, Fresh ws l = true → s.get l = s'.get l) ∧ (∀ w ∈ ws, w.has s.pc = true → s'.r w.r = s.m w.k) ∧
    (∀ w ∈ ws, w.hasM s.pc = true → s.m w.k = s'.m w.k) ∧
    (∀ w ∈ ws, w.hasE s.pc = true → s.r w.r = s'.r w.r)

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

theorem fresh_tbl (ws : List Web) (hwk : ∀ w ∈ ws, w.k < ORC) (k : Nat) (hk : ORC ≤ k) : Fresh ws (.mem k) = true := by
  simp only [Fresh, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
  intro w hw
  refine ⟨by simp, ?_⟩
  have := hwk w hw
  intro h; injection h with h; omega

theorem plain_rel (ws : List Web) (hwk : ∀ w ∈ ws, w.k < ORC) (i : FI) (hnb : i.nb = true) (hc : clean ws i = true)
    (s s' : FSt) (h : PRel ws s s') (he : Edge ws s.pc (s.pc + 1)) :
    PRel ws (fstep i s) (fstep i s') := by
  obtain ⟨hpc, hg, hS, hM, hE⟩ := h
  have hcl := clean_fresh ws i hc
  have hp1 := fstep_pc i hnb s
  have hp2 := fstep_pc i hnb s'
  have hr : ∀ l ∈ i.rdL, s.get l = s'.get l := fun l hl => hg l (hcl l (List.mem_append_left _ hl))
  have hw := fstep_reads i hnb s s' (fun k hk => hg (.mem k) (fresh_tbl ws hwk k hk)) hr
  refine ⟨by rw [hp1, hp2, hpc], ?_, ?_, ?_, ?_⟩
  · intro l h1
    by_cases hl : l ∈ i.wrL
    · exact hw l hl
    · rw [fstep_frame i hnb s l hl, fstep_frame i hnb s' l hl]; exact hg l h1
  · intro w hw' hS1
    rw [hp1] at hS1
    have := hS w hw' ((he w hw').1 hS1)
    have a1 := fstep_frame i hnb s' (.reg w.r) (fun hh => (fresh_ne ws _ (hcl _ (List.mem_append_right _ hh)) w hw').1 rfl)
    have a2 := fstep_frame i hnb s (.mem w.k) (fun hh => (fresh_ne ws _ (hcl _ (List.mem_append_right _ hh)) w hw').2 rfl)
    simp only [FSt.get] at a1 a2
    rw [a1, a2, this]
  · intro w hw' hM1
    rw [hp1] at hM1
    have := hM w hw' ((he w hw').2.1 hM1)
    have a2 := fstep_frame i hnb s (.mem w.k) (fun hh => (fresh_ne ws _ (hcl _ (List.mem_append_right _ hh)) w hw').2 rfl)
    have a3 := fstep_frame i hnb s' (.mem w.k) (fun hh => (fresh_ne ws _ (hcl _ (List.mem_append_right _ hh)) w hw').2 rfl)
    simp only [FSt.get] at a2 a3
    rw [a2, a3, this]
  · intro w hw' hE1
    rw [hp1] at hE1
    have := hE w hw' ((he w hw').2.2 hE1)
    have a2 := fstep_frame i hnb s (.reg w.r) (fun hh => (fresh_ne ws _ (hcl _ (List.mem_append_right _ hh)) w hw').1 rfl)
    have a3 := fstep_frame i hnb s' (.reg w.r) (fun hh => (fresh_ne ws _ (hcl _ (List.mem_append_right _ hh)) w hw').1 rfl)
    simp only [FSt.get] at a2 a3
    rw [a2, a3, this]

theorem rw_ins (ws : List Web) (p : Nat) (i : FI) : ∃ j, rwItem ws p (.ins i) = .ins j := by
  cases i <;> simp only [rwItem] <;> (try split) <;> exact ⟨_, rfl⟩

theorem isLab_rw (ws : List Web) (p l : Nat) (it : Item) : (rwItem ws p it).isLab l = it.isLab l := by
  cases it with
  | ins i => obtain ⟨j, hj⟩ := rw_ins ws p i; rw [hj]; rfl
  | _ => rfl

/-- 変換後の列 `Q`: 長さが同じで、各 pc の項目が `rwItem ws p` -/
def Rw (ws : List Web) (P Q : List Item) : Prop :=
  Q.length = P.length ∧ ∀ p (h : p < P.length), Q[p]? = some (rwItem ws p P[p])

theorem findIdx_congr' (l : Nat) : ∀ (P Q : List Item), (∀ i : Nat, (Q[i]?).map (Item.isLab l) = (P[i]?).map (Item.isLab l)) →
    Q.findIdx (Item.isLab l) = P.findIdx (Item.isLab l) := by
  intro P
  induction P with
  | nil =>
    intro Q h
    cases Q with
    | nil => rfl
    | cons b Q' => have := h 0; simp at this
  | cons a t ih =>
    intro Q h
    cases Q with
    | nil => have := h 0; simp at this
    | cons b Q' =>
      have h0 := h 0
      have h1 : ∀ i : Nat, (Q'[i]?).map (Item.isLab l) = (t[i]?).map (Item.isLab l) := fun i => h (i + 1)
      simp only [List.getElem?_cons_zero, Option.map_some] at h0
      simp only [List.findIdx_cons, ih Q' h1, Option.some.injEq] at h0 ⊢
      rw [h0]

theorem lidx_rw (ws : List Web) (P Q : List Item) (hQ : Rw ws P Q) (l : Nat) : lidx Q l = lidx P l := by
  unfold lidx
  apply findIdx_congr'
  intro i
  by_cases hi : i < P.length
  · rw [hQ.2 i hi, List.getElem?_eq_getElem hi]; simp [isLab_rw]
  · have h2 : ¬ i < Q.length := by rw [hQ.1]; exact hi
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem jump_rel (ws : List Web) (f f' : FSt) (h : PRel ws f f') (q : Nat)
    (he : Edge ws f.pc q) : PRel ws { f with pc := q } { f' with pc := q } := by
  obtain ⟨hpc, hg, hS, hM, hE⟩ := h
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro l h1; have := hg l h1; cases l <;> simpa [FSt.get] using this
  · intro w hw hq; simpa using hS w hw ((he w hw).1 hq)
  · intro w hw hq; simpa using hM w hw ((he w hw).2.1 hq)
  · intro w hw hq; simpa using hE w hw ((he w hw).2.2 hq)

theorem ov_rel0 (ws : List Web) (h0 : regFree ws 0 = true) (h12 : regFree ws 12 = true) (h13 : regFree ws 13 = true)
    (g g' : FSt) (h : PRel ws g g') : PRel ws g.ov g'.ov := by
  obtain ⟨hpc, hg, hS, hM, hE⟩ := h
  have n0 := regFree_ne ws 0 h0
  have n12 := regFree_ne ws 12 h12
  have n13 := regFree_ne ws 13 h13
  have hov : ∀ (g : FSt) x, x ≠ 0 → x ≠ 12 → x ≠ 13 → g.ov.r x = g.r x := by
    intro g x a b c; simp [FSt.ov, FSt.set, a, b, c]
  refine ⟨hpc, ?_, ?_, ?_, ?_⟩
  · intro l h1
    have := hg l h1
    cases l with
    | reg x =>
      by_cases a : x = 0
      · subst a; simp [FSt.get, FSt.ov, FSt.set]
      by_cases b : x = 12
      · subst b; simp [FSt.get, FSt.ov, FSt.set]
      by_cases c : x = 13
      · subst c; simp [FSt.get, FSt.ov, FSt.set]
      show g.ov.r x = g'.ov.r x
      rw [hov g x a b c, hov g' x a b c]; exact this
    | fI => rfl
    | mem k => exact this
    | fN => exact this
    | fZ => exact this
    | fC => exact this
    | fV => exact this
  · intro w hw hq
    show g'.ov.r w.r = g.m w.k
    rw [hov g' w.r (n0 w hw).symm (n12 w hw).symm (n13 w hw).symm]; exact hS w hw hq
  · intro w hw hq; exact hM w hw hq
  · intro w hw hq
    show g.ov.r w.r = g'.ov.r w.r
    rw [hov g w.r (n0 w hw).symm (n12 w hw).symm (n13 w hw).symm, hov g' w.r (n0 w hw).symm (n12 w hw).symm (n13 w hw).symm]
    exact hE w hw hq

theorem ov_rel (ws : List Web) (h0 : regFree ws 0 = true) (h12 : regFree ws 12 = true) (h13 : regFree ws 13 = true)
    (f f' : FSt) (h : PRel ws f f') (q : Nat) (he : Edge ws f.pc q) :
    PRel ws { f.ov with pc := q } { f'.ov with pc := q } :=
  ov_rel0 ws h0 h12 h13 _ _ (jump_rel ws f f' h q he)

theorem edgeS_of (w : Web) (P : List Item) (p : Nat) (it : Item) (h : edgeS w P p it = true) :
    ∀ q ∈ succs P p it, w.has q = true → w.has p = true := by
  intro q hq hSq
  simp only [edgeS, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h q hq with h | h
  · rw [hSq] at h; exact absurd h (by simp)
  · exact h

theorem edgeM_of (w : Web) (P : List Item) (p : Nat) (it : Item) (h : edgeM w P p it = true) :
    ∀ q ∈ succs P p it, w.hasM q = true → w.hasM p = true := by
  intro q hq hSq
  simp only [edgeM, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h q hq with h | h
  · rw [hSq] at h; exact absurd h (by simp)
  · exact h

theorem edgeE_of (w : Web) (P : List Item) (p : Nat) (it : Item) (h : edgeE w P p it = true) :
    ∀ q ∈ succs P p it, w.hasE q = true → w.hasE p = true := by
  intro q hq hSq
  simp only [edgeE, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h q hq with h | h
  · rw [hSq] at h; exact absurd h (by simp)
  · exact h

theorem edge_of (ws : List Web) (P : List Item) (p : Nat) (it : Item) (h : edgesOK ws P p it = true) :
    ∀ q ∈ succs P p it, Edge ws p q := by
  intro q hq w hw
  simp only [edgesOK, edge1, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h w hw
  exact ⟨edgeS_of w P p it h1 q hq, edgeM_of w P p it h2 q hq, edgeE_of w P p it h3 q hq⟩

theorem webAt_some (ws : List Web) (p k : Nat) (w : Web) (h : webAt ws p k = some w) : w ∈ ws ∧ w.k = k := by
  unfold webAt at h
  exact ⟨List.mem_of_find?_eq_some h, by have := List.find?_some h; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1⟩

theorem step_rel (ws : List Web) (hwk : ∀ w ∈ ws, w.k < ORC) (P Q : List Item) (hQ : Rw ws P Q)
    (hP : ∀ p (h : p < P.length), itemOK ws P p P[p] = true)
    (hstrO : ∀ p (h : p < P.length) a k', P[p] = Item.ins (FI.str a k') → k' < ORC)
    (f f' : FSt) (h : PRel ws f f') (hlt : f.pc < P.length) :
    PRel ws (lstep P f) (lstep Q f') := by
  have hpc := h.1
  have hit := hP f.pc hlt
  have e1 : P[f.pc]? = some P[f.pc] := List.getElem?_eq_getElem hlt
  have e2 : Q[f'.pc]? = some (rwItem ws f.pc P[f.pc]) := by
    rw [← hpc]; exact hQ.2 _ hlt
  unfold lstep
  rw [e1, e2]
  have hso : ∀ a k', P[f.pc] = Item.ins (FI.str a k') → k' < ORC := hstrO f.pc hlt
  generalize P[f.pc] = it at hit hso ⊢
  obtain ⟨hpc, hg, hS, hM, hE⟩ := h
  have h0 : PRel ws f f' := ⟨hpc, hg, hS, hM, hE⟩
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
  have hgi : f.iovf = f'.iovf := bflag _ _ (hg .fI (fresh_of ws _ (fun w _ => by simp)))
  have edge1_of : ∀ w ∈ ws, ∀ it' : Item, edge1 w P f.pc it' = true → ∀ q ∈ succs P f.pc it',
      (w.has q = true → w.has f.pc = true) ∧ (w.hasM q = true → w.hasM f.pc = true) ∧ (w.hasE q = true → w.hasE f.pc = true) := by
    intro w _ it' h q hq
    simp only [edge1, Bool.and_eq_true] at h
    exact ⟨edgeS_of w P f.pc it' h.1 q hq, edgeM_of w P f.pc it' h.2.1 q hq, edgeE_of w P f.pc it' h.2.2 q hq⟩
  cases it with
  | ins i =>
    cases i with
    | str a k' =>
      cases hwo : webAt ws f.pc k' with
      | none =>
        by_cases hman : ws.any (fun w => w.k == k') = true
        · obtain ⟨w0, hw0, hw0k⟩ := List.any_eq_true.mp hman
          have hw0k' : w0.k = k' := by simpa using hw0k
          simp only [rwItem, hwo, itemOK, hman, if_true, Bool.and_eq_true] at hit ⊢
          have hra : f.r a = f'.r a := by
            have h1 := hit.1
            simp only [Bool.or_eq_true] at h1
            rcases h1 with h | h
            · exact hgr a (regFree_ne ws a h)
            · obtain ⟨w1, hw1, hw1e⟩ := List.any_eq_true.mp h
              simp only [Bool.and_eq_true, beq_iff_eq] at hw1e
              have := hE w1 hw1 hw1e.2
              rw [hw1e.1] at this; exact this
          have hi := List.all_eq_true.mp hit.2
          simp only [fstep]
          refine ⟨by simp [hpc], ?_, ?_, ?_, ?_⟩
          · intro l h1
            have hn := fresh_ne ws l h1 w0 hw0
            cases l with
            | reg x => simp [FSt.get, FSt.set, hgr x (fun w2 h2 => by simpa using (fresh_ne ws _ h1 w2 h2).1)]
            | mem x => simp [FSt.get, FSt.set, (by rw [← hw0k']; simpa using hn.2 : x ≠ k'), hgm x (fun w2 h2 => by simpa using (fresh_ne ws _ h1 w2 h2).2)]
            | fN => simp [FSt.get, FSt.set, hgf.1]
            | fZ => simp [FSt.get, FSt.set, hgf.2.1]
            | fC => simp [FSt.get, FSt.set, hgf.2.2.1]
            | fV => simp [FSt.get, FSt.set, hgf.2.2.2]
            | fI => simp [FSt.get, FSt.set, hgi]
          · intro w' hw' hq
            have hq' : w'.has (f.pc + 1) = true := hq
            have hi' := hi w' hw'
            by_cases hkk : w'.k = k'
            · simp only [hkk, beq_self_eq_true, if_true, Bool.and_eq_true, Bool.not_eq_true'] at hi'
              rw [hq'] at hi'; exact absurd hi'.1 (by simp)
            · have hkk' : (w'.k == k') = false := by simpa using hkk
              simp only [hkk', Bool.false_eq_true, if_false] at hi'
              have hed := (edge1_of w' hw' _ hi' (f.pc + 1) (by simp [succs])).1 hq'
              simp [hkk, hS w' hw' hed]
          · intro w' hw' hq
            have hq' : w'.hasM (f.pc + 1) = true := hq
            have hi' := hi w' hw'
            by_cases hkk : w'.k = k'
            · simp [hkk, hra]
            · have hkk' : (w'.k == k') = false := by simpa using hkk
              simp only [hkk', Bool.false_eq_true, if_false] at hi'
              have hed := (edge1_of w' hw' _ hi' (f.pc + 1) (by simp [succs])).2.1 hq'
              simp [hkk, hM w' hw' hed]
          · intro w' hw' hq
            have hq' : w'.hasE (f.pc + 1) = true := hq
            have hi' := hi w' hw'
            have hed : w'.hasE f.pc = true := by
              by_cases hkk : w'.k = k'
              · simp only [hkk, beq_self_eq_true, if_true, Bool.and_eq_true] at hi'
                exact edgeE_of w' P f.pc _ hi'.2 (f.pc + 1) (by simp [succs]) hq'
              · have hkk' : (w'.k == k') = false := by simpa using hkk
                simp only [hkk', Bool.false_eq_true, if_false] at hi'
                exact (edge1_of w' hw' _ hi' (f.pc + 1) (by simp [succs])).2.2 hq'
            simpa using hE w' hw' hed
        · have hman' : ws.any (fun w => w.k == k') = false := by simpa using hman
          simp only [rwItem, hwo, itemOK, hman', Bool.false_eq_true, if_false, Bool.and_eq_true] at hit ⊢
          have := plain_rel ws hwk (.str a k') (by simp [FI.nb, hso a k' rfl]) hit.1 f f' h0 (edge_of ws P f.pc _ hit.2 _ (by simp [succs]))
          simpa [lstep, e1, e2, hpc] using this
      | some w =>
        obtain ⟨hw, hwk⟩ := webAt_some ws f.pc k' w hwo
        simp only [rwItem, hwo, itemOK, strOK, Bool.and_eq_true, List.all_eq_true] at hit ⊢
        have ha := regFree_ne ws a hit.1
        simp only [fstep]
        refine ⟨by simp [hpc, FSt.set], ?_, ?_, ?_, ?_⟩
        · intro l h1
          have hn := fresh_ne ws l h1 w hw
          cases l with
          | reg x => simp [FSt.get, FSt.set, (by simpa using hn.1 : x ≠ w.r), hgr x (fun w2 h2 => by simpa using (fresh_ne ws _ h1 w2 h2).1)]
          | mem x => simp [FSt.get, FSt.set, (by rw [← hwk]; simpa using hn.2 : x ≠ k'), hgm x (fun w2 h2 => by simpa using (fresh_ne ws _ h1 w2 h2).2)]
          | fN => simp [FSt.get, FSt.set, hgf.1]
          | fZ => simp [FSt.get, FSt.set, hgf.2.1]
          | fC => simp [FSt.get, FSt.set, hgf.2.2.1]
          | fV => simp [FSt.get, FSt.set, hgf.2.2.2]
          | fI => simp [FSt.get, FSt.set, hgi]
        · intro w' hw' hq
          have hq' : w'.has (f.pc + 1) = true := hq
          have hi := (hit.2 w' hw').1.1
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hi
          by_cases hww : w' = w
          · subst hww
            simp [FSt.set, hgr a ha, hwk]
          · have hi2 : edgeS w' P f.pc (Item.ins (FI.str a k')) = true ∧ ((¬ w'.r = w.r ∧ ¬ w'.k = w.k) ∨ w'.has (f.pc + 1) = false) := by
              rcases hi with h | h
              · exact absurd h hww
              · exact ⟨by simpa using h.1, by simpa using h.2⟩
            have hne : ¬ w'.r = w.r ∧ ¬ w'.k = w.k := by
              rcases hi2.2 with h | h
              · exact h
              · rw [hq'] at h; exact absurd h (by simp)
            have hed : w'.has f.pc = true := edgeS_of w' P f.pc _ hi2.1 (f.pc + 1) (by simp [succs]) hq'
            have hkk : w'.k ≠ k' := by rw [← hwk]; exact hne.2
            simp [FSt.set, hne.1, hkk, hS w' hw' hed]
        · intro w' hw' hq
          have hq' : w'.hasM (f.pc + 1) = true := hq
          have hi := (hit.2 w' hw').1.2
          by_cases hkw : w'.k = w.k
          · have hkw' : (w'.k == w.k) = true := by simpa using hkw
            simp only [hkw', if_true, Bool.not_eq_true'] at hi
            rw [hq'] at hi; exact absurd hi (by simp)
          · have hkw' : (w'.k == w.k) = false := by simpa using hkw
            simp only [hkw', Bool.false_eq_true, if_false] at hi
            have hed := edgeM_of w' P f.pc _ hi (f.pc + 1) (by simp [succs]) hq'
            have hkk : w'.k ≠ k' := by rw [← hwk]; exact hkw
            simp [FSt.set, hkk, hM w' hw' hed]
        · intro w' hw' hq
          have hq' : w'.hasE (f.pc + 1) = true := hq
          have hi := (hit.2 w' hw').2
          by_cases hrw : w'.r = w.r
          · have hrw' : (w'.r == w.r) = true := by simpa using hrw
            simp only [hrw', if_true, Bool.not_eq_true'] at hi
            rw [hq'] at hi; exact absurd hi (by simp)
          · have hrw' : (w'.r == w.r) = false := by simpa using hrw
            simp only [hrw', Bool.false_eq_true, if_false] at hi
            have hed := edgeE_of w' P f.pc _ hi (f.pc + 1) (by simp [succs]) hq'
            simp [FSt.set, hrw, hE w' hw' hed]
    | ldr d k' =>
      cases hwo : webAt ws f.pc k' with
      | none =>
        by_cases hman : ws.any (fun w => w.k == k') = true
        · obtain ⟨w0, hw0, hw0k⟩ := List.any_eq_true.mp hman
          have hw0k' : w0.k = k' := by simpa using hw0k
          simp only [rwItem, hwo, itemOK, hman, if_true, List.all_eq_true] at hit ⊢
          have hm0 : w0.hasM f.pc = true := by
            have := (hit w0 hw0)
            simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
            rcases this.1.1 with h | h
            · exact absurd hw0k' h
            · exact h
          have hv : f.m k' = f'.m k' := by rw [← hw0k']; exact hM w0 hw0 hm0
          simp only [fstep]
          refine ⟨by simp [hpc, FSt.set], ?_, ?_, ?_, ?_⟩
          · intro l h1
            cases l with
            | reg x =>
              by_cases hx : x = d
              · subst hx; simp [FSt.get, FSt.set, hv]
              · simp [FSt.get, FSt.set, hx, hgr x (fun w2 h2 => by simpa using (fresh_ne ws _ h1 w2 h2).1)]
            | mem x => simp [FSt.get, FSt.set, hgm x (fun w2 h2 => by simpa using (fresh_ne ws _ h1 w2 h2).2)]
            | fN => simp [FSt.get, FSt.set, hgf.1]
            | fZ => simp [FSt.get, FSt.set, hgf.2.1]
            | fC => simp [FSt.get, FSt.set, hgf.2.2.1]
            | fV => simp [FSt.get, FSt.set, hgf.2.2.2]
            | fI => simp [FSt.get, FSt.set, hgi]
          · intro w' hw' hq
            have hq' : w'.has (f.pc + 1) = true := hq
            have hi := hit w' hw'
            by_cases hrd : w'.r = d
            · have hrd' : (w'.r == d) = true := by simpa using hrd
              simp only [Bool.and_eq_true, hrd', if_true, Bool.not_eq_true'] at hi
              rw [hq'] at hi; exact absurd hi.2 (by simp)
            · have hrd' : (w'.r == d) = false := by simpa using hrd
              simp only [Bool.and_eq_true, hrd', Bool.false_eq_true, if_false] at hi
              have hed := edgeS_of w' P f.pc _ hi.2.1 (f.pc + 1) (by simp [succs]) hq'
              simp [FSt.set, hrd, hS w' hw' hed]
          · intro w' hw' hq
            have hq' : w'.hasM (f.pc + 1) = true := hq
            have hi := hit w' hw'
            simp only [Bool.and_eq_true] at hi
            have hed := edgeM_of w' P f.pc _ hi.1.2 (f.pc + 1) (by simp [succs]) hq'
            simp [FSt.set]; exact hM w' hw' hed
          · intro w' hw' hq
            have hq' : w'.hasE (f.pc + 1) = true := hq
            have hi := hit w' hw'
            by_cases hrd : w'.r = d
            · simp [FSt.set, hrd, hv]
            · have hrd' : (w'.r == d) = false := by simpa using hrd
              simp only [Bool.and_eq_true, hrd', Bool.false_eq_true, if_false] at hi
              have hed := edgeE_of w' P f.pc _ hi.2.2 (f.pc + 1) (by simp [succs]) hq'
              simp [FSt.set, hrd, hE w' hw' hed]
        · have hman' : ws.any (fun w => w.k == k') = false := by simpa using hman
          simp only [rwItem, hwo, itemOK, hman', Bool.false_eq_true, if_false, Bool.and_eq_true] at hit ⊢
          have := plain_rel ws hwk (.ldr d k') rfl hit.1 f f' h0 (edge_of ws P f.pc _ hit.2 _ (by simp [succs]))
          simpa [lstep, e1, e2, hpc] using this
      | some w =>
        obtain ⟨hw, hwk⟩ := webAt_some ws f.pc k' w hwo
        simp only [rwItem, hwo, itemOK, Bool.and_eq_true] at hit ⊢
        have hd := regFree_ne ws d hit.1.1
        have hvw := hS w hw hit.1.2
        simp only [fstep]
        refine ⟨by simp [hpc, FSt.set], ?_, ?_, ?_, ?_⟩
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
          | fI => simp [FSt.get, FSt.set, hgi]
        · intro w' hw' hq
          have hq' : w'.has (f.pc + 1) = true := hq
          have hed := (edge_of ws P f.pc _ hit.2 _ (by simp [succs]) w' hw').1 hq'
          have hne : w'.r ≠ d := fun hh => hd w' hw' hh.symm
          simp [FSt.set, hne, hS w' hw' hed]
        · intro w' hw' hq
          have hq' : w'.hasM (f.pc + 1) = true := hq
          have hed := (edge_of ws P f.pc _ hit.2 _ (by simp [succs]) w' hw').2.1 hq'
          simp [FSt.set]; exact hM w' hw' hed
        · intro w' hw' hq
          have hq' : w'.hasE (f.pc + 1) = true := hq
          have hed := (edge_of ws P f.pc _ hit.2 _ (by simp [succs]) w' hw').2.2 hq'
          have hne : w'.r ≠ d := fun hh => hd w' hw' hh.symm
          simp [FSt.set, hne, hE w' hw' hed]
    | _ =>
      all_goals
        simp only [rwItem, itemOK, Bool.and_eq_true] at hit ⊢
        have := plain_rel ws hwk _ hit.1.1 hit.1.2 f f' h0 (edge_of ws P f.pc _ hit.2 _ (by simp [succs]))
        simpa [lstep, e1, e2, hpc] using this
  | lab l =>
    simp only [rwItem, itemOK] at hit ⊢
    rw [← hpc]
    exact jump_rel ws f f' h0 _ (edge_of ws P f.pc _ hit _ (by simp [succs]))
  | bcL c l =>
    simp only [rwItem, itemOK] at hit ⊢
    have hc : c.holds f = c.holds f' := holds_congr c f f' (fun x hx => by
      have : x = .fN ∨ x = .fZ ∨ x = .fC ∨ x = .fV := by cases c <;> simp [FCond.rdL] at hx <;> grind
      exact hg x (fresh_of ws _ (fun w _ => by rcases this with h|h|h|h <;> simp [h])))
    rw [lidx_rw ws P Q hQ, ← hpc, ← hc]
    have he := edge_of ws P f.pc _ hit
    split
    · exact jump_rel ws f f' h0 (lidx P l) (he _ (by simp [succs]))
    · exact jump_rel ws f f' h0 (f.pc + 1) (he _ (by simp [succs]))
  | bL l =>
    simp only [rwItem, itemOK] at hit ⊢
    rw [lidx_rw ws P Q hQ]
    exact jump_rel ws f f' h0 _ (edge_of ws P f.pc _ hit _ (by simp [succs]))
  | tbzL nz x b l =>
    simp only [rwItem, itemOK, Bool.and_eq_true] at hit ⊢
    rw [lidx_rw ws P Q hQ, ← hgr x (regFree_ne ws x hit.1), ← hpc]
    have he := edge_of ws P f.pc _ hit.2
    split
    · exact jump_rel ws f f' h0 (lidx P l) (he _ (by simp [succs]))
    · exact jump_rel ws f f' h0 (f.pc + 1) (he _ (by simp [succs]))
  | cbzL nz x l =>
    simp only [rwItem, itemOK, Bool.and_eq_true] at hit ⊢
    rw [lidx_rw ws P Q hQ, ← hgr x (regFree_ne ws x hit.1), ← hpc]
    have he := edge_of ws P f.pc _ hit.2
    split
    · exact jump_rel ws f f' h0 (lidx P l) (he _ (by simp [succs]))
    · exact jump_rel ws f f' h0 (f.pc + 1) (he _ (by simp [succs]))
  | ovL l =>
    simp only [rwItem, itemOK, Bool.and_eq_true] at hit ⊢
    obtain ⟨⟨⟨r0, r12⟩, r13⟩, hed⟩ := hit
    rw [lidx_rw ws P Q hQ, ← hpc]
    have he := edge_of ws P f.pc _ hed
    have hv := hgf.2.2.2
    by_cases hh : f.v = true
    · rw [if_pos hh, if_pos (hv ▸ hh)]
      exact ov_rel ws r0 r12 r13 f f' h0 (lidx P l) (he _ (by simp [succs]))
    · rw [if_neg hh, if_neg (hv ▸ hh)]
      exact jump_rel ws f f' h0 (f.pc + 1) (he _ (by simp [succs]))

theorem lrun_rel (ws : List Web) (hwk : ∀ w ∈ ws, w.k < ORC) (P Q : List Item) (hQ : Rw ws P Q)
    (hP : ∀ p (h : p < P.length), itemOK ws P p P[p] = true)
    (hstrO : ∀ p (h : p < P.length) a k', P[p] = Item.ins (FI.str a k') → k' < ORC) :
    ∀ n f f', PRel ws f f' → PRel ws (lrun P n f) (lrun Q n f') := by
  intro n
  induction n with
  | zero => intro f f' h; exact h
  | succ n ih =>
    intro f f' h
    simp only [lrun, hQ.1]
    by_cases hlt : f.pc < P.length
    · have e : f'.pc < P.length := h.1 ▸ hlt
      rw [if_pos hlt, if_pos e]
      exact ih _ _ (step_rel ws hwk P Q hQ hP hstrO f f' h hlt)
    · have e : ¬ f'.pc < P.length := h.1 ▸ hlt
      rw [if_neg hlt, if_neg e]; exact h

/-- 止まる実行の対応 -/
theorem halts_rel (ws : List Web) (hwk : ∀ w ∈ ws, w.k < ORC) (P Q : List Item) (hQ : Rw ws P Q)
    (hP : ∀ p (h : p < P.length), itemOK ws P p P[p] = true)
    (hstrO : ∀ p (h : p < P.length) a k', P[p] = Item.ins (FI.str a k') → k' < ORC)
    (f g : FSt) (hh : Halts P f g) :
    ∀ f', PRel ws f f' → ∃ g', Halts Q f' g' ∧ PRel ws g g' := by
  induction hh with
  | stop f h =>
    intro f' hr
    exact ⟨f', Halts.stop f' (by simpa [hQ.1, ← hr.1] using h), hr⟩
  | step f f2 h _ ih =>
    intro f' hr
    obtain ⟨g', hg', hg⟩ := ih _ (step_rel ws hwk P Q hQ hP hstrO f f' hr h)
    exact ⟨g', Halts.step f' _ (by simpa [hQ.1, ← hr.1] using h) hg', hg⟩

/-- 検査(Bool): 入口の pc は網の外・`Q` は `P` の各 pc を `rwItem` したもの・全命令が `itemOK` -/
def promoteOK (ws : List Web) (P Q : List Item) : Bool :=
  ws.all (fun w => !w.has 0) && ws.all (fun w => decide (w.k < ORC)) &&
  P.all (fun it => match it with | .ins (.str _ k) => decide (k < ORC) | _ => true) && decide (Q.length = P.length) &&
  (List.range P.length).all (fun p => decide (Q[p]? = (P[p]?).map (rwItem ws p)) &&
    match P[p]? with | some it => itemOK ws P p it | none => true)

/-- 主定理: 検査が通れば、変換後の `Q` は `P` と同じ終わり方をし、
終了状態は網のレジスタ・スロット以外で等しい(複数の網・レジスタの共有・同じスロットが複数の網に分かれる場合を含む) -/
theorem promote_valid (ws : List Web) (P Q : List Item) (h : promoteOK ws P Q = true)
    (f g : FSt) (hh : Halts P f g) (hf : f.pc = 0) :
    ∃ g', Halts Q f g' ∧ g.pc = g'.pc ∧ (∀ l, Fresh ws l = true → g.get l = g'.get l) ∧
      (g.pc = P.length → ∀ w ∈ ws, w.hasE P.length = true → g.r w.r = g'.r w.r) := by
  simp only [promoteOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, hwk'⟩, hstr'⟩, hlen⟩, hP⟩ := h
  have hwk : ∀ w ∈ ws, w.k < ORC := hwk'
  have hstrO : ∀ p (hp : p < P.length) a k', P[p] = Item.ins (FI.str a k') → k' < ORC := by
    intro p hp a k' he
    have := hstr' P[p] (List.getElem_mem hp)
    rw [he] at this
    simpa using this
  have hQ : Rw ws P Q := ⟨hlen, fun p hp => by
    have := (hP p hp).1
    simpa [List.getElem?_eq_getElem hp] using this⟩
  have hP' : ∀ p (hp : p < P.length), itemOK ws P p P[p] = true := by
    intro p hp
    have := (hP p hp).2
    simpa [List.getElem?_eq_getElem hp] using this
  have hr : PRel ws f f := ⟨rfl, fun _ _ => rfl, fun w hw hh => by rw [hf] at hh; rw [h0 w hw] at hh; exact absurd hh (by simp), fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨g', hg', hrel⟩ := halts_rel ws hwk P Q hQ hP' hstrO f g hh f hr
  exact ⟨g', hg', hrel.1, hrel.2.1, fun hpc w hw hE => by simpa [hpc] using hrel.2.2.2.2 w hw (by rw [hpc]; exact hE)⟩

-- 動作の確認: x1 を枠 5 に退避して x2 に戻す → x19 経由
example : promoteOK [⟨5, 19, [(1, 2)], [(0, 1)], [(0, 1)], [0, 1]⟩] [.ins (.str 1 5), .ins (.ldr 2 5)] [.ins (.mov 19 1), .ins (.mov 2 19)] = true := by decide +kernel
-- 網の外で x19 を使う命令があると落ちる
example : promoteOK [⟨5, 19, [(1, 2)], [(0, 1)], [(0, 1)], [0, 2]⟩] [.ins (.str 1 5), .ins (.movz 19), .ins (.ldr 2 5)] [.ins (.mov 19 1), .ins (.movz 19), .ins (.mov 2 19)] = false := by decide +kernel
-- S に入口(pc 0)を入れると落ちる
example : promoteOK [⟨5, 19, [(0, 2)], [(0, 1)], [(0, 1)], [0, 1]⟩] [.ins (.ldr 2 5), .ins (.ldr 3 5)] [.ins (.mov 2 19), .ins (.mov 3 19)] = false := by decide +kernel
-- 2 つの網が 1 つのレジスタを共有(前の網の最後の ldr の次が後ろの網の str)
example : promoteOK [⟨5, 19, [(1, 2)], [(0, 1)], [(0, 1)], [0, 1]⟩, ⟨6, 19, [(3, 4)], [(0, 1)], [(0, 1)], [2, 3]⟩]
    [.ins (.str 1 5), .ins (.ldr 2 5), .ins (.str 2 6), .ins (.ldr 3 6)]
    [.ins (.mov 19 1), .ins (.mov 2 19), .ins (.mov 19 2), .ins (.mov 3 19)] = true := by decide +kernel
-- 共有しているのに、後ろの網の入口で前の網がまだ生きていると落ちる
example : promoteOK [⟨5, 19, [(1, 4)], [(0, 1)], [(0, 1)], [0, 1]⟩, ⟨6, 19, [(3, 4)], [(0, 1)], [(0, 1)], [2, 3]⟩]
    [.ins (.str 1 5), .ins (.ldr 2 5), .ins (.str 2 6), .ins (.ldr 3 6)]
    [.ins (.mov 19 1), .ins (.mov 2 19), .ins (.mov 19 2), .ins (.mov 3 19)] = false := by decide +kernel
-- 同じスロット 5 が 2 つの網(x19 と x20)に分かれる
example : promoteOK [⟨5, 19, [(1, 2)], [(0, 1)], [(0, 1)], [0, 1]⟩, ⟨5, 20, [(3, 4)], [(0, 1)], [(0, 1)], [2, 3]⟩]
    [.ins (.str 1 5), .ins (.ldr 2 5), .ins (.str 2 5), .ins (.ldr 3 5)]
    [.ins (.mov 19 1), .ins (.mov 2 19), .ins (.mov 20 2), .ins (.mov 3 20)] = true := by decide +kernel
-- 部分的な promote: 同じスロット 5 の前半(pc 0〜1)だけがレジスタ化され、後半(pc 2〜3)は枠に残る
example : promoteOK [⟨5, 19, [(1, 2)], [(3, 4)], [(0, 1)], [0, 1]⟩]
    [.ins (.str 1 5), .ins (.ldr 2 5), .ins (.str 2 5), .ins (.ldr 3 5)]
    [.ins (.mov 19 1), .ins (.mov 2 19), .ins (.str 2 5), .ins (.ldr 3 5)] = true := by decide +kernel
-- 枠に残った `ldr` が、レジスタ化した `str` の直後(枠はまだ古い)なら落ちる
example : promoteOK [⟨5, 19, [(1, 2)], [(0, 2)], [(0, 1)], [0, 1]⟩]
    [.ins (.str 1 5), .ins (.ldr 2 5), .ins (.ldr 3 5)]
    [.ins (.mov 19 1), .ins (.mov 2 19), .ins (.ldr 3 5)] = false := by decide +kernel
-- 入口の保存・出口の復元: x19 を枠 9 に保存し、網(スロット 5 → x19)の後で戻す。出口で x19 が等しい(E が `P.length` を含む)
def exitOK (ws : List Web) (P : List Item) : Bool := ws.all (fun w => w.hasE P.length)

example : promoteOK [⟨5, 19, [(2, 3)], [(0, 1)], [(0, 2), (4, 5)], [1, 2]⟩, ⟨9, 19, [], [(0, 5)], [(0, 2), (4, 5)], []⟩]
    [.ins (.str 19 9), .ins (.str 1 5), .ins (.ldr 2 5), .ins (.ldr 19 9)]
    [.ins (.str 19 9), .ins (.mov 19 1), .ins (.mov 2 19), .ins (.ldr 19 9)] = true ∧
  exitOK [⟨5, 19, [(2, 3)], [(0, 1)], [(0, 2), (4, 5)], [1, 2]⟩, ⟨9, 19, [], [(0, 5)], [(0, 2), (4, 5)], []⟩]
    [.ins (.str 19 9), .ins (.str 1 5), .ins (.ldr 2 5), .ins (.ldr 19 9)] = true := by decide +kernel
-- 復元が無いと、出口で x19 が等しいとは言えない(E が `P.length` を含まない)
example : exitOK [⟨5, 19, [(2, 3)], [(0, 1)], [(0, 2)], [1, 2]⟩]
    [.ins (.str 1 5), .ins (.ldr 2 5), .ins (.ldr 19 9)] = false := by decide +kernel
