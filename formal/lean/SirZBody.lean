import SirZFaith
import SirZProg
import SirZStkArg
open SirZAsm SirZF SirZStkArg

/-!
# 橋 (1) の段階 B1: 葉の本体(`call` を含まない `I` の列)の実行を `Item` の列の実行に写す

`DESIGN_OPT_PROOF.md` 末尾の設計。`SirZF.steps_sim` は `FI` の配列(分岐は相対位置)の上、`SirZProg.Halts` は `Item` の列
(ラベルが `pc` を 1 つ使い、分岐は `bcL`/`bL` がラベルを引く)の上なので、間をつなぐ。

`labelize p` は、`p` の各位置 `i` に、ラベル `i` と、その位置の命令(分岐はラベル `i + t` への `bcL`/`bL`)を並べる。
よって `p` の位置 `i` は `Item` の位置 `2 * i`(ラベル)と `2 * i + 1`(命令)になり、ラベル `j` の位置は `2 * j`。
-/
namespace SirZBody

/-- 位置 `i` の命令 → `Item`(分岐はラベル `i + t` へ) -/
def litem (i : Nat) : I → Item
  | .bc c t => .bcL (embC c) (i + t)
  | .b t => .bL (i + t)
  | x => .ins (emb x)

/-- 位置 `i` から始まる列の `Item` 化: ラベル `i`・命令・ラベル `i + 1`・… -/
def lfrom : List I → Nat → List Item
  | [], _ => []
  | x :: xs, i => .lab i :: litem i x :: lfrom xs (i + 1)

def labelize (p : Array I) : List Item := lfrom p.toList 0

theorem lfrom_length (p : List I) (i : Nat) : (lfrom p i).length = 2 * p.length := by
  induction p generalizing i with
  | nil => rfl
  | cons x xs ih => simp [lfrom, ih]; omega

theorem lfrom_lab (p : List I) : ∀ (i k : Nat), k < p.length → (lfrom p i)[2 * k]? = some (.lab (i + k)) := by
  induction p with
  | nil => intro i k hk; simp at hk
  | cons x xs ih =>
    intro i k hk
    cases k with
    | zero => simp [lfrom]
    | succ k =>
      have := ih (i + 1) k (by simp at hk; omega)
      simp only [lfrom, show 2 * (k + 1) = 2 * k + 2 by omega, List.getElem?_cons_succ, this]
      simp [Nat.add_assoc, Nat.add_comm 1 k]

theorem lfrom_ins (p : List I) : ∀ (i k : Nat) (x : I), p[k]? = some x → (lfrom p i)[2 * k + 1]? = some (litem (i + k) x) := by
  induction p with
  | nil => intro i k x h; simp at h
  | cons y ys ih =>
    intro i k x h
    cases k with
    | zero => simp at h; subst h; simp [lfrom]
    | succ k =>
      have := ih (i + 1) k x (by simpa using h)
      simp only [lfrom, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, List.getElem?_cons_succ, this]
      simp [Nat.add_assoc, Nat.add_comm 1 k]

/-- ラベル `l` の位置: `i ≤ l < i + |p|` なら `2 * (l - i)`、そうでなければ列の長さ -/
theorem lfrom_findIdx (p : List I) (i l : Nat) :
    (lfrom p i).findIdx (Item.isLab l) = if i ≤ l ∧ l < i + p.length then 2 * (l - i) else 2 * p.length := by
  induction p generalizing i with
  | nil => simp [lfrom]; intro h1 h2; omega
  | cons x xs ih =>
    by_cases h : l = i
    · subst h; simp [lfrom, List.findIdx_cons, Item.isLab]
    · have hx : ¬ (litem i x).isLab l = true := by cases x <;> simp [litem, Item.isLab]
      have h1 : (Item.isLab l (Item.lab i)) = false := by simp [Item.isLab]; omega
      have h2 : (Item.isLab l (litem i x)) = false := by simpa using hx
      simp only [lfrom, List.findIdx_cons, h1, h2, ih (i + 1)]
      simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : i ≤ l ∧ l < i + (xs.length + 1) <;> by_cases hc2 : i + 1 ≤ l ∧ l < i + 1 + xs.length <;>
        simp only [hc, hc2, ↓reduceIte, and_self, if_true] <;> (try simp only [hc.1, hc.2, hc2.1, hc2.2, and_self, ↓reduceIte]) <;> omega

/-! ## 1 命令の写し -/

/-- `pc` を除く対応 -/
def RelX (s : St) (f : FSt) : Prop := s.r = f.r ∧ s.m = f.m ∧ s.z = f.z ∧ s.n = f.n ∧ s.v = f.v

/-- `Item` の位置: `St` の `pc = j` は、範囲内なら `2 * j`、範囲外(`j ≥ n`)は列の長さ `2 * n` -/
def ipc (n j : Nat) : Nat := 2 * min j n

theorem relx_rel (s : St) (f : FSt) (h : RelX s f) : Rel s { f with pc := s.pc } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, rfl⟩

theorem fstep_setpc (i : FI) (hnb : i.nb = true) (f : FSt) (q : Nat) :
    fstep i { f with pc := q } = { fstep i f with pc := q + 1 } := by
  cases i with
  | csel d a b c => cases c <;> simp_all [FI.nb, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd, FCond.holds] <;> rfl
  | _ => simp_all [FI.nb, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd, FCond.holds, callmix]

/-- 分岐でない命令 -/
def nbI : I → Bool
  | .bc _ _ => false
  | .b _ => false
  | _ => true

theorem emb_nb (x : I) (h : nbI x = true) : (emb x).nb = true := by
  cases x <;> simp_all [nbI, emb, FI.nb]

/-- 非分岐の命令: `Item` の `ins (emb x)` の 1 歩は `step x` に対応 -/
theorem nb_sim (x : I) (hx : nbI x = true) (s : St) (f : FSt) (h : RelX s f) :
    RelX (step x s) (fstep (emb x) f) ∧ (fstep (emb x) f).pc = f.pc + 1 := by
  have hnb := emb_nb x hx
  have hr := step_sim x s { f with pc := s.pc } (relx_rel s f h)
  have e : fstep (emb x) f = { fstep (emb x) { f with pc := s.pc } with pc := f.pc + 1 } := by
    have := fstep_setpc (emb x) hnb { f with pc := s.pc } f.pc
    simpa using this
  refine ⟨?_, by rw [e]⟩
  rw [e]
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := hr
  exact ⟨h1, h2, h3, h4, h5⟩

theorem step_pc_nb (x : I) (hx : nbI x = true) (s : St) : (step x s).pc = s.pc + 1 := by
  cases x <;> simp_all [nbI, step, St.set, St.flagsSub]

theorem fcond_pc (c : FCond) (f : FSt) (q : Nat) : c.holds { f with pc := q } = c.holds f := by cases c <;> rfl

/-- `Item` の列の部分実行(止まるとは限らない) -/
inductive LSteps (P : List Item) : FSt → FSt → Prop
  | refl (f) : LSteps P f f
  | step (f g) (h : f.pc < P.length) : LSteps P (lstep P f) g → LSteps P f g

theorem LSteps.trans {P : List Item} {a b c : FSt} (h1 : LSteps P a b) (h2 : LSteps P b c) : LSteps P a c := by
  induction h1 with
  | refl f => exact h2
  | step f g h _ ih => exact LSteps.step f c h (ih h2)

theorem LSteps.one {P : List Item} {f : FSt} (h : f.pc < P.length) : LSteps P f (lstep P f) :=
  LSteps.step f _ h (LSteps.refl _)

/-- 1 命令の写し: `St` の `pc = k`(範囲内)なら、`Item` の列の 2 歩(ラベル・命令)が `step p[k]` に対応する -/
theorem sim_one (p : Array I) (s : St) (f : FSt) (hk : s.pc < p.size) (h : RelX s f) (hpc : f.pc = 2 * s.pc) :
    ∃ f2, LSteps (labelize p) f f2 ∧ RelX (step p[s.pc] s) f2 ∧ f2.pc = ipc p.size (step p[s.pc] s).pc := by
  have hlen : (labelize p).length = 2 * p.size := by simp [labelize, lfrom_length]
  have hlab : (labelize p)[2 * s.pc]? = some (.lab (0 + s.pc)) := lfrom_lab p.toList 0 s.pc (by simpa using hk)
  have hins : (labelize p)[2 * s.pc + 1]? = some (litem (0 + s.pc) p[s.pc]) :=
    lfrom_ins p.toList 0 s.pc p[s.pc] (by simp [hk])
  have hf1 : lstep (labelize p) f = { f with pc := 2 * s.pc + 1 } := by
    simp [lstep, hpc, hlab]
  have hlt1 : f.pc < (labelize p).length := by omega
  have hlt2 : (lstep (labelize p) f).pc < (labelize p).length := by rw [hf1]; simp; omega
  have hRX1 : RelX s (lstep (labelize p) f) := by rw [hf1]; exact h
  have hpc1 : (lstep (labelize p) f).pc = 2 * s.pc + 1 := by rw [hf1]
  generalize hx : p[s.pc] = x at hins
  by_cases hnb : nbI x = true
  · have hl : litem (0 + s.pc) x = .ins (emb x) := by cases x <;> simp_all [nbI, litem]
    rw [hl] at hins
    have hf2g : ∀ g : FSt, g.pc = 2 * s.pc + 1 → lstep (labelize p) g = fstep (emb x) g := by
      intro g hg; simp [lstep, hg, hins]
    have hf2 : lstep (labelize p) (lstep (labelize p) f) = fstep (emb x) (lstep (labelize p) f) := hf2g _ hpc1
    obtain ⟨hr2, hp2⟩ := nb_sim x hnb s _ hRX1
    refine ⟨_, (LSteps.one hlt1).trans (LSteps.one hlt2), ?_, ?_⟩
    · rw [hf2]; exact hr2
    · rw [hf2, hp2, hpc1, step_pc_nb x hnb s]; unfold ipc; omega
  · have hlidx : ∀ j, lidx (labelize p) j = ipc p.size j := by
      intro j
      unfold lidx labelize
      rw [lfrom_findIdx]
      unfold ipc
      simp only [Array.length_toList, Nat.zero_add, Nat.zero_le, true_and]
      by_cases hj : j < p.size
      · simp [hj, Nat.min_eq_left (Nat.le_of_lt hj)]
      · simp [hj, Nat.min_eq_right (by omega : p.size ≤ j)]
    cases x with
    | bc c t =>
      have hl : litem (0 + s.pc) (I.bc c t) = .bcL (embC c) (0 + s.pc + t) := rfl
      rw [hl] at hins
      have hch : (embC c).holds (lstep (labelize p) f) = c.holds s := by
        have := embC_holds c s { lstep (labelize p) f with pc := s.pc } (relx_rel s _ hRX1)
        rwa [fcond_pc] at this
      have hf2g : ∀ g : FSt, g.pc = 2 * s.pc + 1 → lstep (labelize p) g =
          (if (embC c).holds g then { g with pc := lidx (labelize p) (0 + s.pc + t) } else { g with pc := g.pc + 1 }) := by
        intro g hg; simp [lstep, hg, hins]
      have hf2 := hf2g _ hpc1
      rw [hch] at hf2
      refine ⟨_, (LSteps.one hlt1).trans (LSteps.one hlt2), ?_, ?_⟩
      · rw [hf2]; simp only [step]; split <;> exact hRX1
      · rw [hf2]; simp only [step]
        split
        · simp [hlidx]
        · simp [hpc1]; unfold ipc; omega
    | b t =>
      have hl : litem (0 + s.pc) (I.b t) = .bL (0 + s.pc + t) := rfl
      rw [hl] at hins
      have hf2g : ∀ g : FSt, g.pc = 2 * s.pc + 1 → lstep (labelize p) g = { g with pc := lidx (labelize p) (0 + s.pc + t) } := by
        intro g hg; simp [lstep, hg, hins]
      have hf2 := hf2g _ hpc1
      refine ⟨_, (LSteps.one hlt1).trans (LSteps.one hlt2), ?_, ?_⟩
      · rw [hf2]; simp only [step]; exact hRX1
      · rw [hf2]; simp [step, hlidx]
    | _ => simp [nbI] at hnb

/-- `St` の実行 `Steps p s s'` は、`Item` の列の実行 `LSteps` に写る(`pc` は `ipc` で対応) -/
theorem sim_steps (p : Array I) (s s' : St) (hs : Steps p s s') :
    ∀ f, RelX s f → f.pc = ipc p.size s.pc → ∃ f', LSteps (labelize p) f f' ∧ RelX s' f' ∧ f'.pc = ipc p.size s'.pc := by
  induction hs with
  | refl s => intro f h hp; exact ⟨f, LSteps.refl _, h, hp⟩
  | step s s3 hk _ ih =>
    intro f h hp
    have hpc : f.pc = 2 * s.pc := by rw [hp]; unfold ipc; omega
    obtain ⟨f2, hl2, hr2, hp2⟩ := sim_one p s f hk h hpc
    obtain ⟨f3, hl3, hr3, hp3⟩ := ih f2 hr2 hp2
    exact ⟨f3, hl2.trans hl3, hr3, hp3⟩

theorem lsteps_halts (P : List Item) (f g : FSt) (h : LSteps P f g) (hg : P.length ≤ g.pc) : Halts P f g := by
  induction h with
  | refl f => exact Halts.stop f hg
  | step f g hlt _ ih => exact Halts.step f g hlt (ih hg)

/-- **葉の本体の写し**: `St` で止まる(`pc ≥ |p|`)実行 `Steps p s s'` は、`Item` の列 `labelize p` の `Halts` に写り、
レジスタ・枠・旗が合う(`pc` は列の外)。 -/
theorem body_halts (p : Array I) (s s' : St) (hs : Steps p s s') (hend : p.size ≤ s'.pc)
    (f : FSt) (h : RelX s f) (hp : f.pc = ipc p.size s.pc) :
    ∃ g, Halts (labelize p) f g ∧ RelX s' g := by
  obtain ⟨g, hl, hr, hpg⟩ := sim_steps p s s' hs f h hp
  have hlen : (labelize p).length = 2 * p.size := by simp [labelize, lfrom_length]
  refine ⟨g, lsteps_halts _ _ _ hl ?_, hr⟩
  rw [hpg, hlen]; unfold ipc; omega

/-! ## 葉の関数の実機への橋(B1 の結論) -/

/-- 実機(スロット番号の機械)の状態 `f` から、スロット機械 `St` の入口の状態を作る(`pc = 0`・積んだ枠なし) -/
def stOf (f : FSt) : St :=
  { r := f.r, m := f.m, z := f.z, n := f.n, v := f.v, pc := 0, lr := 0, stk := [] }

theorem relx_stOf (f : FSt) : RelX (stOf f) f := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **葉の関数の橋**: 前 `P = labelize p`(`call` を含まない本体 `p`)が、入口の実機の状態 `f0 = toAbs … (prologue …)` から
スロット機械 `St` 上で止まり `x0 = v` を返す(`hspec`。ごみの局所スロットに依らないこと、`x0〜x7` と
`out` から引数を読むことは、この仮定を作る側が言う)なら、最適化後の `Q` も実機で止まり `x0 = v`(web の外のとき)。 -/
theorem leaf_real (A sp1 Fa Fb : Nat) (hF16a : 16 ≤ Fa) (hF16b : 16 ≤ Fb) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1)
    (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (p : Array I) (Q : List Item) (hok : promoteOK ws (labelize p) Q = true)
    (hvP : PV A Fa (labelize p)) (hvQ : PV A Fb Q)
    (hspP : SP (labelize p)) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (q : Nat) (i : FI), Q[q]? = some (Item.ins i) → i.nb = true)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1) (hpa : ea.pc = 0) (hpb : eb.pc = 0)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv : ea.v = eb.v)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (v : SirZAsm.W) (hspec : ∃ s', Steps p (stOf (toAbs A sp1 Fa (prologue Fa ea))) s' ∧ p.size ≤ s'.pc ∧ s'.r 0 = v)
    (hfresh : Fresh ws (.reg 0) = true) :
    ∃ tb, RHalts A sp1 Fb Q (prologue Fb eb) tb ∧ tb.r 0 = v := by
  obtain ⟨s', hs, hend, hr0⟩ := hspec
  have hp0 : (toAbs A sp1 Fa (prologue Fa ea)).pc = ipc p.size (stOf (toAbs A sp1 Fa (prologue Fa ea))).pc := by
    simp [toAbs, prologue, hpa, stOf, ipc]
  obtain ⟨g, hh, hrx⟩ := body_halts p _ s' hs hend _ (relx_stOf _) hp0
  exact SirZStkArg.callee_transport A sp1 Fa Fb hF16a hF16b hFa hFb hAa hAb hW ws (labelize p) Q hok hvP hvQ hspP hspQ hws DQ hDQ hDQ0
    hnbQ ea eb hea heb hpa hpb hr hn hz hc hv hargs g hh v (by rw [← hr0]; exact (congrFun hrx.1 0).symm) hfresh

/-! ## コンパイル結果の葉(`call` を含まない式 `e`)の本体 -/

/-- 葉の関数の本体(`enter`/`leave`/`ret` を外したもの): 仮引数の写し + 式 `e` -/
def leafBody (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (n : Nat) (e : SirZAsm.E) : Array I := pstore n ++ compileS nov n 0 e

/-- **葉の本体の意味**: `x0〜x(n-1)` に引数 `ρ 0〜ρ (n-1)` の符号化があれば、枠 `m` の中身(ごみ)に依らず、
本体は止まり `x0 = encode (sem ρ e)`。仮引数の写し `pstore` が枠 `0〜n-1` を書いてから式が読む。 -/
theorem leafBody_spec (nov : AOp → SirZAsm.E → SirZAsm.E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (n : Nat) (e : SirZAsm.E)
    (hl : e.lits) (hv : e.maxVar ≤ n) (s : St) (hs : s.pc = 0) (hr : ∀ k < n, s.r k = encode (ρ k)) :
    ∃ s', Steps (leafBody nov n e) s s' ∧ (leafBody nov n e).size ≤ s'.pc ∧ s'.r 0 = encode (sem ρ e) := by
  obtain ⟨t, ht, pt, rt, mt1, _, _, _⟩ := pstore_nostr_m n s hs
  obtain ⟨u, hu, pu, ru, _, _⟩ := compileS_ok nov hnov ρ hρ hvs n e 0 { t with pc := 0 } hl hv rfl (by
    intro k hk
    show t.m k = _
    rw [mt1 k hk]; exact hr k hk)
  have hall := Steps.append' ht (by rw [pt, pstore_size]) hu pu
  refine ⟨_, hall, ?_, ?_⟩
  · simp [leafBody]
  · simpa using ru

/-- **コンパイル結果の葉の橋(B1 の結論)**: 葉の式 `e` のコンパイル結果 `leafBody` から、`ea`(引数 `ρ 0〜ρ (n-1)` が
`x0〜x(n-1)`、`n ≤ 8`)の入口で最適化後 `Q` を実機で走らせると、止まり `x0 = encode (sem ρ e)`。 -/
theorem leaf_compiled (nov : AOp → SirZAsm.E → SirZAsm.E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (n : Nat) (hn8 : n ≤ 8) (e : SirZAsm.E)
    (hl : e.lits) (hv : e.maxVar ≤ n)
    (A sp1 Fa Fb : Nat) (hF16a : 16 ≤ Fa) (hF16b : 16 ≤ Fb) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1)
    (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (Q : List Item) (hok : promoteOK ws (labelize (leafBody nov n e)) Q = true)
    (hvP : PV A Fa (labelize (leafBody nov n e))) (hvQ : PV A Fb Q)
    (hspP : SP (labelize (leafBody nov n e))) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (q : Nat) (i : FI), Q[q]? = some (Item.ins i) → i.nb = true)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1) (hpa : ea.pc = 0) (hpb : eb.pc = 0)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv' : ea.v = eb.v)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (harg : ∀ k < n, ea.r k = encode (ρ k))
    (hfresh : Fresh ws (.reg 0) = true) :
    ∃ tb, RHalts A sp1 Fb Q (prologue Fb eb) tb ∧ tb.r 0 = encode (sem ρ e) := by
  refine leaf_real A sp1 Fa Fb hF16a hF16b hFa hFb hAa hAb hW ws (leafBody nov n e) Q hok hvP hvQ hspP hspQ hws DQ hDQ hDQ0
    hnbQ ea eb hea heb hpa hpb hr hn hz hc hv' hargs (encode (sem ρ e)) ?_ hfresh
  refine leafBody_spec nov hnov ρ hρ hvs n e hl hv _ (by simp [stOf]) ?_
  intro k hk
  have h29 : k ≠ 29 := by omega
  have h31 : k ≠ 31 := by omega
  simp [stOf, toAbs, prologue, h29, h31, harg k hk]

end SirZBody

#print axioms SirZBody.body_halts
#print axioms SirZBody.leaf_real
#print axioms SirZBody.leafBody_spec
#print axioms SirZBody.leaf_compiled
