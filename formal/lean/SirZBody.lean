import SirZFaith
import SirZProg
import SirZStkArg
open SirZT SirZF SirZStkArg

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
  | .bvsC => .ovL (i + 2)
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
def RelX (s : St) (f : FSt) : Prop := s.r = f.r ∧ s.m = f.m ∧ s.z = f.z ∧ s.n = f.n ∧ s.v = f.v ∧ s.iovf = f.iovf

/-- `Item` の位置: `St` の `pc = j` は、範囲内なら `2 * j`、範囲外(`j ≥ n`)は列の長さ `2 * n` -/
def ipc (n j : Nat) : Nat := 2 * min j n

theorem relx_rel (s : St) (f : FSt) (h : RelX s f) : Rel s { f with pc := s.pc } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, rfl, h.2.2.2.2.2⟩

theorem fstep_setpc (i : FI) (hnb : i.nbr = true) (f : FSt) (q : Nat) :
    fstep i { f with pc := q } = { fstep i f with pc := q + 1 } := by
  cases i with
  | csel d a b c => cases c <;> simp_all [FI.nb, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd, FCond.holds] <;> rfl
  | ccmp0 a c => cases c <;> simp [fstep, FSt.flagsSub, FCond.holds] <;> split <;> simp
  | _ => simp_all [FI.nbr, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd, FCond.holds, callmix]

/-- 分岐でない命令 -/
def nbI : I → Bool
  | .bc _ _ => false
  | .b _ => false
  | .bvsC => false
  | _ => true

theorem emb_nb (x : I) (h : nbI x = true) : (emb x).nbr = true := by
  cases x <;> simp_all [nbI, emb, FI.nbr]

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
  obtain ⟨h1, h2, h3, h4, h5, _, h6⟩ := hr
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem step_pc_nb (x : I) (hx : nbI x = true) (s : St) : (step x s).pc = s.pc + 1 := by
  cases x <;> simp_all [nbI, step, St.set, St.flagsSub]
  all_goals (split <;> rfl)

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
    | bvsC =>
      have hl : litem (0 + s.pc) I.bvsC = .ovL (0 + s.pc + 2) := rfl
      rw [hl] at hins
      have hf2g : ∀ g : FSt, g.pc = 2 * s.pc + 1 → lstep (labelize p) g =
          (if g.v then { g.ov with pc := lidx (labelize p) (0 + s.pc + 2) } else { g with pc := g.pc + 1 }) := by
        intro g hg; simp [lstep, hg, hins]
      have hf2 := hf2g _ hpc1
      obtain ⟨xr, xm, xz, xn, xv, xi⟩ := hRX1
      refine ⟨_, (LSteps.one hlt1).trans (LSteps.one hlt2), ?_, ?_⟩
      · rw [hf2]; simp only [step]
        by_cases hh : s.v = true
        · rw [if_pos hh, if_pos (xv.symm.trans hh)]
          refine ⟨?_, xm, xz, xn, xv, rfl⟩
          simp [St.set, FSt.ov, FSt.set, xr]
        · rw [if_neg hh, if_neg (fun e => hh (xv.trans e))]
          exact ⟨xr, xm, xz, xn, xv, xi⟩
      · rw [hf2]; simp only [step]
        by_cases hh : s.v = true
        · rw [if_pos hh, if_pos (xv.symm.trans hh)]
          simp [hlidx]
        · rw [if_neg hh, if_neg (fun e => hh (xv.trans e))]
          simp [hpc1]; unfold ipc; omega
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
  { r := f.r, m := f.m, z := f.z, n := f.n, v := f.v, pc := 0, lr := 0, stk := [], iovf := f.iovf }

theorem relx_stOf (f : FSt) : RelX (stOf f) f := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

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
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv : ea.v = eb.v) (hio : ea.iovf = eb.iovf)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (v : SirZT.W) (hspec : ∃ s', Steps p (stOf (toAbs A sp1 Fa (prologue Fa ea))) s' ∧ p.size ≤ s'.pc ∧ s'.r 0 = v)
    (hfresh : Fresh ws (.reg 0) = true) :
    ∃ tb, RHalts A sp1 Fb Q (prologue Fb eb) tb ∧ tb.r 0 = v := by
  obtain ⟨s', hs, hend, hr0⟩ := hspec
  have hp0 : (toAbs A sp1 Fa (prologue Fa ea)).pc = ipc p.size (stOf (toAbs A sp1 Fa (prologue Fa ea))).pc := by
    simp [toAbs, prologue, hpa, stOf, ipc]
  obtain ⟨g, hh, hrx⟩ := body_halts p _ s' hs hend _ (relx_stOf _) hp0
  exact SirZStkArg.callee_transport A sp1 Fa Fb hF16a hF16b hFa hFb hAa hAb hW ws (labelize p) Q hok hvP hvQ hspP hspQ hws DQ hDQ hDQ0
    hnbQ ea eb hea heb hpa hpb hr hn hz hc hv hio hargs g hh v (by rw [← hr0]; exact (congrFun hrx.1 0).symm) hfresh

/-! ## コンパイル結果の葉(`call` を含まない式 `e`)の本体 -/

/-- 葉の関数の本体(`enter`/`leave`/`ret` を外したもの): 仮引数の写し + 式 `e` -/
def leafBody (nov : AOp → SirZT.E → SirZT.E → Bool) (n : Nat) (e : SirZT.E) : Array I := pstore n ++ compileS nov n 0 e

/-- **葉の本体の意味**: `x0〜x(n-1)` に引数 `ρ 0〜ρ (n-1)` の符号化があれば、枠 `m` の中身(ごみ)に依らず、
本体は止まり `x0 = encode (sem ρ e)`。仮引数の写し `pstore` が枠 `0〜n-1` を書いてから式が読む。 -/
theorem leafBody_spec (nov : AOp → SirZT.E → SirZT.E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (n : Nat) (e : SirZT.E)
    (hl : e.lits) (hv : e.maxVar ≤ n) (s : St) (hs : s.pc = 0) (hr : ∀ k < n, s.r k = encode (ρ k)) :
    ∃ s', Steps (leafBody nov n e) s s' ∧ (leafBody nov n e).size ≤ s'.pc ∧ s'.r 0 = encode (sem ρ e) := by
  obtain ⟨t, ht, pt, rt, mt1, _, _, _⟩ := pstore_nostr_m n s hs
  obtain ⟨u, hu, pu, ru, _, _⟩ := compileS_ok nov ρ (fun o l r h => hnov o l r h ρ) hρ hvs n e 0 { t with pc := 0 } hl hv rfl (by
    intro k hk
    show t.m k = _
    rw [mt1 k hk]; exact hr k hk)
  have hall := Steps.append' ht (by rw [pt, pstore_size]) hu pu
  refine ⟨_, hall, ?_, ?_⟩
  · simp [leafBody]
  · simpa using ru

/-- **コンパイル結果の葉の橋(B1 の結論)**: 葉の式 `e` のコンパイル結果 `leafBody` から、`ea`(引数 `ρ 0〜ρ (n-1)` が
`x0〜x(n-1)`、`n ≤ 8`)の入口で最適化後 `Q` を実機で走らせると、止まり `x0 = encode (sem ρ e)`。 -/
theorem leaf_compiled (nov : AOp → SirZT.E → SirZT.E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (n : Nat) (hn8 : n ≤ 8) (e : SirZT.E)
    (hl : e.lits) (hv : e.maxVar ≤ n)
    (A sp1 Fa Fb : Nat) (hF16a : 16 ≤ Fa) (hF16b : 16 ≤ Fb) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1)
    (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (Q : List Item) (hok : promoteOK ws (labelize (leafBody nov n e)) Q = true)
    (hvP : PV A Fa (labelize (leafBody nov n e))) (hvQ : PV A Fb Q)
    (hspP : SP (labelize (leafBody nov n e))) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (q : Nat) (i : FI), Q[q]? = some (Item.ins i) → i.nb = true)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1) (hpa : ea.pc = 0) (hpb : eb.pc = 0)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv' : ea.v = eb.v) (hio : ea.iovf = eb.iovf)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (harg : ∀ k < n, ea.r k = encode (ρ k))
    (hfresh : Fresh ws (.reg 0) = true) :
    ∃ tb, RHalts A sp1 Fb Q (prologue Fb eb) tb ∧ tb.r 0 = encode (sem ρ e) := by
  refine leaf_real A sp1 Fa Fb hF16a hF16b hFa hFb hAa hAb hW ws (leafBody nov n e) Q hok hvP hvQ hspP hspQ hws DQ hDQ hDQ0
    hnbQ ea eb hea heb hpa hpb hr hn hz hc hv' hio hargs (encode (sem ρ e)) ?_ hfresh
  refine leafBody_spec nov hnov ρ hρ hvs n e hl hv _ (by simp [stOf]) ?_
  intro k hk
  have h29 : k ≠ 29 := by omega
  have h31 : k ≠ 31 := by omega
  simp [stOf, toAbs, prologue, h29, h31, harg k hk]

/-! ## 一般のラベル付け(実 asm の `Item` 列): ラベルを消すと `p` になる列

Python が出す前 `P` は、分岐の飛び先にだけラベルがある `Item` 列で、`labelize p`(全位置にラベル)とは別。
ラベルでない項目だけを数える `nlcount`、次のラベルでない項目の位置 `nextNL`、`P` が `p` のラベル付けであること `LabOK`
を定め、`body_halts` を一般化する。 -/

def isNL : Item → Bool
  | .lab _ => false
  | _ => true

/-- 位置 `q` より前のラベルでない項目の数(= `p` の位置) -/
def nlcount (P : List Item) (q : Nat) : Nat := (P.take q).countP isNL

/-- 位置 `q` 以降で最初のラベルでない項目の位置(無ければ列の長さ) -/
def nextNL : List Item → Nat → Nat
  | [], _ => 0
  | x :: xs, 0 => if isNL x then 0 else nextNL xs 0 + 1
  | _ :: xs, q + 1 => nextNL xs q + 1

theorem nextNL_le (P : List Item) (q : Nat) : q ≤ nextNL P q ∨ P.length ≤ q := by
  induction P generalizing q with
  | nil => simp
  | cons x xs ih =>
    cases q with
    | zero => simp
    | succ q =>
      have := ih q
      simp only [nextNL, List.length_cons]; omega

theorem nextNL_le_len (P : List Item) (q : Nat) : nextNL P q ≤ P.length := by
  induction P generalizing q with
  | nil => simp [nextNL]
  | cons x xs ih =>
    cases q with
    | zero =>
      have := ih 0
      simp only [nextNL, List.length_cons]
      by_cases h : isNL x <;> simp [h] <;> omega
    | succ q =>
      have := ih q
      simp only [nextNL, List.length_cons]; omega

theorem nextNL_ge (P : List Item) (q : Nat) (h : P.length ≤ q) : nextNL P q = P.length := by
  induction P generalizing q with
  | nil => simp [nextNL]
  | cons x xs ih =>
    cases q with
    | zero => simp at h
    | succ q => simp only [nextNL, List.length_cons]; rw [ih q (by simpa using h)]

theorem nextNL_nl (P : List Item) (q : Nat) (x : Item) (h : P[q]? = some x) (hx : isNL x = true) : nextNL P q = q := by
  induction P generalizing q with
  | nil => simp at h
  | cons y ys ih =>
    cases q with
    | zero => simp at h; subst h; simp [nextNL, hx]
    | succ q => simp only [nextNL]; rw [ih q (by simpa using h)]

theorem nextNL_lab (P : List Item) (q : Nat) (l : Nat) (h : P[q]? = some (.lab l)) : nextNL P q = nextNL P (q + 1) := by
  induction P generalizing q with
  | nil => simp at h
  | cons y ys ih =>
    cases q with
    | zero => simp at h; subst h; simp [nextNL, isNL]
    | succ q => simp only [nextNL]; rw [ih q (by simpa using h)]

theorem nlcount_succ (P : List Item) (q : Nat) (x : Item) (h : P[q]? = some x) :
    nlcount P (q + 1) = nlcount P q + (if isNL x then 1 else 0) := by
  have hq : q < P.length := (List.getElem?_eq_some_iff.mp h).1
  unfold nlcount
  rw [List.take_succ, List.countP_append]
  simp [h]

theorem nlcount_nextNL (P : List Item) (q : Nat) : nlcount P (nextNL P q) = nlcount P q := by
  induction P generalizing q with
  | nil => simp [nlcount, nextNL]
  | cons y ys ih =>
    cases q with
    | zero =>
      by_cases hy : isNL y = true
      · simp [nextNL, hy]
      · have hy' : isNL y = false := by simpa using hy
        simp only [nextNL, hy', Bool.false_eq_true, ↓reduceIte]
        have := ih 0
        simp [nlcount, List.take_succ_cons, hy'] at this ⊢
        exact this
    | succ q =>
      have := ih q
      simp only [nextNL]
      simp [nlcount, List.take_succ_cons, List.countP_cons] at this ⊢
      omega

/-- ラベルを飛ばす: `pc = q`(列の中)から、ラベルを `lstep` で通り過ぎて次のラベルでない項目に着く -/
theorem skip_labs (P : List Item) (f : FSt) (hq : f.pc ≤ P.length) :
    LSteps P f { f with pc := nextNL P f.pc } := by
  have key : ∀ m : Nat, ∀ f : FSt, P.length - f.pc ≤ m → f.pc ≤ P.length → LSteps P f { f with pc := nextNL P f.pc } := by
    intro m
    induction m with
    | zero =>
      intro f hm hq
      have : f.pc = P.length := by omega
      have e : nextNL P f.pc = f.pc := by
        rw [nextNL_ge P f.pc (by omega)]; omega
      rw [e]
      exact LSteps.refl _
    | succ m ih =>
      intro f hm hq
      by_cases hlt : f.pc < P.length
      · obtain ⟨x, hx⟩ : ∃ x, P[f.pc]? = some x := ⟨P[f.pc], List.getElem?_eq_getElem hlt⟩
        cases x with
        | lab l =>
          have h1 : lstep P f = { f with pc := f.pc + 1 } := by simp [lstep, hx]
          have h2 := ih { f with pc := f.pc + 1 } (by simp; omega) (by simp; omega)
          rw [nextNL_lab P f.pc l hx]
          exact LSteps.step f _ hlt (by rw [h1]; simpa using h2)
        | _ =>
          rw [nextNL_nl P f.pc _ hx (by simp [isNL])]
          exact LSteps.refl _
      · have : f.pc = P.length := by omega
        have e : nextNL P f.pc = f.pc := by
          rw [nextNL_ge P f.pc (by omega)]; omega
        rw [e]
        exact LSteps.refl _
  exact key _ f (Nat.le_refl _) hq

theorem nlcount_le (P : List Item) (q : Nat) : nlcount P q ≤ (P.filter isNL).length := by
  unfold nlcount
  rw [← List.countP_eq_length_filter]
  exact (List.take_sublist q P).countP_le

/-- 列の中のラベルでない項目 `x`(位置 `q`)は、ラベルを除いた列の `nlcount P q` 番目 -/
theorem filter_index (P : List Item) (q : Nat) (x : Item) (h : P[q]? = some x) (hx : isNL x = true) :
    (P.filter isNL)[nlcount P q]? = some x := by
  induction P generalizing q with
  | nil => simp at h
  | cons y ys ih =>
    cases q with
    | zero =>
      simp at h; subst h
      simp [nlcount, hx]
    | succ q =>
      have := ih q (by simpa using h)
      by_cases hy : isNL y = true
      · simp [nlcount, List.take_succ_cons, List.countP_cons, hy, List.filter_cons] at this ⊢
        exact this
      · have hy' : isNL y = false := by simpa using hy
        simp [nlcount, List.take_succ_cons, List.countP_cons, hy', List.filter_cons] at this ⊢
        exact this

/-- `Item` 列 `P` が `p` のラベル付けであること: ラベルを除くと長さが `p` と同じで、各位置の項目が `p` の命令に対応し、
分岐のラベルは、ラベルの前のラベルでない項目の数 = `p` の飛び先の位置(`j + t`)に置かれている -/
def ItemOK (P : List Item) (j : Nat) : Option Item → I → Prop
  | some (.ins i), x => nbI x = true ∧ emb x = i
  | some (.bcL c l), .bc c' t => embC c' = c ∧ nlcount P (lidx P l) = j + t
  | some (.bL l), .b t => nlcount P (lidx P l) = j + t
  | some (.ovL l), .bvsC => nlcount P (lidx P l) = j + 2
  | _, _ => False

def LabOK (P : List Item) (p : Array I) : Prop :=
  (P.filter isNL).length = p.size ∧ ∀ j (hj : j < p.size), ItemOK P j (P.filter isNL)[j]? p[j]

theorem nextNL_spec (P : List Item) (q : Nat) (h : nextNL P q < P.length) :
    ∃ x, P[nextNL P q]? = some x ∧ isNL x = true := by
  induction P generalizing q with
  | nil => simp [nextNL] at h
  | cons y ys ih =>
    cases q with
    | zero =>
      by_cases hy : isNL y = true
      · exact ⟨y, by simp [nextNL, hy], hy⟩
      · have hy' : isNL y = false := by simpa using hy
        simp only [nextNL, hy', Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨x, hx, hx2⟩ := ih 0 (by simp at h; omega)
        exact ⟨x, by simpa using hx, hx2⟩
    | succ q =>
      simp only [nextNL] at h ⊢
      obtain ⟨x, hx, hx2⟩ := ih q (by simp at h; omega)
      exact ⟨x, by simpa using hx, hx2⟩

theorem nextNL_idem (P : List Item) (q : Nat) : nextNL P (nextNL P q) = nextNL P q := by
  have hle := nextNL_le_len P q
  by_cases h : nextNL P q < P.length
  · obtain ⟨x, hx, hx2⟩ := nextNL_spec P q h
    exact nextNL_nl P _ x hx hx2
  · rw [nextNL_ge P _ (by omega)]; omega

/-- 一般のラベル付けの不変条件: 実機の `pc` はラベルでない項目(または列の終わり)にいて、そこまでのラベルでない項目の数が `St` の `pc` -/
def InvG (P : List Item) (s : St) (f : FSt) : Prop :=
  RelX s f ∧ f.pc ≤ P.length ∧ nextNL P f.pc = f.pc ∧ nlcount P f.pc = s.pc

theorem nextNL_ge_self (P : List Item) (q : Nat) (h : q ≤ P.length) : q ≤ nextNL P q := by
  rcases nextNL_le P q with h1 | h1
  · exact h1
  · rw [nextNL_ge P q h1]; omega

theorem lidx_le (P : List Item) (l : Nat) : lidx P l ≤ P.length := by
  unfold lidx; exact List.findIdx_le_length

theorem sim_oneG (P : List Item) (p : Array I) (hP : LabOK P p) (s : St) (f : FSt) (hk : s.pc < p.size)
    (h : InvG P s f) :
    ∃ f2, LSteps P f f2 ∧ InvG P (step p[s.pc] s) f2 := by
  obtain ⟨hrx, hle, hnx, hnc⟩ := h
  obtain ⟨hlen, hitem⟩ := hP
  have hlt : f.pc < P.length := by
    cases Nat.lt_or_ge f.pc P.length with
    | inl h => exact h
    | inr hc =>
      exfalso
      have : f.pc = P.length := by omega
      have h2 : nlcount P P.length = (P.filter isNL).length := by
        unfold nlcount; rw [List.take_length, List.countP_eq_length_filter]
      have h3 : nlcount P f.pc = (P.filter isNL).length := by rw [this]; exact h2
      omega
  obtain ⟨x0, hx0⟩ : ∃ x, P[f.pc]? = some x := ⟨P[f.pc], List.getElem?_eq_getElem hlt⟩
  have hx0nl : isNL x0 = true := by
    cases x0 with
    | lab l =>
      rw [nextNL_lab P f.pc l hx0] at hnx
      have := nextNL_ge_self P (f.pc + 1) hlt
      omega
    | _ => rfl
  have hfi := filter_index P f.pc x0 hx0 hx0nl
  rw [hnc] at hfi
  have hit := hitem s.pc hk
  rw [hfi] at hit
  have hcnt : nlcount P (f.pc + 1) = s.pc + 1 := by rw [nlcount_succ P f.pc x0 hx0]; simp [hx0nl, hnc]
  have hle1 : f.pc + 1 ≤ P.length := hlt
  generalize hx : p[s.pc] = x at hit
  -- 着いた先 `q`(`≤ |P|`)から、ラベルを飛ばして `InvG` を作る共通の部分
  have fin : ∀ (g : FSt) (s2 : St), RelX s2 g → g.pc ≤ P.length → nlcount P g.pc = s2.pc →
      LSteps P g { g with pc := nextNL P g.pc } ∧ InvG P s2 { g with pc := nextNL P g.pc } := by
    intro g s2 hr hgl hnc2
    refine ⟨skip_labs P g hgl, hr, nextNL_le_len P _, nextNL_idem P _, ?_⟩
    simp only [nlcount_nextNL]; exact hnc2
  by_cases hnb : nbI x = true
  · cases x0 with
    | ins i =>
      obtain ⟨_, hei⟩ := (by simpa [ItemOK, hnb] using hit : nbI x = true ∧ emb x = i)
      subst hei
      have hf1 : lstep P f = fstep (emb x) f := by simp [lstep, hx0]
      obtain ⟨hr2, hp2⟩ := nb_sim x hnb s f hrx
      have hstep : (step x s).pc = s.pc + 1 := step_pc_nb x hnb s
      obtain ⟨hl, hI⟩ := fin (fstep (emb x) f) (step x s) hr2 (by rw [hp2]; exact hle1) (by rw [hp2, hcnt, hstep])
      exact ⟨_, (LSteps.one hlt).trans (by rw [hf1]; exact hl), hI⟩
    | _ =>
      revert hit hnb
      cases x <;> simp [ItemOK, nbI]
  · cases x0 with
    | bcL c l =>
      cases x with
      | bc c' t =>
        obtain ⟨hc, hlbl⟩ : embC c' = c ∧ nlcount P (lidx P l) = s.pc + t := by simpa [ItemOK] using hit
        subst hc
        have hch : (embC c').holds f = c'.holds s := by
          have := embC_holds c' s { f with pc := s.pc } (relx_rel s f hrx)
          rwa [fcond_pc] at this
        have hf1 : lstep P f = (if (embC c').holds f then { f with pc := lidx P l } else { f with pc := f.pc + 1 }) := by
          simp [lstep, hx0]
        rw [hch] at hf1
        by_cases hh : c'.holds s = true
        · rw [if_pos hh] at hf1
          obtain ⟨hl, hI⟩ := fin { f with pc := lidx P l } { s with pc := s.pc + t } hrx (lidx_le P l)
            (by simp [hlbl])
          have hs : step (I.bc c' t) s = { s with pc := s.pc + t } := by simp [step, hh]
          rw [hx] at *
          refine ⟨_, (LSteps.one hlt).trans (by rw [hf1]; exact hl), ?_⟩
          rw [hs]; exact hI
        · have hh' : c'.holds s = false := by simpa using hh
          rw [if_neg (by simp [hh'])] at hf1
          obtain ⟨hl, hI⟩ := fin { f with pc := f.pc + 1 } { s with pc := s.pc + 1 } hrx hle1 (by simp [hcnt])
          have hs : step (I.bc c' t) s = { s with pc := s.pc + 1 } := by simp [step, hh']
          rw [hx] at *
          refine ⟨_, (LSteps.one hlt).trans (by rw [hf1]; exact hl), ?_⟩
          rw [hs]; exact hI
      | _ => simp [ItemOK] at hit
    | bL l =>
      cases x with
      | b t =>
        have hlbl : nlcount P (lidx P l) = s.pc + t := by simpa [ItemOK] using hit
        have hf1 : lstep P f = { f with pc := lidx P l } := by simp [lstep, hx0]
        obtain ⟨hl, hI⟩ := fin { f with pc := lidx P l } { s with pc := s.pc + t } hrx (lidx_le P l) (by simp [hlbl])
        have hs : step (I.b t) s = { s with pc := s.pc + t } := by simp [step]
        rw [hx] at *
        refine ⟨_, (LSteps.one hlt).trans (by rw [hf1]; exact hl), ?_⟩
        rw [hs]; exact hI
      | _ => simp [ItemOK] at hit
    | ovL l =>
      cases x with
      | bvsC =>
        have hlbl : nlcount P (lidx P l) = s.pc + 2 := by simpa [ItemOK] using hit
        have hf1 : lstep P f = (if f.v then { f.ov with pc := lidx P l } else { f with pc := f.pc + 1 }) := by
          simp [lstep, hx0]
        obtain ⟨xr, xm, xz, xn, xv, xi⟩ := hrx
        by_cases hh : s.v = true
        · rw [if_pos (xv.symm.trans hh)] at hf1
          have hs : step I.bvsC s = { ((s.set 12 IOVF).set 13 (BitVec.ofInt 64 1)).set 0 NICHE with iovf := true, pc := s.pc + 2 } := by
            simp [step, hh]
          have hr2 : RelX (step I.bvsC s) { f.ov with pc := lidx P l } := by
            rw [hs]; refine ⟨?_, xm, xz, xn, xv, rfl⟩; simp [St.set, FSt.ov, FSt.set, xr]
          obtain ⟨hl, hI⟩ := fin { f.ov with pc := lidx P l } (step I.bvsC s) hr2 (lidx_le P l) (by rw [hs]; simp [hlbl])
          rw [hx] at *
          exact ⟨_, (LSteps.one hlt).trans (by rw [hf1]; exact hl), hI⟩
        · rw [if_neg (fun e => hh (xv.trans e))] at hf1
          obtain ⟨hl, hI⟩ := fin { f with pc := f.pc + 1 } { s with pc := s.pc + 1 } ⟨xr, xm, xz, xn, xv, xi⟩ hle1 (by simp [hcnt])
          have hs : step I.bvsC s = { s with pc := s.pc + 1 } := by simp [step, hh]
          rw [hx] at *
          refine ⟨_, (LSteps.one hlt).trans (by rw [hf1]; exact hl), ?_⟩
          rw [hs]; exact hI
      | _ => simp [ItemOK] at hit
    | ins i =>
      have : nbI x = true ∧ emb x = i := by simpa [ItemOK] using hit
      exact absurd this.1 hnb
    | _ => simp [ItemOK] at hit

theorem sim_stepsG (P : List Item) (p : Array I) (hP : LabOK P p) (s s' : St) (hs : Steps p s s') :
    ∀ f, InvG P s f → ∃ f', LSteps P f f' ∧ InvG P s' f' := by
  induction hs with
  | refl s => intro f h; exact ⟨f, LSteps.refl _, h⟩
  | step s s3 hk _ ih =>
    intro f h
    obtain ⟨f2, hl2, hI2⟩ := sim_oneG P p hP s f hk h
    obtain ⟨f3, hl3, hI3⟩ := ih f2 hI2
    exact ⟨f3, hl2.trans hl3, hI3⟩

/-- 数え終わったら、実機の `pc` は列の終わり -/
theorem endG (P : List Item) (p : Array I) (hP : LabOK P p) (s : St) (f : FSt) (h : InvG P s f) (hend : p.size ≤ s.pc) :
    f.pc = P.length := by
  obtain ⟨_, hle, hnx, hnc⟩ := h
  have hlen := hP.1
  cases Nat.lt_or_ge f.pc P.length with
  | inr hc => omega
  | inl hlt =>
    exfalso
    obtain ⟨x, hx⟩ : ∃ x, P[f.pc]? = some x := ⟨P[f.pc], List.getElem?_eq_getElem hlt⟩
    have hnl : isNL x = true := by
      cases x with
      | lab l =>
        rw [nextNL_lab P f.pc l hx] at hnx
        have := nextNL_ge_self P (f.pc + 1) hlt
        omega
      | _ => rfl
    have h1 := nlcount_succ P f.pc x hx
    have h2 := nlcount_le P (f.pc + 1)
    simp [hnl] at h1
    omega

/-- **一般のラベル付けの `body_halts`**: `P` が `p` のラベル付け(`LabOK`)なら、`St` の止まる実行は `P` の `Halts` に写る -/
theorem body_haltsG (P : List Item) (p : Array I) (hP : LabOK P p) (s s' : St) (hs : Steps p s s') (hs0 : s.pc = 0)
    (hend : p.size ≤ s'.pc) (f : FSt) (h : RelX s f) (hp : f.pc = 0) :
    ∃ g, Halts P f g ∧ RelX s' g := by
  have hsk := skip_labs P f (by omega)
  have hI : InvG P s { f with pc := nextNL P f.pc } := by
    refine ⟨h, nextNL_le_len P _, ?_, ?_⟩
    · simp only; exact nextNL_idem P _
    · simp only; rw [nlcount_nextNL, hp, hs0]; simp [nlcount]
  obtain ⟨f', hl, hI'⟩ := sim_stepsG P p hP s s' hs _ hI
  refine ⟨f', lsteps_halts P f f' (hsk.trans hl) ?_, hI'.1⟩
  rw [endG P p hP s' f' hI' hend]; exact Nat.le_refl _

/-- **葉の関数の橋**: 前 `P = P`(`call` を含まない本体 `p`)が、入口の実機の状態 `f0 = toAbs … (prologue …)` から
スロット機械 `St` 上で止まり `x0 = v` を返す(`hspec`。ごみの局所スロットに依らないこと、`x0〜x7` と
`out` から引数を読むことは、この仮定を作る側が言う)なら、最適化後の `Q` も実機で止まり `x0 = v`(web の外のとき)。 -/
theorem leaf_realG (A sp1 Fa Fb : Nat) (hF16a : 16 ≤ Fa) (hF16b : 16 ≤ Fb) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1)
    (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P : List Item) (p : Array I) (hlab : LabOK P p) (Q : List Item) (hok : promoteOK ws (P) Q = true)
    (hvP : PV A Fa (P)) (hvQ : PV A Fb Q)
    (hspP : SP (P)) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (q : Nat) (i : FI), Q[q]? = some (Item.ins i) → i.nb = true)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1) (hpa : ea.pc = 0) (hpb : eb.pc = 0)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv : ea.v = eb.v) (hio : ea.iovf = eb.iovf)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (v : SirZT.W) (hspec : ∃ s', Steps p (stOf (toAbs A sp1 Fa (prologue Fa ea))) s' ∧ p.size ≤ s'.pc ∧ s'.r 0 = v)
    (hfresh : Fresh ws (.reg 0) = true) :
    ∃ tb, RHalts A sp1 Fb Q (prologue Fb eb) tb ∧ tb.r 0 = v := by
  obtain ⟨s', hs, hend, hr0⟩ := hspec
  have hp0 : (toAbs A sp1 Fa (prologue Fa ea)).pc = 0 := by simp [toAbs, prologue, hpa]
  obtain ⟨g, hh, hrx⟩ := body_haltsG P p hlab _ s' hs (by simp [stOf]) hend _ (relx_stOf _) hp0
  exact SirZStkArg.callee_transport A sp1 Fa Fb hF16a hF16b hFa hFb hAa hAb hW ws (P) Q hok hvP hvQ hspP hspQ hws DQ hDQ hDQ0
    hnbQ ea eb hea heb hpa hpb hr hn hz hc hv hio hargs g hh v (by rw [← hr0]; exact (congrFun hrx.1 0).symm) hfresh

/-- **コンパイル結果の葉の橋(B1 の結論)**: 葉の式 `e` のコンパイル結果 `leafBody` から、`ea`(引数 `ρ 0〜ρ (n-1)` が
`x0〜x(n-1)`、`n ≤ 8`)の入口で最適化後 `Q` を実機で走らせると、止まり `x0 = encode (sem ρ e)`。 -/
theorem leaf_compiledG (nov : AOp → SirZT.E → SirZT.E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (n : Nat) (hn8 : n ≤ 8) (e : SirZT.E)
    (hl : e.lits) (hv : e.maxVar ≤ n)
    (A sp1 Fa Fb : Nat) (hF16a : 16 ≤ Fa) (hF16b : 16 ≤ Fb) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1)
    (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P : List Item) (hlab : LabOK P (leafBody nov n e)) (Q : List Item) (hok : promoteOK ws (P) Q = true)
    (hvP : PV A Fa (P)) (hvQ : PV A Fb Q)
    (hspP : SP (P)) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (q : Nat) (i : FI), Q[q]? = some (Item.ins i) → i.nb = true)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1) (hpa : ea.pc = 0) (hpb : eb.pc = 0)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv' : ea.v = eb.v) (hio : ea.iovf = eb.iovf)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (harg : ∀ k < n, ea.r k = encode (ρ k))
    (hfresh : Fresh ws (.reg 0) = true) :
    ∃ tb, RHalts A sp1 Fb Q (prologue Fb eb) tb ∧ tb.r 0 = encode (sem ρ e) := by
  refine leaf_realG A sp1 Fa Fb hF16a hF16b hFa hFb hAa hAb hW ws P (leafBody nov n e) hlab Q hok hvP hvQ hspP hspQ hws DQ hDQ hDQ0
    hnbQ ea eb hea heb hpa hpb hr hn hz hc hv' hio hargs (encode (sem ρ e)) ?_ hfresh
  refine leafBody_spec nov hnov ρ hρ hvs n e hl hv _ (by simp [stOf]) ?_
  intro k hk
  have h29 : k ≠ 29 := by omega
  have h31 : k ≠ 31 := by omega
  simp [stOf, toAbs, prologue, h29, h31, harg k hk]

/-! ### 検査器 `labOKb`(Python が `by decide +kernel` の文にする) -/

def itemOKb (P : List Item) (j : Nat) : Option Item → I → Bool
  | some (.ins i), x => nbI x && decide (emb x = i)
  | some (.bcL c l), .bc c' t => decide (embC c' = c) && decide (nlcount P (lidx P l) = j + t)
  | some (.bL l), .b t => decide (nlcount P (lidx P l) = j + t)
  | some (.ovL l), .bvsC => decide (nlcount P (lidx P l) = j + 2)
  | _, _ => false

theorem itemOKb_sound (P : List Item) (j : Nat) (o : Option Item) (x : I) (h : itemOKb P j o x = true) : ItemOK P j o x := by
  cases o with
  | none => simp [itemOKb] at h
  | some it =>
    cases it with
    | ins i => simpa [itemOKb, ItemOK] using h
    | lab l => simp [itemOKb] at h
    | bcL c l => cases x <;> simp_all [itemOKb, ItemOK]
    | bL l => cases x <;> simp_all [itemOKb, ItemOK]
    | tbzL nz r b l => simp [itemOKb] at h
    | cbzL nz r l => simp [itemOKb] at h
    | ovL l => cases x <;> simp_all [itemOKb, ItemOK]

def labOKb (P : List Item) (p : Array I) : Bool :=
  decide ((P.filter isNL).length = p.size) &&
    (List.range p.size).all (fun j => match p[j]? with
      | some x => itemOKb P j (P.filter isNL)[j]? x
      | none => false)

theorem labOKb_sound (P : List Item) (p : Array I) (h : labOKb P p = true) : LabOK P p := by
  simp only [labOKb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have := h.2 j hj
  rw [Array.getElem?_eq_getElem hj] at this
  exact itemOKb_sound _ _ _ _ this

end SirZBody

namespace SirZBody
def pEx : Array I := #[I.cmpI 0 1, I.bc .eq 2, I.movz 0, I.movz 1]
def PEx : List Item := [.ins (emb (I.cmpI 0 1)), .bcL (embC .eq) 7, .ins (emb (I.movz 0)), .lab 7, .ins (emb (I.movz 1))]
/-- 空虚さの点検: 実 asm の形(分岐の飛び先にだけラベル)の `P` が検査を通る例 -/
example : labOKb PEx pEx = true := by decide +kernel
end SirZBody

