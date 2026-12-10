import SirZCallW8
open SirZAsm SirZF SirZStkArg SirZBody

namespace SirZBody

/-- 主の機械の判定器(`n` のみに依る)が `0 ≤ n < 1000` のすべてで通る -/
def machChk (k : Nat) : Bool :=
  labOKbC (itemsG k) (pG k) && dacb arN (pG k) DN && promoteOK [] (itemsG k) (itemsG k) &&
  pvCheck 16 16 (itemsG k) && spCheck (itemsG k) && daCheck 16 (itemsG k) DQN &&
  nbCheck (itemsG k) && strCheck (itemsG k)

theorem machChk_all : (List.range 1000).all machChk = true := by decide +kernel


theorem machChk_of (k : Nat) (hk : k < 1000) : machChk k = true := by
  have := (List.all_eq_true.mp machChk_all) k (List.mem_range.mpr hk)
  exact this

/-- **任意の再帰関数を整数 `k < 1000` で呼ぶ主の橋(実機まで)・機械の前提つき**: `rb0` についての前提
(語の範囲 `hb0` と尺度の判定器 `RDA`)と環境の仮定だけが残る。主の機械の判定器は `k` について全部検査済み。 -/
theorem rec_real_nat (rb0 : Rows) (k : Nat) (hk : k < 1000)
    (hb0 : rowsLits2 rb0 ∧ rowsArOk arN rb0 ∧ rb0.maxVar ≤ 1) (hrda : RDA 0 1 rb0 = true)
    (s0 : St) (hs0 : s0.pc = 0) (ea : FSt) (hea : (ea.r 31).toNat = 16) (hpa : ea.pc = 0)
    (htbl : ∀ c, ORC ≤ c → ea.m (16 + (c - 16)) = tblF (kapPhi (PhiMR (rbodyG rb0) μG0) arN) c)
    (hrel : RelX s0 (toAbs 16 16 16 (prologue 16 ea))) :
    ∃ tb, RHalts 16 16 16 (itemsG k) (prologue 16 ea) tb ∧
      tb.r 0 = encode (sem2 (PhiMR (rbodyG rb0) μG0) (fun _ => some (0 : Int)) (eG k)) := by
  have h := machChk_of k hk
  simp only [machChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine rec_real_lit rb0 (k : Int) (by omega) (by omega) hb0 hrda h1 DN h2 ?_ h3 h4 h5 DQN h6 rfl h7 h8 s0 hs0 ea hea hpa htbl hrel
  have : (pG (k : Int)).size = 2 := rfl
  rw [this]; decide


/-! ### `rb0` の語の範囲の判定器 -/

def litB (n : Int) : Bool := decide (-M ≤ n) && decide (n ≤ M)

def eL : SirZAsm.E → Bool
  | .lit n => litB n
  | .var _ => true
  | .op _ l r => eL l && eL r
  | .neg e => eL e
  | .cmp _ l r => eL l && eL r
  | .call1 _ _ => false
  | .call2 _ _ _ => false
  | .anil => false
  | .acons _ _ => false
  | .callN _ _ => false

def eA (ar : Nat → Nat) : SirZAsm.E → Bool
  | .lit n => litB n
  | .var _ => true
  | .op _ l r => eA ar l && eA ar r
  | .neg e => eA ar e
  | .cmp _ l r => eA ar l && eA ar r
  | .call1 f a => decide (ar f = 1) && eA ar a
  | .call2 f a b => decide (ar f = 2) && eA ar a && eA ar b
  | .anil => false
  | .acons _ _ => false
  | .callN _ _ => false

def eV (mv : Nat) : SirZAsm.E → Bool
  | .lit _ => true
  | .var k => decide (k + 1 ≤ mv)
  | .op _ l r => eV mv l && eV mv r
  | .neg e => eV mv e
  | .cmp _ l r => eV mv l && eV mv r
  | .call1 _ a => eV mv a
  | .call2 _ a b => eV mv a && eV mv b
  | .anil => true
  | .acons a r => eV mv a && eV mv r
  | .callN _ a => eV mv a

def cL : Cn → Bool
  | .val e => eL e
  | .and a b => cL a && cL b
  | .or a b => cL a && cL b

def cV (mv : Nat) : Cn → Bool
  | .val e => eV mv e
  | .and a b => cV mv a && cV mv b
  | .or a b => cV mv a && cV mv b

def rChk (ar : Nat → Nat) (mv : Nat) : Rows → Bool
  | .nil => true
  | .dflt e => eA ar e && eV mv e
  | .row c v rest => cL c && cV mv c && eA ar v && eV mv v && rChk ar mv rest

theorem litB_sound (n : Int) (h : litB n = true) : -M ≤ n ∧ n ≤ M := by
  simp [litB] at h; exact h

theorem eL_sound : ∀ e, eL e = true → e.lits := by
  intro e; induction e with
  | lit n => intro h; exact litB_sound n h
  | var k => intro _; trivial
  | op o l r ihl ihr => intro h; simp [eL] at h; exact ⟨ihl h.1, ihr h.2⟩
  | neg e ih => intro h; exact ih h
  | cmp c l r ihl ihr => intro h; simp [eL] at h; exact ⟨ihl h.1, ihr h.2⟩
  | call1 f a _ => intro h; simp [eL] at h
  | call2 f a b _ _ => intro h; simp [eL] at h
  | anil => first | (intro hh; exact hh.elim) | (intro h; simp [eL] at h)
  | acons x1 x2 _ _ => first | (intro hh; exact hh.elim) | (intro h; simp [eL] at h)
  | callN f1 x1 _ => first | (intro hh; exact hh.elim) | (intro h; simp [eL] at h)

theorem eA_sound (ar : Nat → Nat) : ∀ e, eA ar e = true → e.lits2 ∧ e.arOk ar := by
  intro e; induction e with
  | anil => intro h; simp [eA] at h
  | acons a r _ _ => intro h; simp [eA] at h
  | callN f a _ => intro h; simp [eA] at h
  | lit n => intro h; exact ⟨litB_sound n h, trivial⟩
  | var k => intro _; exact ⟨trivial, trivial⟩
  | op o l r ihl ihr => intro h; simp [eA] at h; exact ⟨⟨(ihl h.1).1, (ihr h.2).1⟩, (ihl h.1).2, (ihr h.2).2⟩
  | neg e ih => intro h; exact ih h
  | cmp c l r ihl ihr => intro h; simp [eA] at h; exact ⟨⟨(ihl h.1).1, (ihr h.2).1⟩, (ihl h.1).2, (ihr h.2).2⟩
  | call1 f a ih => intro h; simp [eA] at h; exact ⟨(ih h.2).1, h.1, (ih h.2).2⟩
  | call2 f a b iha ihb =>
    intro h; simp [eA] at h
    exact ⟨⟨(iha h.1.2).1, (ihb h.2).1⟩, h.1.1, (iha h.1.2).2, (ihb h.2).2⟩

theorem eV_sound (mv : Nat) : ∀ e, eV mv e = true → e.maxVar ≤ mv := by
  intro e; induction e with
  | lit n => intro _; simp [E.maxVar]
  | var k => intro h; simp [eV] at h; simp [E.maxVar]; omega
  | op o l r ihl ihr => intro h; simp [eV] at h; simp [E.maxVar]; have h1 := ihl h.1; have h2 := ihr h.2; omega
  | neg e ih => intro h; exact ih h
  | cmp c l r ihl ihr => intro h; simp [eV] at h; simp [E.maxVar]; have h1 := ihl h.1; have h2 := ihr h.2; omega
  | call1 f a ih => intro h; exact ih h
  | call2 f a b iha ihb => intro h; simp [eV] at h; simp [E.maxVar]; have h1 := iha h.1; have h2 := ihb h.2; omega
  | anil => intro h; simp [E.maxVar]
  | acons x1 x2 ih1 ih2 => intro h; simp [eV] at h; simp [E.maxVar]; have h1 := ih1 h.1; have h2 := ih2 h.2; omega
  | callN f1 x1 ih1 => intro h; simp [eV] at h; simp [E.maxVar]; exact ih1 h

theorem cL_sound : ∀ c, cL c = true → c.lits := by
  intro c; induction c with
  | val e => intro h; exact eL_sound e h
  | and a b iha ihb => intro h; simp [cL] at h; exact ⟨iha h.1, ihb h.2⟩
  | or a b iha ihb => intro h; simp [cL] at h; exact ⟨iha h.1, ihb h.2⟩

theorem cV_sound (mv : Nat) : ∀ c, cV mv c = true → c.maxVar ≤ mv := by
  intro c; induction c with
  | val e => intro h; exact eV_sound mv e h
  | and a b iha ihb => intro h; simp [cV] at h; simp [Cn.maxVar]; have h1 := iha h.1; have h2 := ihb h.2; omega
  | or a b iha ihb => intro h; simp [cV] at h; simp [Cn.maxVar]; have h1 := iha h.1; have h2 := ihb h.2; omega

theorem rChk_sound (ar : Nat → Nat) (mv : Nat) : ∀ rb, rChk ar mv rb = true →
    rowsLits2 rb ∧ rowsArOk ar rb ∧ rb.maxVar ≤ mv := by
  intro rb; induction rb with
  | nil => intro _; simp [rowsLits2, rowsArOk, Rows.maxVar]
  | dflt e =>
    intro h; simp [rChk] at h
    exact ⟨(eA_sound ar e h.1).1, (eA_sound ar e h.1).2, eV_sound mv e h.2⟩
  | row c v rest ih =>
    intro h; simp [rChk] at h
    obtain ⟨⟨⟨⟨hc1, hc2⟩, hv1⟩, hv2⟩, hr⟩ := h
    obtain ⟨r1, r2, r3⟩ := ih hr
    refine ⟨⟨cL_sound c hc1, (eA_sound ar v hv1).1, r1⟩, ⟨(eA_sound ar v hv1).2, r2⟩, ?_⟩
    simp [Rows.maxVar]
    have h1 := cV_sound mv c hc2; have h2 := eV_sound mv v hv2
    omega


/-- **Python が出す文はこれだけ**: 任意の再帰関数 `rb0`(1 引数)を整数 `k < 1000` で呼ぶ主の橋(実機まで)。
前提は `rb0` についての 2 つの判定器(`rChk arN 1 rb0`・`RDA 0 1 rb0`)と環境の仮定のみ。 -/
theorem rec_real_chk (rb0 : Rows) (k : Nat) (hk : k < 1000)
    (hchk : rChk arN 1 rb0 = true) (hrda : RDA 0 1 rb0 = true)
    (s0 : St) (hs0 : s0.pc = 0) (ea : FSt) (hea : (ea.r 31).toNat = 16) (hpa : ea.pc = 0)
    (htbl : ∀ c, ORC ≤ c → ea.m (16 + (c - 16)) = tblF (kapPhi (PhiMR (rbodyG rb0) μG0) arN) c)
    (hrel : RelX s0 (toAbs 16 16 16 (prologue 16 ea))) :
    ∃ tb, RHalts 16 16 16 (itemsG k) (prologue 16 ea) tb ∧
      tb.r 0 = encode (sem2 (PhiMR (rbodyG rb0) μG0) (fun _ => some (0 : Int)) (eG k)) :=
  rec_real_nat rb0 k hk (rChk_sound arN 1 rb0 hchk) hrda s0 hs0 ea hea hpa htbl hrel

/-- 階乗は 2 つの判定器を通る -/
example : rChk arN 1 (rbodyF 0) = true ∧ RDA 0 1 (rbodyF 0) = true := by decide +kernel

end SirZBody
