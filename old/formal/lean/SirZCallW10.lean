import SirZCallW9
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# 2 引数の再帰関数を小さな整数で呼ぶ主(SirZCallW10)

`SirZCallW8`・`SirZCallW9` の鎖を 2 引数の関数 0(`rb0`、`x0`・`x1` を読む行つき)について一般化する。主は `movi 0 a; movi 1 b; call 0`。
尺度は引数 `i`(0 か 1)の整数値(`RDA i 1`)。判定器 `machChk2` は `0 ≤ a < 32`・`0 ≤ b < 32` のすべてについて検査済み。
-/
namespace SirZBody

def arN2 : Nat → Nat := fun _ => 2
def rbodyG2 (rb0 : Rows) : Nat → Rows | 0 => rb0 | _ => .dflt (.lit 0)
def eG2 (a b : Int) : SirZAsm.E := .call2 0 (.lit a) (.lit b)
def mainG2 (a b : Int) : Array I2 := compileS2 novF 0 tgtN 0 0 (eG2 a b)
def fnG2 (rb0 : Rows) : Array I2 := fcodeG 2 (fBodyR novF (rbodyG2 rb0) arN2 tgtN 0)
def P2G2 (rb0 : Rows) (a b : Int) : Array I2 :=
  mainG2 a b ++ Array.replicate (100 - (mainG2 a b).size) (I2.base (I.movz 0)) ++ fnG2 rb0
def pG2 (a b : Int) : Array IC := #[IC.base (I.movi 0 a), IC.base (I.movi 1 b), IC.call 0]
def μG2 (i : Nat) : Nat → List (Option Int) → Nat := μN 1 1000 i
def itemsG2 (a b : Int) : List SirZF.Item :=
  [SirZF.Item.ins (SirZF.emb (I.movi 0 a)), SirZF.Item.ins (SirZF.emb (I.movi 1 b)), SirZF.Item.ins (SirZF.FI.call 0)]
def DN2 : List (List RL) := [[], [RL.r 0], [RL.r 0, RL.r 1], [RL.r 0]]
def DQN2 : List (List Nat) := [[], [], [], []]

theorem mainG2_eq (a b : Int) (ha : -(2 ^ 62 : Int) < a ∧ a < 2 ^ 62) (hb : -(2 ^ 62 : Int) < b ∧ b < 2 ^ 62) :
    mainG2 a b = #[I2.base (I.movi 0 a), I2.base (I.movi 1 b), I2.bl 98] := by
  have h1 : lateN (E.lit a) = some a := by simp only [lateN]; rw [if_pos (by omega)]
  have h2 : lateN (E.lit b) = some b := by simp only [lateN]; rw [if_pos (by omega)]
  unfold mainG2 eG2
  simp [compileS2, h1, h2, siteTail, tailIL, mb, guardCode, loadCodeL, loadI, lateAt, tgtN]

theorem mapM_G2 (a b : Int) (ha : -(2 ^ 62 : Int) < a ∧ a < 2 ^ 62) (hb : -(2 ^ 62 : Int) < b ∧ b < 2 ^ 62) :
    (mainG2 a b).mapM toIC = some (pG2 a b) := by
  rw [mainG2_eq a b ha hb]
  simp [pG2, toIC, Array.mapM_eq_mapM_toList]

section
variable (rb0 : Rows) (a b : Int) (ha : -(2 ^ 62 : Int) < a ∧ a < 2 ^ 62) (hb : -(2 ^ 62 : Int) < b ∧ b < 2 ^ 62)
include ha hb

theorem mainG2_size : (mainG2 a b).size = 3 := by rw [mainG2_eq a b ha hb]; rfl
theorem pG2_size : (pG2 a b).size = 3 := rfl

theorem preG2_size : (mainG2 a b ++ Array.replicate (100 - (mainG2 a b).size) (I2.base (I.movz 0))).size = 100 := by
  simp [mainG2_size a b ha hb]

theorem hP_G2 : ∀ f, f < 1 → ∀ (k : Nat) (x : I2), (fcodeG (arN2 f) (fBodyR novF (rbodyG2 rb0) arN2 tgtN f))[k]? = some x →
    (P2G2 rb0 a b)[tgtN f + k]? = some x := by
  intro f hf k x hk
  have hf0 : f = 0 := by omega
  subst hf0
  have h100 : tgtN 0 = 100 := rfl
  rw [h100]
  have hP2 : P2G2 rb0 a b = (mainG2 a b ++ Array.replicate (100 - (mainG2 a b).size) (I2.base (I.movz 0))) ++ fnG2 rb0 ++ #[] := by
    simp [P2G2]
  exact hP_of_append _ (fnG2 rb0) #[] _ hP2 100 (preG2_size a b ha hb).symm k x hk

theorem hG_G2 : ∀ (k : Nat) (x : I2), (compileS2 novF 0 tgtN 0 0 (eG2 a b))[k]? = some x → (P2G2 rb0 a b)[0 + k]? = some x := by
  intro k x hk
  have hk' : k < (mainG2 a b).size := (Array.getElem?_eq_some_iff.mp hk).1
  unfold P2G2
  rw [Nat.zero_add, Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left hk']
  exact hk

theorem hE_G2 : Embed (P2G2 rb0 a b) (pG2 a b) :=
  embed_of_mapM (P2G2 rb0 a b) (mainG2 a b) (pG2 a b) (mapM_G2 a b ha hb) (fun k x hk => by simpa using hG_G2 rb0 a b ha hb k x hk)

theorem hmap_G2 : ∀ (j id : Nat) (t : Int), (pG2 a b)[j]? = some (IC.call id) → (P2G2 rb0 a b)[j]? = some (I2.bl t) →
    (Int.ofNat j + t).toNat = tgtN id :=
  hmap_of_compileS2 novF 0 tgtN 0 (eG2 a b) (by intro f hf; simp [eG2, callIds] at hf; exact hf) (P2G2 rb0 a b) (pG2 a b)
    (mapM_G2 a b ha hb) (hG_G2 rb0 a b ha hb)

theorem hF_G2 : Fwd (pG2 a b) := by
  intro j hj
  have h3 : j < 3 := hj
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [pG2]

end

theorem hb_G2 (rb0 : Rows) (h0 : rowsLits2 rb0 ∧ rowsArOk arN2 rb0 ∧ rb0.maxVar ≤ 2) :
    ∀ f, rowsLits2 (rbodyG2 rb0 f) ∧ rowsArOk arN2 (rbodyG2 rb0 f) ∧ (rbodyG2 rb0 f).maxVar ≤ arN2 f := by
  intro f; cases f with
  | zero => exact h0
  | succ f => simp [rbodyG2, arN2, rowsLits2, rowsArOk, Rows.maxVar, E.maxVar, E.lits2, E.arOk, M]

theorem rda_G2 (i : Nat) (rb0 : Rows) (h : RDA i 1 rb0 = true) : ∀ f, RDA i 1 (rbodyG2 rb0 f) = true := by
  intro f; cases f with
  | zero => exact h
  | succ f => simp [rbodyG2, RDA, DAb]

theorem het_G2 (i : Nat) (hi : i < 2) (a b : Int) (h0 : 0 ≤ a) (h1 : a < 1000) (h2 : 0 ≤ b) (h3 : b < 1000)
    (Φ : Nat → List (Option Int) → Option Int) :
    Term Φ (fun g ws => μN 1 1000 i g ws < 1000) (fun _ => some 0) (eG2 a b) := by
  refine ⟨trivial, trivial, ?_⟩
  intro _
  show μN 1 1000 i 0 [sem2 Φ (fun _ => some 0) (.lit a), sem2 Φ (fun _ => some 0) (.lit b)] < 1000
  have hca : clamp a = some a := by unfold clamp; rw [if_pos (by unfold M; omega)]
  have hcb : clamp b = some b := by unfold clamp; rw [if_pos (by unfold M; omega)]
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> simp [μN, μG, sem2, hca, hcb] <;> omega

theorem rec_real_lit2 (i : Nat) (hi : i < 2) (rb0 : Rows) (a b : Int) (ha0 : 0 ≤ a) (ha1 : a < 1000) (hb0' : 0 ≤ b) (hb1 : b < 1000)
    (hb0 : rowsLits2 rb0 ∧ rowsArOk arN2 rb0 ∧ rb0.maxVar ≤ 2) (hrda : RDA i 1 rb0 = true)
    (hlab : labOKbC (itemsG2 a b) (pG2 a b) = true) (DG : List (List RL)) (hdac : dacb arN2 (pG2 a b) DG = true)
    (hD0 : RL.r 0 ∈ DG.getD (pG2 a b).size [])
    (hok : promoteOK [] (itemsG2 a b) (itemsG2 a b) = true) (hpv : pvCheck 16 16 (itemsG2 a b) = true)
    (hsp : spCheck (itemsG2 a b) = true) (DQ : List (List Nat)) (hda : daCheck 16 (itemsG2 a b) DQ = true)
    (hDQ0 : DQ.getD 0 [] = [])
    (hnb : nbCheck (itemsG2 a b) = true) (hstr : strCheck (itemsG2 a b) = true)
    (s0 : St) (hs0 : s0.pc = 0) (ea : FSt) (hea : (ea.r 31).toNat = 16) (hpa : ea.pc = 0)
    (htbl : ∀ c, ORC ≤ c → ea.m (16 + (c - 16)) = tblF (kapPhi (PhiMR (rbodyG2 rb0) (μG2 i)) arN2) c)
    (hrel : RelX s0 (toAbs 16 16 16 (prologue 16 ea))) :
    ∃ tb, RHalts 16 16 16 (itemsG2 a b) (prologue 16 ea) tb ∧
      tb.r 0 = encode (sem2 (PhiMR (rbodyG2 rb0) (μG2 i)) (fun _ => some (0 : Int)) (eG2 a b)) := by
  have hqa : -(2 ^ 62 : Int) < a ∧ a < 2 ^ 62 := ⟨by omega, by omega⟩
  have hqb : -(2 ^ 62 : Int) < b ∧ b < 2 ^ 62 := ⟨by omega, by omega⟩
  have hpsz : (compileS2 novF 0 tgtN 0 0 (eG2 a b)).size = (pG2 a b).size := mainG2_size a b hqa hqb
  refine body_real_recR_closed novF (rbodyG2 rb0) arN2 tgtN (μG2 i) 1 1000 (fun f vs h => μN_live 1 1000 i f vs h)
    (by intro o l r h; simp [novF] at h) (by intro o l r h; simp [novF] at h) (by intro id; simp [arN2]) (P2G2 rb0 a b)
    (hb_G2 rb0 hb0) (fun f vs => hterm_of_RDA (rbodyG2 rb0) i 1 1000 (rda_G2 i rb0 hrda) _ f vs) (hP_G2 rb0 a b hqa hqb) (fun _ => some 0) ?_ ?_ 0 0 (eG2 a b)
    ?_ ?_ ?_ (het_G2 i hi a b ha0 ha1 hb0' hb1 _) (pG2 a b) (hE_G2 rb0 a b hqa hqb) (hF_G2 a b hqa hqb) (hG_G2 rb0 a b hqa hqb) hpsz
    (by intro f; show (pG2 a b).size < tgtN f; rw [pG2_size a b hqa hqb]; unfold tgtN; omega)
    (by intro f g h; unfold tgtN at h; omega) (hmap_G2 rb0 a b hqa hqb)
    s0 hs0 ?_ (itemsG2 a b) (labOKbC_sound _ _ hlab) DG (dacb_sound arN2 _ _ hdac) hD0 16 16 16 16
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold WORLD; omega) []
    (itemsG2 a b) hok (pvCheck_sound _ _ _ hpv) (pvCheck_sound _ _ _ hpv) (spCheck_sound _ hsp) (spCheck_sound _ hsp)
    (by intro w hw; cases hw) (strCheck_sound _ hstr) DQ (daCheck_sound _ _ _ hda) hDQ0 (nbCheck_sound _ hnb) ea ea hea hea hpa hpa
    (fun _ _ _ => rfl) rfl rfl rfl rfl (fun _ => rfl) htbl hrel (by decide)
  · intro k z hz; simp at hz; subst hz; simp [M]
  · intro k; exact ⟨0, rfl⟩
  · simp [eG2, E.lits2, M]; omega
  · simp [eG2, E.arOk, arN2]
  · simp [eG2, E.maxVar]
  · intro k hk; omega



/-- 主の機械の判定器(`a`・`b` のみに依る)が `0 ≤ a < 32`・`0 ≤ b < 32` のすべてで通る -/
def machChk2 (a b : Nat) : Bool :=
  labOKbC (itemsG2 a b) (pG2 a b) && dacb arN2 (pG2 a b) DN2 && promoteOK [] (itemsG2 a b) (itemsG2 a b) &&
  pvCheck 16 16 (itemsG2 a b) && spCheck (itemsG2 a b) && daCheck 16 (itemsG2 a b) DQN2 &&
  nbCheck (itemsG2 a b) && strCheck (itemsG2 a b)

theorem machChk2_all : (List.range 32).all (fun a => (List.range 32).all (fun b => machChk2 a b)) = true := by
  decide +kernel

theorem machChk2_of (a b : Nat) (ha : a < 32) (hb : b < 32) : machChk2 a b = true := by
  have h1 := (List.all_eq_true.mp machChk2_all) a (List.mem_range.mpr ha)
  exact (List.all_eq_true.mp h1) b (List.mem_range.mpr hb)

/-- **2 引数の再帰関数を整数 `a`・`b`(`< 32`)で呼ぶ主の橋(実機まで)**: 前提は `rb0` についての 2 つの判定器(`rChk arN2 2 rb0`・`RDA i 1 rb0`)と環境の仮定のみ。 -/
theorem rec_real_chk2 (i : Nat) (hi : i < 2) (rb0 : Rows) (a b : Nat) (ha : a < 32) (hb : b < 32)
    (hchk : rChk arN2 2 rb0 = true) (hrda : RDA i 1 rb0 = true)
    (s0 : St) (hs0 : s0.pc = 0) (ea : FSt) (hea : (ea.r 31).toNat = 16) (hpa : ea.pc = 0)
    (htbl : ∀ c, ORC ≤ c → ea.m (16 + (c - 16)) = tblF (kapPhi (PhiMR (rbodyG2 rb0) (μG2 i)) arN2) c)
    (hrel : RelX s0 (toAbs 16 16 16 (prologue 16 ea))) :
    ∃ tb, RHalts 16 16 16 (itemsG2 a b) (prologue 16 ea) tb ∧
      tb.r 0 = encode (sem2 (PhiMR (rbodyG2 rb0) (μG2 i)) (fun _ => some (0 : Int)) (eG2 a b)) := by
  have h := machChk2_of a b ha hb
  simp only [machChk2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine rec_real_lit2 i hi rb0 a b (by omega) (by omega) (by omega) (by omega) (rChk_sound arN2 2 rb0 hchk) hrda h1 DN2 h2 ?_ h3 h4 h5 DQN2 h6 rfl h7 h8 s0 hs0 ea hea hpa htbl hrel
  have : (pG2 (a : Int) (b : Int)).size = 3 := rfl
  rw [this]; decide

/-- 2 引数の和 `s x y = (x > 0) ? s (x - 1) (y + x) : y` は 2 つの判定器を通る(`i = 0`) -/
def rbodyS : Rows :=
  .row (.val (.cmp .gt (.var 0) (.lit 0))) (.call2 0 (.op .sub (.var 0) (.lit 1)) (.op .add (.var 1) (.var 0))) (.dflt (.var 1))

example : rChk arN2 2 rbodyS = true ∧ RDA 0 1 rbodyS = true := by decide +kernel

/-- 和 `s 5 0` を呼ぶ主: 機械の前提・`rb0` の判定器がすべて `decide +kernel` で満たされる(空虚でない実例) -/
theorem sum_real (s0 : St) (hs0 : s0.pc = 0) (ea : FSt) (hea : (ea.r 31).toNat = 16) (hpa : ea.pc = 0)
    (htbl : ∀ c, ORC ≤ c → ea.m (16 + (c - 16)) = tblF (kapPhi (PhiMR (rbodyG2 rbodyS) (μG2 0)) arN2) c)
    (hrel : RelX s0 (toAbs 16 16 16 (prologue 16 ea))) :
    ∃ tb, RHalts 16 16 16 (itemsG2 5 0) (prologue 16 ea) tb ∧
      tb.r 0 = encode (sem2 (PhiMR (rbodyG2 rbodyS) (μG2 0)) (fun _ => some (0 : Int)) (eG2 5 0)) :=
  rec_real_chk2 0 (by decide) rbodyS 5 0 (by decide) (by decide) (by decide +kernel) (by decide +kernel) s0 hs0 ea hea hpa htbl hrel

#print axioms rec_real_chk2
#print axioms sum_real

end SirZBody
