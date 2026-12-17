import SirZCallW7
import SirZCallW6
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# 任意の再帰関数を小さな整数で呼ぶ主(SirZCallW8)

`SirZCallW5`・`SirZCallW6` の階乗の鎖を、関数 0 の本体 `rb0`(行つき)と引数のリテラル `n`(`0 ≤ n < 1000`)について一般化する。
配置・意味の前提はすべて作り方から出る。残る前提は Python が `rb0`・`n` ごとに検査する判定器の結果(`RDA`・`labOKbC`・`dacb`・
昇格の証明書)と、環境(入口の `x31`・表の置き場・`RelX`)だけ。
-/
namespace SirZBody

def rbodyG (rb0 : Rows) : Nat → Rows | 0 => rb0 | _ => .dflt (.lit 0)
def eG (n : Int) : SirZAsm.E := .call1 0 (.lit n)
def mainG (n : Int) : Array I2 := compileS2 novF 0 tgtN 0 0 (eG n)
def fnG (rb0 : Rows) : Array I2 := fcodeG 1 (fBodyR novF (rbodyG rb0) arN tgtN 0)
def P2G (rb0 : Rows) (n : Int) : Array I2 := mainG n ++ Array.replicate (100 - (mainG n).size) (I2.base (I.movz 0)) ++ fnG rb0
def pG (n : Int) : Array IC := #[IC.base (I.movi 0 n), IC.call 0]
def μG0 : Nat → List (Option Int) → Nat := μN 1 1000 0

theorem mainG_eq (n : Int) (hn : -(2 ^ 62 : Int) < n ∧ n < 2 ^ 62) : mainG n = #[I2.base (I.movi 0 n), I2.bl 99] := by
  have hl : lateN (E.lit n) = some n := by simp only [lateN]; rw [if_pos (by omega)]
  unfold mainG eG
  simp [compileS2, hl, siteTail, tailIL, mb, guardCode, loadCodeL, loadI, lateAt, tgtN]

theorem mapM_G (n : Int) (hn : -(2 ^ 62 : Int) < n ∧ n < 2 ^ 62) : (mainG n).mapM toIC = some (pG n) := by
  rw [mainG_eq n hn]
  simp [pG, toIC, Array.mapM_eq_mapM_toList]


section
variable (rb0 : Rows) (n : Int) (hn : -(2 ^ 62 : Int) < n ∧ n < 2 ^ 62)
include hn

theorem mainG_size : (mainG n).size = 2 := by rw [mainG_eq n hn]; rfl
theorem pG_size : (pG n).size = 2 := rfl

theorem preG_size : (mainG n ++ Array.replicate (100 - (mainG n).size) (I2.base (I.movz 0))).size = 100 := by
  simp [mainG_size n hn]

theorem hP_G : ∀ f, f < 1 → ∀ (k : Nat) (x : I2), (fcodeG (arN f) (fBodyR novF (rbodyG rb0) arN tgtN f))[k]? = some x →
    (P2G rb0 n)[tgtN f + k]? = some x := by
  intro f hf k x hk
  have hf0 : f = 0 := by omega
  subst hf0
  have h100 : tgtN 0 = 100 := rfl
  rw [h100]
  have hP2 : P2G rb0 n = (mainG n ++ Array.replicate (100 - (mainG n).size) (I2.base (I.movz 0))) ++ fnG rb0 ++ #[] := by
    simp [P2G]
  exact hP_of_append _ (fnG rb0) #[] _ hP2 100 (preG_size n hn).symm k x hk

theorem hG_G : ∀ (k : Nat) (x : I2), (compileS2 novF 0 tgtN 0 0 (eG n))[k]? = some x → (P2G rb0 n)[0 + k]? = some x := by
  intro k x hk
  have hk' : k < (mainG n).size := (Array.getElem?_eq_some_iff.mp hk).1
  unfold P2G
  rw [Nat.zero_add, Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left hk']
  exact hk

theorem hE_G : Embed (P2G rb0 n) (pG n) :=
  embed_of_mapM (P2G rb0 n) (mainG n) (pG n) (mapM_G n hn) (fun k x hk => by simpa using hG_G rb0 n hn k x hk)

theorem hmap_G : ∀ (j id : Nat) (t : Int), (pG n)[j]? = some (IC.call id) → (P2G rb0 n)[j]? = some (I2.bl t) →
    (Int.ofNat j + t).toNat = tgtN id :=
  hmap_of_compileS2 novF 0 tgtN 0 (eG n) (by intro f hf; simp [eG, callIds] at hf; exact hf) (P2G rb0 n) (pG n)
    (mapM_G n hn) (hG_G rb0 n hn)

theorem hF_G : Fwd (pG n) := by
  intro j hj
  have h2 : j < 2 := hj
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> simp [pG]

end


def itemsG (n : Int) : List SirZF.Item := [SirZF.Item.ins (SirZF.emb (I.movi 0 n)), SirZF.Item.ins (SirZF.FI.call 0)]

theorem hb_G (rb0 : Rows) (h0 : rowsLits2 rb0 ∧ rowsArOk arN rb0 ∧ rb0.maxVar ≤ 1) :
    ∀ f, rowsLits2 (rbodyG rb0 f) ∧ rowsArOk arN (rbodyG rb0 f) ∧ (rbodyG rb0 f).maxVar ≤ arN f := by
  intro f; cases f with
  | zero => exact h0
  | succ f => simp [rbodyG, arN, rowsLits2, rowsArOk, Rows.maxVar, E.maxVar, E.lits2, E.arOk, M]

theorem rda_G (rb0 : Rows) (h : RDA 0 1 rb0 = true) : ∀ f, RDA 0 1 (rbodyG rb0 f) = true := by
  intro f; cases f with
  | zero => exact h
  | succ f => simp [rbodyG, RDA, DAb]

theorem het_G (n : Int) (h0 : 0 ≤ n) (h1 : n < 1000) (Φ : Nat → List (Option Int) → Option Int) :
    Term Φ (fun g ws => μN 1 1000 0 g ws < 1000) (fun _ => some 0) (eG n) := by
  refine ⟨trivial, ?_⟩
  intro _
  show μN 1 1000 0 0 [sem2 Φ (fun _ => some 0) (.lit n)] < 1000
  have hc : clamp n = some n := by unfold clamp; rw [if_pos (by unfold M; omega)]
  simp [μN, μG, sem2, hc]
  omega


/-- **任意の再帰関数 `rb0` を整数 `n` で呼ぶ主の橋を実機まで**: 配置・意味の前提は作り方から出る。
残る前提は、Python が `(rb0, n)` ごとに検査する判定器の結果(`RDA`・`labOKbC`・`dacb`・昇格の証明書)・`rb0` の語の範囲(`hb0`)と、
環境(入口の `x31 = 16`・表の置き場・`RelX`)だけ。 -/
theorem rec_real_lit (rb0 : Rows) (n : Int) (hn0 : 0 ≤ n) (hn1 : n < 1000)
    (hb0 : rowsLits2 rb0 ∧ rowsArOk arN rb0 ∧ rb0.maxVar ≤ 1) (hrda : RDA 0 1 rb0 = true)
    (hlab : labOKbC (itemsG n) (pG n) = true) (DG : List (List RL)) (hdac : dacb arN (pG n) DG = true)
    (hD0 : RL.r 0 ∈ DG.getD (pG n).size [])
    (hok : promoteOK [] (itemsG n) (itemsG n) = true) (hpv : pvCheck 16 16 (itemsG n) = true)
    (hsp : spCheck (itemsG n) = true) (DQ : List (List Nat)) (hda : daCheck 16 (itemsG n) DQ = true)
    (hDQ0 : DQ.getD 0 [] = [])
    (hnb : nbCheck (itemsG n) = true) (hstr : strCheck (itemsG n) = true)
    (s0 : St) (hs0 : s0.pc = 0) (ea : FSt) (hea : (ea.r 31).toNat = 16) (hpa : ea.pc = 0)
    (htbl : ∀ c, ORC ≤ c → ea.m (16 + (c - 16)) = tblF (kapPhi (PhiMR (rbodyG rb0) μG0) arN) c)
    (hrel : RelX s0 (toAbs 16 16 16 (prologue 16 ea))) :
    ∃ tb, RHalts 16 16 16 (itemsG n) (prologue 16 ea) tb ∧
      tb.r 0 = encode (sem2 (PhiMR (rbodyG rb0) μG0) (fun _ => some (0 : Int)) (eG n)) := by
  have hn : -(2 ^ 62 : Int) < n ∧ n < 2 ^ 62 := ⟨by omega, by omega⟩
  have hpsz : (compileS2 novF 0 tgtN 0 0 (eG n)).size = (pG n).size := mainG_size n hn
  refine body_real_recR_closed novF (rbodyG rb0) arN tgtN μG0 1 1000 (fun f vs h => μN_live 1 1000 0 f vs h)
    (by intro o l r h; simp [novF] at h) (by intro o l r h; simp [novF] at h) (by intro id; simp [arN]) (P2G rb0 n)
    (hb_G rb0 hb0) (fun f vs => hterm_of_RDA (rbodyG rb0) 0 1 1000 (rda_G rb0 hrda) _ f vs) (hP_G rb0 n hn) (fun _ => some 0) ?_ ?_ 0 0 (eG n)
    ?_ ?_ ?_ (het_G n hn0 hn1 _) (pG n) (hE_G rb0 n hn) (hF_G n hn) (hG_G rb0 n hn) hpsz
    (by intro f; show (pG n).size < tgtN f; rw [pG_size n hn]; unfold tgtN; omega)
    (by intro f g h; unfold tgtN at h; omega) (hmap_G rb0 n hn)
    s0 hs0 ?_ (itemsG n) (labOKbC_sound _ _ hlab) DG (dacb_sound arN _ _ hdac) hD0 16 16 16 16
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold WORLD; omega) []
    (itemsG n) hok (pvCheck_sound _ _ _ hpv) (pvCheck_sound _ _ _ hpv) (spCheck_sound _ hsp) (spCheck_sound _ hsp)
    (by intro w hw; cases hw) (strCheck_sound _ hstr) DQ (daCheck_sound _ _ _ hda) hDQ0 (nbCheck_sound _ hnb) ea ea hea hea hpa hpa
    (fun _ _ _ => rfl) rfl rfl rfl rfl (fun _ => rfl) htbl hrel (by decide)
  · intro k z hz; simp at hz; subst hz; simp [M]
  · intro k; exact ⟨0, rfl⟩
  · simp [eG, E.lits2, M]; omega
  · simp [eG, E.arOk, arN]
  · simp [eG, E.maxVar]
  · intro k hk; omega


/-- 階乗 `rbodyF 0` を `n = 5` で呼ぶ主: `rec_real_lit` の機械の前提がすべて `decide +kernel` で満たされる(空虚でない実例) -/
theorem fact_real_G (s0 : St) (hs0 : s0.pc = 0) (ea : FSt) (hea : (ea.r 31).toNat = 16) (hpa : ea.pc = 0)
    (htbl : ∀ c, ORC ≤ c → ea.m (16 + (c - 16)) = tblF (kapPhi (PhiMR (rbodyG (rbodyF 0)) μG0) arN) c)
    (hrel : RelX s0 (toAbs 16 16 16 (prologue 16 ea))) :
    ∃ tb, RHalts 16 16 16 (itemsG 5) (prologue 16 ea) tb ∧
      tb.r 0 = encode (sem2 (PhiMR (rbodyG (rbodyF 0)) μG0) (fun _ => some (0 : Int)) (eG 5)) :=
  rec_real_lit (rbodyF 0) 5 (by decide) (by decide) (by have := rbodyF_hb arN (fun _ => rfl) 0; simpa [arN] using this) (by decide +kernel)
    (by decide +kernel) DN (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    DQN (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) s0 hs0 ea hea hpa htbl hrel

end SirZBody
