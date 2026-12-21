import SirZCallW5
import SirZCallY
open SirZT SirZF SirZStkArg SirZBody

namespace SirZBody

/-- 階乗の主の実機側の証明書 -/
def DQN : List (List Nat) := [[], [], []]

theorem pvN : PV 16 16 PN := pvCheck_sound 16 16 PN (by decide +kernel)
theorem spN : SP PN := spCheck_sound PN (by decide +kernel)
theorem okN : promoteOK [] PN PN = true := by decide +kernel
theorem daN : DAok 16 PN DQN := daCheck_sound 16 PN DQN (by decide +kernel)
theorem nbN : ∀ (p : Nat) (i : FI), PN[p]? = some (Item.ins i) → i.nb = true := nbCheck_sound PN (by decide +kernel)
theorem strN : ∀ (p a k : Nat), PN[p]? = some (Item.ins (FI.str a k)) → k < ORC := strCheck_sound PN (by decide +kernel)


/-- **階乗 `fact 5` の橋を実機まで**: 昇格後の本体 `PN` を実機で走らせると、`x0 = encode (fact 5)` で止まる。
残る仮定は環境(入口の `x31 = 16`・表 `htbl` の配置・`RelX`)だけ。 -/
theorem fact_real (s0 : St) (hs0 : s0.pc = 0) (ea : FSt) (hea : (ea.r 31).toNat = 16) (hpa : ea.pc = 0)
    (htbl : ∀ c, ORC ≤ c → ea.m (16 + (c - 16)) = tblF (kapPhi (PhiMR rbodyN μFN) arN) c)
    (hrel : RelX s0 (toAbs 16 16 16 (prologue 16 ea))) :
    ∃ tb, RHalts 16 16 16 PN (prologue 16 ea) tb ∧
      tb.r 0 = encode (sem2 (PhiMR rbodyN μFN) (fun _ => some (0 : Int)) eMain) := by
  refine body_real_recR_closed novF rbodyN arN tgtN μFN 1 K0N hLive_N
    (by intro o l r h; simp [novF] at h) (by intro o l r h; simp [novF] at h) (by intro id; simp [arN]) P2N
    hb_N (hterm_N _) hP_N (fun _ => some 0) ?_ ?_ 0 0 eMain ?_ ?_ ?_ (het_N _) pN hE_N hF_N hG_N hpsz_N hCR_N hinj_N hmap_N
    s0 hs0 ?_ PN labN DN dacN hD0N 16 16 16 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold WORLD; omega) [] PN okN pvN pvN spN spN (by intro w hw; cases hw) strN DQN daN rfl nbN ea ea hea hea hpa hpa
    (fun _ _ _ => rfl) rfl rfl rfl rfl rfl (fun _ => rfl) htbl hrel (by decide)
  · intro k z hz; simp at hz; subst hz; simp [M]
  · intro k; exact ⟨0, rfl⟩
  · simp [eMain, E.lits2, E.lits, M, clamp]
  · simp [eMain, E.arOk, arN]
  · simp [eMain, E.maxVar]
  · intro k hk; omega

end SirZBody
