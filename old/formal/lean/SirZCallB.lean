import SirZBody
import SirZCallK
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# B2a: 呼びを 1 歩にまとめた抽象機械と、神託つきの忠実な機械の対応

`I2.bl` が呼び先の本体を走らせて `ret` で戻る一連を、抽象側では「値 `v` が決める 1 歩」`callV v` にまとめる。
`v` は神託 `κ id f`(呼び先が返す x0)。`RelX s f` なら `callV (κ id f) s` と `callK κ id f` は `RelX` で対応する
(呼び先の本物の実行がこの 1 歩の抽象になっていること = 呼び先の契約は B2b/B3 で別に示す)。
-/
namespace SirZBody

/-- 呼びのまとめた 1 歩(`callK` と同じ形): x0〜x18 は `v + 番号`、世界の枠は `v * 31 + 1`、旗は `0` と `0` の比較 -/
def callV (v : SirZAsm.W) (s : St) : St :=
  let t : St := { s with pc := s.pc + 1, r := fun x => if x < 19 then v + BitVec.ofNat 64 x else s.r x }
  ({ t with m := fun k => if k = WORLD then v * BitVec.ofNat 64 31 + 1 else t.m k }).flagsSub 0 0

theorem callV_rel (κ : Nat → FSt → SirZAsm.W) (id : Nat) (s : St) (f : FSt) (h : RelX s f) :
    RelX (callV (κ id f) s) (callK κ id f) ∧ (callV (κ id f) s).pc = s.pc + 1 := by
  obtain ⟨hr, hm, hz, hn, hv⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  all_goals simp [callV, callK, St.flagsSub, FSt.flagsSub, hr, hm, cmpV]


/-- `St` を、神託が見る `FSt` に持ち上げる(神託は x0〜x7 と世界だけを見る) -/
def liftF (s : St) : FSt := { r := s.r, m := s.m, n := s.n, z := s.z, c := false, v := s.v, pc := s.pc }

theorem oracle_agree (κ : Nat → FSt → SirZAsm.W) (hκ : ArgDep κ) (id : Nat) (s : St) (f : FSt) (h : RelX s f) :
    κ id f = κ id (liftF s) :=
  hκ id f (liftF s) (fun i _ => by rw [← h.1]; rfl) (by simp [liftF, ← h.2.1])

/-- 呼びを含む本体の命令: 普通の `I` か、神託で決まる呼び -/
inductive IC
  | base (i : I)
  | call (id : Nat)

def stepIC (κ : Nat → FSt → SirZAsm.W) : IC → St → St
  | .base i, s => step i s
  | .call id, s => callV (κ id (liftF s)) s

/-- 抽象側の 1 歩は、神託つきの忠実な 1 歩に `RelX` で写る(分岐でない命令と呼び) -/
theorem stepIC_sim (κ : Nat → FSt → SirZAsm.W) (hκ : ArgDep κ) (x : IC) (hx : match x with | .base i => nbI i = true | .call _ => True)
    (s : St) (f : FSt) (h : RelX s f) :
    RelX (stepIC κ x s) (fstepK κ (match x with | .base i => emb i | .call id => .call id) f) ∧
    (fstepK κ (match x with | .base i => emb i | .call id => .call id) f).pc = f.pc + 1 := by
  cases x with
  | base i =>
    have := nb_sim i hx s f h
    have hn : ∀ id, emb i ≠ FI.call id := by intro id; cases i <;> simp [emb]
    rw [fstepK_nocall κ _ hn]; exact this
  | call id =>
    have := callV_rel κ id s f h
    have e : stepIC κ (IC.call id) s = callV (κ id f) s := by
      simp only [stepIC]; rw [oracle_agree κ hκ id s f h]
    have e2 : fstepK κ (FI.call id) f = callK κ id f := rfl
    simp only [e, e2]
    exact ⟨this.1, by simp [callK, FSt.flagsSub]⟩

end SirZBody
#print axioms SirZBody.stepIC_sim
