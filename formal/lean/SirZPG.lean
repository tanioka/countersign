import SirZPF
/-!
# 既定の形の、実際の配置の命令列を 1 命令ずつ走らせる機械(SirZPG、2027-01-01)

`SirZPE`〜`SirZPF` の実行 `ex`・`lev` は、冷たい道(溢れ・最小値)を `b.vs` の 1 歩、呼びと輪を「呼び先が終わりまで走った結果」とする大きな歩みだった。
ここでは、関数ごとの命令の並びを実際の置き方に展開し(`text`: 本体・`ret`・冷たい道の塊)、位置を 1 つずつ進める機械(`step1`)で走らせる。

  * 溢れたら関数の後ろの塊へ飛び、終わりの `b` で 2 つ先へ戻る。
  * 呼びは戻り先と枠を積み、末尾の呼びは積まずに飛び、自分への末尾の呼びは本当に本体の頭へ戻る。`ret` で戻り先と枠を降ろす。
  * `flat_ok`・`flat_list`: 表の検査を通ったプログラムでは、この機械で、どの関数も、仕様の答えを置いて戻り先へ着くか、罠 7 に着く(読む所の値がちょうど最小値になる時だけ)。
並びが今の `sign_asm.py` の出力と(冷たい道の置き場所も含めて)同じことは `test_sirzpf_lean.py`。
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SirZP
open SirZT

/-! ## 配置 -/

/-- 置いた後の命令。飛び先の位置は関数の頭から数える -/
inductive T
  | h (x : H)                              -- 本体の命令(冷たい道を除く)
  | bvs (to : Nat)                         -- b.vs 冷たい道の塊
  | c (x : J)                              -- 塊の中の命令
  | bk (to : Nat)                          -- 塊の終わり: b 合流点
  | ret                                    -- フレームを戻して ret

/-- 塊の命令 1 つ。`to` は合流点 -/
def ctT (to : Nat) : J → T
  | .done => .bk to
  | x => .c x
def blkT (to : Nat) (L : List J) : List T := L.map (ctT to)
/-- 本体。`q` は次の塊の位置 -/
def hotT : Nat → List H → List T
  | _, [] => []
  | q, .cold _ g aw :: c => .bvs q :: hotT (q + (coldCode g aw).toList.length) c
  | q, x :: c => .h x :: hotT q c
/-- 後ろに並べる塊。`i` は本体の中の位置。合流点は `b.vs` の 2 つ先 -/
def coldT : Nat → List H → List T
  | _, [] => []
  | i, .cold _ g aw :: c => blkT (i + 2) (coldCode g aw).toList ++ coldT (i + 1) c
  | i, _ :: c => coldT (i + 1) c
/-- 関数の全体: 本体・`ret`・冷たい道 -/
def text (C : List H) : List T := hotT (C.length + 1) C ++ ([.ret] ++ coldT 0 C)

/-! ## 機械 -/

structure Cfg where
  f : Nat                                  -- 今の関数
  i : Nat                                  -- その中の位置
  s : St                                   -- レジスタ・旗と、今の枠
  stk : List (Nat × Nat × (Nat → W))       -- 戻り先(関数と位置)と、戻した時の枠
inductive Out
  | go (c : Cfg)
  | trap                                   -- 罠 7
  | stop                                   -- 命令が無い・戻り先が無い

/-- 命令の並び `code`・新しい枠の中身 `Jk`・本体の頭の位置 `hd` の機械の 1 歩 -/
def step1 (code : Nat → List T) (Jk : St → Nat → W) (hd : Nat → Nat) (c : Cfg) : Out :=
  match (code c.f)[c.i]? with
  | none => .stop
  | some .ret => match c.stk with
      | [] => .stop
      | (g, i, m) :: r => .go ⟨g, i, { c.s with m := m }, r⟩
  | some (.bvs to) => .go ⟨c.f, if c.s.v then to else c.i + 1, c.s, c.stk⟩
  | some (.bk to) => .go ⟨c.f, to, c.s, c.stk⟩
  | some (.c x) => match actJ x c.s with | none => .trap | some (k, t) => .go ⟨c.f, c.i + 1 + k, t, c.stk⟩
  | some (.h x) => match x with
      | .call g => .go ⟨g, 0, { c.s with m := Jk c.s }, (c.f, c.i + 1, c.s.m) :: c.stk⟩
      | .tail g _ => .go ⟨g, 0, { c.s with m := Jk c.s }, c.stk⟩
      | .loop _ => .go ⟨c.f, hd c.f, c.s, c.stk⟩
      | .trapEq => if c.s.z then .trap else .go ⟨c.f, c.i + 1, c.s, c.stk⟩
      | .trapNz r => if c.s.r r = 0 then .go ⟨c.f, c.i + 1, c.s, c.stk⟩ else .trap
      | .cold _ _ _ => .stop
      | .stC k q _ => .go ⟨c.f, c.i + 1, putC k q c.s, c.stk⟩
      | .ldC k _ _ => .go ⟨c.f, c.i + 1, c.s.set 0 (c.s.m (cv k)), c.stk⟩
      | .j x => match actJ x c.s with | none => .trap | some (k, t) => .go ⟨c.f, c.i + 1 + k, t, c.stk⟩

section Mach
variable {code : Nat → List T} {Jk : St → Nat → W} {hd : Nat → Nat}

/-- 何歩かで着く -/
inductive Reach (code : Nat → List T) (Jk : St → Nat → W) (hd : Nat → Nat) : Cfg → Cfg → Prop
  | refl (c : Cfg) : Reach code Jk hd c c
  | step {c d e : Cfg} : step1 code Jk hd c = .go d → Reach code Jk hd d e → Reach code Jk hd c e
/-- 何歩かで罠 7 に着く -/
def Traps (code : Nat → List T) (Jk : St → Nat → W) (hd : Nat → Nat) (c : Cfg) : Prop := ∃ d, Reach code Jk hd c d ∧ step1 code Jk hd d = .trap

theorem Reach.trans {a b c : Cfg} (h1 : Reach code Jk hd a b) (h2 : Reach code Jk hd b c) : Reach code Jk hd a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)
theorem Reach.traps {a b : Cfg} (h1 : Reach code Jk hd a b) (h2 : Traps code Jk hd b) : Traps code Jk hd a := by
  obtain ⟨d, h, t⟩ := h2; exact ⟨d, h1.trans h, t⟩

/-! ## 置き場所 -/

/-- 並び `X` の位置 `p` から `L` がある -/
def At (X : List T) (p : Nat) (L : List T) : Prop := ∀ i, i < L.length → X[p + i]? = L[i]?
theorem At.head {X : List T} {p : Nat} {x : T} {L : List T} (h : At X p (x :: L)) : X[p]? = some x := h 0 (by simp)
theorem At.tail {X : List T} {p : Nat} {x : T} {L : List T} (h : At X p (x :: L)) : At X (p + 1) L := by
  intro i hi; have := h (i + 1) (by simpa using hi); rw [show p + 1 + i = p + (i + 1) by omega, this]; rfl
theorem At.left {X : List T} {p : Nat} {A B : List T} (h : At X p (A ++ B)) : At X p A := by
  intro i hi; rw [h i (by simp; omega), List.getElem?_append_left hi]
theorem At.right {X : List T} {p : Nat} {A B : List T} (h : At X p (A ++ B)) : At X (p + A.length) B := by
  intro i hi; rw [show p + A.length + i = p + (A.length + i) by omega, h (A.length + i) (by simp; omega), List.getElem?_append_right (by omega)]; congr 1; omega

/-! ## 冷たい道の塊 -/

/-- 塊の中の飛び先は塊の中にあり、終わりは必ず `done` -/
def okC : List J → Bool
  | [] => true
  | .done :: c => okC c
  | x :: c => decide (jm x < c.length) && okC c
theorem cold_wf (g : G) (aw : Bool) : okC (coldCode g aw).toList = true ∧ 0 < (coldCode g aw).toList.length := by
  cases g with
  | gen o lw rw => cases o <;> cases lw <;> cases rw <;> cases aw <;> decide
  | _ => cases aw <;> decide

theorem actJ_k {x : J} {s t : St} {k : Nat} (h : actJ x s = some (k, t)) : k ≤ jm x := by
  cases x with
  | i y =>
    cases y <;> simp only [actJ, Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, -⟩ := h <;> simp only [jm] <;>
      first | exact Nat.le_refl _ | exact Nat.zero_le _ | (split <;> omega)
  | cbzT a => simp only [actJ] at h; split at h <;> cases h; exact Nat.zero_le _
  | _ => simp only [actJ, Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, -⟩ := h <;> simp only [jm] <;>
      first | exact Nat.le_refl _ | exact Nat.zero_le _ | (split <;> omega)

/-- 塊は、大きな歩みの `exC` と同じ所へ着く -/
theorem blk_sim {f to : Nat} {K : List (Nat × Nat × (Nat → W))} (L : List J) : ∀ q k s, At (code f) q (blkT to L) → okC L = true → k < L.length →
    match exC L k s with
    | none => Traps code Jk hd ⟨f, q + k, s, K⟩
    | some t => Reach code Jk hd ⟨f, q + k, s, K⟩ ⟨f, to, t, K⟩ := by
  induction L with
  | nil => intro q k s _ _ h; simp at h
  | cons x L ih =>
    intro q k s hA ho hk
    have hA' : At (code f) (q + 1) (blkT to L) := At.tail (by simpa only [blkT, List.map_cons] using hA)
    have hx : (code f)[q]? = some (ctT to x) := At.head (by simpa only [blkT, List.map_cons] using hA)
    have hoL : okC L = true := by
      cases x <;> simp only [okC, Bool.and_eq_true] at ho <;> first | exact ho | exact ho.2
    cases k with
    | succ k =>
      have := ih (q + 1) k s hA' hoL (by simpa using hk)
      rw [show q + (k + 1) = q + 1 + k by omega]; exact this
    | zero =>
      by_cases hd' : x = .done
      · subst hd'
        have : step1 code Jk hd ⟨f, q + 0, s, K⟩ = .go ⟨f, to, s, K⟩ := by simp only [step1, Nat.add_zero, hx, ctT]
        exact .step this (.refl _)
      · have e1 : exC (x :: L) 0 s = match actJ x s with | none => none | some (k, t) => exC L k t := by cases x <;> first | rfl | exact absurd rfl hd'
        have hx' : (code f)[q]? = some (.c x) := by rw [hx]; cases x <;> first | rfl | exact absurd rfl hd'
        have hj : jm x < L.length := by cases x <;> simp only [okC, Bool.and_eq_true, decide_eq_true_eq] at ho <;> first | exact absurd rfl hd' | exact ho.1
        rw [e1]
        cases ha : actJ x s with
        | none => exact ⟨_, .refl _, by simp only [step1, Nat.add_zero, hx', ha]⟩
        | some p =>
          obtain ⟨k, t⟩ := p
          have h1 : step1 code Jk hd ⟨f, q + 0, s, K⟩ = .go ⟨f, q + 1 + k, t, K⟩ := by simp only [step1, Nat.add_zero, hx', ha]
          have := ih (q + 1) k t hA' hoL (by have := actJ_k ha; omega)
          simp only
          cases he : exC L k t with
          | none => rw [he] at this; exact (Reach.step h1 (.refl _)).traps this
          | some u => rw [he] at this; exact .step h1 this

/-! ## 本体 -/

/-- 末尾の呼びと輪の添え書き(残りの命令の数)が正しいか。`a` は並びの後ろに残る数 -/
def Tw (a : Nat) : List H → Bool
  | [] => true
  | .tail _ n :: c | .loop n :: c => decide (n = c.length + a) && Tw a c
  | _ :: c => Tw a c

theorem WPs.skip_inv [Env] {c : List H} {k : Nat} {s : St} {T : Prop} {Q : Nat → St → Prop} (h : WPs c (c.length + k) s T Q) : Q k s := by
  induction c with
  | nil => simpa [WPs] using h
  | cons i c ih => rw [show (i :: c).length + k = (c.length + k) + 1 by simp; omega] at h; exact ih h

theorem WPs.after [Env] (a : List H) {b : List H} {s : St} {T : Prop} {Q : Nat → St → Prop} (h : WPs b 0 s T Q) : WPs (a ++ b) a.length s T Q := by
  induction a with
  | nil => exact h
  | cons i a ih => exact ih

/-- 呼び先(`g` の頭から)が、戻り先へ着くか、罠に着く -/
def SimK (code : Nat → List T) (Jk : St → Nat → W) (hd : Nat → Nat) (E : Env) : Prop := ∀ g s, @Leg E g s →
  match E.K g s with
  | none => ∀ r K, Traps code Jk hd ⟨g, 0, { s with m := Jk s }, r :: K⟩
  | some t => t.m = s.m ∧ ∀ g' i' m' K, Reach code Jk hd ⟨g, 0, { s with m := Jk s }, (g', i', m') :: K⟩ ⟨g', i', { t with m := m' }, K⟩
/-- 関数 `f` の輪(本体の頭から)も -/
def SimL (code : Nat → List T) (Jk : St → Nat → W) (hd : Nat → Nat) (E : Env) (f : Nat) : Prop := ∀ s, @LegL E s →
  match E.L s with
  | none => ∀ r K, Traps code Jk hd ⟨f, hd f, s, r :: K⟩
  | some t => ∀ g' i' m' K, Reach code Jk hd ⟨f, hd f, s, (g', i', m') :: K⟩ ⟨g', i', { t with m := m' }, K⟩

/-- **本体のつなぎ**: 大きな歩みで言えたこと(`WP`)は、置いた後の並びを 1 命令ずつ走らせても言える -/
theorem hot_sim {E : Env} {f : Nat} (hK : SimK code Jk hd E) (hL : SimL code Jk hd E f) {g' i' : Nat} {m' : Nat → W} {K : List (Nat × Nat × (Nat → W))} {T : Prop} {Q : Nat → St → Prop}
    (c : List H) : ∀ i q k s, At (code f) i (hotT q c) → At (code f) q (coldT i c) → Tw 0 c = true → @WPs E c k s T Q →
    (Traps code Jk hd ⟨f, i + k, s, (g', i', m') :: K⟩ ∧ T) ∨
    ∃ k' t, Q k' t ∧ (Reach code Jk hd ⟨f, i + k, s, (g', i', m') :: K⟩ ⟨f, i + c.length + k', t, (g', i', m') :: K⟩ ∨
      Reach code Jk hd ⟨f, i + k, s, (g', i', m') :: K⟩ ⟨g', i', { t with m := m' }, K⟩) := by
  letI := E
  induction c with
  | nil => intro i q k s _ _ _ h; exact Or.inr ⟨k, s, h, Or.inl (by simpa using Reach.refl _)⟩
  | cons x c ih =>
    intro i q k s hh hc ht h
    have tw : Tw 0 c = true := by cases x <;> simp only [Tw, Bool.and_eq_true] at ht <;> first | exact ht | exact ht.2
    -- 残りの並びへ
    have next : ∃ q', At (code f) (i + 1) (hotT q' c) ∧ At (code f) q' (coldT (i + 1) c) := by
      cases x with
      | cold o g aw =>
        refine ⟨_, At.tail hh, ?_⟩
        have := At.right hc; simpa only [blkT, List.length_map] using this
      | _ => exact ⟨q, At.tail hh, hc⟩
    obtain ⟨q', n1, n2⟩ := next
    -- 1 歩(または塊)で進んだ後
    have go : ∀ k2 t, Reach code Jk hd ⟨f, i, s, (g', i', m') :: K⟩ ⟨f, i + 1 + k2, t, (g', i', m') :: K⟩ → @WPs E c k2 t T Q →
        (Traps code Jk hd ⟨f, i + 0, s, (g', i', m') :: K⟩ ∧ T) ∨
        ∃ k' t, Q k' t ∧ (Reach code Jk hd ⟨f, i + 0, s, (g', i', m') :: K⟩ ⟨f, i + (x :: c).length + k', t, (g', i', m') :: K⟩ ∨
          Reach code Jk hd ⟨f, i + 0, s, (g', i', m') :: K⟩ ⟨g', i', { t with m := m' }, K⟩) := by
      intro k2 t hr hw
      rw [Nat.add_zero]
      rcases ih (i + 1) q' k2 t n1 n2 tw hw with ⟨a, b⟩ | ⟨k', u, a, b⟩
      · exact Or.inl ⟨hr.traps a, b⟩
      · refine Or.inr ⟨k', u, a, b.imp (fun b => ?_) (fun b => hr.trans b)⟩
        rw [show i + (x :: c).length + k' = i + 1 + c.length + k' by simp; omega]; exact hr.trans b
    cases k with
    | succ k =>
      rcases ih (i + 1) q' k s n1 n2 tw h with h | ⟨k', t, a, b⟩
      · rw [show i + (k + 1) = i + 1 + k by omega]; exact Or.inl h
      · refine Or.inr ⟨k', t, a, ?_⟩
        rw [show i + (k + 1) = i + 1 + k by omega, show i + (x :: c).length + k' = i + 1 + c.length + k' by simp; omega]; exact b
    | zero =>
      cases x with
      | call g =>
        have hx : (code f)[i]? = some (.h (.call g)) := At.head hh
        obtain ⟨hl, hw⟩ : Leg g s ∧ _ := h
        have hk := hK g s hl
        have h1 : step1 code Jk hd ⟨f, i, s, (g', i', m') :: K⟩ = .go ⟨g, 0, { s with m := Jk s }, (f, i + 1, s.m) :: (g', i', m') :: K⟩ := by simp only [step1, hx]
        cases he : E.K g s with
        | none => rw [he] at hk hw; exact Or.inl ⟨(Reach.step h1 (.refl _)).traps (hk _ _), hw⟩
        | some t =>
          rw [he] at hk hw
          refine go 0 t (.step h1 ?_) hw
          have := hk.2 f (i + 1) s.m ((g', i', m') :: K)
          have e : ({ t with m := s.m } : St) = t := by rw [← hk.1]
          rw [e] at this; exact this
      | tail g n =>
        have hx : (code f)[i]? = some (.h (.tail g n)) := At.head hh
        obtain ⟨hl, hw⟩ : Leg g s ∧ _ := h
        have hk := hK g s hl
        have h1 : step1 code Jk hd ⟨f, i, s, (g', i', m') :: K⟩ = .go ⟨g, 0, { s with m := Jk s }, (g', i', m') :: K⟩ := by simp only [step1, hx]
        simp only [Tw, Bool.and_eq_true, decide_eq_true_eq] at ht
        cases he : E.K g s with
        | none => rw [he] at hk hw; exact Or.inl ⟨(Reach.step h1 (.refl _)).traps (hk _ _), hw⟩
        | some t =>
          rw [he] at hk hw; rw [ht.1] at hw
          exact Or.inr ⟨0, t, WPs.skip_inv hw, Or.inr (.step h1 (hk.2 _ _ _ _))⟩
      | loop n =>
        have hx : (code f)[i]? = some (.h (.loop n)) := At.head hh
        obtain ⟨hl, hw⟩ : LegL s ∧ _ := h
        have hk := hL s hl
        have h1 : step1 code Jk hd ⟨f, i, s, (g', i', m') :: K⟩ = .go ⟨f, hd f, s, (g', i', m') :: K⟩ := by simp only [step1, hx]
        simp only [Tw, Bool.and_eq_true, decide_eq_true_eq] at ht
        cases he : E.L s with
        | none => rw [he] at hk hw; exact Or.inl ⟨(Reach.step h1 (.refl _)).traps (hk _ _), hw⟩
        | some t =>
          rw [he] at hk hw; rw [ht.1] at hw
          exact Or.inr ⟨0, t, WPs.skip_inv hw, Or.inr (.step h1 (hk _ _ _ _))⟩
      | cold o g aw =>
        have hx : (code f)[i]? = some (.bvs q) := At.head hh
        rw [WPs.cons rfl] at h; simp only [actH] at h
        cases hv : s.v
        · rw [hv] at h; simp only [Bool.false_eq_true, ite_false] at h
          refine go 0 s (.step ?_ (.refl _)) h
          simp only [step1, hx, hv, Bool.false_eq_true, ite_false, Nat.add_zero]
        · rw [hv] at h; simp only [ite_true] at h
          have h1 : step1 code Jk hd ⟨f, i, s, (g', i', m') :: K⟩ = .go ⟨f, q, s, (g', i', m') :: K⟩ := by simp only [step1, hx, hv, ite_true]
          have hb := blk_sim (Jk := Jk) (hd := hd) (K := (g', i', m') :: K) (coldCode g aw).toList q 0 s (At.left hc) (cold_wf g aw).1 (cold_wf g aw).2
          rw [Nat.add_zero] at hb
          cases he : exC (coldCode g aw).toList 0 s with
          | none => rw [he] at h hb; exact Or.inl ⟨(Reach.step h1 (.refl _)).traps hb, h⟩
          | some t => rw [he] at h hb; exact go 1 t (.step h1 hb) h
      | trapEq =>
        have hx : (code f)[i]? = some (.h .trapEq) := At.head hh
        rw [WPs.cons rfl] at h; simp only [actH] at h
        cases hz : s.z
        · rw [hz] at h; exact go 0 s (.step (by simp only [step1, hx, hz]; rfl) (.refl _)) h
        · rw [hz] at h; exact Or.inl ⟨⟨_, .refl _, by simp only [step1, Nat.add_zero, hx, hz]; rfl⟩, h⟩
      | trapNz r =>
        have hx : (code f)[i]? = some (.h (.trapNz r)) := At.head hh
        rw [WPs.cons rfl] at h; simp only [actH] at h
        by_cases hz : s.r r = 0
        · rw [ite_eq_left hz] at h; exact go 0 s (.step (by simp only [step1, hx, hz, ite_true, Nat.add_zero]) (.refl _)) h
        · rw [ite_eq_right hz] at h; exact Or.inl ⟨⟨_, .refl _, by simp only [step1, Nat.add_zero, hx, hz, ite_false]⟩, h⟩
      | stC k q e =>
        have hx : (code f)[i]? = some (.h (.stC k q e)) := At.head hh
        exact go 0 _ (.step (by simp only [step1, hx]) (.refl _)) h
      | ldC k q e =>
        have hx : (code f)[i]? = some (.h (.ldC k q e)) := At.head hh
        exact go 0 _ (.step (by simp only [step1, hx]) (.refl _)) h
      | j y =>
        have hx : (code f)[i]? = some (.h (.j y)) := At.head hh
        rw [WPs.cons rfl] at h; simp only [actH] at h
        cases ha : actJ y s with
        | none => rw [ha] at h; exact Or.inl ⟨⟨_, .refl _, by simp only [step1, Nat.add_zero, hx, ha]⟩, h⟩
        | some p => rw [ha] at h; exact go p.1 p.2 (.step (by simp only [step1, hx, ha]) (.refl _)) h
end Mach

/-! ## 添え書きの数 -/

def isTl : H → Bool
  | .tail _ _ | .loop _ => true
  | _ => false
/-- 末尾の呼びも輪も無い並び -/
def NT (c : List H) : Bool := c.all fun x => !isTl x
theorem NT.app {a b : List H} (h1 : NT a = true) (h2 : NT b = true) : NT (a ++ b) = true := by
  simp only [NT, List.all_append, Bool.and_eq_true] at *; exact ⟨h1, h2⟩
theorem NT.tw {c : List H} (h : NT c = true) (a : Nat) : Tw a c = true := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    simp only [NT, List.all_cons, Bool.and_eq_true] at h
    cases x <;> first | exact ih h.2 | (have := h.1; simp [isTl] at this)
theorem Tw.app {a : Nat} (x y : List H) (h1 : Tw (y.length + a) x = true) (h2 : Tw a y = true) : Tw a (x ++ y) = true := by
  induction x with
  | nil => exact h2
  | cons i x ih =>
    cases i <;> simp only [Tw, List.cons_append, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢ <;>
      first | exact ih h1 | (refine ⟨?_, ih h1.2⟩; rw [h1.1]; simp; omega)

theorem passF_nt (aw : Bool) (k : K) (left : Bool) : NT (passF aw k left) = true := by cases aw <;> cases k <;> cases left <;> rfl
theorem core_nt (o : AOp) (kl : K) (aw nz nm big : Bool) (g : G) : NT (core o kl aw nz nm big g) = true := by
  cases o <;> cases kl <;> cases aw <;> cases nz <;> cases nm <;> cases big <;> rfl
theorem blk_nt (src oth fl n : Nat) (pr : Bool) (p : List H) (hp : NT p = true) : NT (blk src oth fl pr p n) = true := by
  unfold blk; refine NT.app rfl (NT.app ?_ (NT.app rfl (NT.app hp rfl))); cases pr <;> rfl
theorem ite_nt {c : Prop} [Decidable c] {a b : List H} (h1 : NT a = true) (h2 : NT b = true) : NT (if c then a else b) = true := by split <;> assumption
theorem tail_nt (o : AOp) (kl kr : K) (ul ur : Bool) (aw nz nm big : Bool) (g : G) : NT (tailP o kl kr ul ur aw nz nm big g) = true := by
  unfold tailP; simp only
  refine NT.app (ite_nt rfl rfl) (NT.app (ite_nt (blk_nt _ _ _ _ _ _ (passF_nt _ _ _)) rfl) (NT.app (ite_nt (blk_nt _ _ _ _ _ _ (passF_nt _ _ _)) rfl) (core_nt _ _ _ _ _ _ _)))
theorem negP_nt (m nm : Bool) : NT (negP m nm) = true := by cases m <;> cases nm <;> rfl

section Nt
variable [Att]
theorem chkA_nt (Γ : Ctx) (base f : Nat) (as : E) : ∀ i d n, NT (chkA Γ base f i d n as) = true := by
  induction as with
  | acons a r _ ih => intro i d n; simp only [chkA]; exact NT.app (ite_nt rfl rfl) (ih _ _ _)
  | _ => intro i d n; rfl
omit [Att] in
theorem loadA_nt (base : Nat) (as : E) : ∀ i d, NT (loadA base i d as) = true := by
  induction as with
  | acons a r _ ih => intro i d; exact NT.app (a := [_]) rfl (ih _ _)
  | _ => intro i d; rfl
omit [Att] in
theorem copyA_nt (base : Nat) (as : E) : ∀ i d, NT (copyA base i d as) = true := by
  induction as with
  | acons a r _ ih => intro i d; exact NT.app rfl (ih _ _)
  | _ => intro i d; rfl
theorem postC_nt (aw : Bool) (f : Nat) (mc : Bool) : NT (postC aw f mc) = true := by
  unfold postC; exact ite_nt (ite_nt rfl rfl) (ite_nt (ite_nt rfl rfl) rfl)
theorem unitC_nt (aw : Bool) (f : Nat) (mc : Bool) : NT (unitC aw f mc) = true := by
  unfold unitC; exact NT.app rfl (NT.app (ite_nt rfl rfl) (ite_nt rfl rfl))
theorem callP_nt (Γ : Ctx) (base : Nat) (aw : Bool) (d f : Nat) (as : E) (A : List H) (h : NT A = true) : NT (callP Γ base aw d f as A) = true := by
  unfold callP preC finC; simp only
  exact NT.app h (NT.app (NT.app (ite_nt rfl rfl) (NT.app (chkA_nt _ _ _ _ _ _ _) (loadA_nt _ _ _ _))) (NT.app rfl (NT.app (postC_nt _ _ _) (ite_nt (NT.app rfl (unitC_nt _ _ _)) rfl))))
theorem unitG_nt (Γ : Ctx) (base d reg n : Nat) (q : Bool) (e : E) : NT (unitG Γ base d reg n q e) = true := by
  unfold unitG; exact ite_nt (ite_nt rfl rfl) rfl
theorem pairG_nt (Γ : Ctx) (base dl dr n : Nat) (ql qr : Bool) (c : CmpOp) (l r : E) : NT (pairG Γ base dl dr n ql qr c l r) = true := by
  unfold pairG; simp only
  exact NT.app rfl (NT.app (ite_nt rfl rfl) (NT.app (unitG_nt _ _ _ _ _ _ _) (NT.app (unitG_nt _ _ _ _ _ _ _) rfl)))
theorem stG_nt (base d : Nat) (q : Bool) : NT (stG base d q) = true := by unfold stG; exact NT.app rfl (ite_nt rfl rfl)
theorem valCmp_nt (Γ : Ctx) (base d dr : Nat) (aw ql qr : Bool) (c : CmpOp) (l r : E) : NT (valCmp Γ base d dr aw ql qr c l r) = true := by
  unfold valCmp; simp only
  exact NT.app (pairG_nt _ _ _ _ _ _ _ _ _ _) (NT.app (NT.app rfl (NT.app (ite_nt rfl (ite_nt rfl rfl)) rfl)) (NT.app rfl (ite_nt rfl rfl)))
theorem presG_nt (base d reg n : Nat) (q : Bool) : NT (presG base d reg n q) = true := by unfold presG; exact ite_nt rfl rfl
theorem nePG_nt (Γ : Ctx) (base dl dr n : Nat) (ql qr : Bool) (l r : E) : NT (nePG Γ base dl dr n ql qr l r) = true := by
  unfold nePG; simp only
  exact NT.app rfl (NT.app (ite_nt rfl rfl)
    (NT.app (ite_nt (NT.app (presG_nt _ _ _ _ _) (NT.app (unitG_nt _ _ _ _ _ _ _) rfl)) rfl) (NT.app (unitG_nt _ _ _ _ _ _ _) rfl)))
theorem valNe_nt (Γ : Ctx) (base d dr : Nat) (aw ql qr : Bool) (l r : E) : NT (valNe Γ base d dr aw ql qr l r) = true := by
  unfold valNe; simp only
  exact NT.app (nePG_nt _ _ _ _ _ _ _ _ _) (NT.app (NT.app rfl (NT.app (ite_nt (ite_nt rfl rfl) rfl) (NT.app (ite_nt rfl (ite_nt rfl rfl)) rfl))) (NT.app rfl (ite_nt rfl rfl)))
theorem tailV_nt (Γ : Ctx) (aw g : Bool) (e : E) : NT (tailV Γ aw g e) = true := by
  unfold tailV; exact ite_nt (ite_nt rfl (by unfold markE; split <;> rfl)) (ite_nt rfl rfl)
theorem selT_nt (q aw : Bool) (n : Nat) : NT (selT q aw n) = true := by cases q <;> cases aw <;> rfl
theorem altT_nt (q : Bool) (n : Nat) : NT (altT q n) = true := by cases q <;> rfl
theorem cseM_nt (Γ : Ctx) (e : E) (aw : Bool) : NT (cseM aw (markE Γ e)) = true := by
  unfold cseM; exact ite_nt (by unfold markE; split <;> rfl) rfl
theorem compB_nt (Γ : Ctx) (base : Nat) (e : E) : (∀ aw d, NT (compP Γ base aw d e) = true) ∧ (∀ f i d n, NT (compA Γ base f i d n e) = true) := by
  induction e with
  | neg a ih =>
    refine ⟨fun aw d => ?_, fun _ _ _ _ => rfl⟩
    by_cases hl : ∃ n, a = .lit n
    · obtain ⟨n, rfl⟩ := hl; rfl
    · rw [compP_neg Γ base aw d (fun n hn => hl ⟨n, hn⟩)]; exact NT.app (ih.1 _ _) (ite_nt rfl (negP_nt _ _))
  | op o l r ihl ihr =>
    refine ⟨fun aw d => ?_, fun _ _ _ _ => rfl⟩
    simp only [compP]
    refine ite_nt (NT.app (NT.app (ihl.1 _ _) rfl) (tail_nt _ _ _ _ _ _ _ _ _ _)) ?_
    exact NT.app (NT.app (NT.app (NT.app (NT.app (NT.app (ihl.1 _ _) rfl) (ite_nt (ite_nt rfl rfl) rfl)) (ihr.1 _ _)) rfl) (ite_nt rfl rfl)) (tail_nt _ _ _ _ _ _ _ _ _ _)
  | cmp c l r ihl ihr =>
    refine ⟨fun aw d => ?_, fun _ _ _ _ => rfl⟩
    simp only [compP]
    exact NT.app (ite_nt rfl (NT.app (ihl.1 _ _) (stG_nt _ _ _))) (NT.app (ite_nt rfl (NT.app (ihr.1 _ _) (stG_nt _ _ _))) (valCmp_nt _ _ _ _ _ _ _ _ _ _))
  | neV l r ihl ihr =>
    refine ⟨fun aw d => ?_, fun _ _ _ _ => rfl⟩
    simp only [compP]
    exact NT.app (ite_nt rfl (NT.app (ihl.1 _ _) (stG_nt _ _ _))) (NT.app (ite_nt rfl (NT.app (ihr.1 _ _) (stG_nt _ _ _))) (valNe_nt _ _ _ _ _ _ _ _ _))
  | ch3 c1 c2 a b e iha ihb ihe =>
    refine ⟨fun aw d => ?_, fun _ _ _ _ => rfl⟩
    simp only [compP]
    exact NT.app (ite_nt rfl (NT.app (iha.1 _ _) (stG_nt _ _ _))) (NT.app (ite_nt rfl (NT.app (ihb.1 _ _) (stG_nt _ _ _)))
      (NT.app (pairG_nt _ _ _ _ _ _ _ _ _ _) (NT.app (ite_nt rfl (NT.app (ihe.1 _ _) (stG_nt _ _ _))) (valCmp_nt _ _ _ _ _ _ _ _ _ _))))
  | sel c v ihc ihv =>
    refine ⟨fun aw d => ?_, fun _ _ _ _ => rfl⟩
    simp only [compP]
    exact NT.app (ihc.1 _ _) (NT.app (ite_nt (selT_nt _ _ _) rfl) (NT.app (ihv.1 _ _) (tailV_nt _ _ _ _)))
  | alt a b iha ihb =>
    refine ⟨fun aw d => ?_, fun _ _ _ _ => rfl⟩
    simp only [compP]
    exact NT.app (iha.1 _ _) (ite_nt (NT.app (altT_nt _ _) (NT.app (ihb.1 _ _) (tailV_nt _ _ _ _))) (tailV_nt _ _ _ _))
  | sh k q e ih =>
    refine ⟨fun aw d => ?_, fun _ _ _ _ => rfl⟩
    simp only [compP]
    exact ite_nt (ih.1 _ _) (NT.app (ih.1 _ _) (ite_nt (NT.app rfl (ite_nt rfl rfl)) (NT.app rfl (cseM_nt Γ e aw))))
  | rf k q e ih =>
    refine ⟨fun aw d => ?_, fun _ _ _ _ => rfl⟩
    simp only [compP]
    exact ite_nt (NT.app rfl (ite_nt rfl rfl)) (NT.app rfl (cseM_nt Γ e aw))
  | callN f as ih => exact ⟨fun aw d => by simp only [compP]; exact callP_nt _ _ _ _ _ _ _ (ih.2 _ _ _ _), fun _ _ _ _ => rfl⟩
  | acons a r iha ihr =>
    refine ⟨fun aw d => rfl, fun f i d n => ?_⟩
    simp only [compA]
    exact NT.app (ite_nt rfl (NT.app (iha.1 _ _) (NT.app rfl (ite_nt rfl rfl)))) (ihr.2 _ _ _ _)
  | _ => exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem opdC_nt (Γ : Ctx) (base d : Nat) (e : E) : NT (opdC Γ base d e) = true := by
  unfold opdC opdG; exact ite_nt rfl (NT.app ((compB_nt _ _ _).1 _ _) (stG_nt _ _ _))
theorem unitB_nt (Γ : Ctx) (base d reg n : Nat) (e : E) : NT (unitB Γ base d reg n e) = true := unitG_nt _ _ _ _ _ _ _
theorem pairC_nt (Γ : Ctx) (base dl dr n : Nat) (c : CmpOp) (l r : E) : NT (pairC Γ base dl dr n c l r) = true := pairG_nt _ _ _ _ _ _ _ _ _ _
theorem cmpC_nt (Γ : Ctx) (base d n : Nat) (c : CmpOp) (l r : E) : NT (cmpC Γ base d n c l r) = true := by
  unfold cmpC; exact NT.app (opdC_nt _ _ _ _) (NT.app (opdC_nt _ _ _ _) (pairC_nt _ _ _ _ _ _ _ _))
theorem chC_nt (Γ : Ctx) (base n : Nat) (xs : List (CmpOp × E)) : ∀ dp d p, NT (chC Γ base n dp d p xs) = true := by
  induction xs with
  | nil => intro dp d p; rfl
  | cons x xs ih => intro dp d p; simp only [chC]; exact NT.app (opdC_nt _ _ _ _) (NT.app (pairC_nt _ _ _ _ _ _ _ _) (ih _ _ _))
theorem neC_nt (Γ : Ctx) (base d n : Nat) (l r : E) : NT (neC Γ base d n l r) = true := by
  unfold neC; exact NT.app (opdC_nt _ _ _ _) (NT.app (opdC_nt _ _ _ _) (nePG_nt _ _ _ _ _ _ _ _ _))
theorem valC_nt (Γ : Ctx) (base d n : Nat) (e : E) : NT (valC Γ base d n e) = true := by
  unfold valC; exact NT.app ((compB_nt _ _ _).1 _ _) (ite_nt rfl (ite_nt rfl rfl))
theorem compQ_nt (Γ : Ctx) (base d : Nat) (c : Cn) : ∀ n, NT (compQ Γ base d n c) = true := by
  induction c with
  | val e => intro n; cases e with
    | cmp c l r => simp only [compQ]; exact ite_nt (cmpC_nt _ _ _ _ _ _ _) (cmpC_nt _ _ _ _ _ _ _)
    | _ => exact valC_nt _ _ _ _ _
  | ne l r => intro n; exact neC_nt _ _ _ _ _ _
  | ch l xs => intro n; simp only [compQ]; exact NT.app (opdC_nt _ _ _ _) (chC_nt _ _ _ _ _ _ _)
  | and a b iha ihb => intro n; simp only [compQ]; exact NT.app (iha _) (ihb _)
  | or a b iha ihb => intro n; simp only [compQ]; exact NT.app (iha _) (NT.app rfl (ihb _))
theorem unitT_nt : NT unitT = true := by unfold unitT; exact NT.app rfl (ite_nt rfl rfl)
theorem compT_tw (Γ : Ctx) (base d n f : Nat) (as : E) : Tw n (compT Γ base d n f as) = true := by
  unfold compT; simp only
  have hnU : NT (if anyU Γ f 0 as = true then unitT else []) = true := ite_nt unitT_nt rfl
  generalize (if anyU Γ f 0 as = true then unitT else [] : List H) = U at hnU ⊢
  refine Tw.app _ _ (NT.tw ((compB_nt _ _ _).2 _ _ _ _) _) (Tw.app _ _ (NT.tw (NT.app (ite_nt rfl rfl) (chkA_nt _ _ _ _ _ _ _)) _) (Tw.app _ _ ?_ (NT.tw hnU _)))
  by_cases hf : f = Att.slf
  · rw [ite_eq_left hf]; refine Tw.app _ _ (NT.tw (copyA_nt _ _ _ _) _) ?_
    show (decide _ && true) = true
    rw [Bool.and_true]; exact decide_eq_true (by simp)
  · rw [ite_eq_right hf]; refine Tw.app _ _ (NT.tw (loadA_nt _ _ _ _) _) ?_
    show (decide _ && true) = true
    rw [Bool.and_true]; exact decide_eq_true (by simp)
theorem lfT_tw (Γ : Ctx) (base d n : Nat) (a : Bool) (e : E) : Tw n (lfT Γ base d n a e) = true := by
  cases e with
  | callN f as =>
    simp only [lfT]; split
    · exact compT_tw _ _ _ _ _ _
    · exact NT.tw ((compB_nt _ _ _).1 _ _) _
  | _ => exact NT.tw ((compB_nt _ _ _).1 _ _) _
theorem mkV_nt (Γ : Ctx) (aw : Bool) (e : E) : NT (mkV Γ aw e) = true := by
  unfold mkV; split
  · split <;> rfl
  · rfl
theorem selU_nt (q a : Bool) (n : Nat) : NT (selU q a n) = true := by cases q <;> cases a <;> rfl
theorem orS_nt (q : Bool) (n : Nat) : NT (orS q n) = true := by cases q <;> rfl
/-- 選ばれた側 -/
theorem side_tw {Γ : Ctx} {base d n : Nat} {a : Bool} {e : E} (h : ∀ n a, Tw n (tB (lfT Γ base d) Γ base d n a e) = true) :
    Tw n (tB (lfT Γ base d) Γ base d ((mkV Γ a e).length + n) (a && imay Γ e) e ++ mkV Γ a e) = true := Tw.app _ _ (h _ _) (NT.tw (mkV_nt _ _ _) _)
theorem tB_tw (Γ : Ctx) (base d : Nat) : ∀ (e : E) (n : Nat) (a : Bool), Tw n (tB (lfT Γ base d) Γ base d n a e) = true
  | .sel c v, n, a => by
    simp only [tB]
    exact Tw.app _ _ (NT.tw ((compB_nt _ _ _).1 _ _) _) (Tw.app _ _ (NT.tw (ite_nt (selU_nt _ _ _) rfl) _) (side_tw (tB_tw Γ base d v)))
  | .alt x b, n, a => by
    have hb := side_tw (n := n) (a := a) (tB_tw Γ base d b)
    have gen : Tw n (compP Γ base (a && imay Γ x) d x ++ (mkV Γ a x ++ (if mu Γ x then altT (a && imay Γ x) (tB (lfT Γ base d) Γ base d ((mkV Γ a b).length + n) (a && imay Γ b) b ++ mkV Γ a b).length ++
        (tB (lfT Γ base d) Γ base d ((mkV Γ a b).length + n) (a && imay Γ b) b ++ mkV Γ a b) else []))) = true := by
      refine Tw.app _ _ (NT.tw ((compB_nt _ _ _).1 _ _) _) (Tw.app _ _ (NT.tw (mkV_nt _ _ _) _) ?_)
      split
      · exact Tw.app _ _ (NT.tw (altT_nt _ _) _) hb
      · rfl
    cases x with
    | sel c v =>
      simp only [tB]; split
      · exact gen
      · generalize hB : tB (lfT Γ base d) Γ base d ((mkV Γ a b).length + n) (a && imay Γ b) b ++ mkV Γ a b = B at hb
        refine Tw.app _ _ (NT.tw ((compB_nt _ _ _).1 _ _) _) (Tw.app _ _ (NT.tw (ite_nt (orS_nt _ _) rfl) _) (Tw.app _ _ ?_ (Tw.app _ _ rfl hb)))
        have := side_tw (n := B.length + 1 + n) (a := a) (tB_tw Γ base d v)
        rwa [show ([h (.b (B.length + 1))] ++ B).length + n = B.length + 1 + n by simp]
    | _ => exact gen
  | .sh _ _ _, _, _ | .rf _ _ _, _, _ | .lit _, _, _ | .var _, _, _ | .neg _, _, _ | .op _ _ _, _, _ | .cmp _ _ _, _, _ | .neV _ _, _, _ | .ch3 _ _ _ _ _, _, _ | .callN _ _, _, _ | .anil, _, _ | .acons _ _, _, _ => lfT_tw _ _ _ _ _ _
theorem compVT_tw (Γ : Ctx) (base d n : Nat) (aw : Bool) (e : E) : Tw n (compVT Γ base d n aw e) = true := side_tw (tB_tw Γ base d e)
theorem compWT_tw (base d : Nat) (R : Rows) : ∀ (n : Nat) (aw : Bool) (Γ : Ctx), Tw n (compWT base d n aw Γ R) = true := by
  induction R with
  | nil => intro n aw Γ; exact NT.tw (NT.app rfl (NT.app (ite_nt rfl rfl) (ite_nt rfl rfl))) _
  | dflt e => intro n aw Γ; exact compVT_tw _ _ _ _ _ _
  | row c v rest iv ih =>
    intro n aw Γ; simp only [compWT]
    have hS : NT (if (aw && !imayV (cuP Γ c true) v) = true then [H.j (markV (cuP Γ c true) v)] else []) = true := ite_nt (by unfold markV; split <;> rfl) rfl
    refine Tw.app _ _ (NT.tw (compQ_nt _ _ _ _ _) _) (Tw.app _ _ (Tw.app _ _ ?_ (NT.tw hS _)) (Tw.app _ _ rfl (ih _ _ _)))
    have := iv ((if (aw && !imayV (cuP Γ c true) v) = true then [H.j (markV (cuP Γ c true) v)] else []).length + ((compWT base d n aw (cuP Γ c false) rest).length + 1 + n)) (aw && imayV (cuP Γ c true) v) (cuP Γ c true)
    rwa [show ([h (.b ((compWT base d n aw (cuP Γ c false) rest).length + 1))] ++ compWT base d n aw (cuP Γ c false) rest).length + n = (compWT base d n aw (cuP Γ c false) rest).length + 1 + n by simp]
end Nt

/-! ## 関数の全体 -/

theorem hotT_len (C : List H) : ∀ q, (hotT q C).length = C.length := by
  induction C with
  | nil => intro q; rfl
  | cons x C ih => intro q; cases x <;> simp only [hotT, List.length_cons, ih]

/-- 関数 `f` の全体の並び: 仮引数を枠へ置く所から -/
def fnH (A : Att) (P : Prog) (f : Nat) : List H := prolog (P.ar f) ++ codeF A P f
def codeT (A : Att) (P : Prog) (f : Nat) : List T := text (fnH A P f)

theorem prolog_len (n : Nat) : (prolog n).length = n := by simp [prolog]
theorem prolog_nt (n : Nat) : NT (prolog n) = true := by
  simp only [NT, prolog, List.all_eq_true]; intro x hx; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; rfl
theorem fnH_tw (A : Att) (P : Prog) (f : Nat) : Tw 0 (fnH A P f) = true :=
  Tw.app _ _ (NT.tw (prolog_nt _) _) (@compWT_tw (attF A f) _ _ _ _ _ _)

/-- 関数の本体の実行(大きな歩み)。呼びが約束の中にあることを残した形 -/
theorem body_wp {A : Att} {P : Prog} {J : St → Nat → W} {rg' : Nat → Option (Int × Int)} (hT : Tab A P rg') (n g : Nat) {vs : List Int} {s : St}
    (hl : vs.length = P.ar g) (hv : ∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) (hG : GSP (P.ar g) (argM vs) (P.G g)) (hw : @wfR (lev A P J n g) (P.ar g) (argM vs) (P.R g))
    (hs : ∀ i (h : i < vs.length), (s.m i).toInt = vs[i]) : @WP (lev A P J n g) (codeF A P g) 0 s True (fun k _ => k = 0) := by
  letI := attF A g; letI := lev A P J n g; haveI := (lev_ok (J := J) hT n g).2.1
  have hm : ∀ i, i < P.ar g → s.m i = argM vs i := fun i hi => argM_eq hv hs i (by omega)
  exact WP.mono (compWT_ok (lev_ok (J := J) hT n g).2.2 (P.R g) 0 0 (rootAwR (P.G g) (P.R g)) true (P.G g) s (hG.congr hm) (wfR_congr hw hm)
    (hT.ck g)) (fun _ => trivial) (fun _ _ h => h.elim (·.1) (·.1))

/-- 位置 `k`(頭か、本体の頭)から、戻り先か罠まで -/
theorem fn_sim {A : Att} {P : Prog} {J : St → Nat → W} {n f k : Nat} {s : St} (hK : SimK (codeT A P) J P.ar (lev A P J n f)) (hL : SimL (codeT A P) J P.ar (lev A P J n f) f)
    (h : @WPs (lev A P J n f) (fnH A P f) k s True (fun k _ => k = 0)) :
    match @ex (lev A P J n f) (fnH A P f) k s with
    | none => ∀ r K, Traps (codeT A P) J P.ar ⟨f, k, s, r :: K⟩
    | some (_, t) => ∀ g' i' m' K, Reach (codeT A P) J P.ar ⟨f, k, s, (g', i', m') :: K⟩ ⟨g', i', { t with m := m' }, K⟩ := by
  have hX : At (codeT A P f) 0 (text (fnH A P f)) := fun i _ => by rw [Nat.zero_add]; rfl
  have hh : At (codeT A P f) 0 (hotT ((fnH A P f).length + 1) (fnH A P f)) := At.left hX
  have hr := At.right hX
  rw [hotT_len, Nat.zero_add] at hr
  have hret : (codeT A P f)[(fnH A P f).length]? = some .ret := At.head (At.left hr)
  have hc : At (codeT A P f) ((fnH A P f).length + 1) (coldT 0 (fnH A P f)) := At.right hr
  have h' := @WPs.self (lev A P J n f) _ _ _ _ _ h
  have main := fun g' i' m' K => hot_sim (g' := g') (i' := i') (m' := m') (K := K) hK hL (fnH A P f) 0 _ k s hh hc (fnH_tw A P f) h'
  simp only [Nat.zero_add] at main
  cases he : @ex (lev A P J n f) (fnH A P f) k s with
  | none =>
    intro r K; obtain ⟨g', i', m'⟩ := r
    rcases main g' i' m' K with ⟨a, -⟩ | ⟨k', t, a, -⟩
    · exact a
    · rw [he] at a; cases a.1
  | some p =>
    obtain ⟨k0, t⟩ := p; intro g' i' m' K
    rcases main g' i' m' K with ⟨-, a⟩ | ⟨k', u, a, b⟩
    · rw [he] at a; cases a.1
    · rw [he] at a; obtain ⟨a1, rfl⟩ := a; cases a1
      rcases b with b | b
      · exact b.trans (.step (by simp only [step1, Nat.add_zero, hret]) (.refl _))
      · exact b

/-- どの深さでも、大きな歩みの呼びと輪は、1 命令ずつの機械でも同じ所に着く -/
theorem lev_sim {A : Att} {P : Prog} {J : St → Nat → W} {rg' : Nat → Option (Int × Int)} (hT : Tab A P rg') (n : Nat) : ∀ f,
    SimK (codeT A P) J P.ar (lev A P J n f) ∧ SimL (codeT A P) J P.ar (lev A P J n f) f := by
  induction n with
  | zero => intro f; exact ⟨fun g s h => by obtain ⟨_, h, -⟩ := h; exact False.elim h, fun s h => by obtain ⟨_, h, -⟩ := h; exact False.elim h⟩
  | succ n ih =>
    intro f
    refine ⟨fun g s hl => ?_, fun s hl => ?_⟩
    · obtain ⟨vs, hd, hr⟩ := hl
      obtain ⟨hl, hv, hG, hw⟩ : _ ∧ _ ∧ _ ∧ @wfR (lev A P J n g) _ _ _ := hd
      have h : @WP (lev A P J n g) (fnH A P g) 0 { s with m := J s } True (fun k _ => k = 0) := by
        letI := lev A P J n g
        apply WP.append
        refine WP.mono (prolog_ok (P.ar g) { s with m := J s }) False.elim ?_
        rintro k t ⟨rfl, -, t1, -⟩
        exact body_wp hT n g hl hv hG hw (fun i hi => by rw [t1 i (by omega)]; exact hr i hi)
      have hs := fn_sim (ih g).1 (ih g).2 (@WP.lift (lev A P J n g) (P.ar g) (hT.cb g) (lev_m n g) _ _ _ _ _ _ (hT.cs g) (@atD_nil (lev A P J n g) _ _) h)
      show match (match @ex (lev A P J n g) (fnH A P g) 0 { s with m := J s } with | none => none | some (_, t) => some { t with m := s.m }) with
        | none => _ | some t => _
      cases he : @ex (lev A P J n g) (fnH A P g) 0 { s with m := J s } with
      | none => rw [he] at hs; exact hs
      | some p => rw [he] at hs; exact ⟨rfl, hs⟩
    · obtain ⟨vs, hd, hr⟩ := hl
      obtain ⟨hl, hv, hG, hw⟩ : _ ∧ _ ∧ _ ∧ @wfR (lev A P J n f) _ _ _ := hd
      have hb := @WP.lift (lev A P J n f) (P.ar f) (hT.cb f) (lev_m n f) _ _ _ _ _ _ (hT.cs' f) (@atD_nil (lev A P J n f) _ _) (body_wp (J := J) hT n f hl hv hG hw hr)
      have h : @WPs (lev A P J n f) (fnH A P f) (P.ar f) s True (fun k _ => k = 0) := by
        have := @WPs.after (lev A P J n f) (prolog (P.ar f)) _ _ _ _ hb
        rw [prolog_len] at this; exact this
      have hs := fn_sim (ih f).1 (ih f).2 h
      have e : @ex (lev A P J n f) (fnH A P f) (P.ar f) s = @ex (lev A P J n f) (codeF A P f) 0 s := by
        have := @ex_skip (lev A P J n f) (prolog (P.ar f)) 0 s
        rw [prolog_len, Nat.add_zero] at this
        simp only [fnH]; rw [@ex_append (lev A P J n f), this]
      rw [e] at hs
      show match (match @ex (lev A P J n f) (codeF A P f) 0 s with | none => none | some (_, t) => some t) with
        | none => _ | some t => _
      cases he : @ex (lev A P J n f) (codeF A P f) 0 s with
      | none => rw [he] at hs; exact hs
      | some p => rw [he] at hs; exact hs

/-- **実際の配置で**: 表の検査を通ったプログラムでは、どの関数も、止まる実引数(仮引数の範囲の中)をレジスタに置いて頭から走らせれば、
戻り先へ着いて、枠は元のまま・答えは約束の読み方で仕様どおりか、罠 7 に着く。罠に着くのは、読む所の演算か呼びの答えがちょうど最小値になる時だけ -/
theorem flat_ok {A : Att} {P : Prog} (J : St → Nat → W) {rg' : Nat → Option (Int × Int)} (hT : Tab A P rg') (hC : Calls A P rg') (n f : Nat) (vs : List Int) (s : St)
    (hd : (spec P n).Dom f vs) (hG : GSP (P.ar f) (argM vs) (P.G f)) (hs : ∀ i (h : i < vs.length), (s.r i).toInt = vs[i]) (g' i' : Nat) (m' : Nat → W) (K : List (Nat × Nat × (Nat → W))) :
    (Traps (codeT A P) J P.ar ⟨f, 0, { s with m := J s }, (g', i', m') :: K⟩ ∧ (spec P n).Bad f vs) ∨
    ∃ t : St, Reach (codeT A P) J P.ar ⟨f, 0, { s with m := J s }, (g', i', m') :: K⟩ ⟨g', i', { t with m := m' }, K⟩ ∧ @AnsK A f ((spec P n).Φ f vs) (t.r 0) (t.r 17) := by
  have h1 := run_ok J hT hC n f vs s hd hG hs
  have h2 := (lev_sim (J := J) hT n f).1 f s ⟨vs, dom_of_spec hT hC n f f vs hd hG, hs⟩
  cases he : (lev A P J n f).K f s with
  | none => rw [he] at h1 h2; exact Or.inl ⟨h2 _ _, h1⟩
  | some t => rw [he] at h1 h2; exact Or.inr ⟨t, h2.2 _ _ _ _, h1.2⟩
theorem flat_list {L : List Fn} (h1 : chkTab L = true) (h2 : chkCalls L = true) (J : St → Nat → W) (n f : Nat) (vs : List Int) (s : St)
    (hd : (spec (progOf L) n).Dom f vs) (hG : GSP (fnAt L f).ar (argM vs) ((progOf L).G f)) (hs : ∀ i (h : i < vs.length), (s.r i).toInt = vs[i]) (g' i' : Nat) (m' : Nat → W) (K : List (Nat × Nat × (Nat → W))) :
    (Traps (codeT (attOf L) (progOf L)) J (progOf L).ar ⟨f, 0, { s with m := J s }, (g', i', m') :: K⟩ ∧ (spec (progOf L) n).Bad f vs) ∨
    ∃ t : St, Reach (codeT (attOf L) (progOf L)) J (progOf L).ar ⟨f, 0, { s with m := J s }, (g', i', m') :: K⟩ ⟨g', i', { t with m := m' }, K⟩ ∧
      @AnsK (attOf L) f ((spec (progOf L) n).Φ f vs) (t.r 0) (t.r 17) :=
  flat_ok J (tab_of h1) (calls_of h2) n f vs s hd hG hs g' i' m' K

end SirZP
