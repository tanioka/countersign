/-
Copies.lean — レジスタの写しを減らす段(sign_copy.py)の正しさ。

段の前 P と後 Q の、命令の列どうしを並べて歩く。証明書は「P のここと Q のここが対応する」という節の表で、各節に、
「P のレジスタ a の値と、Q のレジスタ b の値は同じ」と言える対の集まりを書く。
  D : 同じ番号どうし(xn と xn)が、同じとは言えないレジスタの集まり(ビット n が xn)
  X : 番号の違う(か、D に入っている)対 (a, b)
`check` は、節ごとに
  m : 同じ計算を、対になったレジスタから読んで、1 つずつ進める(行き先どうしが、新しい対になる)
  p : P だけ進める(写し・消した計算・飛び)
  q : Q だけ進める(写し・飛び)
が、正しく次の節へ着くことを見る。

`copies_ok`: check が true なら、P が終わる時は Q も同じ終わり方をし、Q が終わる時は P も同じ終わり方をする。その時、終わり方ごとに決めた
「後で読まれるレジスタ」と、ほかの全部の状態(旗・メモリ・sp・外への出力)が同じ。

模型の約束(ここで証明していないこと):
  * 計算は、読むと書いたレジスタと「ほかの全部の状態」だけで決まる、任意の関数とする。何を読み何を書くかの表は copies_validate.py が命令の形から作る
  * 終わり方ごとの、後で読まれるレジスタ: `ret` は x9〜x16 のほか全部、関数の外への飛びは全部、罠(戻らない)は無し
-/
namespace Copies
abbrev W := BitVec 64

/-- 命令。rs は読むレジスタの並び、rd・wr はレジスタの集まり(名前を替えない物) -/
inductive I
  | mov (d s : Nat)                                  -- 写し
  | op (k : Nat) (rs : List Nat) (d : Nat)           -- xd := 計算 k。ほかに何も起こさない
  | act (k : Nat) (rs : List Nat) (rd wr : Nat) (d : Option Nat)      -- 比べ・読み書き・呼びなど。ほかの状態も変える
  | br (k : Nat) (rs : List Nat) (t : Nat)           -- 枝
  | b (t : Nat)
  | hlt (k rd : Nat)                                 -- 終わり方 k。rd は後で読まれるレジスタ
  deriving DecidableEq

structure St (M : Type) where
  r : Nat → W
  m : M

structure Env (M : Type) where
  pu : Nat → List W → M → W
  br : Nat → List W → M → Bool
  ac : Nat → List W → (Nat → W) → M → (Nat → W) × W × M

def restr (s : Nat) (r : Nat → W) : Nat → W := fun n => if s.testBit n then r n else 0
def upd (r : Nat → W) (d : Nat) (v : W) : Nat → W := fun n => if n = d then v else r n
def updM (r : Nat → W) (wr : Nat) (o : Nat → W) : Nat → W := fun n => if wr.testBit n then o n else r n
def updO (r : Nat → W) (d : Option Nat) (v : W) : Nat → W := match d with | some d => upd r d v | none => r

inductive Out (M : Type) | go (pc : Nat) (s : St M) | halt (k : Nat) (s : St M)
variable {M : Type}

def actSt (E : Env M) (k : Nat) (rs : List Nat) (rd wr : Nat) (d : Option Nat) (s : St M) : St M :=
  let o := E.ac k (rs.map s.r) (restr rd s.r) s.m
  ⟨updO (updM s.r wr o.1) d o.2.1, o.2.2⟩

def step (E : Env M) (pc : Nat) (s : St M) : I → Out M
  | .mov d a => .go (pc + 1) { s with r := upd s.r d (s.r a) }
  | .op k rs d => .go (pc + 1) { s with r := upd s.r d (E.pu k (rs.map s.r) s.m) }
  | .act k rs rd wr d => .go (pc + 1) (actSt E k rs rd wr d s)
  | .br k rs t => .go (if E.br k (rs.map s.r) s.m then t else pc + 1) s
  | .b t => .go t s
  | .hlt k _ => .halt k s

/-- 番号で引く表。頭が 0 番、左が 1・3・5…、右が 2・4・6…(Lean の核が速く引けるように、配列でなく木にする) -/
inductive T (α : Type) | nil | node (l : T α) (v : α) (r : T α)
def T.get {α : Type} : T α → Nat → Option α
  | .nil, _ => none
  | .node l v r, i => if i = 0 then some v else if i % 2 = 1 then l.get (i / 2) else r.get (i / 2 - 1)
def T.all {α : Type} (p : α → Bool) : T α → Bool
  | .nil => true
  | .node l v r => p v && l.all p && r.all p
theorem T.all_get {α : Type} {p : α → Bool} {t : T α} (h : t.all p = true) : ∀ {i : Nat} {v : α}, t.get i = some v → p v = true := by
  induction t with
  | nil => intro i v e; cases e
  | node l w r hl hr =>
    simp only [T.all, Bool.and_eq_true] at h
    intro i v e; unfold T.get at e
    split at e
    · simp only [Option.some.injEq] at e; subst e; exact h.1.1
    · split at e
      · exact hl h.1.2 e
      · exact hr h.2 e

/-- n 歩までに終われば、終わり方と、その時の状態 -/
def run (E : Env M) (P : T I) : Nat → Nat → St M → Option (Nat × St M)
  | 0, _, _ => none
  | n + 1, pc, s => match P.get pc with
    | none => none
    | some i => match step E pc s i with
      | .halt k s' => some (k, s')
      | .go pc' s' => run E P n pc' s'

/-! ## 対の集まり -/

structure S where
  D : Nat
  X : List (Nat × Nat)

def bit (d : Nat) : Nat := 1 <<< d
def S.has (e : S) (a b : Nat) : Bool := (a == b && !e.D.testBit a) || e.X.contains (a, b)
def S.R (e : S) (r r' : Nat → W) : Prop := ∀ a b, e.has a b = true → r a = r' b

/-- P が xd を書いた・Q が xd を書いた -/
def S.kp (e : S) (d : Nat) : S := ⟨e.D ||| bit d, e.X.filter fun p => p.1 != d⟩
def S.kq (e : S) (d : Nat) : S := ⟨e.D ||| bit d, e.X.filter fun p => p.2 != d⟩
def S.add (e : S) (l : List (Nat × Nat)) : S := ⟨e.D, l ++ e.X⟩
/-- 両方が、集まり wr のレジスタに同じ値を書いた -/
def S.both (e : S) (wr : Nat) : S := ⟨(e.D ||| wr) ^^^ wr, e.X.filter fun p => !wr.testBit p.1 && !wr.testBit p.2⟩
/-- xa と対になっている Q の側・xb と対になっている P の側 -/
def S.fst (e : S) (a : Nat) : List Nat := (if e.D.testBit a then [] else [a]) ++ (e.X.filter fun p => p.1 == a).map (·.2)
def S.snd (e : S) (b : Nat) : List Nat := (if e.D.testBit b then [] else [b]) ++ (e.X.filter fun p => p.2 == b).map (·.1)

def S.pairs (e : S) : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: l' => e.has a b && e.pairs l l'
  | _, _ => false

def idm (X : List (Nat × Nat)) : Nat := X.foldr (fun p m => if p.1 == p.2 then bit p.1 ||| m else m) 0
/-- 集まり rd のどのレジスタも、同じ番号どうしで同じ -/
def S.ids (e : S) (rd : Nat) : Bool := (rd &&& e.D) ||| idm e.X == idm e.X
def S.sub (e n : S) : Bool := ((e.D ||| n.D) ^^^ n.D) ||| idm e.X == idm e.X && n.X.all fun p => e.has p.1 p.2

/-! ## 節と検査 -/

inductive Rule | m | p | q
  deriving DecidableEq
structure Nd where
  i : Nat
  j : Nat
  D : Nat
  X : List (Nat × Nat)
  fuel : Nat
  rule : Rule
  s1 : Nat
  s2 : Nat
def Nd.s (n : Nd) : S := ⟨n.D, n.X⟩

def lands (N : T Nd) (e i j : Nat) (s : S) (lim : Option Nat) : Bool :=
  match N.get e with
  | none => false
  | some n => n.i == i && n.j == j && s.sub n.s && (match lim with | none => true | some l => decide (n.fuel < l))

def nodeOk (P Q : T I) (N : T Nd) (n : Nd) : Bool :=
  match n.rule with
  | .p => match P.get n.i with
    | some (.b t) => lands N n.s1 t n.j n.s (some n.fuel)
    | some (.mov d a) => lands N n.s1 (n.i + 1) n.j ((n.s.kp d).add ((n.s.fst a).map fun b => (d, b))) (some n.fuel)
    | some (.op _ _ d) => lands N n.s1 (n.i + 1) n.j (n.s.kp d) (some n.fuel)
    | _ => false
  | .q => match Q.get n.j with
    | some (.b t) => lands N n.s1 n.i t n.s (some n.fuel)
    | some (.mov d a) => lands N n.s1 n.i (n.j + 1) ((n.s.kq d).add ((n.s.snd a).map fun b => (b, d))) (some n.fuel)
    | _ => false
  | .m => match P.get n.i, Q.get n.j with
    | some (.op k rs d), some (.op k' rs' d') => k == k' && n.s.pairs rs rs' && lands N n.s1 (n.i + 1) (n.j + 1) (((n.s.kp d).kq d').add [(d, d')]) none
    | some (.act k rs rd wr none), some (.act k' rs' rd' wr' none) => k == k' && n.s.pairs rs rs' && rd == rd' && wr == wr' && n.s.ids rd
        && lands N n.s1 (n.i + 1) (n.j + 1) (n.s.both wr) none
    | some (.act k rs rd wr (some d)), some (.act k' rs' rd' wr' (some d')) => k == k' && n.s.pairs rs rs' && rd == rd' && wr == wr' && n.s.ids rd
        && lands N n.s1 (n.i + 1) (n.j + 1) ((((n.s.both wr).kp d).kq d').add [(d, d')]) none
    | some (.br k rs t), some (.br k' rs' t') => k == k' && n.s.pairs rs rs' && lands N n.s1 t t' n.s none && lands N n.s2 (n.i + 1) (n.j + 1) n.s none
    | some (.hlt k rd), some (.hlt k' rd') => k == k' && rd == rd' && n.s.ids rd
    | _, _ => false

def check (P Q : T I) (N : T Nd) : Bool :=
  N.all (nodeOk P Q N) && match N.get 0 with | some n => n.i == 0 && n.j == 0 && n.D == 0 && n.X.isEmpty | none => false

/-! ## 証明 -/

theorem bit_test (d x : Nat) : (bit d).testBit x = decide (d = x) := by rw [bit, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem has_iff (e : S) (a b : Nat) : e.has a b = true ↔ (a = b ∧ e.D.testBit a = false) ∨ (a, b) ∈ e.X := by
  simp [S.has]

theorem kp_ok {e : S} {r r' : Nat → W} (h : e.R r r') (d : Nat) (v : W) : (e.kp d).R (upd r d v) r' := by
  intro a b hab
  rw [has_iff] at hab
  have hd : a ≠ d ∧ e.has a b = true := by
    rcases hab with ⟨rfl, hD⟩ | hX
    · simp only [S.kp, Nat.testBit_or, Bool.or_eq_false_iff, bit_test, decide_eq_false_iff_not] at hD
      exact ⟨fun h => hD.2 h.symm, (has_iff ..).2 (.inl ⟨rfl, hD.1⟩)⟩
    · simp only [S.kp, List.mem_filter, bne_iff_ne] at hX
      exact ⟨hX.2, (has_iff ..).2 (.inr hX.1)⟩
  simp only [upd, hd.1, ite_false]; exact h a b hd.2

theorem kq_ok {e : S} {r r' : Nat → W} (h : e.R r r') (d : Nat) (v : W) : (e.kq d).R r (upd r' d v) := by
  intro a b hab
  rw [has_iff] at hab
  have hd : b ≠ d ∧ e.has a b = true := by
    rcases hab with ⟨rfl, hD⟩ | hX
    · simp only [S.kq, Nat.testBit_or, Bool.or_eq_false_iff, bit_test, decide_eq_false_iff_not] at hD
      exact ⟨fun h => hD.2 h.symm, (has_iff ..).2 (.inl ⟨rfl, hD.1⟩)⟩
    · simp only [S.kq, List.mem_filter, bne_iff_ne] at hX
      exact ⟨hX.2, (has_iff ..).2 (.inr hX.1)⟩
  simp only [upd, hd.1, ite_false]; exact h a b hd.2

theorem add_ok {e : S} {r r' : Nat → W} (h : e.R r r') {l : List (Nat × Nat)} (hl : ∀ p ∈ l, r p.1 = r' p.2) : (e.add l).R r r' := by
  intro a b hab
  rw [has_iff] at hab
  rcases hab with hD | hX
  · exact h a b ((has_iff ..).2 (.inl hD))
  · rcases List.mem_append.1 hX with h1 | h1
    · exact hl _ h1
    · exact h a b ((has_iff ..).2 (.inr h1))

theorem both_ok {e : S} {r r' : Nat → W} (h : e.R r r') (wr : Nat) (o : Nat → W) : (e.both wr).R (updM r wr o) (updM r' wr o) := by
  intro a b hab
  rw [has_iff] at hab
  rcases hab with ⟨rfl, hD⟩ | hX
  · simp only [updM]; split
    · rfl
    · rename_i hw
      apply h a a; rw [has_iff]; left
      simp only [S.both, Nat.testBit_xor, Nat.testBit_or] at hD
      simp only [Bool.not_eq_true] at hw
      rw [hw] at hD; simpa using hD
  · simp only [S.both, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hX
    simp only [updM, hX.2.1, hX.2.2]; exact h a b ((has_iff ..).2 (.inr hX.1))

theorem fst_ok {e : S} {r r' : Nat → W} (h : e.R r r') {a b : Nat} (hb : b ∈ e.fst a) : r a = r' b := by
  simp only [S.fst, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at hb
  rcases hb with h1 | ⟨⟨x, y⟩, ⟨h1, h2⟩, h3⟩
  · split at h1
    · cases h1
    · rename_i hD; simp only [List.mem_singleton] at h1; subst h1
      exact h _ _ ((has_iff ..).2 (.inl ⟨rfl, by simpa using hD⟩))
  · simp only at h2 h3; subst h2; subst h3; exact h _ _ ((has_iff ..).2 (.inr h1))

theorem snd_ok {e : S} {r r' : Nat → W} (h : e.R r r') {a b : Nat} (ha : a ∈ e.snd b) : r a = r' b := by
  simp only [S.snd, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at ha
  rcases ha with h1 | ⟨⟨x, y⟩, ⟨h1, h2⟩, h3⟩
  · split at h1
    · cases h1
    · rename_i hD; simp only [List.mem_singleton] at h1; subst h1
      exact h _ _ ((has_iff ..).2 (.inl ⟨rfl, by simpa using hD⟩))
  · simp only at h2 h3; subst h2; subst h3; exact h _ _ ((has_iff ..).2 (.inr h1))

theorem pairs_ok {e : S} {r r' : Nat → W} (h : e.R r r') : ∀ {l l' : List Nat}, e.pairs l l' = true → l.map r = l'.map r'
  | [], [], _ => rfl
  | a :: l, b :: l', hp => by
    simp only [S.pairs, Bool.and_eq_true] at hp
    simp only [List.map_cons, h a b hp.1, pairs_ok h hp.2]
  | [], _ :: _, hp => by cases hp
  | _ :: _, [], hp => by cases hp

theorem idm_mem {X : List (Nat × Nat)} {a : Nat} (h : (idm X).testBit a = true) : (a, a) ∈ X := by
  induction X with
  | nil => simp [idm] at h
  | cons p X ih =>
    simp only [idm, List.foldr_cons] at h ih
    split at h
    · rename_i hp; simp only [beq_iff_eq] at hp
      simp only [Nat.testBit_or, Bool.or_eq_true, bit_test, decide_eq_true_eq] at h
      rcases h with h | h
      · obtain ⟨x, y⟩ := p; simp only at hp h; subst hp; subst h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih h)

theorem cover {u v a : Nat} (h : u ||| v = v) (ha : u.testBit a = true) : v.testBit a = true := by
  rw [← h]; simp [ha]

theorem ids_ok {e : S} {r r' : Nat → W} (h : e.R r r') {rd : Nat} (hi : e.ids rd = true) : ∀ x, rd.testBit x = true → r x = r' x := by
  intro x hx
  simp only [S.ids, beq_iff_eq] at hi
  apply h; rw [has_iff]
  cases hD : e.D.testBit x
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (idm_mem (cover hi (by simp [hx, hD])))

theorem sub_ok {e n : S} {r r' : Nat → W} (h : e.R r r') (hs : e.sub n = true) : n.R r r' := by
  simp only [S.sub, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hs
  intro a b hab
  rw [has_iff] at hab
  rcases hab with ⟨rfl, hD⟩ | hX
  · apply h; rw [has_iff]
    cases hE : e.D.testBit a
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (idm_mem (cover hs.1 (by simp [hE, hD])))
  · exact h a b (hs.2 _ hX)

structure Rel (n : Nd) (s t : St M) : Prop where
  r : n.s.R s.r t.r
  m : s.m = t.m

theorem lands_ok {N : T Nd} {e i j : Nat} {z : S} {lim : Option Nat} (h : lands N e i j z lim = true) {s t : St M} (hr : z.R s.r t.r) (hm : s.m = t.m) :
    ∃ n, N.get e = some n ∧ n.i = i ∧ n.j = j ∧ Rel n s t ∧ ∀ l, lim = some l → n.fuel < l := by
  unfold lands at h; split at h
  · cases h
  · rename_i n hn
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨n, hn, h1, h2, ⟨sub_ok hr h3, hm⟩, ?_⟩
    intro l hl; subst hl; simpa using h4

/-- 終わり方 k で終わる時、後で読まれるレジスタと、ほかの全部の状態が同じ -/
def Agree (rd : Nat) (s t : St M) : Prop := (∀ x, rd.testBit x = true → s.r x = t.r x) ∧ s.m = t.m

inductive Adv (E : Env M) (P Q : T I) (N : T Nd) (n : Nd) (s t : St M) : Prop
  | halt (k rd : Nat) (hp : P.get n.i = some (.hlt k rd)) (hq : Q.get n.j = some (.hlt k rd)) (a : Agree rd s t)
  | both (x y : I) (s' t' : St M) (e : Nat) (n' : Nd) (hp : P.get n.i = some x) (hq : Q.get n.j = some y) (hn : N.get e = some n')
      (sp : step E n.i s x = .go n'.i s') (sq : step E n.j t y = .go n'.j t') (h : Rel n' s' t')
  | left (x : I) (s' : St M) (e : Nat) (n' : Nd) (hp : P.get n.i = some x) (hn : N.get e = some n') (sp : step E n.i s x = .go n'.i s') (h : Rel n' s' t) (l : n'.fuel < n.fuel) (hj : n'.j = n.j)
  | right (y : I) (t' : St M) (e : Nat) (n' : Nd) (hq : Q.get n.j = some y) (hn : N.get e = some n') (sq : step E n.j t y = .go n'.j t') (h : Rel n' s t') (l : n'.fuel < n.fuel) (hi : n'.i = n.i)

theorem upd_same (r : Nat → W) (d : Nat) (v : W) : upd r d v d = v := by simp [upd]

theorem adv (E : Env M) {P Q : T I} {N : T Nd} {n : Nd} (h : nodeOk P Q N n = true) {s t : St M} (R : Rel n s t) : Adv E P Q N n s t := by
  obtain ⟨hr, hm⟩ := R
  simp only [nodeOk] at h
  split at h
  · split at h
    · rename_i t' hp
      obtain ⟨n', hn, e1, e2, R', l⟩ := lands_ok h hr hm
      exact .left _ s _ n' hp hn (by simp [step, e1]) R' (l _ rfl) e2
    · rename_i d a hp
      obtain ⟨n', hn, e1, e2, R', l⟩ := lands_ok (s := { s with r := upd s.r d (s.r a) }) (t := t) h
        (add_ok (kp_ok hr d _) (by
          intro p hp
          simp only [List.mem_map] at hp
          obtain ⟨b, hb, hp⟩ := hp
          subst hp; simp only [upd_same]; exact fst_ok hr hb)) hm
      exact .left _ _ _ n' hp hn (by simp [step, e1]) R' (l _ rfl) e2
    · rename_i k rs d hp
      obtain ⟨n', hn, e1, e2, R', l⟩ := lands_ok (s := { s with r := upd s.r d (E.pu k (rs.map s.r) s.m) }) (t := t) h (kp_ok hr d _) hm
      exact .left _ _ _ n' hp hn (by simp [step, e1]) R' (l _ rfl) e2
    · cases h
  · split at h
    · rename_i t' hq
      obtain ⟨n', hn, e1, e2, R', l⟩ := lands_ok h hr hm
      exact .right _ t _ n' hq hn (by simp [step, e2]) R' (l _ rfl) e1
    · rename_i d a hq
      obtain ⟨n', hn, e1, e2, R', l⟩ := lands_ok (s := s) (t := { t with r := upd t.r d (t.r a) }) h
        (add_ok (kq_ok hr d _) (by
          intro p hp
          simp only [List.mem_map] at hp
          obtain ⟨b, hb, hp⟩ := hp
          subst hp; simp only [upd_same]; exact snd_ok hr hb)) hm
      exact .right _ _ _ n' hq hn (by simp [step, e2]) R' (l _ rfl) e1
    · cases h
  · split at h
    · rename_i k rs d k' rs' d' hp hq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hrs⟩, h⟩ := h
      have hv := pairs_ok hr hrs
      obtain ⟨n', hn, e1, e2, R', _⟩ := lands_ok (s := { s with r := upd s.r d (E.pu k (rs.map s.r) s.m) }) (t := { t with r := upd t.r d' (E.pu k (rs'.map t.r) t.m) }) h
        (add_ok (kq_ok (kp_ok hr d _) d' _) (by
          intro p hp; simp only [List.mem_singleton] at hp; subst hp
          simp only [upd_same]; rw [hv, hm])) hm
      exact .both _ _ _ _ _ n' hp hq hn (by simp [step, e1]) (by simp [step, e2]) R'
    · rename_i k rs rd wr k' rs' rd' wr' hp hq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, hrs⟩, rfl⟩, rfl⟩, hi⟩, h⟩ := h
      have hv := pairs_ok hr hrs
      have hd : restr rd s.r = restr rd t.r := by
        funext x; unfold restr; split
        · rename_i hx; exact ids_ok hr hi x hx
        · rfl
      obtain ⟨n', hn, e1, e2, R', _⟩ := lands_ok (s := actSt E k rs rd wr none s) (t := actSt E k rs' rd wr none t) h
        (by simp only [actSt, updO]; rw [hv, hd, hm]; exact both_ok hr wr _) (by simp only [actSt]; rw [hv, hd, hm])
      exact .both _ _ _ _ _ n' hp hq hn (by simp [step, e1]) (by simp [step, e2]) R'
    · rename_i k rs rd wr d k' rs' rd' wr' d' hp hq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, hrs⟩, rfl⟩, rfl⟩, hi⟩, h⟩ := h
      have hv := pairs_ok hr hrs
      have hd : restr rd s.r = restr rd t.r := by
        funext x; unfold restr; split
        · rename_i hx; exact ids_ok hr hi x hx
        · rfl
      obtain ⟨n', hn, e1, e2, R', _⟩ := lands_ok (s := actSt E k rs rd wr (some d) s) (t := actSt E k rs' rd wr (some d') t) h
        (by
          simp only [actSt, updO]; rw [hv, hd, hm]
          refine add_ok (kq_ok (kp_ok (both_ok hr wr _) d _) d' _) ?_
          intro p hp; simp only [List.mem_singleton] at hp; subst hp
          simp only [upd_same]) (by simp only [actSt]; rw [hv, hd, hm])
      exact .both _ _ _ _ _ n' hp hq hn (by simp [step, e1]) (by simp [step, e2]) R'
    · rename_i k rs x k' rs' x' hp hq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, hrs⟩, h1⟩, h2⟩ := h
      have hv := pairs_ok hr hrs
      cases hc : E.br k (rs.map s.r) s.m
      · obtain ⟨n', hn, e1, e2, R', _⟩ := lands_ok h2 hr hm
        exact .both _ _ s t _ n' hp hq hn (by simp [step, e1, hc]) (by simp [step, e2, ← hv, ← hm, hc]) R'
      · obtain ⟨n', hn, e1, e2, R', _⟩ := lands_ok h1 hr hm
        exact .both _ _ s t _ n' hp hq hn (by simp [step, e1, hc]) (by simp [step, e2, ← hv, ← hm, hc]) R'
    · rename_i k rd k' rd' hp hq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hi⟩ := h
      exact .halt k rd hp hq ⟨ids_ok hr hi, hm⟩
    · cases h

/-- 終わり方 k と、その時に読まれるレジスタ rd が、P の終わる所に書いてある -/
def Ends (P : T I) (k : Nat) (s t : St M) : Prop := ∃ i rd, P.get i = some (.hlt k rd) ∧ Agree rd s t

theorem fwd (E : Env M) {P Q : T I} {N : T Nd} (H : N.all (nodeOk P Q N) = true) (c : Nat) :
    ∀ (fl e : Nat) (n : Nd) (s t : St M), N.get e = some n → n.fuel ≤ fl → Rel n s t → ∀ k s', run E P c n.i s = some (k, s') →
      ∃ c' t', run E Q c' n.j t = some (k, t') ∧ Ends P k s' t' := by
  induction c with
  | zero => intro fl e n s t _ _ _ k s' h; cases h
  | succ c ih =>
    intro fl; induction fl with
    | zero =>
      intro e n s t hn hl R k s' h
      cases adv E (T.all_get H hn) R with
      | halt a rd hp hq A => simp only [run, hp, step, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨1, t, by simp [run, hq, step], _, _, hp, A⟩
      | both x y s1 t1 e' n' hp hq hn' sp sq R' =>
        simp only [run, hp, sp] at h
        obtain ⟨c', t', h', A⟩ := ih _ _ n' s1 t1 hn' (Nat.le_refl _) R' k s' h
        exact ⟨c' + 1, t', by simp [run, hq, sq, h'], A⟩
      | left _ _ _ n' _ _ _ _ l => omega
      | right _ _ _ n' _ _ _ _ l => omega
    | succ fl ihf =>
      intro e n s t hn hl R k s' h
      cases adv E (T.all_get H hn) R with
      | halt a rd hp hq A => simp only [run, hp, step, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨1, t, by simp [run, hq, step], _, _, hp, A⟩
      | both x y s1 t1 e' n' hp hq hn' sp sq R' =>
        simp only [run, hp, sp] at h
        obtain ⟨c', t', h', A⟩ := ih _ _ n' s1 t1 hn' (Nat.le_refl _) R' k s' h
        exact ⟨c' + 1, t', by simp [run, hq, sq, h'], A⟩
      | left x s1 e' n' hp hn' sp R' l hj =>
        simp only [run, hp, sp] at h
        obtain ⟨c', t', h', A⟩ := ih _ _ n' s1 t hn' (Nat.le_refl _) R' k s' h
        exact ⟨c', t', by rw [← hj]; exact h', A⟩
      | right y t1 e' n' hq hn' sq R' l hi =>
        obtain ⟨c', t', h', A⟩ := ihf e' n' s t1 hn' (by omega) R' k s' (by rw [hi]; exact h)
        exact ⟨c' + 1, t', by simp [run, hq, sq, h'], A⟩

theorem bwd (E : Env M) {P Q : T I} {N : T Nd} (H : N.all (nodeOk P Q N) = true) (c : Nat) :
    ∀ (fl e : Nat) (n : Nd) (s t : St M), N.get e = some n → n.fuel ≤ fl → Rel n s t → ∀ k t', run E Q c n.j t = some (k, t') →
      ∃ c' s', run E P c' n.i s = some (k, s') ∧ Ends P k s' t' := by
  induction c with
  | zero => intro fl e n s t _ _ _ k s' h; cases h
  | succ c ih =>
    intro fl; induction fl with
    | zero =>
      intro e n s t hn hl R k t' h
      cases adv E (T.all_get H hn) R with
      | halt a rd hp hq A => simp only [run, hq, step, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨1, s, by simp [run, hp, step], _, _, hp, A⟩
      | both x y s1 t1 e' n' hp hq hn' sp sq R' =>
        simp only [run, hq, sq] at h
        obtain ⟨c', s', h', A⟩ := ih _ _ n' s1 t1 hn' (Nat.le_refl _) R' k t' h
        exact ⟨c' + 1, s', by simp [run, hp, sp, h'], A⟩
      | left _ _ _ n' _ _ _ _ l => omega
      | right _ _ _ n' _ _ _ _ l => omega
    | succ fl ihf =>
      intro e n s t hn hl R k t' h
      cases adv E (T.all_get H hn) R with
      | halt a rd hp hq A => simp only [run, hq, step, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨1, s, by simp [run, hp, step], _, _, hp, A⟩
      | both x y s1 t1 e' n' hp hq hn' sp sq R' =>
        simp only [run, hq, sq] at h
        obtain ⟨c', s', h', A⟩ := ih _ _ n' s1 t1 hn' (Nat.le_refl _) R' k t' h
        exact ⟨c' + 1, s', by simp [run, hp, sp, h'], A⟩
      | left x s1 e' n' hp hn' sp R' l hj =>
        obtain ⟨c', s', h', A⟩ := ihf e' n' s1 t hn' (by omega) R' k t' (by rw [hj]; exact h)
        exact ⟨c' + 1, s', by simp [run, hp, sp, h'], A⟩
      | right y t1 e' n' hq hn' sq R' l hi =>
        simp only [run, hq, sq] at h
        obtain ⟨c', s', h', A⟩ := ih _ _ n' s t1 hn' (Nat.le_refl _) R' k t' h
        exact ⟨c', s', by rw [← hi]; exact h', A⟩

/-- 検査を通った段の前 P と後 Q は、どの入口の状態 s からでも、終わるかどうかと終わり方が同じで、後で読まれるレジスタとほかの全部の状態が同じ -/
theorem copies_ok (P Q : T I) (N : T Nd) (h : check P Q N = true) (E : Env M) (s : St M) :
    (∀ c k s', run E P c 0 s = some (k, s') → ∃ c' t', run E Q c' 0 s = some (k, t') ∧ Ends P k s' t') ∧
    (∀ c k t', run E Q c 0 s = some (k, t') → ∃ c' s', run E P c' 0 s = some (k, s') ∧ Ends P k s' t') := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨H, h⟩ := h
  split at h
  · rename_i n hn
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨hi, hj⟩, hD⟩, hX⟩ := h
    have R : Rel n s s := ⟨by intro a b hab; rw [has_iff] at hab; simp [Nd.s, hX] at hab; rw [hab.1], rfl⟩
    constructor
    · intro c k s' hc; rw [← hj]; exact fwd E H c _ _ n s s hn (Nat.le_refl _) R k s' (by rw [hi]; exact hc)
    · intro c k t' hc; rw [← hi]; exact bwd E H c _ _ n s s hn (Nat.le_refl _) R k t' (by rw [hj]; exact hc)
  · cases h

end Copies
#print axioms Copies.copies_ok
