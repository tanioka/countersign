/-
Thread.lean — 道ごとに分かっている事で、`!_` かの確かめを飛ばす段(sign_thread.py)の正しさ。

段の前 P と後 Q の、命令の列どうしを並べて歩く。証明書は「P のここと Q のここが対応する」という節の表で、各節に
  D  : 食い違っていてもよいレジスタ(x9〜x16 の中だけ。消した字面の行き先)
  fd : 旗が食い違っていてもよいか(比べを消した後)
  K・F : P の側で分かっている事(レジスタが字面 v、または最小値でない。旗が何の比べの物か)
を書く。`check` は、節ごとに「同じ命令を 1 つずつ進める(m)」「P だけ進める(p。結果の決まった比べと枝・要らない字面・飛び)」「Q だけ進める(q。飛び)」が
正しく次の節へ着くことを見る。

`thread_ok`: check が true なら、P が終わる時は Q も同じ終わり方をし、Q が終わる時は P も同じ終わり方をする。その時、x9〜x16 のほかのレジスタと、
ほかの全部の状態(メモリ・sp・外への出力)が同じ。

模型の約束(ここで証明していないこと):
  * 名前だけの命令(pur・br・act)は、読むと書いたレジスタ(と旗・ほかの状態)だけで決まる、任意の関数とする。何を読み何を書くかは thread_validate.py が命令の形から作る
  * 呼び(bl)は x9〜x16 と旗を読まない。関数の外へ出る飛びの先は、x9〜x16 と旗を読まない
-/
import Std.Tactic.BVDecide
namespace Thread
abbrev W := BitVec 64
def MIN : W := 0x8000000000000000#64

structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool

/-- ARM の AddWithCarry の旗 -/
def awc (x y : W) (c : Bool) : Flags :=
  let w : BitVec 65 := x.zeroExtend 65 + y.zeroExtend 65 + (BitVec.ofBool c).zeroExtend 65
  let r : W := w.truncate 64
  ⟨r.msb, r == 0, w.msb, x.msb == y.msb && r.msb != x.msb⟩
def subs (x y : W) : Flags := awc x (~~~y) true

inductive CC | eq | ne | lt | ge | gt | le | lo | hs | hi | ls | vs | vc | mi | pl
  deriving DecidableEq
def CC.holds (f : Flags) : CC → Bool
  | .eq => f.z | .ne => !f.z | .lt => f.n != f.v | .ge => !(f.n != f.v) | .gt => !(f.z || f.n != f.v) | .le => f.z || f.n != f.v
  | .lo => !f.c | .hs => f.c | .hi => f.c && !f.z | .ls => !(f.c && !f.z) | .vs => f.v | .vc => !f.v | .mi => f.n | .pl => !f.n

inductive Opd | r (n : Nat) | i (v : W)
  deriving DecidableEq

/-- 命令。rd・wr はレジスタの集まり(ビット n が xn) -/
inductive I
  | mov (d : Nat) (o : Opd)
  | pur (k rd d : Nat)                       -- xd := 読んだレジスタだけで決まる値
  | cmp (a b : Opd)
  | ccn (n : Nat) (c : CC)                   -- ccmp xzr, xn, #1, c
  | bcc (c : CC) (t : Nat)
  | br (k rd t : Nat)                        -- cbz・tbnz など
  | b (t : Nat)
  | act (k rd wr : Nat) (rf wf : Bool)       -- ほかの全部(読み書き・呼び)
  | hlt (k : Nat)                            -- ret・関数の外への飛び
  deriving DecidableEq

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

structure St (M : Type) where
  r : Nat → W
  f : Flags
  m : M

structure Env (M : Type) where
  pu : Nat → (Nat → W) → W
  br : Nat → (Nat → W) → Bool
  ac : Nat → (Nat → W) → Flags → M → (Nat → W) × Flags × M

def restr (s : Nat) (r : Nat → W) : Nat → W := fun n => if s.testBit n then r n else 0
def upd (r : Nat → W) (d : Nat) (v : W) : Nat → W := fun n => if n = d then v else r n
def Opd.ev (r : Nat → W) : Opd → W | .r n => r n | .i v => v
def f0 : Flags := ⟨false, false, false, false⟩

inductive Out (M : Type) | go (pc : Nat) (s : St M) | halt (k : Nat) (s : St M)

variable {M : Type}

def actSt (E : Env M) (k rd wr : Nat) (rf wf : Bool) (s : St M) : St M :=
  let o := E.ac k (restr rd s.r) (if rf then s.f else f0) s.m
  ⟨fun n => if wr.testBit n then o.1 n else s.r n, if wf then o.2.1 else s.f, o.2.2⟩

def step (E : Env M) (pc : Nat) (s : St M) : I → Out M
  | .mov d o => .go (pc + 1) { s with r := upd s.r d (o.ev s.r) }
  | .pur k rd d => .go (pc + 1) { s with r := upd s.r d (E.pu k (restr rd s.r)) }
  | .cmp a b => .go (pc + 1) { s with f := subs (a.ev s.r) (b.ev s.r) }
  | .ccn n c => .go (pc + 1) { s with f := if c.holds s.f then subs 0 (s.r n) else ⟨false, false, false, true⟩ }
  | .bcc c t => .go (if c.holds s.f then t else pc + 1) s
  | .br k rd t => .go (if E.br k (restr rd s.r) then t else pc + 1) s
  | .b t => .go t s
  | .act k rd wr rf wf => .go (pc + 1) (actSt E k rd wr rf wf s)
  | .hlt k => .halt k s

/-- n 歩までに終われば、終わり方と、その時の状態 -/
def run (E : Env M) (P : T I) : Nat → Nat → St M → Option (Nat × St M)
  | 0, _, _ => none
  | n + 1, pc, s => match P.get pc with
    | none => none
    | some i => match step E pc s i with
      | .halt k s' => some (k, s')
      | .go pc' s' => run E P n pc' s'

/-! ## 分かっている事 -/

inductive Fc | eq (v : W) | nm                -- 字面 v・最小値でない
  deriving DecidableEq
inductive FF | none | nm (n : Nat) | cmp (a b : Opd)      -- V = 0 なら xn は最小値でない・旗は a と b の比べの物
  deriving DecidableEq

def Fc.holds (x : W) : Fc → Prop | .eq v => x = v | .nm => x ≠ MIN
def FF.holds (s : St M) : FF → Prop
  | .none => True
  | .nm n => s.f.v = false → s.r n ≠ MIN
  | .cmp a b => s.f = subs (a.ev s.r) (b.ev s.r)

abbrev K := List (Nat × Fc)
def KH (k : K) (r : Nat → W) : Prop := ∀ p ∈ k, p.2.holds (r p.1)

def killS (s : Nat) (k : K) : K := k.filter fun p => !s.testBit p.1
def Opd.un (s : Nat) : Opd → Bool | .r n => !s.testBit n | .i _ => true
def FF.killS (s : Nat) : FF → FF
  | .none => .none
  | .nm n => if s.testBit n then .none else .nm n
  | .cmp a b => if a.un s && b.un s then .cmp a b else .none

def get (k : K) : Opd → Option Fc
  | .i v => some (.eq v)
  | .r n => (k.find? fun p => p.1 == n).map (·.2)

/-- 比べの結果(Z)が決まっているか -/
def dec2 (k : K) (a b : Opd) : Option Bool :=
  match get k a, get k b with
  | some (.eq v), some (.eq w) => some (v == w)
  | some .nm, some (.eq w) => if w = MIN then some false else none
  | some (.eq w), some .nm => if w = MIN then some false else none
  | _, _ => none

def ofOpd (k : K) (d : Nat) (o : Opd) : K := match get k o with | some f => [(d, f)] | none => []

/-- x がレジスタで、比べの相手 y が字面と分かっているか -/
def lit (k : K) (x y : Opd) : Option (Nat × W) :=
  match x with
  | .r n => match get k y with | some (.eq v) => some (n, v) | _ => none
  | .i _ => none
def learn (k : K) (same : Bool) (p : Nat × W) : K :=
  if same then (p.1, .eq p.2) :: k else if p.2 = MIN then (p.1, .nm) :: k else k

/-- 枝の先で、さらに分かる事 -/
def refine (k : K) (f : FF) (c : CC) (taken : Bool) : K :=
  match f with
  | .none => k
  | .nm n => if (c == .vs && !taken) || (c == .vc && taken) then (n, .nm) :: k else k
  | .cmp a b =>
    if c == .eq || c == .ne then
      match lit k a b, lit k b a with
      | some p, _ => learn k ((c == .eq) == taken) p
      | none, some p => learn k ((c == .eq) == taken) p
      | none, none => k
    else k

/-! ## 節と検査 -/

inductive Rule | m | p | q
  deriving DecidableEq
structure Nd where
  i : Nat
  j : Nat
  D : Nat
  fd : Bool
  k : K
  f : FF
  fuel : Nat
  rule : Rule
  s1 : Nat
  s2 : Nat

def TMP : Nat := 0x1fe00      -- x9〜x16
def dis (a b : Nat) : Bool := a &&& b == 0
def Opd.ok (D : Nat) : Opd → Bool | .r n => !D.testBit n | .i _ => true
def bit (d : Nat) : Nat := 1 <<< d
/-- 同じ値を書いたレジスタは、もう食い違わない -/
def clr (D S : Nat) : Nat := (D ||| S) ^^^ S

def Fc.imp (a b : Fc) : Bool := a == b || match a, b with | .eq v, .nm => v != MIN | _, _ => false
def sub (k k' : K) : Bool := k'.all fun p => k.any fun q => q.1 == p.1 && q.2.imp p.2

/-- 節 e が、ここから着いてよい節か。lim は、片方だけ進む時の、残りの歩数の上限 -/
def lands (N : T Nd) (e i j D : Nat) (fd : Bool) (k : K) (f : FF) (lim : Option Nat) : Bool :=
  match N.get e with
  | none => false
  | some n => n.i == i && n.j == j && (D &&& n.D == D) && (!fd || n.fd) && sub k n.k && (n.f == .none || n.f == f)
      && (match lim with | none => true | some l => n.fuel < l)

def nodeOk (P Q : T I) (N : T Nd) (n : Nd) : Bool :=
  (n.D &&& TMP == n.D) &&
  match n.rule with
  | .q => match Q.get n.j with | some (.b t) => lands N n.s1 n.i t n.D n.fd n.k n.f (some n.fuel) | _ => false
  | .p => match P.get n.i with
    | some (.b t) => lands N n.s1 t n.j n.D n.fd n.k n.f (some n.fuel)
    | some (.mov d o) => lands N n.s1 (n.i + 1) n.j (n.D ||| bit d) n.fd (ofOpd n.k d o ++ killS (bit d) n.k) (n.f.killS (bit d)) (some n.fuel)
    | some (.pur _ _ d) => lands N n.s1 (n.i + 1) n.j (n.D ||| bit d) n.fd (killS (bit d) n.k) (n.f.killS (bit d)) (some n.fuel)
    | some (.cmp a b) => lands N n.s1 (n.i + 1) n.j n.D true n.k (.cmp a b) (some n.fuel)
    | some (.bcc c t) => match n.f with
      | .cmp a b => match dec2 n.k a b with
        | some z => (c == .eq || c == .ne) && lands N n.s1 (if (c == .eq) == z then t else n.i + 1) n.j n.D n.fd n.k n.f (some n.fuel)
        | none => false
      | _ => false
    | _ => false
  | .m => match P.get n.i, Q.get n.j with
    | some (.mov d o), some (.mov d' o') => d == d' && o == o' && o.ok n.D
        && lands N n.s1 (n.i + 1) (n.j + 1) (clr n.D (bit d)) n.fd (ofOpd n.k d o ++ killS (bit d) n.k) (n.f.killS (bit d)) none
    | some (.pur a rd d), some (.pur a' rd' d') => a == a' && rd == rd' && d == d' && dis rd n.D
        && lands N n.s1 (n.i + 1) (n.j + 1) (clr n.D (bit d)) n.fd (killS (bit d) n.k) (n.f.killS (bit d)) none
    | some (.cmp a b), some (.cmp a' b') => a == a' && b == b' && a.ok n.D && b.ok n.D
        && lands N n.s1 (n.i + 1) (n.j + 1) n.D false n.k (.cmp a b) none
    | some (.ccn x c), some (.ccn x' c') => x == x' && c == c' && !n.fd && !n.D.testBit x
        && lands N n.s1 (n.i + 1) (n.j + 1) n.D false n.k (.nm x) none
    | some (.bcc c t), some (.bcc c' t') => c == c' && !n.fd
        && lands N n.s1 t t' n.D false (refine n.k n.f c true) n.f none && lands N n.s2 (n.i + 1) (n.j + 1) n.D false (refine n.k n.f c false) n.f none
    | some (.br a rd t), some (.br a' rd' t') => a == a' && rd == rd' && dis rd n.D
        && lands N n.s1 t t' n.D n.fd n.k n.f none && lands N n.s2 (n.i + 1) (n.j + 1) n.D n.fd n.k n.f none
    | some (.act a rd wr rf wf), some (.act a' rd' wr' rf' wf') => a == a' && rd == rd' && wr == wr' && rf == rf' && wf == wf' && dis rd n.D && (!rf || !n.fd)
        && lands N n.s1 (n.i + 1) (n.j + 1) (clr n.D wr) (!wf && n.fd) (killS wr n.k) (if wf then .none else n.f.killS wr) none
    | some (.hlt a), some (.hlt a') => a == a'
    | _, _ => false

def check (P Q : T I) (N : T Nd) : Bool :=
  N.all (nodeOk P Q N) && match N.get 0 with | some n => n.i == 0 && n.j == 0 && n.k.isEmpty && n.f == .none | none => false

/-! ## 証明 -/

structure Rel (n : Nd) (s t : St M) : Prop where
  r : ∀ x, n.D.testBit x = false → s.r x = t.r x
  f : n.fd = false → s.f = t.f
  m : s.m = t.m
  k : KH n.k s.r
  ff : n.f.holds s

/-- 終わった時に同じであること -/
def Agree (s t : St M) : Prop := (∀ x, TMP.testBit x = false → s.r x = t.r x) ∧ s.m = t.m

theorem bit_test (d x : Nat) : (bit d).testBit x = decide (d = x) := by
  rw [bit, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem dis_test {a b : Nat} (h : dis a b = true) {x : Nat} (hx : a.testBit x = true) : b.testBit x = false := by
  simp only [dis, beq_iff_eq] at h
  have := congrArg (·.testBit x) h
  simpa [hx] using this

theorem restr_eq {rd D : Nat} {r r' : Nat → W} (h : dis rd D = true) (e : ∀ x, D.testBit x = false → r x = r' x) : restr rd r = restr rd r' := by
  funext x; unfold restr; split
  · rename_i hx; exact e x (dis_test h hx)
  · rfl

theorem opd_eq {D : Nat} {r r' : Nat → W} {o : Opd} (h : o.ok D = true) (e : ∀ x, D.testBit x = false → r x = r' x) : o.ev r = o.ev r' := by
  cases o with
  | r n => exact e n (by simpa [Opd.ok] using h)
  | i v => rfl

theorem subs_z (x y : W) : (subs x y).z = (x == y) := by
  simp only [subs, awc]; bv_decide

theorem subs_v (x : W) (h : (subs 0 x).v = false) : x ≠ MIN := by
  intro e; subst e; revert h; decide

theorem ccn_v (b : Bool) (x : W) (h : (if b then subs 0 x else ⟨false, false, false, true⟩ : Flags).v = false) : x ≠ MIN := by
  cases b
  · simp at h
  · exact subs_v x (by simpa using h)

theorem get_ok {k : K} {r : Nat → W} (hk : KH k r) {o : Opd} {f : Fc} (h : get k o = some f) : f.holds (o.ev r) := by
  cases o with
  | i v => simp only [get, Option.some.injEq] at h; subst h; rfl
  | r n =>
    simp only [get, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    have h1 := List.mem_of_find?_eq_some hp
    have h2 := List.find?_some hp
    simp only [beq_iff_eq] at h2
    have := hk p h1; rw [h2] at this; exact this

theorem dec2_ok {k : K} {r : Nat → W} (hk : KH k r) {a b : Opd} {z : Bool} (h : dec2 k a b = some z) : (subs (a.ev r) (b.ev r)).z = z := by
  rw [subs_z]; unfold dec2 at h
  split at h
  · rename_i v w ha hb
    have h1 := get_ok hk ha; have h2 := get_ok hk hb
    simp only [Fc.holds] at h1 h2; rw [h1, h2]; simpa using h
  · rename_i w ha hb
    have h1 := get_ok hk ha; have h2 := get_ok hk hb
    simp only [Fc.holds] at h1 h2
    split at h
    · rename_i hw; simp only [Option.some.injEq] at h; subst h; rw [h2, hw]; simpa using h1
    · cases h
  · rename_i w ha hb
    have h1 := get_ok hk ha; have h2 := get_ok hk hb
    simp only [Fc.holds] at h1 h2
    split at h
    · rename_i hw; simp only [Option.some.injEq] at h; subst h; rw [h1, hw]; simpa using (Ne.symm h2)
    · cases h
  · cases h

theorem kill_ok {k : K} {r r' : Nat → W} {S : Nat} (hk : KH k r) (e : ∀ x, S.testBit x = false → r' x = r x) : KH (killS S k) r' := by
  intro p hp
  simp only [killS, List.mem_filter, Bool.not_eq_true'] at hp
  rw [e _ hp.2]; exact hk p hp.1

theorem upd_out (r : Nat → W) (d : Nat) (v : W) : ∀ x, (bit d).testBit x = false → upd r d v x = r x := by
  intro x hx; rw [bit_test] at hx; simp only [decide_eq_false_iff_not] at hx
  unfold upd; rw [ite_eq_right (fun h => hx h.symm)]

theorem un_ok {r r' : Nat → W} {S : Nat} {o : Opd} (h : o.un S = true) (e : ∀ x, S.testBit x = false → r' x = r x) : o.ev r' = o.ev r := by
  cases o with
  | r n => exact e n (by simpa [Opd.un] using h)
  | i v => rfl

theorem ffkill_ok {f : FF} {s s' : St M} {S : Nat} (h : f.holds s) (hf : s'.f = s.f) (e : ∀ x, S.testBit x = false → s'.r x = s.r x) : (f.killS S).holds s' := by
  cases f with
  | none => trivial
  | nm n =>
    simp only [FF.killS]; split
    · trivial
    · rename_i hn; simp only [FF.holds] at h ⊢; rw [hf, e n (by simpa using hn)]; exact h
  | cmp a b =>
    simp only [FF.killS]; split
    · rename_i hn; simp only [Bool.and_eq_true] at hn; simp only [FF.holds] at h ⊢; rw [hf, un_ok hn.1 e, un_ok hn.2 e]; exact h
    · trivial

theorem movk_ok {k : K} {r : Nat → W} (hk : KH k r) (d : Nat) (o : Opd) : KH (ofOpd k d o ++ killS (bit d) k) (upd r d (o.ev r)) := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · unfold ofOpd at h; split at h
    · rename_i f hf; simp only [List.mem_singleton] at h; subst h
      simpa [upd] using get_ok hk hf
    · cases h
  · exact kill_ok hk (upd_out r d _) p h

theorem lit_ok {k : K} {r : Nat → W} (hk : KH k r) {x y : Opd} {p : Nat × W} (h : lit k x y = some p) : ∃ _ : True, x.ev r = r p.1 ∧ y.ev r = p.2 := by
  unfold lit at h; split at h
  · split at h
    · rename_i hv; simp only [Option.some.injEq] at h; subst h
      exact ⟨trivial, rfl, get_ok hk hv⟩
    · cases h
  · cases h

theorem learn_ok {k : K} {r : Nat → W} (hk : KH k r) {same : Bool} {p : Nat × W} (h : (r p.1 == p.2) = same) : KH (learn k same p) r := by
  unfold learn; split
  · rename_i hs; rw [hs] at h; intro q hq; rcases List.mem_cons.1 hq with e | e
    · subst e; simpa [Fc.holds] using h
    · exact hk q e
  · rename_i hs; simp only [Bool.not_eq_true] at hs; rw [hs] at h
    split
    · rename_i hm; intro q hq; rcases List.mem_cons.1 hq with e | e
      · subst e; rw [hm] at h; simpa [Fc.holds] using h
      · exact hk q e
    · exact hk

theorem refine_ok {k : K} {f : FF} {s : St M} (hk : KH k s.r) (hf : f.holds s) {c : CC} {t : Bool} (h : c.holds s.f = t) : KH (refine k f c t) s.r := by
  have cons : ∀ n g, Fc.holds (s.r n) g → KH ((n, g) :: k) s.r := by
    intro n g hg p hp; rcases List.mem_cons.1 hp with e | e
    · subst e; exact hg
    · exact hk p e
  unfold refine; split
  · exact hk
  · rename_i n; split
    · rename_i hc; apply cons; apply hf
      cases c <;> cases t <;> simp_all [CC.holds]
    · exact hk
  · rename_i a b
    simp only [FF.holds] at hf
    have hz : (c == .eq || c == .ne) = true → (a.ev s.r == b.ev s.r) = ((c == .eq) == t) := by
      intro hc; rw [← subs_z, ← hf]
      cases c <;> cases t <;> simp_all [CC.holds]
    split
    · rename_i hc; have hz := hz hc
      split
      · rename_i p hp
        obtain ⟨n, hn, hv⟩ := lit_ok hk hp
        apply learn_ok hk; rw [← hz, hn, hv]
      · rename_i p _ hp
        obtain ⟨n, hn, hv⟩ := lit_ok hk hp
        apply learn_ok hk; rw [← hz, hn, hv]; exact BEq.comm
      · exact hk
    · exact hk

theorem imp_ok {a b : Fc} {x : W} (h : a.imp b = true) (ha : a.holds x) : b.holds x := by
  simp only [Fc.imp, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact ha
  · split at h
    · simp only [Fc.holds] at ha ⊢; subst ha; simpa using h
    · cases h

theorem lands_ok {N : T Nd} {e i j D : Nat} {fd : Bool} {k : K} {f : FF} {lim : Option Nat} (h : lands N e i j D fd k f lim = true) {s t : St M}
    (hr : ∀ x, D.testBit x = false → s.r x = t.r x) (hf : fd = false → s.f = t.f) (hm : s.m = t.m) (hk : KH k s.r) (hff : f.holds s) :
    ∃ n, N.get e = some n ∧ n.i = i ∧ n.j = j ∧ Rel n s t ∧ ∀ l, lim = some l → n.fuel < l := by
  unfold lands at h; split at h
  · cases h
  · rename_i n hn
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    refine ⟨n, hn, h1, h2, ⟨?_, ?_, hm, ?_, ?_⟩, ?_⟩
    · intro x hx; apply hr
      have := congrArg (·.testBit x) h3
      simpa [hx] using this.symm
    · intro hx; rcases h4 with h4 | h4
      · exact hf h4
      · rw [h4] at hx; cases hx
    · intro p hp
      have := List.all_eq_true.1 h5 p hp
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      obtain ⟨q, hq, e1, e2⟩ := this
      rw [← e1]; exact imp_ok e2 (hk q hq)
    · rcases h6 with h6 | h6
      · rw [h6]; trivial
      · rw [h6]; exact hff
    · intro l hl; subst hl; simpa using h7

/-- 節から 1 歩: 両方終わる・両方進む・P だけ進む・Q だけ進む のどれか -/
inductive Adv (E : Env M) (P Q : T I) (N : T Nd) (n : Nd) (s t : St M) : Prop
  | halt (k : Nat) (hp : P.get n.i = some (.hlt k)) (hq : Q.get n.j = some (.hlt k)) (a : Agree s t)
  | both (x y : I) (s' t' : St M) (e : Nat) (n' : Nd) (hp : P.get n.i = some x) (hq : Q.get n.j = some y) (hn : N.get e = some n')
      (sp : step E n.i s x = .go n'.i s') (sq : step E n.j t y = .go n'.j t') (h : Rel n' s' t')
  | left (x : I) (s' : St M) (e : Nat) (n' : Nd) (hp : P.get n.i = some x) (hn : N.get e = some n') (sp : step E n.i s x = .go n'.i s') (h : Rel n' s' t) (l : n'.fuel < n.fuel) (hj : n'.j = n.j)
  | right (y : I) (e : Nat) (n' : Nd) (hq : Q.get n.j = some y) (hn : N.get e = some n') (sq : step E n.j t y = .go n'.j t) (h : Rel n' s t) (l : n'.fuel < n.fuel) (hi : n'.i = n.i)

theorem or_out {D d x : Nat} (h : (D ||| bit d).testBit x = false) : D.testBit x = false ∧ (bit d).testBit x = false := by
  simpa [Nat.testBit_or] using h

theorem clr_out {D S x : Nat} (h : (clr D S).testBit x = false) : S.testBit x = true ∨ D.testBit x = false := by
  simp only [clr, Nat.testBit_xor, Nat.testBit_or] at h
  cases h1 : S.testBit x <;> cases h2 : D.testBit x <;> simp_all

theorem upd_congr {D : Nat} {r r' : Nat → W} (e : ∀ x, D.testBit x = false → r x = r' x) (d : Nat) {v w : W} (h : v = w) :
    ∀ x, (clr D (bit d)).testBit x = false → upd r d v x = upd r' d w x := by
  intro x hx; unfold upd; split
  · exact h
  · rename_i hd
    rcases clr_out hx with h1 | h1
    · rw [bit_test] at h1; exact absurd (of_decide_eq_true h1).symm hd
    · exact e x h1

theorem adv (E : Env M) {P Q : T I} {N : T Nd} {n : Nd} (h : nodeOk P Q N n = true) {s t : St M} (R : Rel n s t) : Adv E P Q N n s t := by
  obtain ⟨hr, hf, hm, hk, hff⟩ := R
  simp only [nodeOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hT, h⟩ := h
  have hA : Agree s t := by
    refine ⟨fun x hx => hr x ?_, hm⟩
    have := congrArg (·.testBit x) hT
    simpa [hx] using this.symm
  split at h
  · -- q
    split at h
    · rename_i t' hq
      obtain ⟨n', hn, e1, e2, R', l⟩ := lands_ok h hr hf hm hk hff
      exact .right _ _ n' hq hn (by simp [step, e2]) R' (l _ rfl) e1
    · cases h
  · -- p
    split at h
    · rename_i t' hp
      obtain ⟨n', hn, e1, e2, R', l⟩ := lands_ok h hr hf hm hk hff
      exact .left _ _ _ n' hp hn (by simp [step, e1]) R' (l _ rfl) e2
    · rename_i d o hp
      have := lands_ok (s := { s with r := upd s.r d (o.ev s.r) }) (t := t) h
        (fun x hx => by have := or_out hx; simp only; rw [upd_out _ _ _ x this.2]; exact hr x this.1) hf hm (movk_ok hk d o) (ffkill_ok hff rfl (upd_out _ _ _))
      obtain ⟨n', hn, e1, e2, R', l⟩ := this
      exact .left _ _ _ n' hp hn (by simp [step, e1]) R' (l _ rfl) e2
    · rename_i k rd d hp
      have := lands_ok (s := { s with r := upd s.r d (E.pu k (restr rd s.r)) }) (t := t) h
        (fun x hx => by have := or_out hx; simp only; rw [upd_out _ _ _ x this.2]; exact hr x this.1) hf hm (kill_ok hk (upd_out _ _ _)) (ffkill_ok hff rfl (upd_out _ _ _))
      obtain ⟨n', hn, e1, e2, R', l⟩ := this
      exact .left _ _ _ n' hp hn (by simp [step, e1]) R' (l _ rfl) e2
    · rename_i a b hp
      have := lands_ok (s := { s with f := subs (a.ev s.r) (b.ev s.r) }) (t := t) h hr (fun h => by cases h) hm hk rfl
      obtain ⟨n', hn, e1, e2, R', l⟩ := this
      exact .left _ _ _ n' hp hn (by simp [step, e1]) R' (l _ rfl) e2
    · rename_i c t' hp
      split at h
      · rename_i a b hfa
        split at h
        · rename_i z hz
          simp only [Bool.and_eq_true] at h
          obtain ⟨hc, h⟩ := h
          obtain ⟨n', hn, e1, e2, R', l⟩ := lands_ok h hr hf hm hk hff
          refine .left _ s _ n' hp hn ?_ R' (l _ rfl) e2
          rw [hfa] at hff
          have hz' := dec2_ok hk hz
          simp only [FF.holds] at hff; rw [← hff] at hz'
          simp only [step, e1]
          cases c <;> simp_all [CC.holds]
          cases hzz : s.f.z <;> simp_all
        · cases h
      · cases h
    · cases h
  · -- m
    split at h
    · rename_i d o d' o' hp hq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, ho⟩, h⟩ := h
      have := lands_ok (s := { s with r := upd s.r d (o.ev s.r) }) (t := { t with r := upd t.r d (o.ev t.r) }) h
        (upd_congr hr d (opd_eq ho hr)) hf hm (movk_ok hk d o) (ffkill_ok hff rfl (upd_out _ _ _))
      obtain ⟨n', hn, e1, e2, R', _⟩ := this
      exact .both _ _ _ _ _ n' hp hq hn (by simp [step, e1]) (by simp [step, e2]) R'
    · rename_i a rd d a' rd' d' hp hq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hd⟩, h⟩ := h
      have := lands_ok (s := { s with r := upd s.r d (E.pu a (restr rd s.r)) }) (t := { t with r := upd t.r d (E.pu a (restr rd t.r)) }) h
        (upd_congr hr d (by rw [restr_eq hd hr])) hf hm (kill_ok hk (upd_out _ _ _)) (ffkill_ok hff rfl (upd_out _ _ _))
      obtain ⟨n', hn, e1, e2, R', _⟩ := this
      exact .both _ _ _ _ _ n' hp hq hn (by simp [step, e1]) (by simp [step, e2]) R'
    · rename_i a b a' b' hp hq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩, h⟩ := h
      have := lands_ok (s := { s with f := subs (a.ev s.r) (b.ev s.r) }) (t := { t with f := subs (a.ev t.r) (b.ev t.r) }) h
        hr (fun _ => by simp only; rw [opd_eq ha hr, opd_eq hb hr]) hm hk rfl
      obtain ⟨n', hn, e1, e2, R', _⟩ := this
      exact .both _ _ _ _ _ n' hp hq hn (by simp [step, e1]) (by simp [step, e2]) R'
    · rename_i x c x' c' hp hq
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hfd⟩, hx⟩, h⟩ := h
      have := lands_ok (s := { s with f := if c.holds s.f then subs 0 (s.r x) else ⟨false, false, false, true⟩ })
        (t := { t with f := if c.holds t.f then subs 0 (t.r x) else ⟨false, false, false, true⟩ }) h
        hr (fun _ => by simp only; rw [hf hfd, hr x hx]) hm hk (ccn_v _ _)
      obtain ⟨n', hn, e1, e2, R', _⟩ := this
      exact .both _ _ _ _ _ n' hp hq hn (by simp [step, e1]) (by simp [step, e2]) R'
    · rename_i c a c' a' hp hq
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨rfl, hfd⟩, h1⟩, h2⟩ := h
      cases hc : c.holds s.f
      · obtain ⟨n', hn, e1, e2, R', _⟩ := lands_ok h2 hr (fun _ => hf hfd) hm (refine_ok hk hff hc) hff
        exact .both _ _ s t _ n' hp hq hn (by simp [step, e1, hc]) (by simp [step, e2, ← hf hfd, hc]) R'
      · obtain ⟨n', hn, e1, e2, R', _⟩ := lands_ok h1 hr (fun _ => hf hfd) hm (refine_ok hk hff hc) hff
        exact .both _ _ s t _ n' hp hq hn (by simp [step, e1, hc]) (by simp [step, e2, ← hf hfd, hc]) R'
    · rename_i a rd x a' rd' x' hp hq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hd⟩, h1⟩, h2⟩ := h
      have hb := restr_eq hd hr
      cases hc : E.br a (restr rd s.r)
      · obtain ⟨n', hn, e1, e2, R', _⟩ := lands_ok h2 hr hf hm hk hff
        exact .both _ _ s t _ n' hp hq hn (by simp [step, e1, hc]) (by simp [step, e2, ← hb, hc]) R'
      · obtain ⟨n', hn, e1, e2, R', _⟩ := lands_ok h1 hr hf hm hk hff
        exact .both _ _ s t _ n' hp hq hn (by simp [step, e1, hc]) (by simp [step, e2, ← hb, hc]) R'
    · rename_i a rd wr rf wf a' rd' wr' rf' wf' hp hq
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hd⟩, hfl⟩, h⟩ := h
      have ho : E.ac a (restr rd s.r) (if rf then s.f else f0) s.m = E.ac a (restr rd t.r) (if rf then t.f else f0) t.m := by
        rw [restr_eq hd hr, hm]; cases rf
        · rfl
        · rcases hfl with hfl | hfl
          · cases hfl
          · rw [hf hfl]
      have hout : ∀ x, wr.testBit x = false → (actSt E a rd wr rf wf s).r x = s.r x := by intro x hx; simp [actSt, hx]
      have := lands_ok (s := actSt E a rd wr rf wf s) (t := actSt E a rd wr rf wf t) h
        (fun x hx => by
          simp only [actSt]; rw [ho]
          rcases clr_out hx with h1 | h1
          · simp [h1]
          · split
            · rfl
            · exact hr x h1)
        (fun hx => by
          simp only [actSt]; rw [ho]; cases wf
          · simp at hx; simpa using hf hx
          · rfl)
        (by simp only [actSt]; rw [ho]) (kill_ok hk hout)
        (by cases wf
            · exact ffkill_ok hff (by simp [actSt]) hout
            · trivial)
      obtain ⟨n', hn, e1, e2, R', _⟩ := this
      exact .both _ _ _ _ _ n' hp hq hn (by simp [step, e1]) (by simp [step, e2]) R'
    · rename_i a a' hp hq
      simp only [beq_iff_eq] at h; subst h
      exact .halt a hp hq hA
    · cases h

theorem node_mem {P Q : T I} {N : T Nd} (h : N.all (nodeOk P Q N) = true) {e : Nat} {n : Nd} (hn : N.get e = some n) : nodeOk P Q N n = true :=
  T.all_get h hn

theorem fwd (E : Env M) {P Q : T I} {N : T Nd} (H : N.all (nodeOk P Q N) = true) (c : Nat) :
    ∀ (fl e : Nat) (n : Nd) (s t : St M), N.get e = some n → n.fuel ≤ fl → Rel n s t → ∀ k s', run E P c n.i s = some (k, s') →
      ∃ c' t', run E Q c' n.j t = some (k, t') ∧ Agree s' t' := by
  induction c with
  | zero => intro fl e n s t _ _ _ k s' h; cases h
  | succ c ih =>
    intro fl; induction fl with
    | zero =>
      intro e n s t hn hl R k s' h
      cases adv E (node_mem H hn) R with
      | halt a hp hq A => simp only [run, hp, step, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨1, t, by simp [run, hq, step], A⟩
      | both x y s1 t1 e' n' hp hq hn' sp sq R' =>
        simp only [run, hp, sp] at h
        obtain ⟨c', t', h', A⟩ := ih _ _ n' s1 t1 hn' (Nat.le_refl _) R' k s' h
        exact ⟨c' + 1, t', by simp [run, hq, sq, h'], A⟩
      | left _ _ _ n' _ _ _ _ l => omega
      | right _ _ n' _ _ _ _ l => omega
    | succ fl ihf =>
      intro e n s t hn hl R k s' h
      cases adv E (node_mem H hn) R with
      | halt a hp hq A => simp only [run, hp, step, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨1, t, by simp [run, hq, step], A⟩
      | both x y s1 t1 e' n' hp hq hn' sp sq R' =>
        simp only [run, hp, sp] at h
        obtain ⟨c', t', h', A⟩ := ih _ _ n' s1 t1 hn' (Nat.le_refl _) R' k s' h
        exact ⟨c' + 1, t', by simp [run, hq, sq, h'], A⟩
      | left x s1 e' n' hp hn' sp R' l hj =>
        simp only [run, hp, sp] at h
        obtain ⟨c', t', h', A⟩ := ih _ _ n' s1 t hn' (Nat.le_refl _) R' k s' h
        exact ⟨c', t', by rw [← hj]; exact h', A⟩
      | right y e' n' hq hn' sq R' l hi =>
        obtain ⟨c', t', h', A⟩ := ihf e' n' s t hn' (by omega) R' k s' (by rw [hi]; exact h)
        exact ⟨c' + 1, t', by simp [run, hq, sq, h'], A⟩

theorem bwd (E : Env M) {P Q : T I} {N : T Nd} (H : N.all (nodeOk P Q N) = true) (c : Nat) :
    ∀ (fl e : Nat) (n : Nd) (s t : St M), N.get e = some n → n.fuel ≤ fl → Rel n s t → ∀ k t', run E Q c n.j t = some (k, t') →
      ∃ c' s', run E P c' n.i s = some (k, s') ∧ Agree s' t' := by
  induction c with
  | zero => intro fl e n s t _ _ _ k s' h; cases h
  | succ c ih =>
    intro fl; induction fl with
    | zero =>
      intro e n s t hn hl R k t' h
      cases adv E (node_mem H hn) R with
      | halt a hp hq A => simp only [run, hq, step, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨1, s, by simp [run, hp, step], A⟩
      | both x y s1 t1 e' n' hp hq hn' sp sq R' =>
        simp only [run, hq, sq] at h
        obtain ⟨c', s', h', A⟩ := ih _ _ n' s1 t1 hn' (Nat.le_refl _) R' k t' h
        exact ⟨c' + 1, s', by simp [run, hp, sp, h'], A⟩
      | left _ _ _ n' _ _ _ _ l => omega
      | right _ _ n' _ _ _ _ l => omega
    | succ fl ihf =>
      intro e n s t hn hl R k t' h
      cases adv E (node_mem H hn) R with
      | halt a hp hq A => simp only [run, hq, step, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨1, s, by simp [run, hp, step], A⟩
      | both x y s1 t1 e' n' hp hq hn' sp sq R' =>
        simp only [run, hq, sq] at h
        obtain ⟨c', s', h', A⟩ := ih _ _ n' s1 t1 hn' (Nat.le_refl _) R' k t' h
        exact ⟨c' + 1, s', by simp [run, hp, sp, h'], A⟩
      | left x s1 e' n' hp hn' sp R' l hj =>
        obtain ⟨c', s', h', A⟩ := ihf e' n' s1 t hn' (by omega) R' k t' (by rw [hj]; exact h)
        exact ⟨c' + 1, s', by simp [run, hp, sp, h'], A⟩
      | right y e' n' hq hn' sq R' l hi =>
        simp only [run, hq, sq] at h
        obtain ⟨c', s', h', A⟩ := ih _ _ n' s t hn' (Nat.le_refl _) R' k t' h
        exact ⟨c', s', by rw [← hi]; exact h', A⟩

/-- 検査を通った段の前 P と後 Q は、どの入口の状態 s からでも、終わるかどうかが同じで、終わり方と、終わった時の状態(x9〜x16 と旗を除く)が同じ -/
theorem thread_ok (P Q : T I) (N : T Nd) (h : check P Q N = true) (E : Env M) (s : St M) :
    (∀ c k s', run E P c 0 s = some (k, s') → ∃ c' t', run E Q c' 0 s = some (k, t') ∧ Agree s' t') ∧
    (∀ c k t', run E Q c 0 s = some (k, t') → ∃ c' s', run E P c' 0 s = some (k, s') ∧ Agree s' t') := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨H, h⟩ := h
  split at h
  · rename_i n hn
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨hi, hj⟩, hk⟩, hf⟩ := h
    have R : Rel n s s := ⟨fun _ _ => rfl, fun _ => rfl, rfl, (by rw [hk]; intro p hp; cases hp), (by rw [hf]; trivial)⟩
    constructor
    · intro c k s' hc; rw [← hj]; exact fwd E H c _ _ n s s hn (Nat.le_refl _) R k s' (by rw [hi]; exact hc)
    · intro c k t' hc; rw [← hi]; exact bwd E H c _ _ n s s hn (Nat.le_refl _) R k t' (by rw [hj]; exact hc)
  · cases h

end Thread
#print axioms Thread.thread_ok
