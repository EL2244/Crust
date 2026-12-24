import Authority.AuthorityProofs.Tree
import Authority.AuthorityProofs.ApprovalRounds
/-! What holds at every marked call of a tree; presses are fair. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open CallFormat
variable {α : Type} {U : ℕ}
def Le (g g' : Log) : Prop := ∀ p y, g p = some y → g' p = some y
theorem Le.go {g g' : Log} (h : Le g g') {a} : ∀ {k i f r c p d o z}, gbGo g a k i f r c p d o = some z → gbGo g' a k i f r c p d o = some z
  | 0, _, _, _, _, _, _, _, _, x => x
  | _ + 1, _, _, _, _, _, _, _, _, x => let ⟨y, e, x⟩ := Option.bind_eq_some_iff.1 x; Option.bind_eq_some_iff.2 ⟨y, h _ _ e, h.go x⟩
theorem Ms.le (s : Ms α) (a) : Le s.g (s.step a).g := fun p y e => by
  show (if _ then _ else _) = _
  split_ifs with u
  exacts [by rw [← u, e]; rfl, e]
theorem Ms.sub (s : Ms α) (a) : s.ms ⊆ (s.step a).ms := List.subset_append_left _ _
theorem Ms.got (s : Ms α) (a) : (s.step a).g s.t.hd.1 = some ((s.g s.t.hd.1).getD a) := if_pos rfl
section
variable (Ω : α → Prop) (Φ : Log → List (Pt × Mark) → Pt → Mark → (Ans → Q α) → Prop)
def Al : Q α → Log → List (Pt × Mark) → Prop
  | .done a, _, _ => Ω a
  | .ask p n k, g, ms => (∀ m ∈ n, Φ g ms p m k) ∧ ∀ y g' ms', Le g g' → ms ⊆ ms' → g' p = some y → (∀ m ∈ n, (p, m) ∈ ms') → Al (k y) g' ms'
variable {Ω Φ}
theorem Al.step : ∀ {s : Ms α}, Al Ω Φ s.t s.g s.ms → ∀ a, Al Ω Φ (s.step a).t (s.step a).g (s.step a).ms
  | ⟨.done _, _, _⟩, h, _ => h
  | ⟨.ask p n k, g, ms⟩, h, a => h.2 _ _ _ (Ms.le ⟨.ask p n k, g, ms⟩ a) (Ms.sub ⟨.ask p n k, g, ms⟩ a) (if_pos rfl) fun _ e =>
      List.mem_append_right _ (by cases e; exact .head _)
theorem Al.chain {a n e} : ∀ {k i f r c p d o g ms}, (∀ g' ms' z, Le g g' → ms ⊆ ms' → gbGo g' a k i f r c p d o = some z → Al Ω Φ (.ask z.1 n e) g' ms') →
    Al Ω Φ (chainQ a n e k i f r c p d) g ms
  | 0, _, _, _, _, _, _, _, _, _, h => h _ _ _ (fun _ _ => id) (fun _ => id) rfl
  | _ + 1, _, _, _, _, _, _, _, _, _, h => ⟨nofun, fun y _ _ l u x _ => Al.chain fun g' ms' z l' u' v =>
      h g' ms' z (fun _ _ t => l' _ _ (l _ _ t)) (fun _ t => u' (u t)) (Option.bind_eq_some_iff.2 ⟨y, l' _ _ x, v⟩)⟩
theorem Al.call {a ro d n e g ms} (h : ∀ g' ms' z, Le g g' → ms ⊆ ms' → gb g' a (role ro) d = some z → Al Ω Φ (.ask z.1 n e) g' ms') :
    Al Ω Φ (callQ a ro d n e) g ms := Al.chain h
theorem Al.idle {t : Q α} (h : ∀ g ms, Al Ω Φ t g ms) : ∀ n g ms, Al Ω Φ (Nat.repeat (fun t => .ask [] none fun _ => t) n t) g ms
  | 0, _, _ => h _ _
  | n + 1, _, _ => ⟨nofun, fun _ _ _ _ _ _ _ => Al.idle h n _ _⟩
/-- What is kept of the marked calls so far. -/
theorem Al.keeps {Ψ : Log → List (Pt × Mark) → Pt → Mark → Prop} (a : ∀ g ms p m k, Φ g ms p m k → Ψ g ms p m)
    (b : ∀ g g' ms ms' p m, Le g g' → ms ⊆ ms' → Ψ g ms p m → Ψ g' ms' p m) {s : Ms α} (h : Al Ω Φ s.t s.g s.ms) (x : ∀ z ∈ s.ms, s.g z.1 ≠ none ∧ Ψ s.g s.ms z.1 z.2) (y) :
    ∀ z ∈ (s.step y).ms, (s.step y).g z.1 ≠ none ∧ Ψ (s.step y).g (s.step y).ms z.1 z.2 := by
  refine List.forall_mem_append.2 ⟨fun z m => ⟨fun n => ?_, b _ _ _ _ _ _ (s.le y) (s.sub y) (x z m).2⟩, fun z m => ?_⟩
  · obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 (x z m).1
    exact nomatch n.symm.trans (s.le y _ _ e)
  · have l := s.le y
    have u := s.sub y
    have v := s.got y
    obtain ⟨_ | ⟨p, _ | n, k⟩, g, ms⟩ := s <;> cases m
    exacts [⟨fun e => (nomatch e.symm.trans v), b _ _ _ _ _ _ l u (a _ _ _ _ _ (h.1 n rfl))⟩, nomatch ‹List.Mem _ []›]
end
theorem Al.out {Ω Φ} {t : Q α} {g ms o} (h : Al Ω Φ t g ms) (e : t.out = some o) : Ω o := by cases t <;> cases e; exact h
theorem Al.play {β : Type} {Ω Φ P} {f : β → Q α} (h : ∀ q e, (∀ y g ms, Al Ω Φ (e y) g ms) → ∀ g ms, Al Ω Φ (P q e) g ms) (u : ∀ b g ms, Al Ω Φ (f b) g ms) :
    ∀ (B : Pg U β) g ms, Al Ω Φ (B.play P f) g ms
  | .out _, _, _ => u _ _ _
  | .ask _ k, _, _ => ⟨nofun, fun y _ _ _ _ _ _ => Al.play h u (k y) _ _⟩
  | .press q k, _, _ => h q _ (fun y => Al.play h u (k y)) _ _
/-- Unmarked calls, then some f z; a state among those calls, or one that meets J z. -/
inductive Lead {ι : Type} (f : ι → Q α) : Q α → Prop
  | base (z) : Lead f (f z)
  | ask (p) {k} : (∀ y, Lead f (k y)) → Lead f (.ask p none k)
def Ph {ι : Type} (f : ι → Q α) (J : ι → Ms α → Prop) (s : Ms α) : Prop := (∃ p k g, s = ⟨.ask p none k, g, []⟩ ∧ ∀ y, Lead f (k y)) ∨ ∃ z, J z s
theorem Ph.step {ι : Type} {f : ι → Q α} {J J' s a} (i : ∀ z g, J' z ⟨f z, g, []⟩) (k : ∀ z, J z s → J' z (s.step a)) : Ph f J s → Ph f J' (s.step a) := by
  rintro (⟨p, t, g, rfl, h⟩ | ⟨z, h⟩)
  · show Ph f J' ⟨t ((g p).getD a), _, []⟩
    have := h ((g p).getD a)
    generalize t _ = t at this ⊢
    cases this with
    | base z => exact .inr ⟨z, i z _⟩
    | ask p h => exact .inl ⟨_, _, _, rfl, h⟩
  · exact .inr ⟨z, k z h⟩
theorem World.ph {W : Warden} (X : World W U) (f J) : Ph f J (X.all f).init := .inl ⟨_, _, _, rfl, fun _ => by
  induction X.Z with
  | out z => exact .base z
  | ask p k ih => exact .ask p ih
  | press q => exact q.u.elim0⟩
/-- The point p is a round of an approval on n.m whose first digest opens, by n's strings, to a port on the key n.u. -/
def FairAt (hm : Str) (Y : Fin U → Str) (g : Log) (p : Pt) (n : Mark) : Prop := ∃ s ds, gb g 4 rQa s = some (p, ds) ∧ s.length % 64 = 60 ∧ sl s 32 32 = n.m ∧
  sl s 128 60 = (H n.c1).take 60 ∧ sl n.c1 64 64 = H n.rt ∧ ∃ u : Fin U, ∃ k : Str, n.u = u ∧ k.length = 32 ∧ sl n.rt 0 112 = lk hm k (Y u)
theorem sl_mid {a b : Str} (c) {o n} (h : a.length = o) (l : b.length = n) : sl (a ++ (b ++ c)) o n = b := by rw [sl, List.drop_left' h, List.take_left' l]
theorem lk_length (hm k Y) : (lk hm k Y).length = 112 := by simp [lk, List.range_succ, F.bytes]
theorem fairAt {hm Y g} {q : Req U} {key x sh put l i w w' ds t z} (k : key.length ≤ 32) (ll : l.length = 32)
    (e : gb g 4 rQa (q.ty.1 ++ q.m.1 ++ l ++ le 4 i ++ le 28 q.g ++ ds) = some z)
    (d : ds = (H (two 30 w (key ++ q.m.1) (H (frame 31 w' (lk hm q.k (Y q.u) ++ x))))).take 60 ++ t) (lt : t.length % 64 = 0) :
    FairAt hm Y g z.1 ⟨q.u, q.m, two 30 w (key ++ q.m.1) (H (frame 31 w' (lk hm q.k (Y q.u) ++ x))), frame 31 w' (lk hm q.k (Y q.u) ++ x), sh, put⟩ := by
  have a := q.ty.2
  have b := q.m.2
  refine ⟨_, _, e, by simp [d, a, b, ll, H_len]; omega, by simp only [List.append_assoc]; exact sl_mid _ a b, d ▸ sl_mid _ (by simp [a, b, ll]) (by simp [H_len]), ?_,
    q.u, q.k, rfl, q.k.2, ?_⟩
  · rw [two, frame, List.append_assoc, List.append_assoc]; exact sl_mid _ (by simp [b]; omega) (H_len _)
  · rw [frame, List.append_assoc, List.append_assoc]; exact sl_mid (a := []) _ rfl (lk_length ..)
def pre (n : ℕ) (d tk : Str) (f : Str → Q α) : Q α := if n = 0 then callQ 1 "tk" d none fun a => f (a.out 32 0) else Nat.repeat (fun t => .ask [] none fun _ => t) 4 (f tk)
def rdc (i : Fin 3) (a : Ans) : Str := a.out [416, 816, 222][i] 1
def c1Of (q : Req U) (rt κ : Str) : Str := two 30 (q.g * 2 ^ 36 + 2 ^ 32) (κ ++ q.m) (H rt)
def nxOf (q : Req U) (i : ℕ) (c y : Str) : Str := H (two 30 (i * 2 ^ 32) c (H (frame 31 (6 * 2 ^ 40 + i) (q.m ++ y))))
/-- What the prover gives: the tops, two messages, the rest of the reply. -/
structure Dat where
  (x : Str) (m2 : Str → Str) (m3 : Str → Str → Str) (rest : Str → List Str)
def rtOf (pc x : Str) : Str := frame 31 (5 * 2 ^ 40) (pc ++ x)
def inq (q : Req U) (l : Str) (i : Fin 3) (ds : Str) : Str := q.ty ++ q.m ++ l ++ le 4 (i + 1) ++ le 28 q.g ++ ds
def three (q : Req U) (key key' pc : Str) (d : Dat) (tag : Fin 3 → ℕ) (put : Fin 3 → Option Ans) (use : Fin 3 → Ans → Str) (e : List Str → Q α) : Q α :=
  let rt := rtOf pc d.x; let h1 := H (c1Of q rt key); let mk := fun i => some (⟨tag i, q.m, c1Of q rt key, rt, (H (c1Of q rt key')).take 60, put i⟩ : Mark)
  callQ 4 "q a" (inq q (zero 32) 0 (h1.take 60)) (mk 0) fun a => let m2 := d.m2 (use 0 a); let h2 := nxOf q 2 h1 m2; let d2 := h1.take 60 ++ zero 4 ++ h2.take 60
  callQ 4 "q a" (inq q (lnk a) 1 d2) (mk 1) fun b => let m3 := d.m3 (use 0 a) (use 1 b)
  callQ 4 "q a" (inq q (lnk b) 2 (d2 ++ zero 4 ++ (nxOf q 3 h2 m3).take 60)) (mk 2) fun c => e (key :: m2 :: m3 :: d.rest (use 2 c))
def dat (D : Device) (n : ℕ) (z pc tk : Str) (L : Luck) (q : Req U) : Dat :=
  let sy := if n < 2 then (List.range 69).flatMap (region tk 354) else L.sy
  let salt := fun p => if n < 2 then (region tk (32 * (p % 4 + 1)) (4096 + p / 4)).drop (32 * (p % 4)) else L.salt (.ofNat _ p)
  let co := fun i => rdc i (L.ans i); let op := D.places (co 2)
  let x := if n < 5 then D.core z q.k sy else let y := D.expand pc (co 0) (co 1) (co 2) sy
    (fun p => ((op.zip y.2.2).lookup p).getD [], fun _ => y.1, fun _ _ => y.2.1)
  let lv := (List.range 1024).map fun p => if n < 4 ∨ p ∈ op then H (frame 28 0 (salt p ++ x.1 p)) else L.leaf (.ofNat _ p)
  ⟨(List.range 64).flatMap (ByteValidator.tn 29 (lv[·]!) 4), x.2.1, x.2.2, fun c => lv ++ ((List.range 1024).filter (· ∈ D.places c)).map fun p => salt p ++ x.1 p⟩
attribute [local irreducible] H callQ region ByteValidator.tn lk frame two List.range Ans.out Nat.repeat in
theorem press_eq (D n hm z tn Y L) (q : Req U) (e : List Str → Q α) : press D n hm z tn Y L q e = pre n (tn ++ zf 256 (q.ty ++ z ++ q.k ++ q.m ++ q.aux ++ le 4 q.g)) L.tk
    fun tk => three q (if n < 2 then region tk 32 8192 else L.key) L.key' (lk hm q.k Y) (dat D n z (lk hm q.k Y) tk L q) (fun _ => q.u)
      (fun i => if n < 3 then none else L.ans i) (fun i a => if n < 3 then rdc i a else rdc i (L.ans i)) e := by
  unfold press pre three dat rtOf c1Of nxOf inq rdc lnk
  rfl
theorem chain_bind {β : Type} (f : β → Q α) (a n e) : ∀ k i j r c p d, (chainQ a n e k i j r c p d).bind f = chainQ a n (fun y => (e y).bind f) k i j r c p d
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, _, _, _ => congrArg (Q.ask _ none) (funext fun _ => chain_bind f a n e k ..)
theorem press_bind {β : Type} (f : β → Q α) (D n hm z tn Y L) (q : Req U) (e) : (press D n hm z tn Y L q e).bind f = press D n hm z tn Y L q fun y => (e y).bind f := by
  simp only [press_eq, pre, three, callQ, apply_ite (Q.bind · f), chain_bind, Nat.repeat, Q.bind]
theorem press_fair {Ω D n hm z tn L} {Y : Fin U → Str} {q : Req U} {e : List Str → Q α} (h : ∀ y g ms, Al Ω (fun g _ p m _ => FairAt hm Y g p m) (e y) g ms) (g ms) :
    Al Ω (fun g _ p m _ => FairAt hm Y g p m) (press D n hm z tn (Y q.u) L q e) g ms := by
  have u : ∀ (key key' : Str) d put use, key.length ≤ 32 → ∀ g ms, Al Ω (fun g _ p m _ => FairAt hm Y g p m) (three q key key' (lk hm q.k (Y q.u)) d (fun _ => q.u) put use e) g ms :=
    fun _ _ _ _ _ k _ _ => .call fun _ _ _ _ _ a => ⟨fun | _, rfl => fairAt k rfl a (List.append_nil _).symm rfl, fun _ _ _ _ _ _ _ =>
      .call fun _ _ _ _ _ a => ⟨fun | _, rfl => fairAt k (lnk_len _) a (List.append_assoc ..) (by simp [nxOf, H_len]), fun _ _ _ _ _ _ _ =>
      .call fun _ _ _ _ _ a => ⟨fun | _, rfl => fairAt k (lnk_len _) a (by simp only [List.append_assoc]; rfl) (by simp [nxOf, H_len]), fun _ _ _ _ _ _ _ => h _ _ _⟩⟩⟩
  have k : ∀ tk, (if n < 2 then region tk 32 8192 else L.key.1).length ≤ 32 := fun _ => by split; exacts [by rw [region, xof_len], L.key.2.le]
  rw [press_eq, pre]
  by_cases c : n = 0
  exacts [(if_pos c).symm ▸ .call fun _ _ _ _ _ _ => ⟨nofun, fun _ _ _ _ _ _ _ => u _ _ _ _ _ (k _) _ _⟩, (if_neg c).symm ▸ .idle (u _ _ _ _ _ (k _)) _ _ _]
variable {W : Warden}
def Play.Fair (P : Play W.1 U) : Prop := ∀ l, ∃ h, (∀ z ∈ (P.st l).ms, FairAt h P.Y (P.st l).g z.1 z.2) ∧ ∀ o ∈ (P.st l).t.out, W.hm o.files = h
namespace World
variable (X : World W U) (n : ℕ)
theorem fair (r k σ) : (X.play n r k σ).Fair := fun l => by
  suffices Ph (fun z => rest r (Yn n k) z (dv n W k σ z.1)) (fun x s => Al (W.hm ·.files = x.1) (fun g _ p m _ => FairAt x.1 (Yn n k) g p m) s.t s.g s.ms ∧
      ∀ z ∈ s.ms, s.g z.1 ≠ none ∧ FairAt x.1 (Yn n k) s.g z.1 z.2) ((X.play n r k σ).st l) from
    this.elim (fun ⟨_, _, _, e, _⟩ => ⟨[], by rw [e]; exact ⟨nofun, nofun⟩⟩) fun ⟨x, h⟩ => ⟨x.1, fun z m => (h.2 z m).2, fun _ => h.1.out⟩
  induction l using List.reverseRecOn with
  | nil => exact X.ph _ _
  | append_singleton l a ih =>
    rw [Play.st_snoc]
    exact ih.step (fun _ _ => ⟨Al.play (fun _ _ => press_fair) (fun y => Al.play (fun _ _ => press_fair) (fun _ _ _ => y.2.1.2) _) _ _ _, nofun⟩) fun x ih =>
      ⟨ih.1.step a, ih.1.keeps (Ψ := fun g _ p m => FairAt x.1 (Yn n k) g p m) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ l _ ⟨s, d, x, y⟩ => ⟨s, d, l.go x, y⟩) ih.2 a⟩
/-- Net and files are picked before r. -/
theorem blind (k σ) (l) : ∃ x : Option (Cfg × W.Files), ∀ r, ∀ o ∈ ((X.play n r k σ).fin l).t.out, x = some (o.c, o.files) := by
  let t := X.first.bind fun z => (z.2 (Yn n k)).play (dv n W k σ z.1) fun y => .done (z.1, y.1, y.2.1.1, y.2.2)
  refine ⟨(t.part (fun _ => none) [] l).map fun z => (z.1.2.1, z.1.2.2.1), fun r o e => ?_⟩
  have := t.part_eq (fun y => (y.2.2.2 r).play (dv n W k σ y.1) fun o => .done (⟨y.2.1, y.2.2.1, o.1, o.2⟩ : Out W.1)) (fun _ => none) [] l
  rw [show t.bind _ = (X.play n r k σ).t from congrArg (Q.ask [] none) (funext fun _ => by
    beta_reduce
    rw [Pg.play_bind (P' := (·.u.elim0)) (fun q => q.u.elim0), Pg.play_bind (P' := (·.u.elim0)) fun q => q.u.elim0]
    exact congrArg (Pg.play _ · _) (funext fun z => Pg.play_bind (fun q => press_bind _ _ _ _ _ _ _ _ q) _ _))] at this
  cases u : t.part (fun _ => none) [] l <;> rw [u] at this
  · exact nomatch e.symm.trans this
  · rename_i z
    have k : ∀ {Ω Φ} (l : List Ans) (s : Ms (Out W.1)), Al Ω Φ s.t s.g s.ms → Al Ω Φ (l.foldl Ms.raw s).t (l.foldl Ms.raw s).g (l.foldl Ms.raw s).ms :=
      fun l => l.rec (fun _ => id) fun _ _ ih s h => ih _ (h.step _)
    rw [show Play.fin _ l = _ from this] at e
    exact (k (Ω := fun o => some (z.1.2.1, z.1.2.2.1) = some (o.c, o.files)) _ _ (Al.play (fun _ _ => press_fair) (fun _ _ _ => by rfl) _ _ _)).out e
end World
end ByteValidator
