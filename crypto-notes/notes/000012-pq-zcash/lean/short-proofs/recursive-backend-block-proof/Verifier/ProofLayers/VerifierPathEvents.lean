import Mathlib
import Verifier.MerkleForests
/-! Runs of a verifier program without hashes, nonces or places in the proof: events, and rules for the wire's calls. -/
namespace TerminalVerifier
abbrev Lg' := In × Cell → Prop
inductive Ev | start (m : Dat) | nam (m : Dat) | abs (p : ByteArray) | draw (c : Cell)
def pass (thr : ℕ) (c : Cell) : Prop := thr = 0 ∨ c.test.toNat < thr
namespace Pg
variable {α β : Type}
/-- B holds the calls off the chain -/
inductive Path (B : Lg') : Pg α → List Ev → α → Prop
  | ret {a} : Path B (ret a) [] a
  | read {n k l a} (pf p) : Path B (k (slice pf p n)) l a → Path B (read n k) l a
  | pre {k l a} (b) : Path B (k b) l a → Path B (pre k) l a
  | part {y k l a} : Path B (k ()) l a → Path B (part y k) l a
  | start {cv m k l a} (d) : Path B (k d) l a → Path B (start cv m k) (.start m :: l) a
  | nam {m k l a} : Path B (k ()) l a → Path B (nam m k) (.nam m :: l) a
  | abs {p k l a} : Path B (k ()) l a → Path B (abs p k) (.abs p :: l) a
  | draw {s thr lo n k l a} (c) : pass thr c → Path B (k c.co) l a → Path B (draw s thr lo n k) (.draw c :: l) a
  | ask {t h j i cv m k l a} (y c) : B (⟨tgNode y t h j 0 i, cv, m⟩, c) → Path B (k c) l a → Path B (ask t h j i cv m k) l a
theorem bind_eq (p : Pg α) (f : α → Pg β) : p >>= f = p.bind f := by cases p <;> rfl
instance : LawfulMonad Pg := .mk' _ (fun p => by change p >>= _ = _; rw [bind_eq]; induction p <;> simp_all [bind, Function.comp_def, pure])
  (fun _ _ => rfl) fun p f g => by simp only [bind_eq]; induction p <;> simp_all [bind]
theorem Path.of_bind {B} {p : Pg α} {f : α → Pg β} {l b} (h : Path B (p.bind f) l b) : ∃ l1 l2 a, l = l1 ++ l2 ∧ Path B p l1 a ∧ Path B (f a) l2 b := by
  induction p generalizing l with
  | ret a => exact ⟨[], _, a, rfl, .ret, h⟩
  | _ => cases h <;> (rename_i h; rename (∀ _, _) => ih; obtain ⟨l1, l2, a, rfl, u, v⟩ := ih _ h
                      first | exact ⟨l1, l2, a, rfl, by constructor <;> assumption, v⟩ | exact ⟨_ :: l1, l2, a, rfl, by constructor <;> assumption, v⟩)
end Pg
variable {α β : Type} {B : Lg'} {c c' : Ch} {l : List Ev}
/-- p, from c, can show the events l, give a and leave c' -/
def Run (B : Lg') (p : M α) (c : Ch) (l : List Ev) (a : α) (c' : Ch) : Prop := (p c).Path B l (a, c')
namespace Run
theorem bind {p : M α} {f : α → M β} {b} (h : Run B (p >>= f) c l b c') : ∃ l1 l2 a c1, l = l1 ++ l2 ∧ Run B p c l1 a c1 ∧ Run B (f a) c1 l2 b c' :=
  have ⟨l1, l2, a, e, u, v⟩ := Pg.Path.of_bind (p := p c) (f := fun r => f r.1 r.2) (by rw [← Pg.bind_eq]; exact h); ⟨l1, l2, a.1, a.2, e, u, v⟩
theorem pure {a b : α} (h : Run B (pure a) c l b c') : l = [] ∧ c' = c ∧ b = a := by cases h; exact ⟨rfl, rfl, rfl⟩
theorem map {p : M α} {f : α → β} {b} (h : Run B (f <$> p) c l b c') : ∃ a, b = f a ∧ Run B p c l a c' := by
  rw [map_eq_pure_bind] at h; obtain ⟨_, _, a, _, rfl, u, v⟩ := h.bind; obtain ⟨rfl, rfl, rfl⟩ := v.pure; exact ⟨a, rfl, by simpa using u⟩
theorem throw {s} {b : α} (h : Run B (throw s) c l b c') : False := by cases h
theorem get {f : Ch → M α} {b} (h : Run B (get >>= f) c l b c') : Run B (f c) c l b c' := h
theorem set {f : Unit → M α} {b x} (h : Run B (set x >>= f) c l b c') : Run B (f ()) x l b c' := h
theorem lp {f : LP → M α} {b} (h : Run B (lp >>= f) c l b c') : Run B (f c.par.ly[c.ly]!) c l b c' := h
theorem term {f : Bool → M α} {b} (h : Run B (term >>= f) c l b c') : Run B (f (c.ly + 1 = c.par.ly.size)) c l b c' := h
theorem need {f : Unit → M α} {b x s} (h : Run B (need x s >>= f) c l b c') : x = true ∧ Run B (f ()) c l b c' := by
  cases x; exacts [(by cases h), ⟨rfl, h⟩]
end Run
/-- p leaves the state alone; its events and value have P -/
def Does (B : Lg') (p : M α) (P : List Ev → α → Prop) : Prop := ∀ c l a c', Run B p c l a c' → c' = c ∧ P l a
/-- and shows no event -/
abbrev Mute (B : Lg') (p : M α) (P : α → Prop) : Prop := Does B p fun l a => l = [] ∧ P a
namespace Does
theorem step {p : M α} {P} (d : Does B p P) {f : α → M β} {b} (h : Run B (p >>= f) c l b c') : ∃ l1 l2 a, l = l1 ++ l2 ∧ P l1 a ∧ Run B (f a) c l2 b c' :=
  have ⟨l1, l2, a, _, e, u, v⟩ := h.bind; have ⟨x, y⟩ := d _ _ _ _ u; ⟨l1, l2, a, e, y, x ▸ v⟩
theorem mono {p : M α} {P Q} (d : Does B p P) (h : ∀ l a, P l a → Q l a) : Does B p Q := fun _ _ _ _ r => (d _ _ _ _ r).imp_right (h _ _)
theorem map {p : M α} {f : α → β} {P : List Ev → β → Prop} (d : Does B p fun l a => P l (f a)) : Does B (f <$> p) P :=
  fun _ _ _ _ r => have ⟨_, e, u⟩ := r.map; e ▸ d _ _ _ _ u
end Does
namespace Mute
theorem step {p : M α} {P} (d : Mute B p P) {f : α → M β} {b} (h : Run B (p >>= f) c l b c') : ∃ a, P a ∧ Run B (f a) c l b c' :=
  have ⟨_, _, a, e, u, v⟩ := Does.step d h; ⟨a, u.2, by rwa [e, u.1]⟩
theorem bind {p : M α} {f : α → M β} {P Q} (d : Mute B p P) (e : ∀ a, P a → Does B (f a) Q) : Does B (p >>= f) Q :=
  fun _ _ _ _ r => have ⟨a, x, y⟩ := d.step r; e a x _ _ _ _ y
theorem pure {a : α} {P : α → Prop} (h : P a) : Mute B (pure a) P := fun _ _ _ _ r => have ⟨x, y, z⟩ := r.pure; ⟨y, x, z ▸ h⟩
theorem throw {s P} : Does B (throw s : M α) P := fun _ _ _ _ r => r.throw.elim
theorem imp {p : M α} {P Q} (d : Mute B p P) (h : ∀ a, P a → Q a) : Mute B p Q := d.mono fun _ a => .imp_right (h a)
theorem need {x s} : Mute B (need x s) fun _ => x = true := by cases x; exacts [throw, pure rfl]
theorem mapM {f : α → M β} {P : α → β → Prop} (h : ∀ x, Mute B (f x) (P x)) : ∀ xs : List α, Mute B (xs.mapM f) (List.Forall₂ P xs)
  | [] => pure .nil
  | x :: xs => by rw [List.mapM_cons]; exact (h x).bind fun _ u => (mapM h xs).bind fun _ v => pure (.cons u v)
theorem forIn {f : α → β → M (ForInStep β)} (h : ∀ x b, Mute B (f x b) fun _ => True) : ∀ (xs : List α) b, Mute B (forIn xs b f) fun _ => True
  | [], _ => pure trivial
  | x :: xs, b => by rw [List.forIn_cons]; exact (h x b).bind fun | .done _, _ => pure trivial | .yield _, _ => forIn h xs _
end Mute
theorem getB_d (n) : Mute B (getB n) fun b => ∃ pf p, b = slice pf p n := by intro c l a c' r; cases r; rename_i h; cases h; exact ⟨rfl, rfl, _, _, rfl⟩
theorem get64_d (n) : Mute B (get64 n) fun _ => True := .map ((getB_d n).imp fun _ _ => trivial)
theorem getS_d (n L) : Mute B (getS n L) fun a => ∃ b, a = (Array.range n).map fun i => bits b (i * L) L := .map ((getB_d _).imp fun b _ => ⟨b, rfl⟩)
theorem golomb_d (m) : Mute B (golomb m) fun _ => True := by
  unfold golomb; simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (Mute.forIn (fun _ _ => (get64_d 1).bind fun _ _ => ?_) _ _).bind fun _ _ => Mute.need.bind fun _ _ => ?_
  · split <;> exact Mute.pure trivial
  split
  · exact Mute.pure trivial
  refine (get64_d _).bind fun _ _ => ?_
  split
  exacts [Mute.pure trivial, (get64_d _).bind fun _ _ => Mute.pure trivial]
theorem absorb_d (p) : Does B (absorb p) fun l _ => l = [.abs p] := by intro c l a c' r; cases r; rename_i h; cases h; exact ⟨rfl, rfl⟩
theorem name_d (d k h i) : Does B (name d k h i) fun l _ => ∃ m : Dat, l = [.nam m] ∧ m.l = d ∧ m.r.b = i % 4294967296 := by
  intro c l a c' r; cases r; rename_i h; cases h; exact ⟨rfl, _, rfl, rfl, rfl⟩
theorem hash_d (t h j i cv m) : Mute B (hash t h j i cv m) fun d => ∃ y c, B (⟨tgNode y t h j 0 i, cv, m⟩, c) ∧ c.d = d :=
  .map (by intro c l a c' r; cases r; rename_i h; cases h; exact ⟨rfl, rfl, _, _, ‹_›, rfl⟩)
theorem send_d (n) : Does B (send n) fun l b => l = [.abs b] ∧ ∃ pf p, b = slice pf p n := (getB_d n).bind fun b u _ _ _ _ r => by
  obtain ⟨_, _, _, rfl, rfl, v⟩ := (absorb_d b).step r; obtain ⟨rfl, rfl, rfl⟩ := v.pure; exact ⟨rfl, rfl, u⟩
theorem chal_d (s thr gx) : Does B (chal s thr gx) fun l x => ∃ c, l = [.draw c] ∧ pass thr c ∧ x = c.co.xof := fun c l a c' r => by
  have k : ∀ s lo n, Does B (Co.xof <$> eff (.draw s thr lo n)) fun l x => ∃ c, l = [.draw c] ∧ pass thr c ∧ x = c.co.xof := fun _ _ _ =>
    .map (by intro c l a c' r; cases r; rename_i h; cases h; exact ⟨rfl, _, rfl, ‹_›, rfl⟩)
  have r := Run.get r; dsimp only at r; split at r
  exacts [(golomb_d _).bind (fun _ _ => k _ _ _) _ _ _ _ r, k _ _ _ _ _ _ _ r]
/-- the threshold of chalF -/
def thrF (lam s nu : ℕ) : ℕ := let t := 15 * 2 ^ (60 + s - lam) / nu; if t < 2 ^ 64 then t else 0
theorem chalF_r {k s nu x} (r : Run B (chalF k s nu) c l x c') : c' = c ∧ (c.par.g.i "lam" ≤ 60 + s ∧ 0 < 15 * 2 ^ (60 + s - c.par.g.i "lam") / nu) ∧
    ∃ y, l = [.draw y] ∧ pass (thrF (c.par.g.i "lam") s nu) y ∧ x = y.co.xof :=
  have ⟨a, r⟩ := (Run.get r).need; have ⟨b, r⟩ := r.need; have r := chal_d _ _ _ _ _ _ _ r; ⟨r.1, ⟨(of_decide_eq_true a).1, of_decide_eq_true b⟩, r.2⟩
theorem query_d (k t q thr gx tn) : Does B (query k t q thr gx tn) fun l x => ∃ c, l = [.draw c] ∧ c.test.toNat < thr ∧ x = X.draw t.n q c.co.xof ∧ x.1.size = q :=
  Mute.need.bind fun _ a _ _ _ _ r => by
    obtain ⟨_, _, _, rfl, ⟨y, rfl, u, rfl⟩, r⟩ := (chal_d _ _ _).step r; obtain ⟨b, r⟩ := r.need; obtain ⟨rfl, rfl, rfl⟩ := r.pure
    exact ⟨rfl, y, rfl, u.resolve_left (of_decide_eq_true a), rfl, (of_decide_eq_true b).1⟩
/-- on the last layer -/
theorem post_r {n s cl m} (t : c.ly + 1 = c.par.ly.size) (r : Run B (post n s cl) c l m c') :
    c' = c ∧ ∃ b, l = [.abs b] ∧ m = ⟨none, (Array.range n).map fun i => bitsF b (i * s) s⟩ := by
  have r := Run.term r; simp only [t, decide_true, Bool.not_true, Bool.false_eq_true, false_and, ite_false] at r
  obtain ⟨_, _, b, rfl, ⟨rfl, _⟩, v⟩ := (send_d _).step r; obtain ⟨rfl, rfl, rfl⟩ := v.pure; exact ⟨rfl, b, rfl, rfl⟩
end TerminalVerifier
