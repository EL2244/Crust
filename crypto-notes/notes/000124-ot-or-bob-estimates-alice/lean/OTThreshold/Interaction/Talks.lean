import OTThreshold.Interaction.Knowledge

/-! # Conversations

Alice holds `x`, Bob holds `y`, and both know a parameter `a`. `Talks e R τ` says that in `R a` exchanges of messages they
can make `τ a x y` public, and nothing else. Conversations can be held one after the other, and many at a time. -/

noncomputable section
namespace OTThreshold
open Complexity

/-! ## One party's side -/

section
variable {Ω : Type} {know : Ω → Tree} {M N : Ω → Type} [∀ ω, Coded (M ω)] [∀ ω, Coded (N ω)]

/-- A party that knows `know` can compute each of its messages from the earlier exchanges. -/
def Speaks (know : Ω → Tree) (own : ∀ ω, ℕ → M ω) (other : ∀ ω, ℕ → N ω) : Prop :=
  ∀ ⦃γ : Type⦄ ⦃c : γ → Tree⦄ (ω : γ → Ω) (k : γ → ℕ), PTree c (fun x => know (ω x)) →
    PTime c (fun x => before (own (ω x)) (k x)) → PTime c (fun x => before (other (ω x)) (k x)) →
      PTime c fun x => own (ω x) (k x)

/-- The first `R` terms of `m`, followed by `m'`. -/
def splice (R : ℕ) (m m' : ℕ → Tree) (k : ℕ) : Tree := if k < R then m k else m' (k - R)

variable {R k l : Ω → ℕ} {f g f' g' : Ω → ℕ → Tree}

theorem ptime_splice_left (h : PTime know fun ω => before (splice (R ω) (f ω) (f' ω)) (k ω)) (hl : PTime know l)
    (le : ∀ ω, l ω ≤ k ω) (le' : ∀ ω, l ω ≤ R ω) : PTime know fun ω => before (f ω) (l ω) :=
  ptime_stretch h (.const 0) hl (by simpa using le) fun ω j hj => by simp [splice, hj.trans_le (le' ω)]

theorem ptime_splice_right (h : PTime know fun ω => before (splice (R ω) (f ω) (f' ω)) (k ω)) (hR : PTime know R)
    (hl : PTime know l) (le : ∀ ω, R ω + l ω ≤ k ω) : PTime know fun ω => before (f' ω) (l ω) :=
  ptime_stretch h hR hl le fun ω j _ => by simp [splice]

theorem ptime_splice (h : PTime know fun ω => before (f ω) (R ω)) (h' : PTime know fun ω => before (f' ω) (l ω)) :
    PTime know fun ω => before (splice (R ω) (f ω) (f' ω)) (R ω + l ω) :=
  (h.finAppend h').congr fun ω => funext fun j => by induction j using Fin.addCases <;> simp [before, splice]

/-- The second conversation may use what the party has learned in the first. -/
theorem Speaks.splice {know' : Ω → Tree} (h : Speaks know f g) (h' : Speaks know' f' g') (hR : PTime know R)
    (learns : Yields know (fun ω => (before (f ω) (R ω), before (g ω) (R ω))) know') :
    Speaks know (fun ω => splice (R ω) (f ω) (f' ω)) fun ω => splice (R ω) (g ω) (g' ω) := by
  intro γ c ω k knows own other
  have hk : PTime c k := .of_listed_fin own.listed
  replace hR := hR.pull ω knows
  refine PTime.dite (f := fun x _ => f (ω x) (k x)) (g := fun x _ => f' (ω x) (k x - R (ω x))) (.ltNat hk hR) ?_ ?_
  · exact h (fun x : {x // k x < R (ω x)} => ω x) (fun x => k x) (knows.pull _ ptree_sub)
      (ptime_splice_left own.restrict hk.restrict (fun _ => le_rfl) fun x => x.2.le)
      (ptime_splice_left other.restrict hk.restrict (fun _ => le_rfl) fun x => x.2.le)
  · have late (x : {x // ¬k x < R (ω x)}) : R (ω x) ≤ k x := not_lt.1 x.2
    have rest (x : {x // ¬k x < R (ω x)}) := (Nat.add_sub_cancel' (late x)).le
    exact h' (fun x : {x // ¬k x < R (ω x)} => ω x) (fun x => k x - R (ω x))
      (learns (fun x : {x // ¬k x < R (ω x)} => ω x) (knows.pull _ ptree_sub)
        ((ptime_splice_left own.restrict hR.restrict late fun _ => le_rfl).pair
          (ptime_splice_left other.restrict hR.restrict late fun _ => le_rfl)))
      (ptime_splice_right own.restrict hR.restrict (hk.subNat hR).restrict rest)
      (ptime_splice_right other.restrict hR.restrict (hk.subNat hR).restrict rest)

/-- To hold many conversations at once, a party sends the table of its messages. -/
theorem Speaks.pi {Ω' : Type} {know' : Ω' → Tree} {ι : Ω' → Type} [∀ ω, Coded (ι ω)] [∀ ω, Finite (ι ω)]
    (h : Speaks know f g) (hι : Listed know' ι) (part : ∀ ω, ι ω → Ω)
    (knows_part : PTree (ext know' ι) fun p => know (part p.1 p.2)) :
    Speaks know' (fun ω k i => f (part ω i) k) fun ω k i => g (part ω i) k := fun _ _ ω k knows own other =>
  .lam (hι.pull ω knows) <| h (fun q : Σ x, ι (ω x) => part (ω q.1) q.2) (fun q => k q.1)
    (knows_part.pull _ (knows.ext_map ι)) (ptime_column own) (ptime_column other)

end

/-! ## Both parties -/

variable {α α' : Type} {e : α → Tree} {R R' : α → ℕ} {A B A' B' T T' : α → Type} [∀ a, Coded (A a)] [∀ a, Coded (B a)]
  [∀ a, Coded (A' a)] [∀ a, Coded (B' a)] [∀ a, Coded (T a)] [∀ a, Coded (T' a)] {τ : ∀ a, A a → B a → T a}

/-- There are messages `f` that Alice can compute and messages `g` that Bob can compute, and the first `R a` of each are the
same information as `τ a x y`. An execution `ω` consists of `a`, `x` and `y`. -/
structure Talks (e : α → Tree) (R : α → ℕ) (τ : ∀ a, A a → B a → T a) : Prop where
  rounds : PTime e R
  /-- Whoever has both `x` and `y` can hold the conversation alone, so the messages stay short. -/
  ptime : PTime (ext e fun a => A a × B a) fun ω => τ ω.1 ω.2.1 ω.2.2
  messages : ∃ f g : (Σ a, A a × B a) → ℕ → Tree,
    Speaks (fun ω => .node (e ω.1) (enc ω.2.1)) f g ∧ Speaks (fun ω => .node (e ω.1) (enc ω.2.2)) g f ∧
      Equivalent (fun ω => e ω.1) (fun ω => τ ω.1 ω.2.1 ω.2.2) fun ω => (before (f ω) (R ω.1), before (g ω) (R ω.1))

namespace Talks

/-- The messages may be of any types. -/
theorem of_messages {M N : α → Type} [∀ a, Coded (M a)] [∀ a, Coded (N a)] (f : ∀ ω : Σ a, A a × B a, ℕ → M ω.1)
    (g : ∀ ω : Σ a, A a × B a, ℕ → N ω.1) (hR : PTime e R)
    (hτ : PTime (ext e fun a => A a × B a) fun ω => τ ω.1 ω.2.1 ω.2.2)
    (alice : Speaks (fun ω => .node (e ω.1) (enc ω.2.1)) f g) (bob : Speaks (fun ω => .node (e ω.1) (enc ω.2.2)) g f)
    (same : Equivalent (fun ω => e ω.1) (fun ω => τ ω.1 ω.2.1 ω.2.2) fun ω => (before (f ω) (R ω.1), before (g ω) (R ω.1))) :
    Talks e R τ := by
  have codes {γ : Type} {c : γ → Tree} {U : γ → Type} [∀ x, Coded (U x)] {m : ∀ x, ℕ → U x} {k : γ → ℕ} :
      PTime c (fun x => before (fun j => enc (m x j)) (k x)) ↔ PTime c fun x => before (m x) (k x) :=
    ⟨fun h => .lam h.listed (h.unlam :), fun h => .lam h.listed (h.unlam :)⟩
  exact ⟨hR, hτ, fun ω k => enc (f ω k), fun ω k => enc (g ω k),
    fun _ _ ω k knows own other => alice ω k knows (codes.1 own) (codes.1 other),
    fun _ _ ω k knows own other => bob ω k knows (codes.1 own) (codes.1 other),
    fun _ _ ω he h => (codes.2 (same.forth ω he h).fst).pair (codes.2 (same.forth ω he h).snd),
    fun _ _ ω he h => same.back ω he ((codes.1 h.fst).pair (codes.1 h.snd))⟩

theorem recode (h : Talks e R τ) (τ' : ∀ a, A a → B a → T' a)
    (equal : Equivalent (fun ω : Σ a, A a × B a => e ω.1) (fun ω => τ ω.1 ω.2.1 ω.2.2) fun ω => τ' ω.1 ω.2.1 ω.2.2) :
    Talks e R τ' :=
  let ⟨f, g, alice, bob, same⟩ := h.messages
  ⟨h.rounds, equal.forth (fun ω => ω) ptree_ext h.ptime, f, g, alice, bob, .trans ⟨equal.back, equal.forth⟩ same⟩

theorem silent (hR : PTime e R) : Talks e R fun a (_ : A a) (_ : B a) => () := by
  refine of_messages (M := fun _ => Unit) (N := fun _ => Unit) (fun _ _ => ()) (fun _ _ => ()) hR (.const _)
    (fun _ _ _ _ _ _ _ => .const _) (fun _ _ _ _ _ _ _ => .const _) ⟨fun _ _ ω he _ => ?_, fun _ _ _ _ _ => .const _⟩
  have nothing := PTime.lam (f := fun _ _ => ()) (.fin (hR.pull (fun x => (ω x).1) he)) (.const _)
  exact nothing.pair nothing

/-- Each party sends one message. -/
theorem exchange {f : ∀ a, A a → T a} {g : ∀ a, B a → T' a} (hf : PTime (ext e A) fun p => f p.1 p.2)
    (hg : PTime (ext e B) fun p => g p.1 p.2) : Talks e (fun _ => 1) fun a x y => (f a x, g a y) :=
  of_messages (fun ω _ => f ω.1 ω.2.1) (fun ω _ => g ω.1 ω.2.2) (.const 1)
    ((ptime_on hf Sigma.fst ptree_ext PTime.var.fst).pair (ptime_on hg Sigma.fst ptree_ext PTime.var.snd))
    (fun _ _ ω _ knows _ _ => hf.pull (fun x => ⟨(ω x).1, (ω x).2.1⟩) knows)
    (fun _ _ ω _ knows _ _ => hg.pull (fun x => ⟨(ω x).1, (ω x).2.2⟩) knows)
    ⟨fun _ _ _ _ h => .pair (.lam (.const _) h.fst.weaken) (.lam (.const _) h.snd.weaken),
      fun _ _ _ _ h => ((h.fst.app _ (fun _ => 0) (.const _)).pair (h.snd.app _ (fun _ => 0) (.const _)) :)⟩

theorem aliceSends {f : ∀ a, A a → T a} (hf : PTime (ext e A) fun p => f p.1 p.2) :
    Talks e (fun _ => 1) fun a x (_ : B a) => f a x :=
  (exchange (g := fun _ _ => ()) hf (.const _)).recode _ .with_unit

theorem bobSends {g : ∀ a, B a → T a} (hg : PTime (ext e B) fun p => g p.1 p.2) :
    Talks e (fun _ => 1) fun a (_ : A a) y => g a y :=
  (exchange (f := fun _ _ => ()) (.const _) hg).recode _ ⟨fun _ _ _ _ h => h.snd, fun _ _ _ _ h => (PTime.const _).pair h⟩

/-- The common parameter may be computed from another. -/
theorem pull {e' : α' → Tree} (h : Talks e R τ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Talks e' (fun a => R (φ a)) fun a => τ (φ a) := by
  obtain ⟨f, g, alice, bob, same⟩ := h.messages
  let inner (ω : Σ a, A (φ a) × B (φ a)) : Σ a, A a × B a := ⟨φ ω.1, ω.2⟩
  exact ⟨h.rounds.pull φ hφ, h.ptime.pull inner (hφ.ext_map fun a => A a × B a), fun ω => f (inner ω), fun ω => g (inner ω),
    fun _ _ ω k knows => alice (fun x => inner (ω x)) k ((hφ.pull (fun x => (ω x).1) knows.fst).node knows.snd),
    fun _ _ ω k knows => bob (fun x => inner (ω x)) k ((hφ.pull (fun x => (ω x).1) knows.fst).node knows.snd),
    fun _ _ ω he => same.forth (fun x => inner (ω x)) (hφ.pull (fun x => (ω x).1) he),
    fun _ _ ω he => same.back (fun x => inner (ω x)) (hφ.pull (fun x => (ω x).1) he)⟩

/-- Each party first computes what it will talk about. -/
theorem comp (h : Talks e R τ) (u : ∀ a, A' a → A a) (v : ∀ a, B' a → B a) (hu : PTime (ext e A') fun p => u p.1 p.2)
    (hv : PTime (ext e B') fun p => v p.1 p.2) : Talks e R fun a x y => τ a (u a x) (v a y) := by
  obtain ⟨f, g, alice, bob, same⟩ := h.messages
  let inner (ω : Σ a, A' a × B' a) : Σ a, A a × B a := ⟨ω.1, u ω.1 ω.2.1, v ω.1 ω.2.2⟩
  exact ⟨h.rounds, h.ptime.pull inner (ptree_ext.node
      ((ptime_on hu Sigma.fst ptree_ext PTime.var.fst).pair (ptime_on hv Sigma.fst ptree_ext PTime.var.snd))),
    fun ω => f (inner ω), fun ω => g (inner ω),
    fun _ _ ω k knows => alice (fun x => inner (ω x)) k (knows.fst.node (hu.pull (fun x => ⟨(ω x).1, (ω x).2.1⟩) knows)),
    fun _ _ ω k knows => bob (fun x => inner (ω x)) k (knows.fst.node (hv.pull (fun x => ⟨(ω x).1, (ω x).2.2⟩) knows)),
    fun _ _ ω => same.forth fun x => inner (ω x), fun _ _ ω => same.back fun x => inner (ω x)⟩

/-- One conversation after another. The second is about values `u` and `v` that the parties know after the first. -/
theorem seq {τ' : ∀ a, A' a → B' a → T' a} (h : Talks e R τ) (h' : Talks e R' τ') (u : ∀ a, A a → B a → A' a)
    (v : ∀ a, A a → B a → B' a)
    (hu : Yields (fun ω : Σ a, A a × B a => e ω.1) (fun ω => (ω.2.1, τ ω.1 ω.2.1 ω.2.2)) fun ω => u ω.1 ω.2.1 ω.2.2)
    (hv : Yields (fun ω : Σ a, A a × B a => e ω.1) (fun ω => (ω.2.2, τ ω.1 ω.2.1 ω.2.2)) fun ω => v ω.1 ω.2.1 ω.2.2) :
    Talks e (fun a => R a + R' a) fun a x y => (τ a x y, τ' a (u a x y) (v a x y)) := by
  obtain ⟨f, g, alice, bob, same⟩ := h.messages
  obtain ⟨f', g', alice', bob', same'⟩ := h'.messages
  let next (ω : Σ a, A a × B a) : Σ a, A' a × B' a := ⟨ω.1, u ω.1 ω.2.1 ω.2.2, v ω.1 ω.2.1 ω.2.2⟩
  have alone := (hu (fun ω => ω) ptree_ext (PTime.var.fst.pair h.ptime)).pair
    (hv (fun ω => ω) ptree_ext (PTime.var.snd.pair h.ptime))
  refine ⟨h.rounds.addNat h'.rounds, h.ptime.pair (h'.ptime.pull next (ptree_ext.node alone)),
    fun ω => splice (R ω.1) (f ω) (f' (next ω)), fun ω => splice (R ω.1) (g ω) (g' (next ω)), ?_, ?_, ?_, ?_⟩
  · exact alice.splice (fun _ _ ω => alice' fun x => next (ω x)) (h.rounds.pull Sigma.fst PTree.self.fst)
      (know' := fun ω => .node (e ω.1) (enc (next ω).2.1)) fun _ _ ω knows said =>
        knows.fst.node (hu ω knows.fst (knows.snd.node (same.back ω knows.fst said)))
  · exact bob.splice (fun _ _ ω => bob' fun x => next (ω x)) (h.rounds.pull Sigma.fst PTree.self.fst)
      (know' := fun ω => .node (e ω.1) (enc (next ω).2.2)) fun _ _ ω knows said =>
        knows.fst.node (hv ω knows.fst (knows.snd.node (same.back ω knows.fst (said.snd.pair said.fst))))
  · intro _ _ ω he said
    have first := same.forth ω he said.fst
    have second := same'.forth (fun x => next (ω x)) he said.snd
    exact (ptime_splice first.fst second.fst).pair (ptime_splice first.snd second.snd)
  · intro _ _ ω he said
    have hR := h.rounds.pull (fun x => (ω x).1) he
    have hR' := h'.rounds.pull (fun x => (ω x).1) he
    exact (same.back ω he ((ptime_splice_left said.fst hR (fun _ => Nat.le_add_right ..) fun _ => le_rfl).pair
        (ptime_splice_left said.snd hR (fun _ => Nat.le_add_right ..) fun _ => le_rfl))).pair
      (same'.back (fun x => next (ω x)) he ((ptime_splice_right said.fst hR hR' fun _ => le_rfl).pair
        (ptime_splice_right said.snd hR hR' fun _ => le_rfl)))

theorem pair {τ' : ∀ a, A a → B a → T' a} (h : Talks e R τ) (h' : Talks e R' τ') :
    Talks e (fun a => R a + R' a) fun a x y => (τ a x y, τ' a x y) :=
  h.seq h' (fun _ x _ => x) (fun _ _ y => y) (fun _ _ _ _ known => known.fst) fun _ _ _ _ known => known.fst

theorem prod {τ' : ∀ a, A' a → B' a → T' a} (h : Talks e R τ) (h' : Talks e R' τ') :
    Talks e (fun a => R a + R' a) fun a (x : A a × A' a) (y : B a × B' a) => (τ a x.1 y.1, τ' a x.2 y.2) :=
  (h.comp (fun _ => Prod.fst) (fun _ => Prod.fst) PTime.var.fst PTime.var.fst).pair
    (h'.comp (fun _ => Prod.snd) (fun _ => Prod.snd) PTime.var.snd PTime.var.snd)

theorem mono (h : Talks e R τ) (hR' : PTime e R') (le : ∀ a, R a ≤ R' a) : Talks e R' τ := by
  simpa only [Nat.add_sub_cancel' (le _)] using (h.pair (silent (hR'.subNat h.rounds))).recode τ .with_unit

/-- Polynomially many conversations at the same time. -/
theorem pi {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {A B T : (Σ a, ι a) → Type} [∀ p, Coded (A p)]
    [∀ p, Coded (B p)] [∀ p, Coded (T p)] {τ : ∀ p, A p → B p → T p} (hι : Listed e ι) (hR : PTime e R)
    (h : Talks (ext e ι) (fun p => R p.1) τ) :
    Talks e R fun a (x : ∀ i, A ⟨a, i⟩) (y : ∀ i, B ⟨a, i⟩) i => τ ⟨a, i⟩ (x i) (y i) := by
  obtain ⟨f, g, alice, bob, same⟩ := h.messages
  let Ω := Σ a, (∀ i, A ⟨a, i⟩) × ∀ i, B ⟨a, i⟩
  let part (ω : Ω) (i : ι ω.1) : Σ p, A p × B p := ⟨⟨ω.1, i⟩, ω.2.1 i, ω.2.2 i⟩
  refine of_messages (M := fun a => ι a → Tree) (N := fun a => ι a → Tree) (fun ω k i => f (part ω i) k)
    (fun ω k i => g (part ω i) k) hR (.lam (hι.pull _ ptree_ext) ?_) (alice.pi (hι.pull _ PTree.self.fst) part ?_)
    (bob.pi (hι.pull _ PTree.self.fst) part ?_) ⟨?_, ?_⟩
  · exact h.ptime.pull (Sigma.uncurry part) (.ext_mk (ptree_ext.ext_map ι) (by dsimp only [Sigma.uncurry, part]; ptime))
  · exact (PTree.self.fst.fst.node PTree.self.snd).node (PTime.unlam (f := fun ω : Ω => ω.2.1) PTree.self.snd)
  · exact (PTree.self.fst.fst.node PTree.self.snd).node (PTime.unlam (f := fun ω : Ω => ω.2.2) PTree.self.snd)
  · intro γ _ ω he said
    have each := same.forth (fun q : Σ x : γ, ι (ω x).1 => part (ω q.1) q.2) (he.ext_map ι) said.unlam
    exact (ptime_of_columns (.fin (hR.pull _ he)) (hι.pull _ he) each.fst).pair
      (ptime_of_columns (.fin (hR.pull _ he)) (hι.pull _ he) each.snd)
  · intro γ _ ω he said
    exact .lam (hι.pull _ he) (same.back (fun q : Σ x : γ, ι (ω x).1 => part (ω q.1) q.2) (he.ext_map ι)
      ((ptime_column said.fst).pair (ptime_column said.snd)))

end Talks
end OTThreshold
