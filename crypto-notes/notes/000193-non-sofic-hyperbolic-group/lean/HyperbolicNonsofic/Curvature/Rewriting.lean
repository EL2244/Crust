import HyperbolicNonsofic.Curvature.Newman
import HyperbolicNonsofic.Curvature.TriangleComplex

/-!
# Straightening paths

Two consecutive edges of a path can be cancelled if the second undoes the first, or replaced by the third side if they
lie in a triangle. If they are two sides of a rhombus made of two triangles, the other two sides are equally short, and
the orientations break the tie.

When the links have no cycles of length four, the order in which these moves are made does not matter. So in a simply
connected complex all paths between two vertices straighten to the same one. This is the combinatorial form of the
Cartan–Hadamard theorem, and takes its place.
-/

namespace HyperbolicNonsofic.TriangleComplex

open Relation

variable {V : Type} (Y : TriangleComplex V)

/-- The labels `c` on the edges multiply to `1` around every triangle. -/
def IsCocycle {Γ : Type} [Group Γ] (c : V → V → Γ) : Prop := ∀ ⦃u v w⦄, Y.Tri u v w → c u v * c v w * c w u = 1

/-- The complex is connected and every homomorphism from its fundamental group is trivial: each cocycle, with values in
any group, comes from a function on the vertices. -/
structure SimplyConnected : Prop where
  connected : Y.graph.Connected
  exists_potential : ∀ {Γ : Type} [Group Γ] {c : V → V → Γ}, Y.IsCocycle c →
    ∃ f : V → Γ, ∀ ⦃u v⦄, Y.Arc u v → f u * c u v = f v

/-- `Move u v w m` says that the path `uvw` may be replaced by the list of edges `m`. -/
inductive Move (u v w : V) : List (V × V) → Prop
  | cancel : u = w → Move u v w []
  | forward : Y.Tri u v w → Move u v w [(u, w)]
  | backward : Y.Tri w v u → Move u v w [(u, w)]
  | flip {v'} : Y.Tri u v v' → Y.Tri w v v' → Move u v w [(u, v'), (v', w)]

/-- One move, made anywhere in a list of edges. -/
inductive Step : List (V × V) → List (V × V) → Prop
  | head {u v w m l} : Y.Move u v w m → Step ((u, v) :: (v, w) :: l) (m ++ l)
  | cons {e l l'} : Step l l' → Step (e :: l) (e :: l')

/-- `IsPath o v l` says that the edges `l` lead from `v` to `o`. We use plain lists, and not Mathlib's walks, because
`prepend` must be able to put any edge in front of any list. -/
def IsPath (o : V) : V → List (V × V) → Prop
  | v, [] => v = o
  | v, (a, b) :: l => a = v ∧ Y.graph.Adj a b ∧ IsPath o b l

open Classical in
/-- A list of edges, read as a number in base two with the digits 1 and 2 for the two orientations. -/
noncomputable def weight : List (V × V) → ℕ
  | [] => 0
  | (a, b) :: l => (if Y.Arc a b then 1 else 2) + 2 * weight l

variable {Y} {o u v v' w x : V} {l l' m m' : List (V × V)}

theorem Step.cancel : Y.Step ((u, v) :: (v, u) :: l) l := .head (.cancel rfl)

theorem Step.forward (h : Y.Tri u v w) : Y.Step ((u, v) :: (v, w) :: l) ((u, w) :: l) := .head (.forward h)

theorem Step.backward (h : Y.Tri w v u) : Y.Step ((u, v) :: (v, w) :: l) ((u, w) :: l) := .head (.backward h)

theorem Step.flip (h : Y.Tri u v v') (h' : Y.Tri w v v') : Y.Step ((u, v) :: (v, w) :: l) ((u, v') :: (v', w) :: l) :=
  .head (.flip h h')

theorem Step.append (h : Y.Step l l') : ∀ m, Y.Step (m ++ l) (m ++ l')
  | [] => h
  | _ :: m => (h.append m).cons

/-! ## Straightening ends, and keeps paths short -/

theorem Step.weight_lt (h : Y.Step l l') : Y.weight l' < Y.weight l := by
  induction h with
  | cons _ ih => simpa [weight] using ih
  | head h =>
    cases h with
    | flip h h' => simp [weight, h.arc₁₂, h'.arc₁₂.asymm, h.arc₃₁.asymm, h'.arc₃₁]; omega
    | _ => simp only [weight, List.cons_append, List.nil_append]; split_ifs <;> omega

theorem Step.length_le (h : Y.Step l l') : l'.length ≤ l.length := by
  induction h with
  | cons _ ih => simpa using ih
  | head h => cases h <;> simp; omega

theorem Step.isPath (h : Y.Step l l') (p : Y.IsPath o v l) : Y.IsPath o v l' := by
  induction h generalizing v with
  | cons _ ih => exact ⟨p.1, p.2.1, ih p.2.2⟩
  | head h =>
    obtain ⟨rfl, -, -, -, p⟩ := p
    cases h with
    | cancel e => exact e ▸ p
    | forward h => exact ⟨rfl, .inr h.arc₃₁, p⟩
    | backward h => exact ⟨rfl, .inl h.arc₃₁, p⟩
    | flip h h' => exact ⟨rfl, .inr h.arc₃₁, rfl, .inl h'.arc₃₁, p⟩

/-! ## The order of the moves does not matter -/

/-- Two moves on the same two edges. Here, and not in the next lemma, curvature is needed: a path is a pair of sides of
at most one rhombus. -/
theorem Move.join (square : Y.NoSquareAt v) (h : Y.Move u v w m) (h' : Y.Move u v w m') :
    Join (ReflTransGen Y.Step) (m ++ l) (m' ++ l) := by
  by_cases e : u = w
  · subst e
    have cancels {m} (h : Y.Move u v u m) : ReflTransGen Y.Step (m ++ l) l := by
      rcases h with _ | h | h | _
      exacts [.refl, (h.arc₃₁.ne rfl).elim, (h.arc₃₁.ne rfl).elim, .single .cancel]
    exact ⟨l, cancels h, cancels h'⟩
  suffices m = m' from this ▸ ⟨_, .refl, .refl⟩
  match h, h' with
  | .cancel h, _ | _, .cancel h => exact (e h).elim
  | .forward _, .forward _ | .forward _, .backward _ | .backward _, .forward _ | .backward _, .backward _ => rfl
  | .forward h, .flip _ h' | .flip _ h', .forward h => exact (h.arc₂₃.asymm h'.arc₁₂).elim
  | .backward h, .flip h' _ | .flip h' _, .backward h => exact (h.arc₂₃.asymm h'.arc₁₂).elim
  | .flip h₁ h₂, .flip h₁' h₂' => rw [(square h₁.rotate h₁'.rotate h₂'.rotate h₂.rotate).resolve_right e]

/-- Two moves that share the middle edge of the path `uvwx`. -/
theorem Move.join_overlap (h : Y.Move u v w m) (h' : Y.Move v w x m') :
    Join (ReflTransGen Y.Step) (m ++ (w, x) :: l) ((u, v) :: (m' ++ l)) := by
  match h, h' with
  | .cancel e, .cancel e' => subst e e'; exact ⟨_, .refl, .refl⟩
  | .cancel e, .forward k => subst e; exact ⟨_, .refl, .single (.backward k.rotate.rotate)⟩
  | .cancel e, .backward k => subst e; exact ⟨_, .refl, .single (.forward k.rotate)⟩
  | .cancel e, .flip k k' => subst e; exact ⟨_, .refl, .head (.backward k.rotate.rotate) (.single (.forward k'.rotate))⟩
  | .forward h, .cancel e => subst e; exact ⟨_, .single (.backward h.rotate), .refl⟩
  | .backward h, .cancel e => subst e; exact ⟨_, .single (.forward h.rotate.rotate), .refl⟩
  | .flip h₁ h₂, .cancel e =>
    subst e; exact ⟨_, .head (.cons (.forward h₂.rotate.rotate)) (.single (.backward h₁.rotate)), .refl⟩
  | .forward h, .forward k => exact ⟨_, .refl, .single (.flip h k.rotate.rotate)⟩
  | .backward h, .backward k => exact ⟨_, .single (.flip h.rotate.rotate k), .refl⟩
  | .forward h, .flip k k' => exact ⟨_, .refl, .head (.flip h k.rotate.rotate) (.single (.cons (.forward k'.rotate)))⟩
  | .flip h h', .backward k => exact ⟨_, .head (.cons (.flip h'.rotate.rotate k)) (.single (.backward h.rotate)), .refl⟩
  -- In the other cases the two moves orient the middle edge in opposite ways.
  | .forward h, .backward k => exact (h.arc₂₃.asymm k.arc₂₃).elim
  | .backward h, .forward k | .backward h, .flip k _ | .flip _ h, .forward k | .flip _ h, .flip k _ =>
    exact (h.arc₁₂.asymm k.arc₁₂).elim

theorem Step.join (hY : Y.NonpositivelyCurved) {a b c : List (V × V)} (hb : Y.Step a b) (hc : Y.Step a c) :
    Join (ReflTransGen Y.Step) b c := by
  have first {u v w m l c} (h : Y.Move u v w m) (hc : Y.Step ((u, v) :: (v, w) :: l) c) :
      Join (ReflTransGen Y.Step) (m ++ l) c := by
    cases hc with
    | head h' => exact h.join (hY v) h'
    | cons hc =>
      cases hc with
      | head h' => exact h.join_overlap h'
      | cons hc => exact ⟨_, .single (hc.append m), .single (.head h)⟩
  induction hb generalizing c with
  | head h => exact first h hc
  | @cons e _ _ hb ih =>
    cases hc with
    | head h => exact (first h hb.cons).imp fun _ => And.symm
    | cons hc =>
      obtain ⟨d, h₁, h₂⟩ := ih hc
      have lift := ReflTransGen.lift (r := Y.Step) (p := Y.Step) (e :: ·) fun _ _ => .cons
      exact ⟨e :: d, lift _ _ h₁, lift _ _ h₂⟩

/-! ## Simply connected complexes -/

/-- Putting an edge in front permutes the lists of edges, taken up to moves. -/
def prepend (Y : TriangleComplex V) (u v : V) : Equiv.Perm (Quot Y.Step) where
  toFun := Quot.map ((u, v) :: ·) fun _ _ => .cons
  invFun := Quot.map ((v, u) :: ·) fun _ _ => .cons
  left_inv := by rintro ⟨l⟩; exact Quot.sound .cancel
  right_inv := by rintro ⟨l⟩; exact Quot.sound .cancel

theorem isCocycle_prepend : Y.IsCocycle Y.prepend := fun u v w h => by
  ext ⟨l⟩
  exact (Quot.sound (Step.forward h)).trans (Quot.sound .cancel)

/-- Any two paths with the same ends are related by moves and their inverses. -/
theorem SimplyConnected.homotopic (hY : Y.SimplyConnected) (p : Y.IsPath o v l) (p' : Y.IsPath o v l') :
    Quot.mk Y.Step l = Quot.mk Y.Step l' := by
  obtain ⟨f, hf⟩ := hY.exists_potential isCocycle_prepend
  have transport {v l} (p : Y.IsPath o v l) : f v (.mk _ l) = f o (.mk _ []) := by
    induction l generalizing v with
    | nil => rw [show v = o from p]
    | cons e l ih =>
      obtain ⟨rfl, adj, p⟩ := p
      have : f e.1 * Y.prepend e.1 e.2 = f e.2 :=
        adj.elim (hf ·) fun h => (eq_mul_inv_of_mul_eq (hf h)).symm
      rw [← ih p, ← this]
      rfl
  exact (f v).injective ((transport p).trans (transport p').symm)

theorem exists_isPath (p : Y.graph.Walk v o) : ∃ l, Y.IsPath o v l ∧ l.length = p.length := by
  induction p with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons h _ ih => obtain ⟨l, hl, e⟩ := ih; exact ⟨(_, _) :: l, ⟨rfl, h, hl⟩, by simp [e]⟩

theorem IsPath.exists_walk (p : Y.IsPath o v l) : ∃ q : Y.graph.Walk v o, q.length = l.length := by
  induction l generalizing v with
  | nil => obtain rfl : v = o := p; exact ⟨.nil, rfl⟩
  | cons e l ih => obtain ⟨rfl, h, p⟩ := p; obtain ⟨q, hq⟩ := ih p; exact ⟨.cons h q, by simp [hq]⟩

/-- A path is straight if no move applies to it. -/
def IsStraight (Y : TriangleComplex V) (o v : V) (l : List (V × V)) : Prop := Y.IsPath o v l ∧ ∀ l', ¬ Y.Step l l'

/-- **Any two vertices are joined by exactly one straight path, and it is a geodesic.** -/
theorem SimplyConnected.exists_unique_straight (hY : Y.SimplyConnected) (curved : Y.NonpositivelyCurved) (o v : V) :
    ∃ l, l.length = Y.graph.dist o v ∧ ∀ l', Y.IsStraight o v l' ↔ l' = l := by
  obtain ⟨normal, reaches, stop, invariant⟩ :=
    exists_normalForm Y.weight (fun _ _ => Step.weight_lt) fun _ _ _ => Step.join curved
  obtain ⟨p, hp⟩ := hY.connected.exists_walk_length_eq_dist v o
  obtain ⟨l, path, hl⟩ := exists_isPath p
  have keeps {l'} (h : ReflTransGen Y.Step l l') : Y.IsPath o v l' ∧ l'.length ≤ l.length := by
    induction h with
    | refl => exact ⟨path, le_rfl⟩
    | tail _ h ih => exact ⟨h.isPath ih.1, h.length_le.trans ih.2⟩
  obtain ⟨path', short⟩ := keeps (reaches l)
  refine ⟨normal l, ?_, fun l' => ⟨fun h => ?_, fun e => e ▸ ⟨path', stop l⟩⟩⟩
  · obtain ⟨q, hq⟩ := path'.exists_walk
    have := SimpleGraph.dist_le q
    rw [SimpleGraph.dist_comm]
    omega
  · calc l' = normal l' := ((reflTransGen_iff_eq h.2).1 (reaches l')).symm
      _ = normal l := congrArg (Quot.lift normal invariant) (hY.homotopic h.1 path)

end HyperbolicNonsofic.TriangleComplex
