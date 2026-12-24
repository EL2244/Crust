import ShortCollisions.MerkleDamgard.Graph

/-!
# The edge that completes a collision

Add edges one at a time to a graph whose short walks form trees. They go on forming trees until an edge *closes* a pair of walks:
it leads from a descendant of some `u` to an ancestor of a descendant of `u`.
-/

noncomputable section
namespace ShortCollisions.MD

variable {V Block : Type} {H : V × Block → V} {G G' : V × Block → Prop} {B j : ℕ} {u v : V}

/-- A walk stays in `G`, or has a first edge outside it. -/
theorem isWalk_or_leaves (H : V × Block → V) (G : V × Block → Prop) (u : V) (m : List Block) :
    IsWalk H G u m ∨ ∃ m₁ b m₂, m = m₁ ++ b :: m₂ ∧ IsWalk H G u m₁ ∧ ¬G (mdHash H u m₁, b) := by
  induction m generalizing u with
  | nil => exact .inl trivial
  | cons b m ih =>
    by_cases first : G (u, b)
    · rcases ih (H (u, b)) with walk | ⟨m₁, c, m₂, rfl, walk, leaves⟩
      exacts [.inl ⟨first, walk⟩, .inr ⟨b :: m₁, c, m₂, rfl, ⟨first, walk⟩, leaves⟩]
    · exact .inr ⟨[], b, m, rfl, trivial, first⟩

/-- A walk that leaves `G'` reaches, within `G'`, the first edge by which it does so. -/
theorem Reaches.or_first_outside (h : Reaches H G j u v) (G' : V × Block → Prop) :
    Reaches H G' j u v ∨ ∃ e, G e ∧ ¬G' e ∧ Reaches H G' j u e.1 := by
  obtain ⟨m, short, walk, ends⟩ := h
  rcases isWalk_or_leaves H G' u m with inside | ⟨m₁, b, m₂, rfl, inside, leaves⟩
  · exact .inl ⟨m, short, inside, ends⟩
  · exact .inr ⟨_, (isWalk_append.1 walk).2.1, leaves, m₁, by simp at short; omega, inside, rfl⟩

/-- Likewise it ends, within `G'`, after a last edge outside `G'`. -/
theorem Reaches.or_last_outside (h : Reaches H G j u v) (G' : V × Block → Prop) :
    Reaches H G' j u v ∨ ∃ e, G e ∧ ¬G' e ∧ Reaches H G' j (H e) v ∧ ∃ i < j, Reaches H G i u e.1 := by
  obtain ⟨m, short, walk, ends⟩ := h
  induction m generalizing u j with
  | nil => exact .inl ⟨[], short, trivial, ends⟩
  | cons b m ih =>
    rw [List.length_cons] at short
    rcases ih le_rfl walk.2 ends with inside | ⟨e, he, outside, inside, i, lt, before⟩
    · by_cases first : G' (u, b)
      · exact .inl (((Reaches.edge first).trans inside).of_le (by omega))
      · exact .inr ⟨_, walk.1, first, inside.of_le (by omega), 0, by omega, .refl _ _⟩
    · exact .inr ⟨e, he, outside, inside.of_le (by omega), 1 + i, by omega, (Reaches.edge walk.1).trans before⟩

/-- An edge from `w` to `y` would give a second way from `u` to one of its descendants. -/
def Closes (H : V × Block → V) (G : V × Block → Prop) (B : ℕ) (u w y : V) : Prop :=
  Reaches H G B u w ∧ ∃ v, Reaches H G B u v ∧ Reaches H G B y v

theorem Closes.mono {w y : V} (h : Closes H G B u w y) (sub : ∀ x, G x → G' x) : Closes H G' B u w y :=
  ⟨h.1.mono sub, h.2.imp fun _ h => ⟨h.1.mono sub, h.2.mono sub⟩⟩

theorem TreeAt.subgraph (h : TreeAt H G' B u) (sub : ∀ x, G x → G' x) : TreeAt H G B u :=
  fun m m' short short' walk walk' => h m m' short short' (walk.mono sub) (walk'.mono sub)

theorem treeAt_of_no_edges (empty : ∀ x, ¬G x) : TreeAt H G B u := by
  rintro (_ | ⟨b, m⟩) (_ | ⟨b', m'⟩) - - walk walk' -
  exacts [rfl, (empty _ walk'.1).elim, (empty _ walk.1).elim, (empty _ walk.1).elim]

/-- **An edge that closes nothing leaves the trees as trees.** This is the paper's lemma on two walks. -/
theorem treeAt_add_edge {e : V × Block} (trees : ∀ u, TreeAt H G' B u) (sub : ∀ x, G x → G' x ∨ x = e)
    (harmless : ∀ u, ¬Closes H G' B u e.1 (H e)) (u : V) : TreeAt H G B u := by
  -- A walk that used `e` twice would contain a cycle that `e` closes.
  have once (m : List Block) (short : m.length ≤ B) (walk : IsWalk H G u m) : IsWalk H G' u m ∨
      ∃ m₁ m₂, m = m₁ ++ e.2 :: m₂ ∧ (m₁.length ≤ B ∧ IsWalk H G' u m₁ ∧ mdHash H u m₁ = e.1) ∧
        m₂.length ≤ B ∧ IsWalk H G' (H e) m₂ ∧ mdHash H (H e) m₂ = mdHash H u m := by
    refine (isWalk_or_leaves H G' u m).imp_right ?_
    rintro ⟨m₁, b, m₂, rfl, before, leaves⟩
    obtain ⟨-, here, after⟩ := isWalk_append.1 walk
    obtain rfl := (sub _ here).resolve_left leaves
    simp only [List.length_append, List.length_cons] at short
    refine ⟨m₁, m₂, rfl, ⟨by omega, before, rfl⟩, by omega, (isWalk_or_leaves H G' _ m₂).resolve_right ?_, by simp⟩
    rintro ⟨m₃, c, m₄, rfl, between, leaves⟩
    have again := (sub _ (isWalk_append.1 after).2.1).resolve_left leaves
    exact harmless _ ⟨⟨m₃, by simp at short; omega, between, congrArg Prod.fst again⟩, _, .refl _ _, .refl _ _⟩
  -- If only one of two colliding walks uses `e`, then `e` closes them. If both do, they agree before it and after it.
  intro m m' short short' walk walk' collide
  rcases once m short walk with old | ⟨m₁, m₂, split, before, after⟩ <;>
    rcases once m' short' walk' with old' | ⟨m₁', m₂', split', before', after'⟩
  · exact trees u m m' short short' old old' collide
  · exact (harmless u ⟨⟨m₁', before'⟩, _, ⟨m, short, old, collide⟩, m₂', after'⟩).elim
  · exact (harmless u ⟨⟨m₁, before⟩, _, ⟨m', short', old', collide.symm⟩, m₂, after⟩).elim
  · rw [split, split', trees u m₁ m₁' before.1 before'.1 before.2.1 before'.2.1 (before.2.2.trans before'.2.2.symm),
      trees (H e) m₂ m₂' after.1 after'.1 after.2.1 after'.2.1 (by rw [after.2.2, after'.2.2, collide])]

end ShortCollisions.MD
