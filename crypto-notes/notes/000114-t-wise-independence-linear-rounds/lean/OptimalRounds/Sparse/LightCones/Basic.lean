import OptimalRounds.Sparse.ColumnGraph

/-!
# Light cones

A word of the state after a round depends only on one input column of the state before it. Following these dependencies
for `h` rounds gives the backward light cone of depth `h` (Definition 13.3). The forward light cone is the backward one
in the reversed graph.
-/

noncomputable section

open Finset

namespace OptimalRounds.Sparse.ColumnGraph

variable {Pos : Type} [Fintype Pos] {m a : ℕ} (H : ColumnGraph Pos m a)

/-- The positions on which the words in `A` depend, `h` rounds earlier. -/
def lightCone : ℕ → Finset Pos → Finset Pos
  | 0, A => A
  | h + 1, A => {j | H.input j ∈ (lightCone h A).image H.output}

/-- The positions `p 0, …, p h` go back in time, each depending on the next. -/
def IsWalk (h : ℕ) (p : ℕ → Pos) : Prop := ∀ j < h, H.input (p (j + 1)) = H.output (p j)

/-- `part` is a set of one to eight positions of `A` whose light cone of depth `h` avoids that of the rest of `A`. -/
structure IsSmallPart [DecidableEq Pos] (h : ℕ) (A part : Finset Pos) : Prop where
  subset : part ⊆ A
  nonempty : part.Nonempty
  card_le : #part ≤ 8
  disjoint : Disjoint (H.lightCone h part) (H.lightCone h (A \ part))

/-- The set `A` has at least `|A| / 8` disjoint small parts, for the light cones of depth `h`. -/
def Splits [DecidableEq Pos] (h : ℕ) (A : Finset Pos) : Prop :=
  ∃ parts : Finset (Finset Pos), #A ≤ 8 * #parts ∧ (∀ part ∈ parts, H.IsSmallPart h A part) ∧
    Set.Pairwise (parts : Set (Finset Pos)) Disjoint

variable {H} {h : ℕ} {A B : Finset Pos} {j : Pos}

@[simp] theorem lightCone_zero : H.lightCone 0 A = A := rfl

theorem mem_lightCone_succ : j ∈ H.lightCone (h + 1) A ↔ ∃ i ∈ H.lightCone h A, H.output i = H.input j := by
  simp [lightCone]

theorem lightCone_add (h h' : ℕ) : H.lightCone (h + h') A = H.lightCone h' (H.lightCone h A) := by
  induction h' with
  | zero => rfl
  | succ h' ih => rw [← add_assoc, lightCone, ih, lightCone]

/-- The light cone consists of the ends of the walks that start in `A`. -/
theorem mem_lightCone : j ∈ H.lightCone h A ↔ ∃ p, H.IsWalk h p ∧ p 0 ∈ A ∧ p h = j := by
  induction h generalizing j with
  | zero => exact ⟨fun hj => ⟨fun _ => j, nofun, hj, rfl⟩, fun ⟨p, _, start, finish⟩ => finish ▸ start⟩
  | succ h ih =>
    simp only [mem_lightCone_succ, ih]
    constructor
    · rintro ⟨_, ⟨p, walk, start, rfl⟩, step⟩
      refine ⟨fun l => if l ≤ h then p l else j, fun l hl => ?_, by simpa using start, by simp⟩
      have := walk l
      grind
    · rintro ⟨p, walk, start, rfl⟩
      exact ⟨p h, ⟨p, fun l hl => walk l (by omega), start, rfl⟩, (walk h (by omega)).symm⟩

theorem mem_lightCone_iff_singleton : j ∈ H.lightCone h A ↔ ∃ i ∈ A, j ∈ H.lightCone h {i} := by
  simp only [mem_lightCone, mem_singleton]
  grind

theorem lightCone_mono (sub : A ⊆ B) : H.lightCone h A ⊆ H.lightCone h B := fun _ hj =>
  let ⟨p, walk, start, finish⟩ := mem_lightCone.1 hj
  mem_lightCone.2 ⟨p, walk, sub start, finish⟩

/-- Every word depends on some word. -/
theorem exists_input_eq_output (H : ColumnGraph Pos m a) (i : Pos) : ∃ j, H.input j = H.output i := by
  have pos : 0 < #{j | H.output j = H.output i} := Finset.card_pos.2 ⟨i, by simp⟩
  rw [H.card_output] at pos
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (pos.trans_eq (H.card_input (H.output i)).symm)
  exact ⟨j, (mem_filter.1 hj).2⟩

/-- Light cones that are disjoint at one depth are disjoint at all smaller depths. -/
theorem disjoint_lightCone_of_le {h' : ℕ} (le : h' ≤ h) (disjoint : Disjoint (H.lightCone h A) (H.lightCone h B)) :
    Disjoint (H.lightCone h' A) (H.lightCone h' B) := by
  induction h, le using Nat.le_induction with
  | base => exact disjoint
  | succ h _ ih =>
    refine ih (disjoint_left.2 fun i inA inB => ?_)
    obtain ⟨j, step⟩ := H.exists_input_eq_output i
    exact disjoint_left.1 disjoint (mem_lightCone_succ.2 ⟨i, inA, step.symm⟩) (mem_lightCone_succ.2 ⟨i, inB, step.symm⟩)

end OptimalRounds.Sparse.ColumnGraph
