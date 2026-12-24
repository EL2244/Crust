import WorstCaseEquivalence.Background.Actions
import WorstCaseEquivalence.Background.Queries

/-!
# Striped cells

This file lists what the measurement of the sensitivity needs to know about the lattices `L(D₁, D₂)`.

Matrices are drawn on a very fine grid, so a displacement has integer entries. The unit of length is `width` steps of the grid,
which is a constant times `1 / Q`. Noise is a sum of `n + 1` displacements that are uniform in a cube of that width, where the
paper has a Gaussian.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Scheme

/-- The position of an entry in an `n × n` matrix. -/
abbrev Position (n : ℕ) : Type := Fin n × Fin n

/-- A displacement on the grid. -/
abbrev Shift (n : ℕ) : Type := Position n → ℤ

/-- The part of one column of `A` that lies in one band of `n²` rows. -/
abbrev Cell (n : ℕ) : Type := Fin (n ^ 2) → ZMod (Q n)

variable {n : ℕ} {Sub : Type} [MulAction (Perm (Fin n)) Sub]

/-- The table `v` with its rows moved by `g` and its columns by `g'`. -/
def moved {β : Type} (g g' : Perm (Fin n)) (v : Position n → β) : Position n → β := fun p => v (g⁻¹ p.1, g'⁻¹ p.2)

open Classical in
/-- The subspace `U` has a fair share of every irreducible piece of the space of matrices: the identity is the average over
`G × G` of a matrix with small entries whose rows lie in `U`. So an invariant form that vanishes on `U` has no trace. -/
def MeetsEveryPiece (G : Subgroup (Perm (Fin n))) (U : Submodule ℚ (Position n → ℚ)) : Prop :=
  ∃ W : Position n → Position n → ℚ, (∀ p, W p ∈ U) ∧ (∀ p p', |W p p'| ≤ 2 * n ^ 2) ∧ ∀ p p' : Position n,
    (∑ g : G, ∑ g' : G, W (g.1 p.1, g'.1 p.2) (g.1 p'.1, g'.1 p'.2)) / Nat.card G ^ 2 = if p = p' then 1 else 0

/-- A way of making cells from two subspaces. -/
structure Stripes (n : ℕ) (Sub : Type) where
  /-- The width of the noise, in steps of the grid. -/
  width : ℕ
  /-- The cell of a random point of the dual lattice, after a displacement. -/
  cell : Sub → Sub → Shift n → Law (Cell n)
  /-- A random displacement that is large enough to wipe out the stripes. -/
  far : Law (Shift n)

/-- The cells for all pairs of permuted copies of `D` are striped, and there are directions that run along all the stripes. -/
structure Stripes.Suit (S : Stripes n Sub) (G : Subgroup (Perm (Fin n))) (D : Sub) : Prop where
  fine : 2 ^ (3 * n) ≤ S.width
  far_le : ∀ y ∈ S.far.support, ∀ p, 0 ≤ y p ∧ y p ≤ n ^ 15 * S.width
  /-- After a far displacement, a cell is uniform. -/
  uniform : ∀ g ∈ G, ∀ g' ∈ G, ∀ x, (S.far.bind fun y => S.cell (g • D) (g' • D) (x + y)) = unif (Cell n)
  /-- The equivalence gives a short vector `y`, whose inner product with every slightly displaced cell is small (Lemma 8.1). -/
  striped : ∀ g ∈ G, ∀ g' ∈ G, ∃ y : Fin (n ^ 2) → ℤ, y ≠ 0 ∧ (∀ i, |y i| ≤ n) ∧
    ∀ x : Shift n, (∀ p, |x p| ≤ 2 * n * S.width) → ∀ c ∈ (S.cell (g • D) (g' • D) x).support,
      ∃ r : ℤ, |r| ≤ 2 * n ^ 3 ∧ (r : ZMod (Q n)) = ∑ i, c i * y i
  /-- The cells have periods that are far shorter than the noise, in every irreducible piece (Proposition 7.4). -/
  periods : ∃ (ι : Type) (_ : Fintype ι) (t : ι → Shift n), 32 * ∑ i, ∑ p, |t i p| ≤ S.width ∧
    MeetsEveryPiece G (Submodule.span ℚ (Set.range fun i p => (t i p : ℚ))) ∧
    ∀ g ∈ G, ∀ g' ∈ G, ∀ i x, S.cell (g • D) (g' • D) (x + moved g g' (t i)) = S.cell (g • D) (g' • D) x

/-- The cells can be drawn in polynomial time. Displacements are written in binary. -/
structure PStripes {α : Type} (e : α → Tree) {n : α → ℕ} {Sub : α → Type} [∀ a, Coded (Sub a)]
    (S : ∀ a, Stripes (n a) (Sub a)) : Prop where
  width : BTime e fun a => (S a).width
  cell : PApprox (ext e fun a => Sub a × Sub a × (Position (n a) → Binary ℤ)) fun p =>
    (S p.1).cell p.2.1 p.2.2.1 fun i => (p.2.2.2 i).val
  far : PApprox e fun a => (S a).far.map fun y i => Binary.mk (y i)

end WorstCaseEquivalence
