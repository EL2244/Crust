import SymmetricActions.FalseSymmetry

/-! # Sorting the points into classes

The solver sees an object only through its local symmetries, the small partial maps that it cannot tell from restrictions
of symmetries. It marks sets of points, one after another, until its classes are small. This file says when that can be
done cheaply. Nothing here mentions circuits. -/

noncomputable section
namespace SymmetricActions
open Equiv

/-- A stable equivalence on tuples of at most `k` points (Definition 11.3), given by its local automorphisms:
`Holds F σ` says that a list of the points of `F` is equivalent to its image under `σ`. -/
structure LocalSymmetries (Ω : Type) [DecidableEq Ω] (k : ℕ) where
  Holds : Finset Ω → Perm Ω → Prop
  card_le {F σ} : Holds F σ → F.card ≤ k
  one {F} : F.card ≤ k → Holds F 1
  restrict {F F' σ σ'} : Holds F σ → F' ⊆ F → (∀ p ∈ F', σ' p = σ p) → Holds F' σ'
  inv {F σ} : Holds F σ → Holds (F.image σ) σ⁻¹
  mul {F σ τ} : Holds F σ → Holds (F.image σ) τ → Holds F (τ * σ)
  extend {F σ} : Holds F σ → F.card < k → ∃ ψ : Perm Ω, (∀ p ∈ F, ψ p = σ p) ∧ ∀ p, Holds (insert p F) ψ

namespace LocalSymmetries
variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k : ℕ} (L : LocalSymmetries Ω k)

open Classical in
/-- The points that cannot be told from `p`. -/
def classOf (p : Ω) : Finset Ω := {q | ∃ σ, L.Holds {p} σ ∧ σ p = q}

/-- The points of each marked set are told from those outside it. -/
def Respects (marks : List (Finset Ω)) : Prop := ∀ F σ, L.Holds F σ → ∀ M ∈ marks, ∀ p ∈ F, σ p ∈ M ↔ p ∈ M

/-- Some point can be marked without a guess: true symmetries that keep the marks, and that move so few points that the
solver can list them, send it to every point of its class. -/
def HasFreeMark (K : Subgroup (Perm Ω)) (marks : List (Finset Ω)) : Prop :=
  ∃ a, 1 < (L.classOf a).card ∧
    ∀ b ∈ L.classOf a, ∃ g ∈ K, g a = b ∧ g.support.card ≤ k ∧ ∀ M ∈ marks, ∀ p, g p ∈ M ↔ p ∈ M

/-- Adding these marks halves the class of each point of `H`. -/
def Halves (marks : List (Finset Ω)) (H : Finset Ω) : Prop :=
  ∀ L' : LocalSymmetries Ω k, (∀ F σ, L'.Holds F σ → L.Holds F σ) → L'.Respects marks →
    ∀ p ∈ H, 2 * (L'.classOf p).card ≤ (L.classOf p).card

end LocalSymmetries

variable {n : ℕ}

/-- The number of guesses that some marks cost. For each one the solver guesses that it comes, its size, the set, and the
image of the set. -/
def guesses (marks : List (Finset (Fin n))) : ℕ := (marks.map fun M => 2 * (n + 1) * n.choose M.card ^ 2).prod

/-- The solver can bring all classes down to `b` points with `2 ^ b` guesses. As long as some class is larger, it can
either mark a point for free, or halve the classes of some points at a fixed price for each point. It never pays for a
point whose class has been halved `j` times. The sets that it marks have at most `s` points. -/
def Sortable (K : Subgroup (Perm (Fin n))) (looksTrue : Claim n → Prop) (k : ℕ) (b : ℝ) : Prop :=
  ∃ (s j : ℕ) (price : ℝ), 1 ≤ s ∧ 0 ≤ price ∧ price * n * j ≤ b ∧
    ∀ (marks : List (Finset (Fin n))) (L : LocalSymmetries (Fin n) k),
      (∀ M ∈ marks, M.card ≤ s) → L.Respects marks → (∀ F σ, L.Holds F σ → looksTrue (agrees σ F)) →
      (∃ p, b < (L.classOf p).card) →
      L.HasFreeMark K marks ∨
        ∃ (new : List (Finset (Fin n))) (H : Finset (Fin n)), (∀ M ∈ new, M.card ≤ s) ∧ H.Nonempty ∧ L.Halves new H ∧
          (∀ p ∈ H, n < 2 ^ j * (L.classOf p).card) ∧ (guesses new : ℝ) ≤ 2 ^ (price * H.card)

end SymmetricActions
