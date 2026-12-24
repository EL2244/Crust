import OptimalRounds.General.Transition
import OptimalRounds.Sparse.Round
import Shared.Probability.Fourier.Definitions

/-!
# Differential probabilities and linear potentials (Definition 12.3)

The nonzero words of a difference or a mask `x` are called active, so there are `hammingNorm x` of them.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {b : ℕ}

/-- The character `(-1) ^ (α · x)` of the mask `α`. -/
def character (α x : State Pos b) : ℝ := bitSign (∑ i, α i ⬝ᵥ x i)

/-- An entry of the correlation matrix of `e`. -/
def correlation (e : State Pos b → State Pos b) (α β : State Pos b) : ℝ :=
  (unif (State Pos b)).ex fun x => character α x * character β (e x)

/-- The expected linear potential of the masks `α` and `β`. -/
def elp (E : Law (State Pos b → State Pos b)) (α β : State Pos b) : ℝ := E.ex fun e => correlation e α β ^ 2

/-- The maximum expected differential probability is at most `ζ`. -/
def MEDPAtMost (E : Law (State Pos b → State Pos b)) (ζ : ℝ) : Prop :=
  ∀ x x' Δ, x ≠ x' → (E.pr fun e => e x + e x' = Δ) ≤ ζ

/-- The maximum expected linear potential is at most `ζ`. -/
def MELPAtMost (E : Law (State Pos b → State Pos b)) (ζ : ℝ) : Prop := ∀ α β, β ≠ 0 → elp E α β ≤ ζ

/-- Over `h` rounds `R`, an output mask with at most 8 active words has potential at most `p ^ G`, for any `G` up to a
constant fraction of `(3 / 2) ^ h` and of `m`. -/
def LightMasksDecay (R : Perm (State Pos b)) (m : ℕ) (p c : ℝ) : Prop :=
  ∀ h G : ℕ, c * G ≤ (3 / 2) ^ h → c * G ≤ m → ∀ α β, β ≠ 0 → hammingNorm β ≤ 8 → elp (iterated R h) α β ≤ p ^ G

end OptimalRounds.Sparse
