import Toolkit.Background
/-!
# Changing a secret that one does not know

Let `M` have a left inverse `L`. Given `(A, b)`, draw a uniform `A'` with `A' M = A`, and output `(A', b + A' v)`. The new
matrix is uniform, and if `b = A s + e` then the new labels are `A' (M s + v) + e`. So a reduction can replace the secret
`s` by `M s + v`. Both `ExactEquations` and `TernaryWeight` do this.

The paper appends uniform columns to `A` and then multiplies by the inverse of a square matrix. That draws the same `A'`.
-/
namespace Toolkit
noncomputable section
open Classical Law Matrix
open Fintype (card)
variable {R m n N : Type} [CommRing R] [Finite R] [Fintype m] [Fintype n] [Fintype N]

/-- Take an instance with the secret `s` to an instance with the secret `M s + v`. -/
def moveSecret (M : Matrix N n R) (L : Matrix n N R) (v : N → R) (x : Samples R m n) : Law (Samples R m N) := do
  let U ← unif (Matrix m N R)
  let A' ← pure ((x.1 - U * M) * L + U)
  pure (A', x.2 + A' *ᵥ v)

section
variable [DecidableEq n] {M : Matrix N n R} {L : Matrix n N R}

/-- The new matrix `A'` is uniform, and the given one is `A' M`. -/
theorem moveSecret_matrix (inverse : L * M = 1) (F : Matrix m n R → Matrix m N R → ℝ) :
    ((unif (Matrix m n R)).ex fun A => (unif (Matrix m N R)).ex fun U => F A ((A - U * M) * L + U))
      = (unif (Matrix m N R)).ex fun A' => F (A' * M) A' := by
  rw [← ex_unif_lift (fun U : Matrix m N R => U * M) (· * L) fun A' => F (A' * M) A']
  simp only [Matrix.add_mul, Matrix.mul_assoc, inverse, Matrix.mul_one, sub_add_cancel]

/-- A real instance becomes one with the secret `M s + v` and the same error. -/
theorem moveSecret_real (inverse : L * M = 1) (v : N → R) (s : n → R) (e : m → R) (F : Samples R m N → ℝ) :
    ((unif (Matrix m n R)).ex fun A => (moveSecret M L v (A, A *ᵥ s + e)).ex F)
      = (unif (Matrix m N R)).ex fun A => F (A, A *ᵥ (M *ᵥ s + v) + e) := by
  simp only [moveSecret, ex_bind', ex_pure']
  rw [moveSecret_matrix inverse fun A A' => F (A', A *ᵥ s + e + A' *ᵥ v)]
  simp only [mulVec_add, mulVec_mulVec, add_right_comm _ e]

/-- A random instance stays random. -/
theorem moveSecret_random (inverse : L * M = 1) (v : N → R) (F : Samples R m N → ℝ) :
    ((unif (Matrix m n R)).ex fun A => (unif (m → R)).ex fun b => (moveSecret M L v (A, b)).ex F)
      = (unif (Matrix m N R)).ex fun A => (unif (m → R)).ex fun b => F (A, b) := by
  simp only [moveSecret, ex_bind', ex_pure', ex_comm (unif (m → R)) (unif (Matrix m N R))]
  rw [moveSecret_matrix inverse fun _ A' => (unif (m → R)).ex fun b => F (A', b + A' *ᵥ v)]
  exact ex_congr _ fun A => ex_unif_add_right _ fun b => F (A, b)

end

/-- The matrices `M` and `L` are constants of the program, and `v` is an input. -/
theorem moveSecret_program {B : Operations} [Arith B R] (M : Matrix N n R) (L : Matrix n N R) :
    Program B (fun p : (N → R) × Samples R m n => moveSecret M L p.1 p.2)
      (4 * (card m + 1) * (card N + 1) * (card n + 3)) := by
  unfold moveSecret; prog; cost

end
end Toolkit
