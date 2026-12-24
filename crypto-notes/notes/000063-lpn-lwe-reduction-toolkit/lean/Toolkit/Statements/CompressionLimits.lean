import Toolkit.Definitions.Problems
/-!
# Statements of Section 9: a limit on compressing the matrix

The theorem restricts one kind of reduction. It does not show that a structured matrix is weaker than a uniform one.
-/
namespace Toolkit
noncomputable section
open Matrix

open scoped Classical in
/-- `T` has rows of weight at most `w`, takes the code of `A` into the code with parity-check matrix `H`, and takes uniform
labels to a word with a uniform syndrome. -/
def SparseEmbeds {R : Type} [CommRing R] {m m' n r : ℕ} (w : ℕ) (A : Matrix (Fin m) (Fin n) R)
    (H : Matrix (Fin r) (Fin m') R) (T : Matrix (Fin m') (Fin m) R) : Prop :=
  (∀ i, hammingNorm (T i) ≤ w) ∧ H * T * A = 0 ∧ Function.Surjective (H * T).mulVec

/-- **Theorem 9.1.** Fix `K` parity-check matrices. A uniform matrix `A` rarely has a sparse map into one of these codes.
This is a statement about matrices alone. What it means for reductions is informal, in the paper too. -/
def DescriptionCount : Prop :=
  ∀ (R : Type) [CommRing R] [Fintype R] (m m' n r K w : ℕ) (H : Fin K → Matrix (Fin r) (Fin m') R), 1 ≤ m →
    ((unif (Matrix (Fin m) (Fin n) R)).pr fun A => ∃ i T, SparseEmbeds w A (H i) T)
      ≤ K * (m * Fintype.card R : ℝ) ^ (w * m') / (Fintype.card R : ℝ) ^ (n * r)

/-- The numerical case: `2 ^ 16384` binary codes of length 32768 with 16384 checks, and sums of at most 16 out of `2 ^ 20`
samples in dimension 674. -/
def DescriptionCount.Sized : Prop :=
  ∀ H : (Fin 16384 → Bool) → Matrix (Fin 16384) (Fin 32768) (ZMod 2),
    ((unif (Matrix (Fin (2 ^ 20)) (Fin 674) (ZMod 2))).pr fun A => ∃ i T, SparseEmbeds 16 A (H i) T) ≤ 2⁻¹ ^ 128

end
end Toolkit
