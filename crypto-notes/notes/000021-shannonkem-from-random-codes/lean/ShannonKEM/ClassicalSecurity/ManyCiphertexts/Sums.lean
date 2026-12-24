import ShannonKEM.ClassicalSecurity.ManyCiphertexts.Transcripts
/-!
# Averaging an affine bound

We use the square-root bound in the affine form `p ≤ (1 + k) p' + (1 + 1 / k) ε`, because that form can
be averaged over everything else that a game draws.
-/
namespace ShannonKEM.Basic

/-- An affine bound that holds at every point holds for the means. -/
theorem avg_le_mul_avg_add {α : Type} [Finite α] [Nonempty α] {x y : α → ℚ} {p q : ℚ}
    (h : ∀ θ, x θ ≤ p * y θ + q) : avg x ≤ p * avg y + q :=
  (avg_le h).trans_eq (by rw [avg_add, avg_mul, avg_const])

end ShannonKEM.Basic
