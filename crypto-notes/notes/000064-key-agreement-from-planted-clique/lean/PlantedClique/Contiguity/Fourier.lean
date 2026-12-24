import PlantedClique.Contiguity.Definitions
import Shared.Probability.Fourier.Noise

/-!
# The power series of a test

The mean of `f` on signs with the means `θ μ` is a polynomial in `θ`, whose coefficients come from the levels of the
Fourier expansion of `f`. The shared library's `Cube.noiseOp θ f` is the paper's `U_θ f`.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Cube Finset

variable {I : Type} [Fintype I] {θ : ℝ} {μ : I → ℝ} {s : ℕ} {f : (I → Bool) → ℝ}

/-- The part of `f` of degree `j`. -/
def level (j : ℕ) (f : (I → Bool) → ℝ) : (I → Bool) → ℝ := part (powersetCard j univ) f

/-- The *remainder* of Section 8: the part of `U_θ f` of degree above `D`. -/
def remainder (D : ℕ) (θ : ℝ) (f : (I → Bool) → ℝ) (y : I → Bool) : ℝ :=
  noiseOp θ f y - ∑ j ∈ range (D + 1), θ ^ j * level j f y

/-- `U_θ f` is the mean of `f` when each sign is kept with probability `θ` and is uniform otherwise. -/
theorem noiseOp_eq_ex_signs (hθ : |θ| ≤ 1) (f : (I → Bool) → ℝ) (y : I → Bool) :
    noiseOp θ f y = (signs fun i => θ * sgn (y i)).ex f := by
  have bit (b : Bool) : noisyBit θ b = randomSign (θ * sgn b) := Law.ext' fun φ => by
    rw [ex_noisyBit hθ, ex_randomSign, clip_of_abs_le (by simpa [abs_mul] using hθ),
      show BitType.not b = !b from rfl]
    cases b <;> simp [sub_eq_add_neg, add_comm]
  simp only [noiseOp_eq_ex hθ, noisy, bit, signs]

/-- Weakening a law is the same as applying the noise operator to the function. -/
theorem ex_weaken (hθ : |θ| ≤ 1) (P : Law (I → Bool)) (f : (I → Bool) → ℝ) : (weaken θ P).ex f = P.ex (noiseOp θ f) :=
  P.ex_congr fun y => (noiseOp_eq_ex_signs hθ f y).symm

/-- **Equation (8.2), first half.** On independent signs, the noise operator multiplies the means by `θ`. -/
theorem ex_signs_noiseOp (hθ : |θ| ≤ 1) (hμ : ∀ i, |μ i| ≤ 1) (f : (I → Bool) → ℝ) :
    (signs μ).ex (noiseOp θ f) = (signs fun i => θ * μ i).ex f := by
  rw [← ex_weaken hθ, weaken_signs hθ hμ]

/-- The mean of `f` as a power series in the strength `θ`. -/
theorem ex_signs_expansion (hθ : |θ| ≤ 1) (hμ : ∀ i, |μ i| ≤ 1) (D : ℕ) (f : (I → Bool) → ℝ) :
    (signs fun i => θ * μ i).ex f
      = ∑ j ∈ range (D + 1), θ ^ j * (signs μ).ex (level j f) + (signs μ).ex (remainder D θ f) := by
  unfold remainder
  simp only [Law.ex_sub, Law.ex_sum, Law.ex_const_mul, ex_signs_noiseOp hθ hμ, add_sub_cancel]

/-- Noise costs a test only a constant factor in size. -/
theorem tossable_noiseOp (h : Tossable s f) (hθ : |θ| ≤ 1) : Tossable (4 * s + 2) (noiseOp θ f) :=
  (tossable_ex_signs h (fun _ => θ) id).congr (noiseOp_eq_ex_signs hθ f)

end PlantedClique
