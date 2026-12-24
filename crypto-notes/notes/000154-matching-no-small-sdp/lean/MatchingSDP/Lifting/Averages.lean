import MatchingSDP.Definitions
import Shared.LinearAlgebra.PositiveMatrices
import Shared.Probability.Basic
import Shared.Probability.Concentration.Jensen

/-! # Averages of matrices, and the root mean square -/

noncomputable section

namespace MatchingSDP

open Finset Matrix

variable {X ι m : Type} {μ : Law X}

theorem abs_ex_sub_le_of_support {f : X → ℝ} {c θ : ℝ} (h : ∀ x ∈ μ.support, |f x - c| ≤ θ) : |μ.ex f - c| ≤ θ := by
  simpa [Law.ex_sub] using (μ.abs_ex_le (f · - c)).trans (μ.ex_le_const_support h)

/-- The average of a random matrix. -/
def average (μ : Law X) (A : X → Matrix m m ℝ) : Matrix m m ℝ := .of fun i j => μ.ex fun x => A x i j

@[simp] theorem average_apply (A : X → Matrix m m ℝ) (i j : m) : average μ A i j = μ.ex fun x => A x i j := rfl

theorem posSemidef_average [Fintype m] {A : X → Matrix m m ℝ} (hA : ∀ x, (A x).PosSemidef) :
    (average μ A).PosSemidef := by
  simp only [posSemidef_iff_sum_nonneg] at hA ⊢
  refine ⟨fun i j => μ.ex_congr fun x => (hA x).1 i j, fun w => ?_⟩
  simpa only [Law.ex_sum, Law.ex_mul_const, Law.ex_const_mul, average_apply] using μ.ex_nonneg _ fun x => (hA x).2 w

theorem trace_average_mul [Fintype m] (A : X → Matrix m m ℝ) (B : Matrix m m ℝ) :
    (average μ A * B).trace = μ.ex fun x => (A x * B).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, average_apply, Law.ex_sum, Law.ex_mul_const]

/-- The root mean square of a random number. -/
def rms (μ : Law X) (f : X → ℝ) : ℝ := √(μ.ex fun x => f x ^ 2)

theorem rms_nonneg (f : X → ℝ) : 0 ≤ rms μ f := Real.sqrt_nonneg _

theorem rms_sq (f : X → ℝ) : rms μ f ^ 2 = μ.ex fun x => f x ^ 2 := Real.sq_sqrt (μ.ex_nonneg _ fun _ => sq_nonneg _)

theorem rms_mono {f g : X → ℝ} (nonneg : ∀ x, 0 ≤ f x) (le : ∀ x, f x ≤ g x) : rms μ f ≤ rms μ g :=
  Real.sqrt_le_sqrt (μ.ex_mono fun x => pow_le_pow_left₀ (nonneg x) (le x) 2)

theorem rms_const_mul {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) : (rms μ fun x => c * f x) = c * rms μ f := by
  simp only [rms, mul_pow, Law.ex_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Minkowski's inequality. -/
theorem rms_add_le (f g : X → ℝ) : (rms μ fun x => f x + g x) ≤ rms μ f + rms μ g := by
  simpa only [rms, Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] using μ.minkowski f g one_le_two

theorem rms_sum_le (s : Finset ι) (f : ι → X → ℝ) : (rms μ fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, rms μ (f i) := by
  simpa only [sum_fn] using le_sum_of_subadditive (rms μ) (by simp [rms]) rms_add_le s f

end MatchingSDP
