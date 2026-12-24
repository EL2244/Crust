import Shared.Probability.Gaussian.Modular

/-! # The Gaussian mass of the integers

The sum of a Gaussian over the integers is largest when its centre is an integer, and hardly depends on the centre once the
width is well above 1. These two consequences of the Poisson summation formula (11.1) are all the analysis that is needed. -/

noncomputable section
namespace DecodingToLWE
open Real
variable {σ T : ℝ}

/-- The sum over the integers of the Gaussian with width `σ` and centre `c`. -/
def theta (σ c : ℝ) : ℝ := ∑' k : ℤ, gaussianWeight σ (k - c)

theorem hasSum_theta (hσ : 0 < σ) (c : ℝ) : HasSum (fun k : ℤ => gaussianWeight σ (k - c)) (theta σ c) :=
  (summable_gaussianWeight_sub hσ c).hasSum

theorem theta_pos (hσ : 0 < σ) (c : ℝ) : 0 < theta σ c := tsum_gaussianWeight_sub_pos hσ c

/-- The sum is largest for the centre 0. -/
theorem theta_le (hσ : 0 < σ) (c : ℝ) : theta σ c ≤ theta σ 0 := by
  simpa only [theta, sub_zero] using tsum_gaussianWeight_sub_le hσ c

/-- **Smoothing.** From the width `T` on, the centre matters only up to the factor 1 - exp (-T²). -/
theorem le_theta (hT : 1 ≤ T) (hσ : T ≤ σ) (c : ℝ) : (1 - exp (-T ^ 2)) * theta σ 0 ≤ theta σ c :=
  have := theta_pos (σ := σ) (by linarith) 0
  calc _ ≤ (1 - exp (-σ ^ 2)) * theta σ 0 := by gcongr
    _ ≤ theta σ c := by simpa only [theta, sub_zero] using le_tsum_gaussianWeight_sub (hT.trans hσ) c

end DecodingToLWE
