import Shared.Probability.Measure.Definitions

/-!
# Gaussian and Poisson laws

The width `σ` of a Gaussian is that of the density `exp (-x² / 2σ²)`. Regev's parameter `s`, for the density
`exp (-π x² / s²)`, is `σ √(2π)`.
-/

noncomputable section

open MeasureTheory

/-! ## Real Gaussians -/

/-- The standard normal density. -/
def normalPDF (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 x

theorem normalPDF_def (x : ℝ) : normalPDF x = Real.exp (-x ^ 2 / 2) / √(2 * Real.pi) := by
  simp only [normalPDF, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, inv_mul_eq_div]

/-- The standard normal law `N(0, 1)`. -/
abbrev stdNormal : Measure ℝ := ProbabilityTheory.gaussianReal 0 1

/-- The standard normal distribution function `Φ`. -/
def normalCDF (x : ℝ) : ℝ := stdNormal.real (Set.Iic x)

/-- Independent standard Gaussians, one for each element of `ι`. -/
def stdGaussian (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => stdNormal

/-- On Euclidean space this is Mathlib's standard Gaussian. -/
theorem stdGaussian_map_toLp (ι : Type*) [Fintype ι] :
    (stdGaussian ι).map (WithLp.toLp 2) = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.map_pi_eq_stdGaussian

/-- The uniform law on the Euclidean unit sphere, for nonempty `ι`: the direction of a standard Gaussian vector. -/
def uniformSphere (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := (stdGaussian ι).map fun x i => x i / √(∑ j, x j ^ 2)

/-! ## Gaussians on the integers and modulo `q` -/

/-- The Gaussian function of width `σ > 0`. -/
def gaussianWeight (σ x : ℝ) : ℝ := Real.exp (-x ^ 2 / (2 * σ ^ 2))

/-- The probability of the integer `x` under the discrete Gaussian of width `σ > 0`. -/
def discreteGaussianMass (σ : ℝ) (x : ℤ) : ℝ := gaussianWeight σ x / ∑' k : ℤ, gaussianWeight σ k

/-- The probability that a real Gaussian with mean 0 and standard deviation `σ` rounds to the integer `x`. -/
def roundedGaussianMass (σ : ℝ) (x : ℤ) : ℝ := stdNormal.real {z | round (σ * z) = x}

/-- The discrete Gaussian of width `σ > 0`, conditioned on lying between `-B` and `B`. -/
def truncatedGaussian (σ : ℝ) (B : ℕ) : Law ℤ :=
  have pos : 0 < ∑ k ∈ Finset.Icc (-B : ℤ) B, gaussianWeight σ k :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, by simp⟩
  .ofFinset (Finset.Icc (-B : ℤ) B) (fun x => gaussianWeight σ x / ∑ k ∈ Finset.Icc (-B : ℤ) B, gaussianWeight σ k)
    (fun _ _ => (div_pos (Real.exp_pos _) pos).le) (by rw [← Finset.sum_div, div_self pos.ne'])

open Classical in
/-- The law of `x` modulo `q > 0`, for an integer `x` drawn with probability proportional to `p x`. The weights must be
nonnegative, with a finite and positive sum, and then `lawMod_ex` gives its expectations. If the sum is zero or
diverges, the law is the point 0. -/
def lawMod (q : ℕ) (p : ℤ → ℝ) : Law (ZMod q) :=
  let w (r : ℕ) := (∑' k : ℤ, p (r + q * k)) / ∑' x, p x
  if h : (∀ r ∈ Finset.range q, 0 ≤ w r) ∧ ∑ r ∈ Finset.range q, w r = 1 then
    (Law.ofFinset (Finset.range q) w h.1 h.2).map Nat.cast
  else Law.pure 0

/-- The discrete Gaussian of width `σ > 0` on the integers, reduced modulo `q > 0`. -/
def discreteGaussianMod (q : ℕ) (σ : ℝ) : Law (ZMod q) := lawMod q (discreteGaussianMass σ)

/-- A real Gaussian with standard deviation `σ`, rounded to the nearest integer and reduced modulo `q > 0`. -/
def roundedGaussianMod (q : ℕ) (σ : ℝ) : Law (ZMod q) := lawMod q (roundedGaussianMass σ)

/-! ## The Poisson law -/

/-- The probability of `k` under the Poisson law with mean `r ≥ 0`. -/
def poissonMass (r : ℝ) (k : ℕ) : ℝ := Real.exp (-r) * r ^ k / k.factorial
