import Forrelation.Background.Hadamard
import Forrelation.Fooling.Rounding

/-!
# A forrelated distribution that looks uniform (Section 6.2)

Round the Gaussian vector `(ξ, H ξ)` to signs. The result is strongly forrelated on average. But the evidence is spread over
`N²` covariances of size `1/√N`, and a function can pool them only if its level-two sum is about `√N`. This is the argument
of Raz and Tal, in the form that Bansal and Sinha gave it.
-/

noncomputable section
namespace Forrelation
open Finset Matrix MeasureTheory
open Complexity (Restriction)

/-! ## Small covariances go unnoticed -/

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The function `u = F⁺ ∘ θ` of the Gaussian vector. The rounding leaves room to keep each bit free with probability
`η = 1/200`. -/
def smoothed (Ψ : Restriction ι → ℝ) (a : ι → ℝ) : ℝ := biasedMean 0.005 Ψ fun i => θ (a i)

theorem moderate_smoothed (Ψ : Restriction ι → ℝ) : Moderate (smoothed Ψ) := by
  unfold smoothed biasedMean restrictionSum biasFactor
  exact {}

theorem hasGradient_smoothed (Ψ : Restriction ι → ℝ) :
    HasGradient (smoothed Ψ) fun i a => 200 * θ' (a i) * smoothed (difference i Ψ) a := fun _ _ t hc =>
  (hasDerivAt_biasedMean (by norm_num) Ψ fun i => (hasDerivAt_θ _).comp t (hc i)).congr_deriv
    (sum_congr rfl fun i _ => by simp only [smoothed, Function.comp_apply]; ring)

/-- **Lemma 6.5.** If the covariances are at most `γ`, then a function whose level-two sums are at most `L`, up to an error
`ε`, tells the rounded Gaussians from uniform bits with advantage `ε + O(γ L)`. The constant is `(8 / η)²`, with
`η = 0.005`. -/
theorem LevelTwoWithin.fooled_by_rounded {F : (ι → Bool) → ℝ} {ε L γ : ℝ} (h : LevelTwoWithin ε L F) {A : Matrix ι κ ℝ}
    (hγ : 0 ≤ γ) (unit : ∀ i, A i ⬝ᵥ A i = 1) (faint : ∀ i j, i ≠ j → |A i ⬝ᵥ A j| ≤ γ) :
    |(rounded A).ex F - (unif (ι → Bool)).ex F| ≤ ε + 1600 ^ 2 * γ * L := by
  obtain ⟨Ψ, hΨ⟩ := h
  have continuous (Ψ : Restriction ι → ℝ) := (moderate_smoothed Ψ).continuous
  have growth (Ψ : Restriction ι → ℝ) := (moderate_smoothed Ψ).growth
  -- Whatever the covariances are, the mean of `u` exceeds the mean of `F` by at most `ε`.
  have close {κ : Type} [Fintype κ] (B : Matrix ι κ ℝ) :
      ∫ ξ, smoothed Ψ (B *ᵥ ξ) ∂stdGaussian κ - (rounded B).ex F ∈ Set.Icc 0 ε := by
    have pointwise (ξ) := biasedMean_sub_multilinear (by norm_num) (fun i => abs_θ_le ((B *ᵥ ξ) i)) fun ρ => (hΨ ρ).1
    have integrable : Integrable (fun ξ => multilinear F fun i => θ ((B *ᵥ ξ) i)) (stdGaussian κ) :=
      integrable_finsetSum _ fun x _ => (integrable_biasedMass B x).mul_const _
    rw [ex_rounded, ← integral_sub (by integrable_by_growth) integrable]
    exact ⟨integral_nonneg fun ξ => (pointwise ξ).1, (le_abs_self _).trans
      (abs_integral_le_const fun ξ => (abs_of_nonneg (pointwise ξ).1).trans_le (pointwise ξ).2)⟩
  -- The mixed second derivatives of `u` are small in total, so its mean hardly depends on the covariances.
  have stable : |∫ ξ, smoothed Ψ (A *ᵥ ξ) ∂stdGaussian κ - ∫ ξ, smoothed Ψ (1 *ᵥ ξ) ∂stdGaussian ι| ≤
      1600 ^ 2 * γ * (2 * L) / 2 := by
    refine gaussian_comparison (hasGradient_smoothed Ψ)
      (fun i => hasGradient_coordinate_mul (hasGradient_smoothed _) (fun a => (hasDerivAt_θ' a).const_mul 200) i)
      (moderate_smoothed Ψ) (fun _ => {}) (fun _ _ => {}) A 1 fun a => ?_
    have total := sum_abs_biasedMean_difference_le (by norm_num) (fun i => abs_θ_le (a i)) fun ρ => (hΨ ρ).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left total (by positivity))
    rw [sum_comm]
    simp only [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_))
    rw [show (1 : Matrix ι ι ℝ) i ⬝ᵥ (1 : Matrix ι ι ℝ) j = if i = j then 1 else 0 by simp [dotProduct, Matrix.one_apply]]
    split_ifs with e
    · rw [e, unit, sub_self, zero_mul, abs_zero]
      positivity
    · simp only [sub_zero, zero_mul, zero_add, abs_mul]
      calc _ ≤ γ * (|200| * 8 * (|200| * 8 * |smoothed (difference j (difference i Ψ)) a|)) := by
            gcongr
            exacts [faint i j e, abs_θ'_le _, abs_θ'_le _]
        _ = _ := by rw [smoothed, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 200)]; ring
  obtain ⟨correlated, correlated'⟩ := close A
  obtain ⟨independent, independent'⟩ := close (1 : Matrix ι ι ℝ)
  rw [← rounded_one, abs_le]
  constructor <;> linarith [abs_le.1 stable]

end

/-! ## The distribution `μ_N` -/

variable {k : ℕ}

/-- The matrix that takes `ξ` to `(ξ, H ξ)`. -/
def withTransform (k : ℕ) : Matrix (Variable k) (Position k) ℝ
  | (false, i) => Pi.single i 1
  | (true, j) => walshHadamard k j

theorem withTransform_unit (v : Variable k) : withTransform k v ⬝ᵥ withTransform k v = 1 := by
  rcases v with ⟨_ | _, i⟩ <;> simp [withTransform, walshHadamard_dotProduct]

theorem withTransform_faint (v w : Variable k) (ne : v ≠ w) : |withTransform k v ⬝ᵥ withTransform k w| ≤ 1 / √(2 ^ k) := by
  rcases v with ⟨_ | _, i⟩ <;> rcases w with ⟨_ | _, j⟩ <;>
    simp_all [withTransform, walshHadamard_dotProduct, abs_walshHadamard]

/-- **Definition 6.2.** The distribution `μ_N`. -/
def forrelated (k : ℕ) : Law (Input k) := rounded (withTransform k)

/-- **Lemma 6.3.** The distribution is strongly forrelated on average. -/
theorem lt_ex_forr (k : ℕ) : 0.62 < (forrelated k).ex forr := by
  have pair (i j : Position k) :
      0.624 * walshHadamard k i j ^ 2 ≤ walshHadamard k i j * (forrelated k).ex (Cube.chi (crossPair i j)) := by
    have covariance : withTransform k (false, i) ⬝ᵥ withTransform k (true, j) = walshHadamard k i j := by
      simp [withTransform, walshHadamard_comm j]
    exact covariance ▸ rounded_correlation withTransform_unit (i := (false, i)) (j := (true, j)) (by simp)
  calc (0.62 : ℝ) < (∑ i, ∑ j, 0.624 * walshHadamard k i j ^ 2) / 2 ^ k := by
        simp only [← mul_sum, sum_walshHadamard_sq]
        norm_num
    _ ≤ (∑ i, ∑ j, walshHadamard k i j * (forrelated k).ex (Cube.chi (crossPair i j))) / 2 ^ k :=
        div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => pair i j) (by positivity)
    _ = _ := by simp only [Law.ex_congr _ forr_eq_sum, Law.ex_div_const, Law.ex_sum, Law.ex_const_mul]

/-- **Lemma 6.3.** So the answer is "yes" with constant probability. -/
theorem le_pr_forrelated_yes (k : ℕ) : 1 / 20 ≤ (forrelated k).pr (· ∈ (forrelation k).yes) := by
  have markov := (forrelated k).ex_sub_le_mul_pr_gt (fun z => (le_abs_self _).trans (abs_forr_le_one z)) (3 / 5)
  have : ((forrelated k).pr fun z => 3 / 5 < forr z) ≤ (forrelated k).pr (· ∈ (forrelation k).yes) :=
    Law.pr_mono _ fun _ h => h.le
  linarith [lt_ex_forr k]

/-- In particular the answer "yes" occurs at every length. -/
theorem exists_yes (k : ℕ) : ∃ z, z ∈ (forrelation k).yes :=
  (forrelated k).exists_of_pr_pos (by linarith [le_pr_forrelated_yes k])

/-- To tell `μ_N` from the uniform distribution, a function needs a level-two sum of about `√N`. -/
theorem LevelTwoWithin.fooled {F : Input k → ℝ} {ε L : ℝ} (h : LevelTwoWithin ε L F) :
    |(forrelated k).ex F - (unif (Input k)).ex F| ≤ ε + 1600 ^ 2 * L / √(2 ^ k) :=
  (h.fooled_by_rounded (by positivity) withTransform_unit withTransform_faint).trans_eq (by ring)

end Forrelation
