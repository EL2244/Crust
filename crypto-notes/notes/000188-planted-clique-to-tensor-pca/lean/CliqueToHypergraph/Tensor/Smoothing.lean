import Shared.Probability.Gaussian.CentralLimit
import Shared.Probability.Basic
import Shared.LinearAlgebra.Taylor

/-!
# Gaussian noise makes every test smooth

Shifting a Gaussian multiplies its density by an exponential. So the mean of any bounded function, however rough, is a
smooth function of the shift.
-/

noncomputable section

namespace CliqueToHypergraph.Pca

open MeasureTheory Real

/-! ## Tests -/

section

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → ℝ}

/-- A measurable function with values in `[-1, 1]`. -/
structure IsTest (f : X → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∀ x, |f x| ≤ 1

theorem IsTest.integrable (h : IsTest f) {μ : Measure X} [IsProbabilityMeasure μ] : Integrable f μ :=
  .of_bounded h.measurable h.bounded

theorem IsTest.comp (h : IsTest f) {g : Y → X} (hg : Measurable g) : IsTest fun y => f (g y) :=
  ⟨h.measurable.fun_comp hg, fun _ => h.bounded _⟩

theorem IsTest.indicator {p : X → Prop} {_ : DecidablePred p} (h : Measurable p) :
    IsTest fun x => if p x then 1 else 0 :=
  ⟨h.ite_prop measurable_const measurable_const, fun _ => by split_ifs <;> simp⟩

theorem IsTest.integral {f : X → Y → ℝ} (h : IsTest fun p : X × Y => f p.1 p.2) (ν : Measure Y)
    [IsProbabilityMeasure ν] : IsTest fun x => ∫ y, f x y ∂ν :=
  ⟨h.measurable.integral_prod_right, fun x => abs_integral_le_const fun y => h.bounded (x, y)⟩

theorem IsTest.ex (μ : Law Ω) {f : Ω → X → ℝ} (h : ∀ ω, IsTest (f ω)) : IsTest fun x => μ.ex fun ω => f ω x := by
  refine ⟨?_, fun x => μ.abs_ex_le_const fun ω => (h ω).bounded x⟩
  have := fun ω => (h ω).measurable
  simp only [Law.ex_eq_sum_support]
  fun_prop

theorem ex_integral (μ : Law Ω) (ν : Measure X) [IsProbabilityMeasure ν] {f : Ω → X → ℝ} (h : ∀ ω, IsTest (f ω)) :
    (μ.ex fun ω => ∫ x, f ω x ∂ν) = ∫ x, (μ.ex fun ω => f ω x) ∂ν :=
  (μ.ex_integral fun ω => (h ω).integrable).2

/-- Continuous coins can be fixed without loss. -/
theorem exists_ex_integral_le (μ : Law Ω) (ν : Measure X) [IsProbabilityMeasure ν] {f : Ω → X → ℝ}
    (h : ∀ ω, IsTest (f ω)) : ∃ x, (μ.ex fun ω => ∫ x, f ω x ∂ν) ≤ μ.ex fun ω => f ω x :=
  ex_integral μ ν h ▸ exists_integral_le (IsTest.ex μ h).integrable

theorem IsTest.abs_integral_sub_le {g : X → ℝ} (hf : IsTest f) (hg : IsTest g) (μ : Measure X) [IsProbabilityMeasure μ]
    {ε : ℝ} (h : ∀ x, |f x - g x| ≤ ε) : |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ ε :=
  integral_sub (hf.integrable (μ := μ)) hg.integrable ▸ abs_integral_le_const h

end

/-! ## Shifts -/

/-- A bound on the third-order error in the density of a shift. -/
private def envelope (z : ℝ) : ℝ := (|z| + 1) ^ 3 * exp (|z| + 1) + (|z| + 1) + (z ^ 2 + 1)

private theorem abs_hermite_le (z : ℝ) : |(z ^ 2 - 1) / 2| ≤ z ^ 2 + 1 :=
  abs_le.2 ⟨by linarith [sq_nonneg z], by linarith [sq_nonneg z]⟩

/-- For a short shift, expand the exponential. -/
private theorem density_taylor_of_le {h : ℝ} (short : |h| ≤ 1) (z : ℝ) :
    |exp (h * z - h * h / 2) - (1 + h * z + h ^ 2 * ((z ^ 2 - 1) / 2))|
      ≤ |h| ^ 3 * ((|z| + 1) ^ 3 * exp (|z| + 1) + (|z| + 1)) := by
  obtain ⟨_, _⟩ := abs_le.1 short
  obtain ⟨_, _⟩ := abs_le.1 (le_refl |z|)
  obtain ⟨u, hu⟩ : ∃ u, u = h * (z - h / 2) := ⟨_, rfl⟩
  have small : |u| ≤ |h| * (|z| + 1) := by
    rw [hu, abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg h)
  have top : u ≤ |z| + 1 := (le_abs_self u).trans (small.trans (mul_le_of_le_one_left (by positivity) short))
  have taylor := abs_sub_taylor_le (a := 0) (x := u) (M := exp (|z| + 1)) (fun _ => exp) 3
    (fun _ _ t _ => Real.hasDerivAt_exp t) fun t ht =>
      (abs_exp t).trans_le (exp_le_exp.2 (ht.2.trans (max_le (by positivity) top)))
  replace taylor : |exp u - (1 + u + u ^ 2 / 2)| ≤ exp (|z| + 1) / 6 * |u| ^ 3 := by
    simpa [Finset.sum_range_succ, Nat.factorial, div_eq_inv_mul] using taylor
  have cube := mul_le_mul (div_le_self (exp_pos (|z| + 1)).le (show 1 ≤ 6 by norm_num))
    (pow_le_pow_left₀ (abs_nonneg u) small 3) (by positivity) (exp_pos _).le
  have rest : |h ^ 3 * (h / 8 - z / 2)| ≤ |h| ^ 3 * (|z| + 1) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
  calc _ = |exp u - (1 + u + u ^ 2 / 2) + h ^ 3 * (h / 8 - z / 2)| := by
        rw [show h * z - h * h / 2 = u by rw [hu]; ring]
        generalize exp u = y
        exact congrArg _ (by rw [hu]; ring)
    _ ≤ _ := ((abs_add_le _ _).trans (add_le_add (taylor.trans cube) rest)).trans_eq (by ring)

private theorem density_taylor (h z : ℝ) : |exp (h * z - h * h / 2) - (1 + h * z + h ^ 2 * ((z ^ 2 - 1) / 2))|
    ≤ |h| ^ 3 * (envelope z + exp (h * z - h * h / 2)) := by
  have pos := exp_pos (h * z - h * h / 2)
  rcases le_total |h| 1 with short | long
  · exact (density_taylor_of_le short z).trans
      (mul_le_mul_of_nonneg_left (by rw [envelope]; linarith [sq_nonneg z]) (by positivity))
  -- For a long shift, each term is small enough by itself.
  have term {k : ℕ} (hk : k ≤ 3) {x y : ℝ} (le : |x| ≤ y) : |h ^ k * x| ≤ |h| ^ 3 * y := by
    rw [abs_mul, abs_pow]; exact mul_le_mul (pow_le_pow_right₀ long hk) le (abs_nonneg x) (by positivity)
  obtain ⟨_, _⟩ := abs_le.1 (term (k := 0) (by norm_num) (abs_of_pos pos).le)
  obtain ⟨_, _⟩ := abs_le.1 (term (k := 0) (by norm_num) abs_one.le)
  obtain ⟨_, _⟩ := abs_le.1 (term (k := 1) (by norm_num) (le_refl |z|))
  obtain ⟨_, _⟩ := abs_le.1 (term (k := 2) (by norm_num) (abs_hermite_le z))
  have : 0 ≤ |h| ^ 3 * ((|z| + 1) ^ 3 * exp (|z| + 1)) := by positivity
  rw [envelope]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Along a coordinate, the smoothed test is a quadratic up to an error of third order, with absolute constants. -/
theorem smoothed_taylor : ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ), IsTest f → ∀ i,
    ∃ A₀ A₁ A₂ : ℝ, |A₂| ≤ 2 ∧ ∀ h : ℝ,
      |∫ z, f (Pi.single i h + z) ∂stdGaussian ι - (A₀ + A₁ * h + A₂ * h ^ 2)| ≤ C * |h| ^ 3 := by
  refine ⟨∫ z, envelope z ∂stdNormal + 1, fun ι _ _ f hf i => ?_⟩
  have measurable := hf.measurable
  have growth : ExpGrowth f := .of_bounded hf.bounded
  have coordinate {g : ℝ → ℝ} (hg : Measurable g) : ∫ z, g (z i) ∂stdGaussian ι = ∫ y, g y ∂stdNormal :=
    integral_pi_eval (α := fun _ => ℝ) i hg
  have weighted {g G : (ι → ℝ) → ℝ} (hG : Integrable G (stdGaussian ι)) (le : ∀ z, |g z| ≤ G z) :
      |∫ z, g z * f z ∂stdGaussian ι| ≤ ∫ z, G z ∂stdGaussian ι := abs_integral_le_of_abs_le hG fun z => by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hf.bounded z)).trans (le z)
  refine ⟨∫ z, f z ∂stdGaussian ι, ∫ z, z i * f z ∂stdGaussian ι, ∫ z, (z i ^ 2 - 1) / 2 * f z ∂stdGaussian ι, ?_,
    fun h => ?_⟩
  · refine (weighted (G := fun z => z i ^ 2 + 1) (by integrable_by_growth) fun z => abs_hermite_le _).trans_eq ?_
    rw [coordinate (g := fun y => y ^ 2 + 1) (by fun_prop), integral_add (by integrable_by_growth) (integrable_const 1),
      integral_sq_stdNormal, integral_const, probReal_univ]
    norm_num
  have hE : Integrable (fun z : ι → ℝ => envelope (z i)) (stdGaussian ι) := by unfold envelope; integrable_by_growth
  have hD : Integrable (fun z : ι → ℝ => exp (h * z i - h * h / 2)) (stdGaussian ι) := by integrable_by_growth
  have total := integral_add_stdGaussian (Pi.single i h) (f := fun _ => 1) measurable_const
  have bound := weighted ((hE.add hD).const_mul (|h| ^ 3)) fun z => density_taylor h (z i)
  rw [integral_add_stdGaussian _ measurable]
  simp only [single_dotProduct, Pi.single_eq_same, integral_const, probReal_univ, one_smul, mul_one] at total ⊢
  rw [integral_const_mul, integral_add' hE hD, ← total, coordinate (g := envelope) (by unfold envelope; fun_prop),
    mul_comm (|h| ^ 3)] at bound
  rw [← integral_mul_const, ← integral_mul_const, ← integral_add hf.integrable (by integrable_by_growth),
    ← integral_add (by integrable_by_growth) (by integrable_by_growth),
    ← integral_sub (by integrable_by_growth) (by integrable_by_growth)]
  exact (congrArg _ (integral_congr fun z => by ring)).trans_le bound

end CliqueToHypergraph.Pca
