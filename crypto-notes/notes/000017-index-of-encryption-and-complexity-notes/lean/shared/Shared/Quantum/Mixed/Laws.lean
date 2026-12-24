import Shared.Quantum.Mixed.TraceDistance
import Shared.Quantum.Definitions.Mixtures
import Shared.Probability.Distance

/-! # States and probability distributions

Measuring a state gives a distribution, and a distribution of states gives a state. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker ComplexOrder
variable {ι κ α β : Type} [Fintype ι]

/-! ## Random states -/

omit [Fintype ι] in
theorem re_averageState_apply (μ : Law α) (ρ : α → Op ι) (i j : ι) : (averageState μ ρ i j).re = μ.ex fun a => (ρ a i j).re := by
  simp [averageState, Matrix.sum_apply, μ.ex_eq_sum_support]

omit [Fintype ι] in
theorem im_averageState_apply (μ : Law α) (ρ : α → Op ι) (i j : ι) : (averageState μ ρ i j).im = μ.ex fun a => (ρ a i j).im := by
  simp [averageState, Matrix.sum_apply, μ.ex_eq_sum_support]

omit [Fintype ι] in
theorem averageState_bind (μ : Law α) (f : α → Law β) (ρ : β → Op ι) :
    averageState (μ.bind f) ρ = averageState μ fun a => averageState (f a) ρ :=
  Matrix.ext fun i j => Complex.ext (by simp only [re_averageState_apply]; rfl) (by simp only [im_averageState_apply]; rfl)

omit [Fintype ι] in
@[simp] theorem averageState_pure (a : α) (ρ : α → Op ι) : averageState (Law.pure a) ρ = ρ a :=
  Matrix.ext fun i j => Complex.ext (re_averageState_apply _ _ i j) (im_averageState_apply _ _ i j)

omit [Fintype ι] in
theorem averageState_map (μ : Law α) (f : α → β) (ρ : β → Op ι) : averageState (μ.map f) ρ = averageState μ fun a => ρ (f a) := by
  simp only [Law.map, averageState_bind, averageState_pure]

omit [Fintype ι] in
@[simp] theorem averageState_const (μ : Law α) (ρ : Op ι) : averageState μ (fun _ => ρ) = ρ := by
  rw [averageState, ← sum_smul, μ.sum_support_mass, one_smul]

omit [Fintype ι] in
theorem averageState_eq_sum [Fintype α] (μ : Law α) (ρ : α → Op ι) : averageState μ ρ = ∑ a, μ.mass a • ρ a :=
  sum_subset (subset_univ _) fun a _ ha => by rw [show μ.mass a = 0 by simpa [Law.support] using ha, zero_smul]

theorem isDensity_averageState (μ : Law α) {ρ : α → Op ι} (h : ∀ a, IsDensity (ρ a)) : IsDensity (averageState μ ρ) :=
  isDensity_sum (fun a _ => μ.mass_nonneg a) μ.sum_support_mass fun a _ => h a

theorem expectation_averageState (M : Op ι) (μ : Law α) (ρ : α → Op ι) :
    expectation M (averageState μ ρ) = μ.ex fun a => expectation M (ρ a) := by
  simp only [averageState, expectation_sum_right, expectation_smul_right, μ.ex_eq_sum_support]

theorem HasKraus.map_averageState {Φ : Op ι → Op κ} (h : HasKraus Φ) (μ : Law α) (ρ : α → Op ι) :
    Φ (averageState μ ρ) = averageState μ fun a => Φ (ρ a) := by simp only [averageState, h.map_sum, h.map_real_smul]

variable [DecidableEq ι] {ρ σ : Op ι}

theorem traceDist_averageState_le (μ : Law α) (ρ σ : α → Op ι) :
    traceDist (averageState μ ρ) (averageState μ σ) ≤ μ.ex fun a => traceDist (ρ a) (σ a) :=
  (traceDist_mixture_le (fun a _ => μ.mass_nonneg a) ρ σ).trans_eq (μ.ex_eq_sum_support _).symm

/-! ## Classical states -/

theorem isDensity_classicalState (μ : Law ι) : IsDensity (classicalState μ) := isDensity_diagonal μ.mass_nonneg μ.sum_mass

theorem expectation_proj_classicalState (E : ι → Prop) (μ : Law ι) : expectation (proj E) (classicalState μ) = μ.pr E := by
  classical
  rw [expectation_proj, Law.pr, μ.ex_eq_sum_mass]
  exact sum_congr rfl fun i _ => by by_cases h : E i <;> simp [classicalState, h]

/-- On classical states, the trace distance is the statistical distance. -/
theorem traceDist_classicalState (μ ν : Law ι) : traceDist (classicalState μ) (classicalState ν) = statDist μ ν := by
  simp only [classicalState, traceDist_diagonal, statDist_eq_half_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-! ## The outcome of a measurement -/

variable [Fintype α] {M : α → Op ι}

/-- The distribution of the outcome when `ρ` is measured with `M`. -/
def IsPOVM.law (hM : IsPOVM M) (hρ : IsDensity ρ) : Law α :=
  Law.ofFinset univ (fun a => expectation (M a) ρ) (fun a _ => expectation_nonneg (hM.posSemidef a) hρ.posSemidef)
    ((hM.sum_expectation ρ).trans hρ.re_trace)

theorem IsPOVM.ex_law (hM : IsPOVM M) (hρ : IsDensity ρ) (f : α → ℝ) : (hM.law hρ).ex f = ∑ a, expectation (M a) ρ * f a := rfl

theorem IsPOVM.mass_law (hM : IsPOVM M) (hρ : IsDensity ρ) (a : α) : (hM.law hρ).mass a = expectation (M a) ρ := by
  classical exact (Law.mass_ofFinset _ _ _ _ a).trans (ite_eq_left (mem_univ a))

theorem IsPOVM.statDist_law_le (hM : IsPOVM M) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    statDist (hM.law hρ) (hM.law hσ) ≤ traceDist ρ σ := by
  simpa only [statDist_eq_half_sum, hM.mass_law] using hM.sum_abs_expectation_sub_le ρ σ

end Shared.Quantum
