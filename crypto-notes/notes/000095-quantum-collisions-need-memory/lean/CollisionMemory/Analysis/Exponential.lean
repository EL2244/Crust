import Mathlib

/-! # The exponential series, and the difference quotient of the exponential -/

noncomputable section
namespace CollisionMemory
open Finset Filter Complex

theorem tendsto_exp_series (z : ℂ) : Tendsto (fun n => ∑ m ∈ range n, z ^ m / m.factorial) atTop (nhds (exp z)) :=
  exp_eq_exp_ℂ ▸ (NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat

/-- The function (e^{tx} - 1)/t, with its singularity at t = 0 removed. -/
def expSlope (t x : ℂ) : ℂ := if t = 0 then x else (exp (t * x) - 1) / t

@[simp] theorem expSlope_zero_left (x : ℂ) : expSlope 0 x = x := ite_eq_left rfl

@[simp] theorem expSlope_zero_right (t : ℂ) : expSlope t 0 = 0 := by simp [expSlope]

theorem expSlope_eq_dslope (t x : ℂ) : expSlope t x = x * dslope exp 0 (t * x) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [expSlope, ite_eq_right ht, dslope_of_ne _ (mul_ne_zero ht hx), slope_def_field, exp_zero, sub_zero]
  field_simp

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t x : E → ℂ}

@[fun_prop]
theorem contDiff_expSlope {n : WithTop ℕ∞} (ht : ContDiff ℂ n t) (hx : ContDiff ℂ n x) :
    ContDiff ℂ n fun z => expSlope (t z) (x z) := by
  have removable : Differentiable ℂ (dslope exp 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 differentiable_exp.differentiableOn)
  simp only [expSlope_eq_dslope]
  exact hx.mul (removable.contDiff.comp (ht.mul hx))

@[fun_prop]
theorem differentiable_expSlope (ht : Differentiable ℂ t) (hx : Differentiable ℂ x) :
    Differentiable ℂ fun z => expSlope (t z) (x z) :=
  ((contDiff_expSlope contDiff_fst contDiff_snd).differentiable one_ne_zero).comp (ht.prodMk hx)

end

@[fun_prop]
theorem continuous_expSlope {E : Type} [TopologicalSpace E] {t x : E → ℂ} (ht : Continuous t) (hx : Continuous x) :
    Continuous fun z => expSlope (t z) (x z) :=
  (differentiable_expSlope (E := ℂ × ℂ) differentiable_fst differentiable_snd).continuous.comp (ht.prodMk hx)

end CollisionMemory
