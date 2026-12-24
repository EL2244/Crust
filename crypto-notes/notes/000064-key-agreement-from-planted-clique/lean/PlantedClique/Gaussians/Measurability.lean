import Shared.LinearAlgebra.OperatorNorm
import Shared.Probability.Measure.Measurable

/-!
# The operations of linear algebra are measurable

The σ-algebra on real matrices is the Borel one, so Mathlib's rules for sums, scalar multiples and equations apply to
them. With the rules below, `fun_prop` proves by itself that the formulas of the protocol are measurable.
-/

namespace PlantedClique

open Matrix

variable {Ω I J K : Type} [MeasurableSpace Ω] {A : Ω → Matrix I J ℝ} {u : Ω → I → ℝ} {v : Ω → J → ℝ}

instance [Finite I] [Finite J] : SecondCountableTopology (Matrix I J ℝ) :=
  inferInstanceAs (SecondCountableTopology (I → J → ℝ))

instance [Finite I] [Finite J] : BorelSpace (Matrix I J ℝ) := Pi.borelSpace (X := fun _ : I => J → ℝ)

theorem measurable_of_entries (h : ∀ i j, Measurable fun ω => A ω i j) : Measurable A :=
  Measurable.of_eval fun i => Measurable.of_eval (h i)

theorem measurable_entry (hA : Measurable A) (i : I) (j : J) : Measurable fun ω => A ω i j := hA.eval.eval

@[fun_prop] theorem measurable_transpose (hA : Measurable A) : Measurable fun ω => (A ω)ᵀ :=
  measurable_of_entries fun i j => measurable_entry hA j i

@[fun_prop] theorem measurable_vecMulVec (hu : Measurable u) (hv : Measurable v) :
    Measurable fun ω => vecMulVec (u ω) (v ω) :=
  measurable_of_entries fun _ _ => hu.eval.fun_mul hv.eval

variable [Fintype J]

@[fun_prop] theorem measurable_matrix_mul {B : Ω → Matrix J K ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun ω => A ω * B ω :=
  measurable_of_entries fun i k =>
    Finset.measurable_fun_sum _ fun j _ => (measurable_entry hA i j).fun_mul (measurable_entry hB j k)

@[fun_prop] theorem measurable_l2Norm (hv : Measurable v) : Measurable fun ω => l2Norm (v ω) := by
  simp only [l2Norm_eq_norm_toLp]
  fun_prop

open scoped Matrix.Norms.L2Operator in
@[fun_prop] theorem measurable_opNorm [Fintype I] (hA : Measurable A) : Measurable fun ω => (A ω).opNorm := by
  classical
  simpa only [opNorm_eq_norm] using hA.norm

end PlantedClique
