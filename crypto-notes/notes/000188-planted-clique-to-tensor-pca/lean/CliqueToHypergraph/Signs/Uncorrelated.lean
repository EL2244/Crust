import CliqueToHypergraph.Signs.Basic
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.Jensen

/-!
# A sum of uncorrelated signs is close to its mean
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

variable {Ω ι : Type*}

/-- Independent signs are uncorrelated. -/
theorem signs_uncorrelated [Fintype ι] (m : ι → ℝ) {i j : ι} (ne : i ≠ j) :
    ((signs m).ex fun z => sgn (z i) * sgn (z j)) = clip (m i) * clip (m j) := by
  classical
  have := Law.ex_pi_prod_finset (fun i => randomSign (m i)) {i, j} fun _ => sgn
  simp only [prod_pair ne, ex_randomSign_sgn] at this
  exact this

/-- A sum of `k` uncorrelated signs has variance at most `k`. -/
theorem uncorrelated_sum_sq_le (μ : Law Ω) (B : Finset ι) (z : ι → Ω → Bool) {b : ℝ}
    (bias : ∀ i ∈ B, (μ.ex fun ω => sgn (z i ω)) = b)
    (uncorrelated : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → (μ.ex fun ω => sgn (z i ω) * sgn (z j ω)) = b * b) :
    (μ.ex fun ω => (∑ i ∈ B, sgn (z i ω) - B.card * b) ^ 2) ≤ B.card := by
  have mean : (μ.ex fun ω => ∑ i ∈ B, sgn (z i ω)) = B.card * b := by
    rw [μ.ex_sum, sum_congr rfl bias, sum_const, nsmul_eq_mul]
  rw [← mean]
  refine (μ.variance_sum_of_uncorrelated B (fun i ω => sgn (z i ω)) fun i hi j hj ne => by
    rw [uncorrelated i hi j hj ne, bias i hi, bias j hj]).trans_le ?_
  refine (sum_le_sum fun i _ => μ.ex_sub_ex_sq_le fun ω => (abs_sgn (z i ω)).le).trans ?_
  simp

theorem uncorrelated_sum_abs_le (μ : Law Ω) (B : Finset ι) (z : ι → Ω → Bool) {b : ℝ}
    (bias : ∀ i ∈ B, (μ.ex fun ω => sgn (z i ω)) = b)
    (uncorrelated : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → (μ.ex fun ω => sgn (z i ω) * sgn (z j ω)) = b * b) :
    (μ.ex fun ω => |∑ i ∈ B, sgn (z i ω) - B.card * b|) ≤ √B.card :=
  (μ.ex_abs_le_sqrt_ex_sq _).trans (Real.sqrt_le_sqrt (uncorrelated_sum_sq_le μ B z bias uncorrelated))

end CliqueToHypergraph
