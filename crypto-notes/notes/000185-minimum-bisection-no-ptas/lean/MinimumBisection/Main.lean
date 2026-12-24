import DeterminantPCP.Construction
import MinimumBisection.Approximation
import MinimumBisection.Graphs.Bisection
import MinimumBisection.Graphs.Cubic
import MinimumBisection.Graphs.SparsestCut
import MinimumBisection.Parity

/-!
# The theorems

The proof is in two steps. The PCP of the companion paper (note 000184) gives hard parity equations whose pairs mix, and a cut can count
the violations of such equations.
-/

namespace MinimumBisection

open Constants

/-- **Proposition 7.2.** -/
theorem hardEquations {ε : ℝ} (pos : 0 < ε) : HardEquations ε := hardEquations_of_pcp DeterminantPCP.algebraicPCP pos

/-- **Theorem 1.1.** -/
theorem bisectionIsHard : BisectionIsHard := bisectionIsHard_of_hardEquations (hardEquations (by norm_num [g_eq]))

theorem cubicBisectionIsHard : CubicBisectionIsHard := bisectionIsHard.cubic (by norm_num)

/-- **Theorem 1.2.** -/
theorem sparsestCutIsHard : SparsestCutIsHard := sparsestCutIsHard_of_hardEquations (hardEquations (by norm_num [g_eq]))

theorem noCloseApproximation : NoCloseApproximation := fun differ =>
  ⟨fun approx => differ (bisectionIsHard.P_eq_NP (by simpa only [true_and, minimumBisection] using approx)),
    fun approx => differ (cubicBisectionIsHard.P_eq_NP approx),
    fun approx => differ (sparsestCutIsHard.P_eq_NP approx)⟩

theorem noScheme : NoScheme := fun differ =>
  have ⟨bisection, cubic, sparsest⟩ := noCloseApproximation differ
  ⟨fun scheme => bisection (scheme _ (by norm_num)), fun scheme => cubic (scheme _ (by norm_num)),
    fun scheme => sparsest (scheme _ (by norm_num))⟩

end MinimumBisection
