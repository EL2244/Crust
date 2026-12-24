import QuantumOracleQueries.Background.PolynomialSpace
import QuantumOracleQueries.Remarks.Deterministic

/-!
# Why a separation by a random oracle would be hard to prove

If `P = PSPACE`, then classical computers solve every problem in `PromiseBQP`, which is the hypothesis of Corollary 8.1.
-/

noncomputable section
namespace QuantumOracleQueries

/-- **A random oracle separates `BQP` from `P` only if `P ≠ PSPACE`.** -/
theorem random_oracle_collapse_from_pspace : RandomOracleCollapseFromPSPACE := fun collapse =>
  random_oracle_collapse_to_p (promiseBQP_subset_promiseBPP_of_P_eq_PSPACE collapse)

end QuantumOracleQueries
