import LayoutProtocol.RowInequalityChecker
import LayoutProtocol.CertifiedParameterSets
/-! The certificates. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
set_option maxRecDepth 100000
lemma okMain : rowsMain.all check := by decide +kernel
lemma okMore : rowsMore.all check := by decide +kernel
lemma okByRounds : rowsByRounds.all check := by decide +kernel
lemma okAllStrata : rowsAllStrata.all check := by decide +kernel

theorem rows_hold : ∀ r ∈ rowsMain ++ rowsMore ++ rowsByRounds ++ rowsAllStrata, r.Holds := fun r hr => by
  have : (rowsMain ++ rowsMore ++ rowsByRounds ++ rowsAllStrata).all check := by
    simp only [List.all_append, okMain, okMore, okByRounds, okAllStrata, Bool.and_self]
  exact check_sound (List.all_eq_true.1 this r hr)

/-- Control: the checker refuses a μ = 4 set at k_0 = 1624. -/
theorem control :
    check ⟨4, 1624, 256, 40, 9493, 2388, 638, 1956712, 119500, 116000, 111500, 65536, 19⟩ = false := by
  decide +kernel

theorem plain_bits : (2 ^ 16 / 2 ^ 128 : ℝ) = 1 / 2 ^ 112 ∧ (2 ^ 16 / (2 ^ 128 - 2 ^ 16) : ℝ) ≤ bits 111900 := by
  refine ⟨by norm_num, le_trans (le_of_eq ?_) (below_sound (N := 2 ^ 16) (D := 2 ^ 128 - 2 ^ 16) (by decide +kernel))⟩
  norm_num
end ClaimLayer.LayerProofs
