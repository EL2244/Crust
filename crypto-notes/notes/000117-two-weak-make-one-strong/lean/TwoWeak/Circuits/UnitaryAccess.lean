import TwoWeak.Background.Haar
import TwoWeak.Circuits.Access

/-! # The oracles for a unitary are continuous, and the Haar mean is invariant -/

noncomputable section
namespace TwoWeak
open Matrix Shared.Quantum

theorem isLawful_unitaryAccess (S : Set UnitaryOracle) (n : ℕ) : (unitaryAccess S n).IsLawful := by
  have forms (form : Form) : Continuous fun U : Op (Block n) => form.of U := by cases form <;> simp only [Form.of] <;> fun_prop
  refine ⟨hasUnitaryOracles_unitaryAccess S n, fun a => continuous_matrix fun y x => ?_, isInvariantMean_haar (Unitary n)⟩
  simp only [onQubits, submatrix_apply, controlled_apply]
  split_ifs
  exacts [((forms _).comp continuous_subtype_val).matrix_elem _ _, continuous_const, continuous_const]

end TwoWeak
