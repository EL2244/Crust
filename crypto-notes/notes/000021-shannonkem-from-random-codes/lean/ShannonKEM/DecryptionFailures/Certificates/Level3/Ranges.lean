import ShannonKEM.DecryptionFailures.KeyClasses.AverageOverKeys
import ShannonKEM.Specification.Fields.NoZeroDivisors
import ShannonKEM.GeneralForm.ParameterSets
import ShannonKEM.DecryptionFailures.Certificates.Level3.Passing0.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level3.Inner0.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level3.Inner1.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level3.Middle0.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level3.Middle1.Bound
/-! The ranges of total overlap cover each of the three classes of keys. -/
namespace ShannonKEM.Slots.Level3
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

theorem passing_ranges : code3.RangeBounds 108288 332 332 passingKeys (25582086 / 2 ^ 217) 0 [5106] :=
  ⟨⟨_, _, _, _, by decide +kernel, noise_passing0, first_polynomial_passing0, second_polynomial_passing0⟩,
  (by decide : _ ≤ _)⟩

theorem middle_ranges : code3.RangeBounds 108288 332 332 middleKeys (975198 / 2 ^ 217) 0 [3740, 3985] :=
  ⟨⟨_, _, _, _, by decide +kernel, noise_middle0, first_polynomial_middle0, second_polynomial_middle0⟩,
  ⟨⟨_, _, _, _, by decide +kernel, noise_middle1, first_polynomial_middle1, second_polynomial_middle1⟩,
  (by decide : _ ≤ _)⟩⟩

theorem inner_ranges : code3.RangeBounds 108288 332 332 innerKeys (455057 / 2 ^ 217) 0 [3330, 3560] :=
  ⟨⟨_, _, _, _, by decide +kernel, noise_inner0, first_polynomial_inner0, second_polynomial_inner0⟩,
  ⟨⟨_, _, _, _, by decide +kernel, noise_inner1, first_polynomial_inner1, second_polynomial_inner1⟩,
  (by decide : _ ≤ _)⟩⟩

/-- The sizes of the message code fit together, and its evaluation points are distinct. -/
theorem code_fits : code3.Fit :=
  ⟨by decide, by simp only [ReedSolomon.Level.Apart, Fields.point_eq]; decide +kernel, whole8, whole16, whole8⟩

end ShannonKEM.Slots.Level3
