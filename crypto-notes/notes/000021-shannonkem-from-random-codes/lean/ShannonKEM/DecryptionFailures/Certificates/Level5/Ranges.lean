import ShannonKEM.DecryptionFailures.KeyClasses.AverageOverKeys
import ShannonKEM.Specification.Fields.NoZeroDivisors
import ShannonKEM.GeneralForm.ParameterSets
import ShannonKEM.DecryptionFailures.Certificates.Level5.Passing0.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level5.Passing1.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level5.Inner0.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level5.Inner1.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level5.Middle0.Bound
/-! The ranges of total overlap cover each of the three classes of keys. -/
namespace ShannonKEM.Slots.Level5
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

theorem passing_ranges : code5.RangeBounds 182272 428 428 passingKeys (105157914 / 2 ^ 283) 0 [5680, 6252] :=
  ⟨⟨_, _, _, _, by decide +kernel, noise_passing0, first_polynomial_passing0, second_polynomial_passing0⟩,
  ⟨⟨_, _, _, _, by decide +kernel, noise_passing1, first_polynomial_passing1, second_polynomial_passing1⟩,
  (by decide : _ ≤ _)⟩⟩

theorem middle_ranges : code5.RangeBounds 182272 428 428 middleKeys (1921019 / 2 ^ 283) 0 [4836] :=
  ⟨⟨_, _, _, _, by decide +kernel, noise_middle0, first_polynomial_middle0, second_polynomial_middle0⟩,
  (by decide : _ ≤ _)⟩

theorem inner_ranges : code5.RangeBounds 182272 428 428 innerKeys (483538 / 2 ^ 283) 0 [4100, 4400] :=
  ⟨⟨_, _, _, _, by decide +kernel, noise_inner0, first_polynomial_inner0, second_polynomial_inner0⟩,
  ⟨⟨_, _, _, _, by decide +kernel, noise_inner1, first_polynomial_inner1, second_polynomial_inner1⟩,
  (by decide : _ ≤ _)⟩⟩

/-- The sizes of the message code fit together, and its evaluation points are distinct. -/
theorem code_fits : code5.Fit :=
  ⟨by decide, by simp only [ReedSolomon.Level.Apart, Fields.point_eq]; decide +kernel, whole8, whole16, whole8⟩

end ShannonKEM.Slots.Level5
