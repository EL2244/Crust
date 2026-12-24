import ShannonKEM.DecryptionFailures.KeyClasses.AverageOverKeys
import ShannonKEM.Specification.Fields.NoZeroDivisors
import ShannonKEM.GeneralForm.ParameterSets
import ShannonKEM.DecryptionFailures.Certificates.Level1.Passing0.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level1.Passing1.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level1.Passing2.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level1.Inner0.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level1.Inner1.Bound
import ShannonKEM.DecryptionFailures.Certificates.Level1.Middle0.Bound
/-! The ranges of total overlap cover each of the three classes of keys. -/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

theorem passing_ranges : code1.RangeBounds 63744 248 248 passingKeys (124320585 / 2 ^ 155) 0 [2530, 2800, 2910] :=
  ⟨⟨_, _, _, _, by decide +kernel, noise_passing0, first_polynomial_passing0, second_polynomial_passing0⟩,
  ⟨⟨_, _, _, _, by decide +kernel, noise_passing1, first_polynomial_passing1, second_polynomial_passing1⟩,
  ⟨⟨_, _, _, _, by decide +kernel, noise_passing2, first_polynomial_passing2, second_polynomial_passing2⟩,
  (by decide : _ ≤ _)⟩⟩⟩

theorem middle_ranges : code1.RangeBounds 63744 248 248 middleKeys (8319125 / 2 ^ 155) 0 [2249] :=
  ⟨⟨_, _, _, _, by decide +kernel, noise_middle0, first_polynomial_middle0, second_polynomial_middle0⟩,
  (by decide : _ ≤ _)⟩

theorem inner_ranges : code1.RangeBounds 63744 248 248 innerKeys (1687740 / 2 ^ 155) 0 [1780, 1962] :=
  ⟨⟨_, _, _, _, by decide +kernel, noise_inner0, first_polynomial_inner0, second_polynomial_inner0⟩,
  ⟨⟨_, _, _, _, by decide +kernel, noise_inner1, first_polynomial_inner1, second_polynomial_inner1⟩,
  (by decide : _ ≤ _)⟩⟩

/-- The sizes of the message code fit together, and its evaluation points are distinct. -/
theorem code_fits : code1.Fit :=
  ⟨by decide, by simp only [ReedSolomon.Level.Apart, Fields.point_eq]; decide +kernel, whole8, whole16, whole8⟩

end ShannonKEM.Slots.Level1
