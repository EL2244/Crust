import ShannonKEM.Correctness.FailureRates
import ShannonKEM.MainTheorems.Level1
import ShannonKEM.MainTheorems.Level3
import ShannonKEM.MainTheorems.Level5
/-!
# The failure rates of the keys of the three parameter sets

These are the results of the long computation in `DecryptionFailures/`, before they are rounded.
-/
namespace ShannonKEM.KEM.Correctness
set_option exponentiation.threshold 1000

theorem fits1 : Fits shannonKEM1 := ⟨by decide, by decide, by decide, by decide⟩
theorem fits3 : Fits shannonKEM3 := ⟨by decide, by decide, by decide, by decide⟩
theorem fits5 : Fits shannonKEM5 := ⟨by decide, by decide, by decide, by decide⟩

theorem rates1 : KeyRates shannonKEM1 (6779 / 2 ^ 147 : ℚ) (7588 / 2 ^ 141 : ℚ) :=
  .of_bounds (P := shannonKEM1) MainTheorems.level1_unrounded

theorem rates3 : KeyRates shannonKEM3 (7401 / 2 ^ 211 : ℚ) (6246 / 2 ^ 205 : ℚ) :=
  .of_bounds (P := shannonKEM3) MainTheorems.level3_unrounded

theorem rates5 : KeyRates shannonKEM5 (8011 / 2 ^ 277 : ℚ) (6419 / 2 ^ 269 : ℚ) :=
  .of_bounds (P := shannonKEM5) MainTheorems.level5_unrounded

end ShannonKEM.KEM.Correctness
