import ShannonKEM.ClassicalSecurity.Margins
import ShannonKEM.Correctness.Levels
import ShannonKEM.ManyKeys.KeySearch
import ShannonKEM.ManyKeys.VeryManyKeys
import ShannonKEM.ManyKeys.WithCorruptions
import ShannonKEM.ManyKeys.WorstKey
/-!
# The theorems for many keys

Each is a general lemma applied to the three parameter sets. A `decide +kernel` is a list of
inequalities between rational numbers, which the kernel evaluates. The argument itself is in
`ClassicalSecurity.lean` and `ClassicalSecurity/ManyCiphertexts/UnionBound.lean`.
-/
namespace ShannonKEM.KEM
open ManyKeys Correctness Margins MainTheorems
set_option exponentiation.threshold 5000
set_option synthInstance.maxSize 2000

namespace ManyKeys

theorem proved1 : Proved manyKeyLevel1 level1 :=
  ⟨level1_theorems, fits1, rfl, by decide, by decide +kernel⟩

theorem proved3 : Proved manyKeyLevel3 level3 :=
  ⟨level3_theorems, fits3, rfl, by decide, by decide +kernel⟩

theorem proved5 : Proved manyKeyLevel5 level5 :=
  ⟨level5_theorems, fits5, rfl, by decide, by decide +kernel⟩

theorem enough1 :
    Enough manyKeyLevel1 (2 ^ 10) (2 ^ 20) (548 * 2 ^ 160) (548 * 2 ^ 156) 0.2106 0.78425 0.00484 := by
  decide +kernel

theorem enough3 :
    Enough manyKeyLevel3 (2 ^ 10) (2 ^ 20) (955 * 2 ^ 225) (548 * 2 ^ 221) 0.171 0.822 0.005 := by
  decide +kernel

theorem enough5 :
    Enough manyKeyLevel5 (2 ^ 10) (2 ^ 20) (675 * 2 ^ 291) (588 * 2 ^ 287) 0.181 0.739 0.078 := by
  decide +kernel

end ManyKeys

theorem failures_for_many_keys : FailuresForManyKeys := by
  simp only [FailuresForManyKeys, List.forall_mem_cons]
  exact ⟨worstKeyRarelyFails proved1 (by decide +kernel), worstKeyRarelyFails proved3 (by decide +kernel),
    worstKeyRarelyFails proved5 (by decide +kernel), nofun⟩

theorem attackers_on_many_keys : AttackersOnManyKeys :=
  ⟨generalBound proved1, matchesKeySearchAt (generalBound proved1) enough1
      (le_two_rpow 1691 (by norm_num) (by decide +kernel))
      (le_two_rpow 1651 (by norm_num) (by decide +kernel)),
    generalBound proved3, matchesKeySearchAt (generalBound proved3) enough3
      (le_two_rpow 2349 (by norm_num) (by decide +kernel))
      (le_two_rpow 2301 (by norm_num) (by decide +kernel)),
    generalBound proved5, matchesKeySearchAt (generalBound proved5) enough5
      (le_two_rpow 3004 (by norm_num) (by decide +kernel))
      (le_two_rpow 2962 (by norm_num) (by decide +kernel))⟩

theorem attackers_with_corruptions : AttackersWithCorruptions :=
  have bound1 := generalBoundWithCorruptions proved1
  have bound3 := generalBoundWithCorruptions proved3
  have bound5 := generalBoundWithCorruptions proved5
  ⟨bound1, matchesKeySearchWithCorruptionsAt bound1 enough1
      (le_two_rpow 1691 (by norm_num) (by decide +kernel))
      (le_two_rpow 1651 (by norm_num) (by decide +kernel)),
    bound3, matchesKeySearchWithCorruptionsAt bound3 enough3
      (le_two_rpow 2349 (by norm_num) (by decide +kernel))
      (le_two_rpow 2301 (by norm_num) (by decide +kernel)),
    bound5, matchesKeySearchWithCorruptionsAt bound5 enough5
      (le_two_rpow 3004 (by norm_num) (by decide +kernel))
      (le_two_rpow 2962 (by norm_num) (by decide +kernel))⟩

theorem many_keys_and_ciphertexts : ManyKeysAndCiphertexts :=
  ⟨manyKeysMatchKeySearch (generalBound proved1) enough1
      (le_two_rpow 1851 (by norm_num) (by decide +kernel)) (by decide +kernel),
    manyKeysMatchKeySearch (generalBound proved3) enough3
      (le_two_rpow 2501 (by norm_num) (by decide +kernel)) (by decide +kernel),
    manyKeysMatchKeySearch (generalBound proved5) enough5
      (le_two_rpow 3162 (by norm_num) (by decide +kernel)) (by decide +kernel)⟩

theorem very_many_keys : VeryManyKeys :=
  ⟨veryManyKeys proved1 level1_cheap (by norm_num) (by decide +kernel),
    hasMargin (2 ^ 215) (by norm_num) (by decide +kernel),
    veryManyKeys proved3 level3_cheap (by norm_num) (by decide +kernel),
    hasMargin (2 ^ 280) (by norm_num) (by decide +kernel),
    veryManyKeys proved5 level5_cheap (by norm_num) (by decide +kernel),
    hasMargin (2 ^ 340) (by norm_num) (by decide +kernel)⟩

end ShannonKEM.KEM
