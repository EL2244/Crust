import EquivalenceEncryption.Main
import EquivalenceEncryption.Checks.Attackers
import EquivalenceEncryption.Checks.Circuits
import EquivalenceEncryption.Checks.HardFunction
import EquivalenceEncryption.Checks.Primes
import EquivalenceEncryption.Checks.Problem

/-! # Checks on the definitions

The main theorem does not use these. They show that its hypotheses can be met (`Checks/Primes`), that the problem is neither
impossible nor trivial (`Checks/Problem`), that attackers and algorithms can do what they should (`Checks/Attackers`) but not
everything (`Checks/HardFunction`), and that our notion of security implies the library's (`Checks/Circuits`). -/

namespace EquivalenceEncryption

theorem hardness_gives_encryption : HardnessGivesEncryption := fun G p hp hard =>
  let ⟨E, hE⟩ := exists_implementation .signed hp
  encryptionExists_of_secure hE.efficient (hE.correct nofun hp) (any_hard_problem_suffices p hp E hE _ G hard)

end EquivalenceEncryption
