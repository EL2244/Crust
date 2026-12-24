import EquivalenceEncryption.Equivalence
import EquivalenceEncryption.Implementation
import EquivalenceEncryption.MonomialMaps
import EquivalenceEncryption.Scheme

/-! # Public-key encryption from code equivalence over large fields

The proof can be read in this order.

* `Scheme`: the noise has only small frequencies, and any solution of the instance decrypts.
* `Rigidity`: for almost every self-dual code, the only small relations are the multiples of the secret.
* `Security`: so a ciphertext carries its message only in the secret sum, and an attacker reveals the secret cells.
* `Equivalence`: the two reductions, for all large lengths. `Computers` shows that they can be run classically or quantumly.
* `Implementation`: the scheme runs in polynomial time.
* `MonomialMaps`: reductions among the three forms of the problem. -/

namespace EquivalenceEncryption

/-- **There is a polynomial-time encryption scheme that is secure if and only if code equivalence is hard.** -/
theorem security_equals_hardness : SecurityEqualsHardness := fun G p hG hp =>
  let ⟨E, hE⟩ := exists_implementation G hp
  ⟨E, hE, every_implementation_works G p hG hp E hE⟩

theorem any_hard_problem_suffices : AnyHardProblemSuffices := fun _ hp _ hE _ _ hard => (hard.signed hp).secure nofun hp hE

end EquivalenceEncryption
