import EitherKEM.Companions.Classical
import EitherKEM.Security
/-!
# The main theorem, for classical attackers

`Security.lean` proves it from a bound for ShannonKEM, which comes from the project on ShannonKEM.
-/
namespace EitherKEM

theorem classical_security : ClassicalSecurity := classical_security_of Companions.classical_bound

theorem attack_solves_both : AttackSolvesBoth := attack_solves_both_of classical_security

end EitherKEM
