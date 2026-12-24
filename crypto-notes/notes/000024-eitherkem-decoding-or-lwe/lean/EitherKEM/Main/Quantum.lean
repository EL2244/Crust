import EitherKEM.Companions.Quantum
import EitherKEM.Security
/-!
# The main theorem, for quantum attackers

`Security.lean` proves it from a bound for ShannonKEM, which comes from the project on ShannonKEM.
-/
namespace EitherKEM

theorem quantum_security : QuantumSecurity := quantum_security_of Companions.quantum_bound

theorem one_level_lower : OneLevelLower := one_level_lower_of quantum_security

end EitherKEM
