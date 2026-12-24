import ThreeXors.PostQuantum.ExtraGates.FromLift

/-! # The theorems hold against extra gates

The classical reductions only run the attacker, so they also work if all attackers have extra gates. The paper shows
this by inspection. Here the command `lift_to_extra_gates` copies the classical proofs with the gates as a
parameter (the module `ExtraGates.Lifted`). The command need not be trusted, since the kernel checks the copies. -/
namespace ThreeXors.PostQuantum

/-- A form of Proposition 30.6: the classical theorems hold against every set of extra gates. -/
theorem against_extra_gates (G : ExtraGates.Gates) : AgainstGates.Theorems G := AgainstGates.theorems G

end ThreeXors.PostQuantum
