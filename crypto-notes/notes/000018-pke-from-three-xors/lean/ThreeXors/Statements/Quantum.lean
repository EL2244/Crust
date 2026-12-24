import ThreeXors.Definitions.AnyPredicate
import ThreeXors.Definitions.Quantum
import ThreeXors.Statements.LocalGenerators

/-! # Security against circuits with extra gates

These are the notions of security of `ThreeXors.Definitions`, for attackers with the extra gates G. They are working definitions of
the proof against quantum attackers, whose theorems are stated in the folder `Paper`. -/

namespace ExtraGates
open ThreeXors

/-- This family contains no extra gates. -/
def noGates : Gates := fun _ _ _ => False

/-- All keys but a fraction 1/S decrypt every honest ciphertext correctly, and circuits of size S with the extra
gates G have advantage at most 1/S in an adaptive chosen-ciphertext attack. -/
def CCA (G : Gates) (E : Scheme) (S : Nat) : Prop :=
  prob (bits E.coins) (fun ρ => ∃ m r, E.dec (append ρ (E.ct m ρ r)) ≠ append (fun _ => 1) m) ≤ 1 / (S : Rat) ∧
    ∀ σ M A, HasOracleCircuit G M S → HasOracleCircuit G A S → Close (E.accept σ M A 0) (E.accept σ M A 1) S

end ExtraGates
