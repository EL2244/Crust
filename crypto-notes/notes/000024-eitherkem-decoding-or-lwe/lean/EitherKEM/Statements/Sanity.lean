import EitherKEM.Definitions.Assumptions
/-!
# Tests of the definitions

These are not results of the paper. They show that the game and the assumptions behave as a reader expects.
-/
noncomputable section
namespace EitherKEM
open Classical Sum ShannonKEM.KEM

/-- The game is not trivially secure. If the secrets of both components are exposed, a cheap attacker
wins. -/
def GameCanBeWon : Prop :=
  ∀ L ∈ levels, ∀ X : L.Implementation, ∃ E : L.ClassicalAttacker 1,
    E.cost ≤ 2 ^ 60 ∧ 99 / 100 ≤ X.advantage Set.univ E.accepts

/-- A faulty component. Its ciphertexts have one more bit, which the sender sets to 0 and the recipient ignores. -/
def Component.padded {P : Params} {Coins PK CT : Type} (K : Component P Coins PK CT) :
    Component P Coins PK (CT ⊕ Unit) where
  keyPair := K.keyPair
  encaps H pk x := ((K.encaps H pk x).1 ⧺ 0, (K.encaps H pk x).2)
  decaps H σ ct := K.decaps H σ (ct ∘ inl)
  ζ := K.ζ

/-- EitherKEM with this fault in ShannonKEM. The final hash does not read the new bit either. -/
def Level.Implementation.faulty {L : Level} (X : L.Implementation) :=
  hybrid X.shannonKEM.padded X.lweKEM fun H pk ct => X.combine H pk (ct ∘ Sum.map inl id)

/-- The game counts a second ciphertext as a break (Section 6). An attacker who has no hint flips the ignored bit, makes
one decapsulation query, and compares one bit of the answer with her key. -/
def IgnoredBitIsFatal : Prop :=
  ∀ L ∈ levels, ∀ X : L.Implementation,
    let CT := (L.code.CiphertextPosition ⊕ Unit) ⊕ L.CiphertextPosition₂
    ∃ E : ClassicalProgram (queries L.code CT (Unit ⊕ Unit) hashGates L.d).toInterface
        (Input L.code L.KeyPosition Empty CT 1) Unit,
      E.cost ≤ L.d + 2 ∧ 49 / 100 ≤ X.faulty.advantage (fun _ _ _ => 0) E.accepts

/-- The LWE assumption is a matter of cost. At very small costs it is a theorem, and at some cost it fails. -/
def HardnessDependsOnCost : Prop := ∀ L ∈ levels, L.LWEIsQuantumHard 1000 ∧ L.LWEIsHard 1000 ∧ ∃ W, ¬ L.LWEIsHard W

/-- So is decoding, for the instances of both theorems. The quantum assumption holds at a margin that leaves only
programs of cost 0. -/
def DecodingDependsOnCost : Prop :=
  ∀ L ∈ levels, ∀ W ∈ L.assumed, (∀ D, W.codes.Assumption 500 D) ∧
    ∀ p ∈ [L.decoding, W.codes.keyProblem, W.codes.slotProblem], p.IsHard 0 ∧ ∃ cost, ¬ p.IsHard cost

/-- The quantum assumption implies the classical one. -/
def QuantumHardnessImpliesClassical : Prop := ∀ (L : Level) W, L.LWEIsQuantumHard W → L.LWEIsHard W

/-- The classical assumption follows from that of the companion paper on LWE (note 000059). Its programs must output residues on every
input, and ours may output any bits. We allow 256 gates for each unknown to turn these into a residue. -/
def CompanionAssumptionSuffices : Prop :=
  ∀ (L : Level) W, L.lwe.Hard OneInstance.programs (W + 256 * L.lwe.n₀) → L.LWEIsHard W

end EitherKEM
