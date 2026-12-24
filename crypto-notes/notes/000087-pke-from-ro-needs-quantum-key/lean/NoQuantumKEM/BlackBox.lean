import NoQuantumKEM.Statements
import NoQuantumKEM.BlackBox.Reductions
import NoQuantumKEM.BlackBox.Rewinding
import NoQuantumKEM.BlackBox.Separation
import Shared.LinearAlgebra.Growth

/-!
# No black-box construction

Corollary 11.2(b). Theorem 1.1 gives an adversary with polynomially many queries. A reduction that is run with this
adversary is an inverter of polynomial degree (see `Degree`), and such an inverter fails for almost every permutation.
So for some permutation the adversary wins and the reduction fails. The steps are in the folder `BlackBox`:

* `SideBySide` and `Repetition`: decryption can be made correct with probability 2/3;
* `Degree`, `RandomPermutation` and `Switching`: on long strings, few queries cannot tell a random permutation from a
  random function;
* `Padding` and `Adversary`: so the attack succeeds for a random permutation;
* `BorelCantelli` and `Inversion`: but each inverter fails for almost every permutation;
* `Separation`: so for each inverter, some permutation has both properties;
* `Reductions` and `Rewinding`: a reduction of either kind, with this adversary, is an inverter.
-/

namespace NoQuantumKEM
open Shared Shared.Quantum

/-- A random permutation is one-way, but gives no secure encryption. -/
theorem oracle_separation : OracleSeparation := by
  refine ⟨fun _ I cheap => ?_, fun _ _ h => ?_⟩
  · have degree : HasPolynomialDegree fun κ y F => (I κ).run (oracleOf F) (ketbra (ket y) (ket y)) :=
      ⟨_, (PolyBounded.const 2).mul cheap, fun κ y =>
        (channelOfDegree_queries (A := I κ) le_rfl).apply (stateOfDegree_ket y)⟩
    simpa only [Inverter.inversionProb, findsPreimage, QueryChannel.prob] using degree.ae_negligible
  · simpa only [MeasureTheory.frequently_ae_iff, pos_iff_ne_zero] using h.exists_breaks fun _ => id

variable {L : ℕ → ℕ} {scheme : ∀ κ, Encryption (QueryUpTo (L κ))} {allowed : LengthPreserving → Prop}

theorem not_isBlackBoxConstruction (permutations : ∀ F, IsPermutation F → allowed F) :
    ¬IsBlackBoxConstruction allowed scheme := fun h => by
  obtain ⟨c, A, few, separates⟩ := h.separation permutations
  obtain ⟨R, cheap, inverts⟩ := h.secure c
  obtain ⟨F, permutation, breaks, oneWay⟩ := separates _ (Reduction.hasPolynomialDegree cheap few)
  exact inverts F _ (permutations F permutation) (fun κ => (A κ).isChannel_run (isUnitary_oracleOf F)) breaks oneWay

theorem not_isRewindingConstruction (permutations : ∀ F, IsPermutation F → allowed F) :
    ¬IsRewindingConstruction allowed scheme := fun h => by
  obtain ⟨c, A, few, separates⟩ := h.separation permutations
  choose _ blank _ unitary degree same using fun κ =>
    exists_unitary_adversary (A κ) isUnitary_oracleOf degreeIn_oracleOf
  choose width U unitary degree onQubits using fun κ => exists_qubits (blank κ) (unitary κ) (degree κ)
  obtain ⟨R, cheap, inverts⟩ := h.secure c width
  obtain ⟨F, permutation, breaks, oneWay⟩ :=
    separates _ (RewindingReduction.hasPolynomialDegree cheap unitary degree few)
  exact inverts F (U · F) (permutations F permutation) (unitary · F) (by simpa only [onQubits, same] using breaks) oneWay

/-- **Corollary 11.2(b).** -/
theorem no_black_box_construction : NoBlackBoxConstruction := fun _ _ =>
  ⟨not_isBlackBoxConstruction fun _ _ => trivial, not_isBlackBoxConstruction fun _ => id⟩

/-- **The last sentence of Section 11.** -/
theorem no_rewinding_construction : NoRewindingConstruction := fun _ _ =>
  ⟨not_isRewindingConstruction fun _ _ => trivial, not_isRewindingConstruction fun _ => id⟩

end NoQuantumKEM
