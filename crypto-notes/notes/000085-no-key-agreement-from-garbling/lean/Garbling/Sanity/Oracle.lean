import Garbling.Common.Queries
import Shared.Probability.Measure.Distance

/-! # The oracle and its table behave as they should -/

noncomputable section
namespace Garbling.Sanity
open Cryptography MeasureTheory Classical

variable {F : Format} {H : Table} {z : LabeledCircuit} {G : Word (4 * z.shape.u)}

/-- If the garbling of a circuit collides with no other, then `Eval` runs the circuit on the labels of any input, and
`Reveal` returns it on the labels of any two. -/
theorem oracle_garbles (garbled : oracle F H (.garble z) = .word G) (unique : ∀ z', H (.garble z') = .word G → z' = z)
    (x : Word z.shape.inputs) :
    oracle F H (.eval (z.encode G x)) = .word ((F.circuit z.shape z.code x).run (oracle F H)) ∧
      ∀ x' ≠ x, eveOracle F H (.reveal (z.encode G x) (z.encode G x')) = .circuit z := by
  have valid x : (z.encode G x).ValidFor H z := ⟨G, x, (oracle_garble z).symm.trans garbled, rfl⟩
  have only z' (h : (z.encode G x).ValidFor H z') : z' = z := unique z' (GarbledPair.Matches.answer_eq h)
  refine ⟨by rw [oracle_eval, first_eq_some (valid x) only, Option.elim, Format.start, decode_encode], fun x' ne => ?_⟩
  rw [eveOracle, first_eq_some (a := z) ⟨fun eq => ne (encode_injective eq).symm, valid x, valid x'⟩
    fun z' h => only z' h.2.1]; rfl

/-- The labels of one input, given twice, reveal nothing. -/
theorem one_pair_reveals_nothing (e : GarbledPair) : eveOracle F H (.reveal e e) = .error := by simp [eveOracle, first]

/-- Any finitely many entries of the table are independent, and have the laws that they should. In particular, with no
entries, the total probability is 1. -/
theorem entries_independent (mode : Mode) (s : Finset Query) (event : Query → Answer → Prop) :
    (randomTable mode).real {H | ∀ q ∈ s, event q (H q)} = ∏ q ∈ s, (entry mode q).pr (event q) := by
  have box : randomTable mode {H | ∀ q ∈ s, event q (H q)} = ∏ q ∈ s, (entry mode q).toMeasure {r | event q r} :=
    Measure.infinitePi_pi (fun q => (entry mode q).toMeasure) (t := fun q => {r | event q r}) fun _ _ => trivial
  rw [Measure.real, box, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun q _ => (entry mode q).toMeasure_real trivial

end Garbling.Sanity
