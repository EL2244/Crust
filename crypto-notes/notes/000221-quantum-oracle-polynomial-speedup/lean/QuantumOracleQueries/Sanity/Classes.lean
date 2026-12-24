import QuantumOracleQueries.Fakes.Fakeable
import QuantumOracleQueries.RandomOracle.Machines
import Shared.Quantum.Circuits.Wires

/-!
# Tests of the definitions in Section 8

`PromiseBPPWith O` can use its oracle, and neither class gains anything from an empty one. The new attacker computes no more than
`PromiseBQP` allows.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity Shared.Quantum

/-- With the oracle `O`, membership in `O` can be decided. -/
theorem ofSet_mem_promiseBPPWith (O : Lang) : .ofSet O ∈ PromiseBPPWith O :=
  mem_promiseBPPWith.2 (PromiseProblem.separatedIn_ofSet.2 (mem_iff_pIn.1 (subset_PWith (C := {O}) rfl))).inBP

/-- With the empty oracle, the class is `PromiseBPP`. -/
theorem promiseBPPWith_empty : PromiseBPPWith ∅ = PromiseBPP := by
  have useless : PWith {∅} = P := Set.Subset.antisymm (fun L h => mem_P_iff.2 <| PDec.polyDecidable <|
    (pIn_oracle.1 (mem_iff_pIn.1 h)).ptime ((PTime.const false).congr fun _ => by simp [Set.boolIndicator])) P_subset
  ext A
  rw [mem_promiseBPPWith, useless]
  exact PromiseProblem.inBPP_iff.symm

/-- The same holds for quantum machines, since the gates of the empty oracle do nothing. -/
theorem promiseBQPWith_empty : PromiseBQPWith ∅ = PromiseBQP := by
  refine Set.Subset.antisymm (fun A h => ?_) (promiseBQP_subset_promiseBQPWith ∅)
  -- An oracle gate becomes a NOT gate with no qubit to act on.
  refine inBQPWith_of_translation h (fun c => c.1.elim (fun k => (.inl k, c.2)) fun _ => (.inl 0, [])) (by polytime) ?_
  rintro n ⟨k | k, l⟩
  · rfl
  have idle : gateAt n .not [] = 1 := dite_eq_right fun ⟨_, h⟩ => Nat.zero_ne_one ((congrArg List.length h).trans List.length_ofFn)
  have identity : (languageGate ∅ k).matrix = 1 := (congrArg basisMap (funext fun z => by simp)).trans basisMap_id
  refine idle.trans ?_
  rw [Sum.elim_inr, gateAt, identity]
  simp

/-- Without queries, an algorithm in quantum polynomial time decides nothing outside `PromiseBQP`. -/
theorem InQuantumPolyTime.mem_promiseBQP {n m : List Bool → ℕ}
    {B : ∀ x, ClassicalQueryAlgorithm (BitString (n x)) (BitString (m x)) Bool} (efficient : InQuantumPolyTime B) {A : Problem}
    (yes : ∀ x ∈ A.yes, 2 / 3 ≤ ((B x).output []).mass true) (no : ∀ x ∈ A.no, ((B x).output []).mass true ≤ 1 / 3) :
    A ∈ PromiseBQP := by
  have start : PolyTime fun x : List Bool => (⟨x, []⟩ : Σ x, List (BitString (n x) × BitString (m x))) :=
    PTime.polyTime (by ptime)
  obtain ⟨P, hP, same⟩ := efficient.output.comp start
  exact ⟨P, hP, fun x hx => (yes x hx).trans_eq (same x _), fun x hx => (same x _).ge.trans (no x hx)⟩

end QuantumOracleQueries
