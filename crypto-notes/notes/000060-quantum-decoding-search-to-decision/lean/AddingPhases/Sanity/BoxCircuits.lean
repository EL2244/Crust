import AddingPhases.Circuits.Box
import AddingPhases.Sanity.OracleAlgorithms
import Shared.Quantum.Circuits.Queries

/-!
# Checks on the circuits with a black box

Their runs are the evaluations that Theorem 5.1 counts, and runs that wait for one another take separate rounds.
-/

noncomputable section
namespace AddingPhases
open Complexity Matrix Shared.Quantum

variable {N ι B X Y : Type} [Register B] [Register X] [Register Y] {kind : N → OracleKind}

/-- On each input, a circuit with `q` runs of the box is an oracle algorithm with `q` evaluations in superposition. -/
theorem OracleAlgorithm.exists_of_boxCircuit (A : Algorithm (fun _ : Unit => boxKind B) X Y) (x : X) :
    ∃ R : OracleAlgorithm B Y 0 A.circuit.queries,
      ∀ f y, R.prob f (· = y) = (BoxCircuit.mk (.pure A)).prob f x y := by
  let wires := Equiv.ofBijective _ (toQubits_comp_bijective (boxWires B))
  let result := Equiv.ofBijective _ (toQubits_bijective (X := Y))
  have run : QueryImplements (fun f : B → F2 => standardOracle f) (fun f => xorOracle (boxTable f)) 1 :=
    ((QueryImplements.oracle _).submatrix wires.symm wires.symm).congr fun f => Matrix.ext fun z z' => by
      have entry := standardOracle_boxOf (boxTable f) (wires.symm z) (wires.symm z')
      rw [boxOf_boxTable] at entry
      exact entry.trans (congrArg₂ (xorOracle (boxTable f)) (wires.apply_symm_apply z) (wires.apply_symm_apply z'))
  obtain ⟨Q, count, same⟩ := A.exists_queryAlgorithm (O := fun f _ => xorOracle (boxTable f))
    (invertibleGates_gatesOn 3).unitary (fun _ => run) isState_zeros (toQubits x)
  obtain ⟨R, prob⟩ := OracleAlgorithm.exists_of_queryAlgorithm { Q with output := fun z => result.symm (Q.output z) }
  rw [← count.trans (mul_one _)]
  refine ⟨R, fun f y => (prob f _).trans ((same f (result.symm · = y)).trans ?_)⟩
  simp only [Equiv.symm_apply_eq]
  rfl

/-- If each gate of a chain shares a qubit with the next, then its queries are in different rounds. -/
theorem FitsInRounds.chain {C : List (Gate kind ι)} {k l : ℕ} (h : FitsInRounds C k) (chain : ℕ → Fin C.length)
    (linked : ∀ s < l, chain s < chain (s + 1) ∧ (C.get (chain s)).Overlaps (C.get (chain (s + 1)))) :
    ∑ s ∈ Finset.range (l + 1), (C.get (chain s)).rounds ≤ k := by
  obtain ⟨start, ends, order⟩ := h
  have before : ∑ s ∈ Finset.range l, (C.get (chain s)).rounds ≤ start (chain l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have earlier := ih fun s lt => linked s (by omega)
      have next := order _ _ (linked l l.lt_succ_self).1 (linked l l.lt_succ_self).2
      rw [Finset.sum_range_succ]; omega
  rw [Finset.sum_range_succ]
  exact (Nat.add_le_add_right before _).trans (ends _)

end AddingPhases
