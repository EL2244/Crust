import QuantumOracleQueries.Background.Compiling.Gates

/-!
# Circuits and the uniform algorithms of the shared library

A `QProgram` writes a circuit on numbered qubits, runs it on `|0…0⟩`, measures, and computes its output from the outcome.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Complexity Shared.Quantum

variable {α M : Type} [Coded M] {e : α → Tree} {O : M → QGate}

/-- Polynomial time for a program, in the form that the calculus of polynomial time uses. -/
theorem isPolyTime_iff [Coded α] {Y : α → Type} [∀ a, Coded (Y a)] {P : QProgram M α Y} : P.IsPolyTime ↔
    PTime enc P.qubits ∧ PTime enc P.code ∧ PTime (ext enc fun _ => List Bool) fun p => P.output p.1 p.2 := by
  refine ⟨fun h => ⟨h.qubits.ptime, h.code.ptime, ?_⟩, fun ⟨hqubits, hcode, houtput⟩ => ⟨hqubits.polyTime, hcode.polyTime, ?_⟩⟩
  · exact h.output.ptime.pull (fun p : Σ _ : α, List Bool => (p.1, p.2)) .self
  · exact (houtput.pull (e' := enc) (fun p : α × List Bool => ⟨p.1, p.2⟩) .self).polyTime

namespace Compiles

/-- The circuit of a program. -/
protected theorem codeOp {n : α → ℕ} {code : α → List ((ℕ ⊕ Empty) × List ℕ)} (hn : PTime e n) (hcode : PTime e code) :
    Compiles e (fun a => codeOp (Sum.elim numberedGate Empty.elim) (n a) (code a)) O := by
  refine (listProd (U := fun a (c : (ℕ ⊕ Empty) × List ℕ) => gateAt (n a) (numberedGate (c.1.elim (fun k => k) fun _ => 0)) c.2)
    (.fin hn) hcode.reverse (.gateAt hn.weaken (by ptime) (by ptime))).congr fun a => ?_
  induction code a with
  | nil => rfl
  | cons c code ih =>
    obtain ⟨k | ⟨⟨⟩⟩, l⟩ := c
    simp [codeOp, ih]

/-- The program of a circuit. -/
theorem exists_program {ι Y : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)] [∀ a, Coded (Y a)]
    {U : ∀ a, Op (ι a → Bool)} {output : ∀ a, (ι a → Bool) → Y a} (hU : Compiles e U O)
    (houtput : PTime (ext e fun a => ι a → Bool) fun p => output p.1 p.2) :
    ∃ P : QProgram M α Y, PTime e P.qubits ∧ PTime e P.code ∧ PTime (ext e fun _ => List Bool) (fun p => P.output p.1 p.2) ∧
      ∀ a E, P.prob O a E = outcomeProb (U a *ᵥ zeros) fun z => E (output a z) := by
  obtain ⟨hι, k, code, hk, hcode, correct⟩ := hU
  obtain ⟨number, hnumber, -⟩ := (hι.sum (.fin hk)).exists_equivFin
  refine ⟨⟨fun a => Fintype.card (ι a ⊕ Fin (k a)),
    fun a => ((code a).map fun c => (c.1, c.2.map fun i => number a i)).map fun c => (c.1, c.2.map fun i => i.val),
    fun a l => output a fun i => l.getD (number a (.inl i)).val false⟩, .fintypeCard (hι.sum (.fin hk)),
    by dsimp only; ptime, by ptime, fun a E => ?_⟩
  have renamed := onWires_equiv_mulVec (number a) (circuitOp (Sum.elim numberedGate O) (code a)) zeros
  simp only [zeros_comp_equiv, ← circuitOp_move, ← codeOp_eq_circuitOp] at renamed
  rw [← outcomeProb_sideBySide_left (κ := Fin (k a)) _ isState_zeros, ← (correct a).mulVec_eq, sideBySide_zeros,
    ← outcomeProb_comp_equiv _ _ (renameBits (number a))]
  refine (congrArg (outcomeProb · _) renamed).trans (outcomeProb_congr _ fun z _ => iff_of_eq ?_)
  refine congrArg (fun z => E (output a z)) (funext fun i => ?_)
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (Fin.is_lt _)]
  rfl

end Compiles
end QuantumOracleQueries
