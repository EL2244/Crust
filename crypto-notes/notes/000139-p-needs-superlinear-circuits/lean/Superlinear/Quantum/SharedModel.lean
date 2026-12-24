import Superlinear.Quantum.Closure
import Shared.Quantum.Definitions.Efficient

/-! # The shared library's quantum circuits are a special case of ours

The library counts gates and ancillas, where we count gates only. So our lower bounds hold in its model too, for every
set of unitary gates on a bounded number of qubits, with classical or quantum advice. -/

namespace Superlinear
open Complexity Shared.Quantum

theorem HasQuantumCirc.of_hasQCirc {α β : Type} [Bits α] [Bits β] {G : Set QGate} {kind : Advice} {k s : ℕ}
    {f : α → Law β} (hG : G ⊆ gatesOn k) (h : HasQCirc G kind f s) : HasQuantumCirc k f s := by
  classical
  obtain ⟨g, ⟨A, advice, size, allowed, outcome⟩, samples⟩ := h
  obtain ⟨C, length, same⟩ := Quantum.hasGates_op hG A.circuit
  have isState : IsState advice := by
    cases kind
    · rw [show advice = zeros from allowed]
      exact isState_ket _
    · exact allowed
  refine ⟨A.ancillas, advice, C, A.output, isState, length.trans ((Nat.le_add_right _ _).trans size), fun x E => ?_⟩
  rw [same]
  exact (congrArg (Law.pr · E) (samples x)).symm.trans (outcome (toBools x) E)

end Superlinear
