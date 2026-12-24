import QuantumSponge.Definitions.Circuits
import Shared.Quantum.Circuits.Oracles

/-! # Words on qubits, and the number of gates -/

namespace QuantumSponge
open Shared.Quantum
variable {N ι κ : Type} {F : N → Type} [∀ a, Fintype (F a)] {b : ℕ}

theorem Word.ofQubits_toQubits (s : Word b) : Word.ofQubits s.toQubits = s :=
  funext fun i => (by decide : ∀ a : Bit, (if decide (a = 1) then 1 else 0) = a) (s i)

theorem Word.toQubits_ofQubits (x : Fin b → Bool) : (Word.ofQubits x).toQubits = x :=
  funext fun i => by simp [toQubits, ofQubits]

theorem gateCount_append (C D : QOracleCircuit (gatesOn 2) F ι) : gateCount (C ++ D) = gateCount C + gateCount D := by
  simp [gateCount]

theorem gateCount_relabel (C : QOracleCircuit (gatesOn 2) F ι) (w : ι ↪ κ) : gateCount (C.relabel w) = gateCount C := by
  rw [gateCount, QOracleCircuit.relabel, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun g _ => by cases g <;> rfl)

end QuantumSponge
