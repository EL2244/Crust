import UnconditionalEncryption.Attack.RAM.Input
import Shared.Complexity.Circuit.Gates

/-!
# Removing the pad

The key bits are in array 1. The machine evaluates the circuit for the pad gate by gate, into array 2.
-/

noncomputable section
namespace UnconditionalEncryption.RAM
open Complexity Formula
set_option synthInstance.maxSize 2048

/-- The value of the wire that is written at `p`: a key bit, a constant or a gate. -/
def wire (p : Formula Var) : Formula Var :=
  let index := input (p + 1)
  equal (input p) 0 * entry 1 index + equal (input p) 1 * index + equal (input p) 2 * entry 2 index

def leftAt : Formula Var := circuitAt + 1 + Dim.gates * 4
def rightAt : Formula Var := leftAt + Dim.gates * 2
def outputsAt : Formula Var := rightAt + Dim.gates * 2

/-- The value of the current gate is an entry of its truth table. -/
def gateValue : Formula Var :=
  input (circuitAt + 1 + var .current * 4 + wire (leftAt + var .current * 2) * 2 + wire (rightAt + var .current * 2))

def messageBit : Formula Var := modTwo (wire (outputsAt + var .current * 2) + input (paddedAt + var .current))

variable {M : Memory} {ρ : Var → ℕ}

theorem wire_is {k s : ℕ} {κ : Str k} {values : Str s} {w : Fin k ⊕ F2 ⊕ Fin s} {p : Formula Var}
    (keys : ∀ i : Fin k, M.array 1 i = number (κ i)) (gates : ∀ g : Fin s, M.array 2 g = number (values g))
    (written : p.Points M ρ w) : (wire p).Is M ρ (w.elim κ (Sum.elim id values)) := by
  constructor
  rcases w with i | b | g <;> obtain ⟨kind, index, -⟩ := written.stands
  · simp [wire, equal, negate, differ, eval, kind, index, keys]
  · simp [wire, equal, negate, differ, eval, kind, index, show number b = b.val from rfl]
  · simp [wire, equal, negate, differ, eval, kind, index, gates]

namespace Given
variable {ℓ : ℕ} {D : Design ℓ} {pad : Netlist (Fin D.k) (Fin ℓ)} {pk : D.PublicKey} {c : D.Ciphertext} {κ : Str D.k}
  (h : Given M D pad pk c)
include h

private theorem fromTables : (circuitAt + 1).Points M ρ (pad.2.op, pad.2.left, pad.2.right, pad.2.out) := ⟨h.circuit.stands.2⟩
private theorem fromLeft : leftAt.Points M ρ (pad.2.left, pad.2.right, pad.2.out) := h.fromTables.snd (by simp [h.gates])
private theorem fromRight : rightAt.Points M ρ (pad.2.right, pad.2.out) := h.fromLeft.snd (by simp [h.gates])
private theorem outputs : outputsAt.Points M ρ pad.2.out := h.fromRight.snd (by simp [h.gates])

theorem gateValue_is {g : Fin pad.1} (current : ρ .current = number g) (keys : ∀ i : Fin D.k, M.array 1 i = number (κ i))
    (earlier : ∀ g' : Fin pad.1, M.array 2 g' = number (if g' < g then pad.2.value κ g' else 0)) :
    gateValue.Is M ρ (pad.2.value κ g) := by
  have index : (var .current).Is M ρ g := ⟨current⟩
  have left := wire_is keys earlier (h.fromLeft.fst.apply (n := 2) index (by simp))
  have right := wire_is keys earlier (h.fromRight.fst.apply (n := 2) index (by simp))
  have row := (h.fromTables.fst.apply (n := 4) index fun _ => rfl).apply (n := 2) left fun _ => rfl
  rw [Gates.value_eq]
  exact row.read right

theorem messageBit_is {i : Fin ℓ} (current : ρ .current = number i) (keys : ∀ i : Fin D.k, M.array 1 i = number (κ i))
    (values : ∀ g : Fin pad.1, M.array 2 g = number (pad.2.value κ g)) : messageBit.Is M ρ (pad.run κ i + c.2 i) :=
  have index : (var .current).Is M ρ i := ⟨current⟩
  (wire_is keys values (h.outputs.apply (n := 2) index (by simp))).add (h.padded.read index)

theorem cost_messageBit : messageBit.cost M ρ = D.lengths := by
  simp (disch := decide) [messageBit, paddedAt, bobAt, aliceAt, offsetsAt, modTwo, cost, cost_dataAt, cost_eq_zero, h.header]

end Given
end UnconditionalEncryption.RAM
