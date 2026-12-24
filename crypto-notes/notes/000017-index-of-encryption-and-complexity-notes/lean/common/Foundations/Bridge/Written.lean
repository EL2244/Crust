import Foundations.Notions.Obfuscation
import Foundations.Circuit.Gates
import Foundations.Math.ListSum

/-! Writes a circuit as an explicit list of gates, each an operation with two wires, together with prescribed
output wires, and proves that gate values and outputs agree with the original circuit. -/

noncomputable section

namespace Pke

open Notions (Wire)

/-- A gate, given by its operation and its two wires. -/
abbrev Gate (ι : Type) (s : ℕ) : Type := (F2 → F2 → F2) × Wire ι s × Wire ι s

variable {ι κ : Type} {n s W : ℕ}

/-- The same wire, viewed in the circuit extended by one gate. -/
def laterWire : Wire ι s → Wire ι (s + 1) := Sum.map id (Sum.map id Fin.castSucc)

/-- The gate at each position of a circuit of `Notions`. -/
def gateAt : {s : ℕ} → Notions.Circuit ι s → Fin s → Gate ι s
  | _, .nil => nofun
  | s + 1, .gate C op a b => fun g =>
    (Fin.snoc (α := fun _ => Gate ι s) (gateAt C) (op, a, b) g).map id (Prod.map laterWire laterWire)

/-- A circuit of `Notions` as its list of gates, together with the prescribed output wires. -/
def Gates.ofCircuit (C : Notions.Circuit ι s) (out : κ → Wire ι s) : Gates ι κ s where
  op g := (gateAt C g).1
  left g := (gateAt C g).2.1
  right g := (gateAt C g).2.2
  out := out

theorem Gates.value_ofCircuit (C : Notions.Circuit ι s) (out : κ → Wire ι s) (x : ι → F2) :
    (ofCircuit C out).value x = C.gates x := by
  refine value_unique _ _ fun g => ?_
  simp only [ofCircuit]
  clear out
  induction C with
  | nil => exact g.elim0
  | @gate s C op a b ih =>
    have last (w : Fin s → F2) (c : F2) (v : Wire ι s) :
        read x (Fin.snoc w c) (Fin.last s) (laterWire v) = v.val x w := by
      obtain _ | _ | _ := v <;> simp [read, laterWire, Wire.val]
    have earlier (w : Fin s → F2) (c : F2) (g : Fin s) (v : Wire ι s) :
        read x (Fin.snoc w c) g.castSucc (laterWire v) = read x w g v := by
      obtain _ | _ | _ := v <;> simp [read, laterWire]
    induction g using Fin.lastCases with
    | last => simp [Notions.Circuit.gates, gateAt, last]
    | cast g => simpa [Notions.Circuit.gates, gateAt, earlier] using ih g

theorem Gates.run_ofCircuit (C : Notions.Circuit ι s) (out : κ → Wire ι s) (x : ι → F2) (k : κ) :
    (ofCircuit C out).run x k = (out k).val x (C.gates x) := by
  rw [run_apply, value_ofCircuit]
  rfl

end Pke
