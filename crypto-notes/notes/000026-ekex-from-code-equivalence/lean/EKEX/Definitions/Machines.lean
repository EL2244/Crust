import EKEX.Definitions.Memory

/-! # Circuits with a memory

A machine is a circuit with one more kind of operation: an access to a memory, at an address that it has computed. It plays the
same game as a circuit, with the transcripts on its input wires.

The paper's machine (`Processor`) repeats one small circuit, with at most one access each time. Here the circuits between the accesses may all
differ and may be much larger, and keys may also be revealed. The folder Processor unrolls the one into the other. -/

noncomputable section
namespace EKEX
open Complexity Matrix Shared.Quantum
variable {G : EKEX.GateSet} {n k : ℕ} {In W : Type} [Bits In]

/-- A machine starts with any table in its memory. The table is fixed before the hash function is drawn. -/
structure Machine (Operation : Type → Type) (k : ℕ) (In : Type) [Bits In] : Type extends Eve Operation In where
  table : Memory k

/-! ## Classical machines -/

inductive ClassicalOperation (n k : ℕ) (W : Type) : Type
  | step (s : ClassicalStep n W)
  | access (source : Port k → W) (target : Fin 64 ↪ W)

def ClassicalOperation.run [DecidableEq W] (H : Hash) :
    List (ClassicalOperation n k W) → Keys n → Memory k → (W → Bool) → W → Bool
  | [], _, _, z => z
  | .step (.gate f a b target) :: rest, keys, memory, z => run H rest keys memory (Function.update z target (f (z a) (z b)))
  | .step (.hash source target) :: rest, keys, memory, z => run H rest keys memory (Function.extend target (H (z ∘ source)) z)
  | .step (.key j source target) :: rest, keys, memory, z =>
      run H rest (keys.after j (z ∘ source)) memory (Function.extend target (keys.answer j (z ∘ source)) z)
  | .access source target :: rest, keys, memory, z =>
      run H rest keys (memory.access (z ∘ source)).2 (Function.extend target (memory.access (z ∘ source)).1 z)

abbrev ClassicalMachine (k : ℕ) (In : Type) [Bits In] (n : ℕ) : Type := Machine (ClassicalOperation n k) k In

namespace ClassicalMachine
variable (M : ClassicalMachine k In n)

def strategy : Strategy In n :=
  fun H x keys => if ClassicalOperation.run H M.steps keys M.table (M.start x) M.output then 1 else 0

def accesses : ℕ := M.steps.countP fun | .access .. => true | _ => false

def queries : ℕ := M.steps.countP fun | .step (.hash ..) => true | _ => false

def requests : ℕ := M.steps.countP fun | .step (.key ..) => true | _ => false

end ClassicalMachine

/-! ## Quantum machines -/

inductive QuantumOperation (G : EKEX.GateSet) (n k : ℕ) (W : Type) : Type
  | step (s : QuantumStep G n W)
  | access (wires : Port k ↪ W)

/-- The probability that the qubit `out` is 1 after these operations. We sum over the outcomes of each measurement. -/
def QuantumOperation.run [Fintype W] [DecidableEq W] (addressing : Addressing) (H : Hash) (out : W) :
    List (QuantumOperation G n k W) → Keys n → Ket ((W → Bool) × Memory k) → ℝ
  | [], _, ψ => outcomeProb ψ fun state => state.1 out
  | .step (.gate g) :: rest, keys, ψ => run addressing H out rest keys (onRegisters g.op ψ)
  | .step (.hash w) :: rest, keys, ψ => run addressing H out rest keys (onRegisters (onWires w (xorOracle H)) ψ)
  | .step (.key j w) :: rest, keys, ψ => ∑ request : Fin 2 → Bool,
      run addressing H out rest (keys.after j request)
        (onRegisters (onWires w (xorOracle (keys.answer j)) * proj fun z => ∀ i, z (w (.inl i)) = request i) ψ)
  | .access w :: rest, keys, ψ => ∑ seen : Address k,
      run addressing H out rest keys
        (basisMap (accessAt w) *ᵥ proj (fun state => addressing.outcome (fun i => state.1 (w (.inl i))) = seen) *ᵥ ψ)

abbrev QuantumMachine (G : EKEX.GateSet) (k : ℕ) (In : Type) [Bits In] (n : ℕ) : Type := Machine (QuantumOperation G n k) k In

namespace QuantumMachine
variable (M : QuantumMachine G k In n)

def strategy (addressing : Addressing) : Strategy In n :=
  fun H x keys => QuantumOperation.run addressing H M.output M.steps keys (ket (M.start x, M.table))

def accesses : ℕ := M.steps.countP fun | .access _ => true | _ => false

def queries : ℕ := M.steps.countP fun | .step (.hash _) => true | _ => false

def requests : ℕ := M.steps.countP fun | .step (.key ..) => true | _ => false

end QuantumMachine

/-- The number of wires and of operations of all kinds. -/
def Machine.size {Operation : Type → Type} (M : Machine Operation k In) : ℕ := M.wires + M.steps.length

end EKEX
