import OneInstance.Definitions.Cost
import Shared.Quantum.Definitions.Circuits

/-!
# Programs with qubits (Remark 6.3)

Only the statement about quantum attackers needs these definitions. A program may now also apply quantum gates and
measurements to qubits that start at zero, at a fixed price for each. Its classical steps keep their costs.
-/

noncomputable section
namespace OneInstance
open Complexity Matrix Shared.Quantum

/-- The state after a measurement. The outcome counts as one more bit of input, and is put on a wire. -/
def State.withOutcome {X : Type} (s : State X) : State (X × Bool) where
  wires := insert (fun x => if x.2 then 1 else 0) ((· ∘ Prod.fst) '' s.wires)
  memories x := s.memories x.1

open Classical in
/-- `QuantumReaches G price k s ψ c p`: from the classical state `s` and the state `ψ x` of `k` qubits, a fixed sequence of
instructions of total cost at most `c` outputs `y` with probability `p x y`. A gate from the set `G` is applied if a chosen
wire is 1. States are not normalised after a measurement, so with unitary gates the squared length of `ψ x` is the
probability of the outcomes so far. -/
inductive QuantumReaches (G : Set QGate) (price k : ℕ) {Y : Type} [Bits Y] :
    ∀ {X : Type}, State X → (X → Ket (Fin k → Bool)) → ℕ → (X → Y → ℝ) → Prop
  | stop {X} {s : State X} {ψ c} {f : X → Y} : s.Holds f →
      QuantumReaches G price k s ψ c fun x y => if f x = y then normSq (ψ x) else 0
  | step {X} {s t : State X} {ψ c d p} : Step s c t → QuantumReaches G price k t ψ d p →
      QuantumReaches G price k s ψ (c + d) p
  | gate {X} {s : State X} {ψ c p} (g : PlacedGate G (Fin k)) {w} : w ∈ s.wires →
      QuantumReaches G price k s (fun x => if w x = 1 then g.op *ᵥ ψ x else ψ x) c p →
      QuantumReaches G price k s ψ (price + c) p
  | measure {X} {s : State X} {ψ c p} (i : Fin k) :
      QuantumReaches G price k s.withOutcome (fun x => proj (· i = x.2) *ᵥ ψ x.1) c p →
      QuantumReaches G price k s ψ (price + c) fun x y => p (x, false) y + p (x, true) y

/-- A program with qubits, of cost at most `c`, has the output distribution `f x` on every input `x`. -/
def HasQuantumProgram (G : Set QGate) (price : ℕ) {X Y : Type} [Bits X] [Bits Y] (f : X → Law Y) (c : ℕ) : Prop :=
  ∃ k, QuantumReaches G price k (.start X) (fun _ => zeros) c fun x => (f x).mass

/-- Distributions on such programs. -/
def quantumPrograms (G : Set QGate) (price : ℕ) : Algorithms where
  Computes {X Y} _ _ f c :=
    ∃ μ : Law (X → Law Y), (∀ g ∈ μ.support, HasQuantumProgram G price g c) ∧ ∀ x, f x = μ.bind (· x)

end OneInstance
