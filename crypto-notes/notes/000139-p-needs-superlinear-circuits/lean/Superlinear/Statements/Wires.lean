import Superlinear.Statements
import Superlinear.Definitions.Wires

/-! # The quantum bounds in the paper's own model

`Statements.lean` speaks of circuits of unitaries and of channels on a fixed register. Here the same bounds are stated
for the circuits of Definition 7.2, whose classical wires can be read many times. -/

noncomputable section
namespace Superlinear
open Complexity Filter

/-- Gate for gate, the circuits of Definition 7.2 can do all that Boolean circuits and channels on two qubits can do,
and nothing that channels on four qubits cannot. -/
def WiresAddNothing : Prop :=
  ∀ (α β : Type) [Bits α] [Bits β] (s : ℕ),
    (∀ f : α → β, HasCirc f s → HasWiredCirc (fun x => .pure (f x)) s) ∧
    (∀ f : α → Law β, HasChannelCirc 2 f s → HasWiredCirc f s) ∧
    (∀ f : α → Law β, HasWiredCirc f s → HasChannelCirc 4 f s)

/-- The four lower bounds for the quantum circuits of Definition 7.2. A circuit has an input wire for each bit of the
task's input, and an output wire for each bit of the answer. -/
def WiredBounds : Prop :=
  -- Theorem 1.1
  (lookupParity ∈ P ∧ ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ C : WiredCircuit _ _,
    C.Solves (fun x answer => answer = atLength lookupParity n x) → n * Real.logb 2 n ^ c < C.size) ∧
  -- Theorem 1.2
  (∃ c > (0 : ℝ), ∃ᶠ w : ℕ in atTop, ∀ C : WiredCircuit _ _,
    C.Solves (Sorts w) → (w : ℝ) ^ (1 + c) * 2 ^ w < C.size) ∧
  -- Theorem 1.3
  (∃ A : ∀ n : ℕ, Matrix (Fin n) (Fin n) F2, PolyTime A ∧ (∀ n, Sparse (A n)) ∧
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ C : WiredCircuit _ _,
      C.Solves (FirstCoordinate (A n)) → n * Real.logb 2 n ^ c < C.size) ∧
  -- Theorem 7.4
  (∃ δ > (0 : ℝ), ∀ᶠ p : ℕ in atTop, ∃ d w : ℕ,
    d.isPowerOfTwo ∧ w.isPowerOfTwo ∧ (p : ℝ) ^ δ ≤ d ∧ d ≤ w ∧ w ≤ p ∧
    ∀ t : ℕ, t.isPowerOfTwo → ∀ (labels : Lists t w (2 * w)) (C : WiredCircuit _ _),
      C.size ≤ d ^ 3 * (t * w * 2 ^ w) → meanCorrelation labels C.bias < 2 ^ (-(t * 2 ^ w / d) : ℝ))

end Superlinear
