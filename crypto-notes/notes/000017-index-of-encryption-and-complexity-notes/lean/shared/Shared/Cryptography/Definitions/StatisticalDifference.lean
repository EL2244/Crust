import Shared.Complexity.Definitions.Netlist
import Shared.Complexity.Definitions.Promise
import Shared.Probability.Entropy.Definitions
import Shared.Cryptography.Definitions.Attackers

/-!
# Statistical Difference and Entropy Difference

Both problems ask about the distributions that two given circuits produce from uniformly random inputs.
-/

noncomputable section
namespace Cryptography
open Complexity

/-- The descriptions of two circuits, numbered 0 and 1, with the same numbers of inputs and of outputs. -/
structure CircuitPair where
  (inputs outputs : ℕ)
  circuit : F2 → Netlist (Fin inputs) (Fin outputs)

namespace CircuitPair

instance : Coded CircuitPair :=
  .comap (fun C : CircuitPair => (⟨C.inputs, C.outputs, C.circuit⟩ : Σ n m, F2 → Netlist (Fin n) (Fin m)))
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

/-- The output distribution of circuit number `b`. -/
def output (C : CircuitPair) (b : F2) : Law (Str C.outputs) := law (C.circuit b).run

/-- The statistical distance between the two output distributions. -/
def distance (C : CircuitPair) : ℝ := statDist (C.output 0) (C.output 1)

/-- The Shannon entropy of the output of circuit 0 minus that of circuit 1, in bits. -/
def entropyGap (C : CircuitPair) : ℝ := (C.output 0).entropy - (C.output 1).entropy

end CircuitPair

/-- Statistical Difference with thresholds that depend on the instance, usually through its size. -/
def statisticalDifferenceWith (far near : CircuitPair → ℝ) (gap : ∀ C, near C < far C) : PromiseProblem CircuitPair where
  yes := {C | far C ≤ C.distance}
  no := {C | C.distance ≤ near C}
  disjoint C yes no := absurd (le_trans yes no) (not_le.2 (gap C))

/-- **Statistical Difference**: is the distance at least `far`, or at most `near`? The usual thresholds are 2/3 and 1/3. -/
def statisticalDifference (far near : ℝ) (gap : near < far := by norm_num) : PromiseProblem CircuitPair :=
  statisticalDifferenceWith (fun _ => far) (fun _ => near) fun _ => gap

/-- **Entropy Difference**: does circuit 0 have at least one bit more entropy than circuit 1, or at least one bit less? -/
def entropyDifference : PromiseProblem CircuitPair where
  yes := {C | 1 ≤ C.entropyGap}
  no := {C | C.entropyGap ≤ -1}
  disjoint _ yes no := absurd (le_trans yes no : (1 : ℝ) ≤ -1) (by norm_num)

/-- The problem can be **polarized**: from an instance and a number `u` in unary, one computes in polynomial time two circuits
whose distance is at least `1 - 2⁻ᵘ` if the answer is yes, and at most `2⁻ᵘ` if it is no. If the instance is itself a pair of
circuits, they need not be used as black boxes. -/
def _root_.Complexity.PromiseProblem.Polarizable {α : Type} [Coded α] (A : PromiseProblem α) : Prop :=
  ∃ f : α × ℕ → CircuitPair, PolyTime f ∧
    (∀ x ∈ A.yes, ∀ u, 1 - 1 / 2 ^ u ≤ (f (x, u)).distance) ∧ ∀ x ∈ A.no, ∀ u, (f (x, u)).distance ≤ 1 / 2 ^ u

end Cryptography
