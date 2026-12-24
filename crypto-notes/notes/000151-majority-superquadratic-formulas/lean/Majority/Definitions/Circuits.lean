import Majority.Definitions.Functions
import Shared.Complexity.Definitions.Circuit

/-!
# Circuits with few negations

In a `Circuit ι κ` of the shared library, the inputs are indexed by `ι` and the outputs by `κ`. The size is the number
of gates, and the inputs and the two constants are free. `GateSet.monotone` is AND and OR of two arguments, and
`GateSet.binary` is all functions of at most two arguments.
-/

namespace Majority
open Complexity

variable {ι κ : Type}

/-- The NOT gate. -/
def notGate : Gate := ⟨1, fun x => !x 0⟩

/-- AND and OR of two arguments, and NOT. -/
def andOrNot : GateSet := fun g => GateSet.monotone g ∨ g = notGate

/-- The number of NOT gates. Negating an input takes a gate too. -/
noncomputable def negations (C : Circuit ι κ) : ℕ := Nat.card {j // C.gate j = notGate}

/-- One of the outputs of the circuit is `f`. -/
def Computes (C : Circuit ι κ) (f : BoolFn ι) : Prop := ∃ k, ∀ x, C.eval x k = f x

/-- The circuit computes majority, or it computes parity, or it is an inverter: it negates all of its inputs. -/
def MajorityParityOrInverter {n : ℕ} (C : Circuit (Fin n) κ) : Prop :=
  Computes C (majority n) ∨ Computes C (parity Finset.univ) ∨ ∀ i, Computes C fun x => !x i

/-- `f` is 1 on the inputs with at least k ones, and 0 on those with at most k - ℓ. In between it may do anything. -/
def IsGapThreshold [Fintype ι] (f : BoolFn ι) (k ℓ : ℕ) : Prop :=
  ∀ x, (k ≤ ones x → f x = true) ∧ (ones x + ℓ ≤ k → f x = false)

/-- The largest number of times that `f` changes its value along an increasing chain of inputs. -/
noncomputable def alternation (f : BoolFn ι) : ℕ :=
  sSup {m | ∃ x : ℕ → ι → Bool, ∀ i < m, x i ≤ x (i + 1) ∧ f (x i) ≠ f (x (i + 1))}

/-- log* n, the number of times that the logarithm must be applied to `n` to reach a number at most 1. -/
noncomputable def logStar (n : ℕ) : ℕ := sInf {k | (Real.logb 2)^[k] n ≤ 1}

end Majority
