import Mathlib
import Shared.Complexity.Definitions.BooleanMeasures
import Shared.Complexity.Definitions.Circuit
import Shared.Probability.Definitions

/-!
# Threshold functions, subcubes, parity and depth

Circuits are those of the shared library. In a `C : Circuit ι Unit`, each of the `C.size` gates reads any input bits,
constants and earlier gates, and there is one output. `C.Over .threshold` says that all the gates are threshold gates,
with no bound on their weights or their fan-in. `InSizeDepth .threshold f s d` says that such a circuit computes `f` with
at most `s` gates and depth at most `d`.
-/

noncomputable section

namespace ParityThreshold

open Complexity

variable {ι : Type}

/-- The sum `w₁x₁ + ⋯ + wₙxₙ`. -/
def weightedSum [Fintype ι] (w : ι → ℝ) (x : ι → Bool) : ℝ := ∑ i, if x i then w i else 0

/-- A *threshold function* tests whether `w₁x₁ + ⋯ + wₙxₙ ≥ c`, for some real weights `w` and threshold `c`. -/
def IsThreshold [Fintype ι] (f : (ι → Bool) → Bool) : Prop :=
  ∃ (w : ι → ℝ) (c : ℝ), ∀ x, f x = true ↔ c ≤ weightedSum w x

/-- Threshold gates with *small weights*: integers whose absolute values add up to at most `W`. The bound is on the sum because
a gate may read a wire more than once. -/
def smallWeights (W : ℕ) : GateSet :=
  fun g => ∃ (k : ℕ) (w : Fin k → ℤ) (θ : ℤ), ∑ i, |w i| ≤ W ∧ g = .threshold w θ

/-- The *subcube* in which the bits of `S` are free and the others are as in `a`. Its dimension is the size of `S`. -/
def subcube (a : ι → Bool) (S : Finset ι) : Set (ι → Bool) := {x | ∀ i ∉ S, x i = a i}

/-- The parity of `n` bits: whether the number of ones is odd. -/
abbrev parity (n : ℕ) : (Fin n → Bool) → Bool := parityOf

/-- `PathTo C v t`: there is a path with `t` gates from an input bit to `v`. If `v` is a gate, it is counted. -/
inductive PathTo (C : Circuit ι Unit) : Source ι C.size → ℕ → Prop
  | input (i : ι) : PathTo C (.input i) 0
  | gate {g : Fin C.size} {a : Fin (C.gate g).arity} {t : ℕ} : PathTo C (C.arg g a) t → PathTo C (.gate g) (t + 1)

/-- The circuit has *depth exactly* `d`: a longest path from an input bit to the output has `d` gates. -/
def HasDepth (C : Circuit ι Unit) (d : ℕ) : Prop := IsGreatest {t | PathTo C (C.out ()) t} d

end ParityThreshold
