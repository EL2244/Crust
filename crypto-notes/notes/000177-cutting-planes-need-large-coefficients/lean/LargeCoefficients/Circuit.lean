import Mathlib
/-!
# Circuits of sums, minima and maxima

The formula of Section 5 and its refutations make sense for any circuit of this kind. The game enters only in the lower
bound.
-/
namespace LargeCoefficients

inductive Op
  | add | min | max
deriving DecidableEq

def Op.apply {α : Type} [Add α] [Min α] [Max α] : Op → α → α → α
  | .add => (· + ·)
  | .min => Min.min
  | .max => Max.max

/-- A circuit with inputs `ι` and gates `Γ`. The two arguments of a gate are indexed by `Bool`. -/
structure NumberCircuit (ι Γ : Type) where
  op : Γ → Op
  arg : Γ → Bool → ι ⊕ Γ
  out : ι ⊕ Γ
  rank : ι ⊕ Γ → ℕ
  acyclic : ∀ g side, rank (arg g side) < rank (.inr g)

namespace NumberCircuit
variable {ι Γ : Type} (C : NumberCircuit ι Γ)

/-- The value of an input or a gate, when the inputs are the numbers `c`. -/
def value (c : ι → ℕ) : ι ⊕ Γ → ℕ
  | .inl i => c i
  | .inr g => (C.op g).apply (value c (C.arg g false)) (value c (C.arg g true))
termination_by g => C.rank g
decreasing_by all_goals exact C.acyclic _ _

@[simp] theorem value_input (c : ι → ℕ) (i : ι) : C.value c (.inl i) = c i := by rw [value]

theorem value_gate (c : ι → ℕ) (g : Γ) :
    C.value c (.inr g) = (C.op g).apply (C.value c (C.arg g false)) (C.value c (C.arg g true)) := by rw [value]

end NumberCircuit
end LargeCoefficients
