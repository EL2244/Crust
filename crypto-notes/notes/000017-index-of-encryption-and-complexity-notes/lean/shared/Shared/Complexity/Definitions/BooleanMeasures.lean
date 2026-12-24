import Mathlib
import Shared.Complexity.Definitions.Circuit
import Shared.Complexity.Definitions.Formula

/-! # Formula size, depth, programs over a group, and the parity function -/

noncomputable section

namespace Complexity

variable {ι G : Type} [Group G]

/-- A De Morgan formula with at most `L` occurrences of variables and depth at most `d` computes `f`. -/
def InFormula (f : (ι → Bool) → Bool) (L d : ℕ) : Prop :=
  ∃ F : DeMorganFormula ι, F.size ≤ L ∧ F.depth ≤ d ∧ F.eval = f

/-- A circuit of depth at most `d`, whose gates are any functions of two arguments, computes `f`. -/
def InDepth (f : (ι → Bool) → Bool) (d : ℕ) : Prop := ∃ s, InSizeDepth .binary f s d

/-- `Φ` is a product of exactly `n` instructions. An instruction reads one input bit and gives a group element that depends
on it. -/
def HasGroupProgram (Φ : (ι → Bool) → G) (n : ℕ) : Prop :=
  ∃ B : List (ι × (Bool → G)), B.length = n ∧ ∀ x, (B.map fun l => l.2 (x l.1)).prod = Φ x

variable [Fintype ι]

/-- The parity of the input bits. -/
def parityOf (x : ι → Bool) : Bool := decide (Odd (Finset.univ.filter fun i => x i = true).card)

end Complexity
