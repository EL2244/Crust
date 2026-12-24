import SearchToDecision.Invariants.Basic
import SearchToDecision.Solvers.Finds

/-!
# Weak solvers, and what holds when there is none

Most lemmas of the long reduction have the form: "there are constants such that, for large `N`, either there is a weak solver or
such-and-such holds". We write this as `∀ᶠ X in hard F A, such-and-such`. Since `hard F A` is a filter, such lemmas can be
combined without naming their constants. Lemmas that only need `N` to be large use the filter `large F A`.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Fintype (card)

/-- A machine, a format of generator matrices, and a size parameter. -/
structure Setting (F : Type) [Bits F] extends Machine F where
  /-- The rows of a generator matrix. -/
  Row : Type
  /-- The columns of a generator matrix. -/
  Col : Type
  [rowFintype : Fintype Row]
  [colFintype : Fintype Col]
  [rowEq : DecidableEq Row]
  [colEq : DecidableEq Col]
  [colNonempty : Nonempty Col]
  [rowFits : toMachine.Fits Row]
  [colFits : toMachine.Fits Col]
  /-- The size parameter: the cost of the invariants under consideration. -/
  s : ℝ

namespace Setting
attribute [instance] rowFintype colFintype rowEq colEq colNonempty rowFits colFits
variable {F : Type} [Bits F] (X : Setting F)

/-- The dimension. -/
abbrev k : ℕ := card X.Row

/-- The length. -/
abbrev N : ℕ := card X.Col

/-- The generator matrices. -/
abbrev Mat : Type := Matrix X.Row X.Col F

/-- The rate lies between `1/A` and `1 - 1/A`, the length is at least `c`, and the machine has room to spare. -/
structure IsLarge (A c : ℕ) : Prop where
  rate_ge : X.N ≤ A * X.k
  rate_le : A * X.k + X.N ≤ A * X.N
  length_ge : c ≤ X.N
  width_ge : c * X.N ^ 2 ≤ X.width
  one_le_s : 1 ≤ X.s

/-- A *weak solver* with the constant `c`. On codes that are longer by a constant, it finds the permutation for one code in
eight, with noticeable probability and with polynomial overhead. -/
def HasWeakSolver [Field F] [Fintype F] (c : ℕ) : Prop :=
  ∃ y ≤ c, X.Finds (Fin (X.k + y)) (Fin (X.N + 2 * y)) (X.N ^ c * X.s) (1 / X.N ^ c) (1 / 8)

end Setting

variable (F : Type) [Bits F]

/-- "For all large `N`", at rates between `1/A` and `1 - 1/A`. -/
def large (A : ℕ) : Filter (Setting F) := ⨅ c, 𝓟 {X | X.IsLarge A c}

/-- "For all large `N`, unless there is a weak solver". -/
def hard [Field F] [Fintype F] (A : ℕ) : Filter (Setting F) := ⨅ c, 𝓟 {X | X.IsLarge A c ∧ ¬X.HasWeakSolver c}

end SearchToDecision
