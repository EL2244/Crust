import SearchToDecision.Definitions
import SearchToDecision.Analysis.Mean

/-!
# Counting operations in place of gates

The paper adds a polynomial `P` to the size of a circuit whenever it does linear algebra. We make that polynomial the unit of
cost. One *operation* is a call of the distinguisher, or a step of linear algebra such as a matrix product or a Gaussian
elimination. This is only a way of counting: cost `s` means an oracle circuit with at most `s * unit` gates.
-/

noncomputable section
namespace SearchToDecision
open Complexity Cryptography
open Fintype (card)

/-- An oracle, which will be the distinguisher, and a bound on the dimensions of the matrices that a circuit handles. -/
structure Machine (F : Type) [Bits F] : Type 1 where
  /-- The inputs of the oracle. -/
  Query : Type
  [queryBits : Bits Query]
  /-- The oracle. -/
  oracle : Query → Bool
  /-- A bound on the numbers of rows and columns of the matrices. -/
  width : ℕ
  faithful : Faithful F

attribute [instance] Machine.queryBits

namespace Machine
variable {F α β : Type} [Bits F] (M : Machine F)

/-- `ι` is small enough to index the rows or the columns of a matrix. -/
class Fits (ι : Type) [Fintype ι] : Prop where
  card_le : card ι ≤ M.width

variable [Fintype F] [Bits α] [Bits β]

/-- The number of gates that is allowed for one operation. The exponent is generous. -/
@[irreducible] def unit : ℕ := (M.width + card F + len F) ^ 40

/-- A circuit with calls to the oracle computes `f` at the cost of `s` operations. -/
def Computes (f : α → β) (s : ℝ) : Prop :=
  ∃ (A : (M.Query → Bool) → α → β) (gates : ℕ), HasOracleCirc A gates ∧ A M.oracle = f ∧ gates ≤ s * M.unit

/-- A randomized circuit of cost `s` has the output distribution `κ x` on the input `x`. A randomized circuit is a distribution
on circuits that does not depend on the input, so its random choices cost nothing. They are fixed by averaging at the end. -/
def Samples (κ : α → Law β) (s : ℝ) : Prop :=
  ∃ μ : Law (α → β), (∀ f ∈ μ.support, M.Computes f s) ∧ ∀ x, (μ.map fun f => f x) = κ x

/-- `y` is the mean output of a randomized circuit of cost `s` with values `±1`. -/
def Estimates (y : α → ℝ) (s : ℝ) : Prop :=
  ∃ κ : α → Law Bool, M.Samples κ s ∧ ∀ x, y x = (κ x).ex fun b => if b then 1 else -1

end Machine

end SearchToDecision
