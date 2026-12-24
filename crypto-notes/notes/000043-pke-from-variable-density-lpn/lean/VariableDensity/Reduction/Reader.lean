import Shared.Complexity.Definitions.Bits

/-!
# How a lock is read

A lock is a list of copies. The program evaluates one copy at a time, by visiting the blocks and adding up one bit for each.
Between two copies it remembers only a counter and the string that it is assembling.
-/

noncomputable section
namespace VariableDensity
open Complexity

/-- A copy, as the program sees it: a bit for each block and each guess for that block. -/
abbrev Ballot (Block Guess : Type) : Type := Block → Guess → F2

/-- The result of a copy under the guesses `r`. -/
def vote {Block Guess : Type} [Fintype Block] (r : Block → Guess) (ballot : Ballot Block Guess) : F2 := ∑ B, ballot B (r B)

/-- A reader turns votes into a string in `m` rounds. -/
structure Reader (Copy Counter A : Type) (m : ℕ) where
  /-- The copy that is evaluated in a round. -/
  copy : Fin m → Copy
  /-- The effect of its vote on the counter and the string. -/
  step : Fin m → F2 → Counter × A → Counter × A

/-- On these votes, the reader gets from a clear memory to the string `α`, and leaves its counter clear. -/
def Reader.Finds {Copy Counter A : Type} [Zero Counter] [Zero A] {m : ℕ} (M : Reader Copy Counter A m) (votes : Copy → F2)
    (α : A) : Prop :=
  ∃ memory : ℕ → Counter × A, memory 0 = (0, 0) ∧ (∀ ρ : Fin m, memory (ρ + 1) = M.step ρ (votes (M.copy ρ)) (memory ρ)) ∧
    memory m = (0, α)

end VariableDensity
