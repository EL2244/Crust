import SearchToDecision.Analysis.Noise
import Shared.Algebra.Counting.RandomMatrix

/-!
# Row reduction on a few columns

Let a generator matrix consist of a few columns `P` and the other columns `Z`. If the columns of `P` are independent, row
operations bring it to the form

    I  B
    0  A

Then `A` generates the code shortened at `P`, and `B` is determined up to the rows of `A`. For uniform `Z`, the pair `(B, A)` is
uniform. This is how a function of short codes, or of short codes with extra data, becomes a function of longer codes.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F E ρ ι : Type} [Field F] [Fintype E] [DecidableEq E] [Fintype ρ] [DecidableEq ρ]

/-- The row operation `S` turns the columns `P` into the first unit vectors. -/
def RowReduces (S : Matrix (E ⊕ ρ) (E ⊕ ρ) F) (P : Matrix (E ⊕ ρ) E F) : Prop := IsUnit S ∧ S * P = fromRows 1 0

/-- `Θ (B, A)` depends only on the code with the generator matrix `(I B; 0 A)`. -/
def BlockInvariant (Θ : Matrix E ι F → Matrix ρ ι F → ℝ) : Prop :=
  ∀ B A (Ξ : Matrix E ρ F) (S : Matrix ρ ρ F), IsUnit S → Θ (B + Ξ * A) (S * A) = Θ B A

open Classical in
/-- The value `Θ (B, A)` after `(P Z)` has been reduced to `(I B; 0 A)`, and 0 if the columns of `P` are dependent. -/
def reduced (Θ : Matrix E ι F → Matrix ρ ι F → ℝ) (P : Matrix (E ⊕ ρ) E F) (Z : Matrix (E ⊕ ρ) ι F) : ℝ :=
  if h : ∃ S, RowReduces S P then Θ (h.choose * Z).toRows₁ (h.choose * Z).toRows₂ else 0

/-- The value of `y` at the code of the words `x Z` with `x P = 0`, and 0 if the columns of `P` are dependent. -/
def shortened (y : Matrix ρ ι F → ℝ) (P : Matrix (E ⊕ ρ) E F) (Z : Matrix (E ⊕ ρ) ι F) : ℝ := reduced (fun _ A => y A) P Z

end SearchToDecision
