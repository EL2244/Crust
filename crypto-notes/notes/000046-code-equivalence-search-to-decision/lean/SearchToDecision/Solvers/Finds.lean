import SearchToDecision.Circuits.Machine
import SearchToDecision.Codes.Monomial

/-!
# Finding the permutation

Both reductions first build a randomized circuit that finds the secret permutation with some small probability. The scalars
then follow by linear algebra, and repetition does the rest.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix

variable {F ρ ι : Type} [Field F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]

/-- A permutation as a table of bits: the entry `(i, j)` says whether `π j = i`. -/
def table (π : Equiv.Perm ι) (i j : ι) : Bool := π j = i

/-- The procedure `κ` works on the code `C` that `Y` generates. For every monomial map `g`, and any generator matrices of `C` and
`C g`, it outputs the permutation of `g` with probability at least `p`. -/
def WorksOn (κ : Matrix ρ ι F × Matrix ρ ι F → Law (ι → ι → Bool)) (p : ℝ) (Y : Matrix ρ ι F) : Prop :=
  ∀ (g : MonomialMap F ι) (S S' : Matrix ρ ρ F), IsUnit S → IsUnit S' →
    p ≤ (κ (S * Y, S' * Y * g.matrix)).pr (· = table g.perm)

variable (ρ ι) in
/-- A randomized circuit of cost `s` finds the permutation with probability `p`, on each code in a set whose generator matrices
have measure `μ`. -/
def Machine.Finds [Fintype F] [Bits F] (M : Machine F) (s p μ : ℝ) : Prop :=
  ∃ κ, M.Samples κ s ∧ μ ≤ ℙ[Y : Matrix ρ ι F, WorksOn κ p Y]

end SearchToDecision
