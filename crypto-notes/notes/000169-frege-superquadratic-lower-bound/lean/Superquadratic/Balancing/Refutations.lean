import Mathlib
import Shared.ProofSystems.Frege.Basic
import Superquadratic.Expressions
/-!
# Balanced refutations (Definition 8.1)

Once the set Γ(L) of an inference is given, nothing is lost by allowing as premises all the earlier lines, and as equations
all the equations, whose atoms lie in it. So only Γ(L) is recorded.
-/
namespace Superquadratic
open ProofSystems.Frege
variable {V : Type} [DecidableEq V]

/-- E is implied by one constraint, and its atoms are variables of that constraint. -/
def Expression.Initial (constraints : List (Formula V)) (E : Expression V) : Prop :=
  ∃ C ∈ constraints, (∀ α ∈ E.atoms, ∃ v ∈ C.vars, α = .var v) ∧
    ∀ a : Atom V → Bool, C.eval (fun v => a (.var v)) = true → E.eval a = true

/-- L is implied by those of the earlier lines and those equations [F] ↔ F whose atoms all lie in Γ. -/
def FollowsWithin (Γ : Finset (Atom V)) (earlier : Set (Expression V)) (L : Expression V) : Prop :=
  ∀ a : Atom V → Bool, (∀ F ∈ earlier, F.atoms ⊆ Γ → F.eval a = true) →
    (∀ F, .bracket F ∈ Γ → F.atoms ⊆ Γ → a (.bracket F) = F.eval a) → L.eval a = true

/-- A sequence of balanced lines that reaches 0, in which each inference involves at most u atoms. -/
structure BalancedRefutation (constraints : List (Formula V)) (u s : ℕ) where
  length : ℕ
  line : Fin length → Expression V
  Γ : Fin length → Finset (Atom V)
  balanced : ∀ i, (line i).Balanced u s
  atoms_subset : ∀ i, (line i).atoms ⊆ Γ i
  card_le : ∀ i, (Γ i).card ≤ u
  level_le : ∀ i, ∀ α ∈ Γ i, α.level ≤ s
  step : ∀ i, (line i).Initial constraints ∨ FollowsWithin (Γ i) {F | ∃ j < i, line j = F} (line i)
  reaches_false : ∃ i, line i = .const false

def BalancedRefutation.size {constraints : List (Formula V)} {u s : ℕ} (π : BalancedRefutation constraints u s) : ℕ :=
  ∑ i, (π.line i).size

theorem BalancedRefutation.length_le_size {constraints : List (Formula V)} {u s : ℕ}
    (π : BalancedRefutation constraints u s) : π.length ≤ π.size :=
  calc π.length = ∑ _i : Fin π.length, 1 := by simp
    _ ≤ π.size := Finset.sum_le_sum fun i _ => (π.line i).size_pos

end Superquadratic
