import Mathlib
import Shared.Complexity.Definitions.PolyTime

/-!
# The one published theorem that is assumed

Section 6 cites block reduction of lattices (Schnorr 1987; Gama and Nguyen 2008). It is a hypothesis of the two worst-case
statements, and of nothing else.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Filter

/-- `v` is a nonzero vector of the lattice `L`, and is within a factor `γ` of the shortest, in the Euclidean norm. -/
def IsNearlyShortest {r : ℕ} (γ : ℝ) (L : Submodule ℤ (Fin r → ℤ)) (v : Fin r → ℤ) : Prop :=
  v ∈ L ∧ v ≠ 0 ∧ ∀ w ∈ L, w ≠ 0 → ‖WithLp.toLp 2 v‖ ≤ γ * ‖WithLp.toLp 2 w‖

/-- **Block reduction.** For each fixed `ε > 0` there is an algorithm that reads a basis of a lattice in `ℤ ^ r`, written in
binary, and takes polynomial time. For all large `r` it returns a nonzero lattice vector within a factor `2 ^ (ε r)` of the
shortest. (On rows that are not a basis, a clock stops it.) -/
def BlockReduction : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ∀ r, (Fin r → Fin r → ℤ) → Fin r → ℤ,
    (PolyTime fun (B : Σ r, Fin r → Fin r → Binary ℤ) j => Binary.mk (A B.1 (fun i j => (B.2 i j).val) j)) ∧
    ∀ᶠ r : ℕ in atTop, ∀ B, LinearIndependent ℤ B → IsNearlyShortest (2 ^ (ε * r)) (.span ℤ (Set.range B)) (A r B)

end NumberPartitioning
