import Mathlib
import Shared.Complexity.Definitions.DecisionTree
/-!
# Hidden bits (Section 8.1)
-/
namespace SatTimeSpace.HiddenBits
open Complexity (DecisionTree)

variable {m r : ℕ}

/-- Z_h(X). It has `m` blocks of `r` bits. Block `i` holds `X i` at the position `h i`, and zeros
elsewhere. -/
def hide (h : Fin m → Fin r) (X : Fin m → Bool) : Fin m × Fin r → Bool :=
  fun (i, j) => if j = h i then X i else false

/-- The variables that a decision tree reads on the input `Z`. -/
def queries {V β : Type} : DecisionTree V β → (V → Bool) → List V
  | .leaf _, _ => []
  | .query v next, Z => v :: queries (next (Z v)) Z

/-- The number of distinct hidden bits that a tree reads on the input Z_h(X). -/
def found {β : Type} (T : DecisionTree (Fin m × Fin r) β) (h : Fin m → Fin r) (X : Fin m → Bool) : ℕ :=
  Finset.card {i | (i, h i) ∈ queries T (hide h X)}

/-- The family `H` is `S`-wise independent: a fraction 1/r^S of the finitely many seeds give any
prescribed values at any `S` distinct points. -/
def Independent {Seed : Type} (S : ℕ) (H : Seed → Fin m → Fin r) : Prop :=
  ∀ (points : Finset (Fin m)) (values : Fin m → Fin r), points.card = S →
    Nat.card {seed // ∀ i ∈ points, H seed i = values i} * r ^ S = Nat.card Seed

end SatTimeSpace.HiddenBits
