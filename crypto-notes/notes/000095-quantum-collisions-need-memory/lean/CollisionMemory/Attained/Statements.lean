import CollisionMemory.Definitions

/-!
# The known algorithms attain the trade-offs

This is the third column of Table 1, which the paper cites from the literature. In each row an algorithm with a table of `s`
values lies on the curve, up to logarithms. So the exponents of Table 1 are exact, and none of its bounds holds merely because
the problem is impossible. All but the first statement are in the paper's model, whose coins are free, and whose queries may
use the whole value at a position. No algorithm here reads a record, except for the pairs that it has printed.
-/

noncomputable section
namespace CollisionMemory
open Shared.Quantum Filter
open Real (logb)

/-- The algorithm writes nothing to the record, so its memory is all that it has. -/
def Algorithm.KeepsNoRecord {X Y Out : Type} [Fintype X] [Fintype Out] (A : Algorithm X Y Out) : Prop :=
  ∀ P ∈ Law.support A, Subsingleton P.Entry

/-- One collision with `T²S = Õ(N)`, for `s ≤ N ^ (1/3)` (Brassard, Høyer and Tapp). This holds already in the usual model,
with unitaries and the standard oracle. -/
def TableAndSearch : Prop :=
  ∃ p > (0 : ℝ), ∃ C : ℝ, ∀ (N s : ℕ) [NeZero N], 2 ≤ N → 1 ≤ s → s ^ 3 ≤ N →
    ∃ (A : QueryAlgorithm (Fin N × Fin N) (Fin N × Fin N)) (S : ℕ),
      A.queries ≤ C * √(N / s) ∧ Fintype.card ((Fin N × Fin N) × A.Work) ≤ 2 ^ S ∧ S ≤ C * s * Real.logb 2 N ∧
      p ≤ (unif (Fin N → Fin N)).ex fun f => A.prob (standardOracle f) (IsCollision f)

/-- `k` disjoint collisions, output as they are found, with `T²S = Õ(k²N)`, for `s ≤ k ^ (2/3) N ^ (1/3)` (Hamoudi and
Magniez). We assume that `k = O(N / lg² N)`. -/
def ManyCollisionsAttained : Prop :=
  ∃ p > (0 : ℝ), ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ k s : ℕ,
    1 ≤ k → C * k * logb 2 N ^ 2 ≤ N → 1 ≤ s → s ^ 3 ≤ k ^ 2 * N →
      ∃ A : Algorithm (Fin N) (Fin N) (Finset (Fin N × Fin N)),
        A.Within ⌈C * k * √(N / s) * logb 2 N ^ 2⌉₊ ⌈C * s * logb 2 N⌉₊ ∧ A.WriteOnly ∧ p ≤ manyCollisionsProb k A

/-- Element distinctness with `T²S = Õ(M²)`, for `s ≤ M ^ (2/3)` (Ambainis). -/
def DistinctnessAttained : Prop :=
  ∃ C : ℝ, ∀ M N s : ℕ, 2 ≤ M → M ≤ N → 1 ≤ s → s ^ 3 ≤ M ^ 2 →
    ∃ A : Algorithm (Fin M) (Fin N) Bool, A.Within ⌈C * M / √s⌉₊ ⌈C * s * logb 2 N⌉₊ ∧ A.KeepsNoRecord ∧
      A.Separates (fun f => ∃ p, IsCollision f p) Function.Injective

/-- Double encryption with `M` keys and `n ≥ M` blocks, with `T²S = Õ(M²)`, for `s ≤ M ^ (2/3)` (Kaplan). -/
def DoubleEncryptionAttained : Prop :=
  ∃ C : ℝ, ∀ (M n s : ℕ) [NeZero M], 16 ≤ M → M ≤ n → 1 ≤ s → s ^ 3 ≤ M ^ 2 →
    ∃ A : Equiv.Perm (Fin n) → Algorithm (Fin M) (Equiv.Perm (Fin n)) Bool,
      (∀ ϖ, (A ϖ).Within ⌈C * M / √s⌉₊ ⌈C * s * logb 2 n⌉₊ ∧ (A ϖ).KeepsNoRecord) ∧
        1 / 4 ≤ doubleEncryptionAdvantage A

/-- Telling a permutation from a random or a two-to-one function, with `T²S = Õ(M)`, for `s ≤ M ^ (1/3)` (Brassard, Høyer
and Tapp). The same algorithm solves the collision problem. -/
def SwitchingAttained : Prop :=
  ∃ p > (0 : ℝ), ∃ C : ℝ, ∀ (M s : ℕ) [NeZero M], 2 ≤ M → 1 ≤ s → s ^ 3 ≤ M →
    ∃ A : Algorithm (Fin M) (Fin M) Bool, A.Within ⌈C * √(M / s)⌉₊ ⌈C * s * logb 2 M⌉₊ ∧ A.KeepsNoRecord ∧
      p ≤ advantage A (randomPermutation _) (unif _) ∧
      (Even M → p ≤ advantage A (randomTwoToOne _) (randomPermutation _)) ∧
      A.Separates IsTwoToOne Function.Injective

end CollisionMemory
