import ShiftConjugacy.Equivalences
/-!
# Patterns

The paper asks an isomorphism to preserve the subspaces V_K. For matrices, this says that the entries vanish outside a
pattern. This file has the words in which `exists_small_equivalence` is stated.
-/
namespace ShiftConjugacy
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The entries of `R` outside the pattern `P` are 0. -/
def SupportedIn (P : ι → κ → Prop) (R : Matrix ι κ ℤ) : Prop := ∀ i j, R i j ≠ 0 → P i j

/-- All entries have absolute value at most `n`. -/
def EntriesLE (n : ℕ) (R : Matrix ι κ ℤ) : Prop := ∀ i j, |R i j| ≤ n

/-- (X, Y) is a shift equivalence over ℤ from A to itself that is supported in `P`, with a lag divisible by `p`. Up to
powers of A^p these form a group, which is the paper's Γ. -/
def IsPatternAut (A : Matrix ι ι ℤ) (p : ℕ) (P : ι → ι → Prop) (X Y : Matrix ι ι ℤ) : Prop :=
  SupportedIn P X ∧ SupportedIn P Y ∧ ∃ l, IsShiftEquivalence A A X Y (p * l)

/-- The property `H` defines a subgroup of index at most `n` in this group. -/
structure HasIndexLE (A : Matrix ι ι ℤ) (p : ℕ) (P : ι → ι → Prop) (H : Matrix ι ι ℤ → Prop) (n : ℕ) : Prop where
  one : H 1
  delay : ∀ X, H (A ^ p * X) ↔ H X
  mul : ∀ {X Y X' Y'}, IsPatternAut A p P X Y → IsPatternAut A p P X' Y' → H X → H X' → H (X * X')
  inv : ∀ {X Y}, IsPatternAut A p P X Y → H X → H Y
  pigeonhole : ∀ X Y : Fin (n + 1) → Matrix ι ι ℤ, (∀ i, IsPatternAut A p P (X i) (Y i)) → ∃ i j, i ≠ j ∧ H (X i * Y j)

end ShiftConjugacy
