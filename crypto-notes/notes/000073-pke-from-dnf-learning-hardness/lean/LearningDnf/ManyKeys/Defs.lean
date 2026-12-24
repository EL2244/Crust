import LearningDnf.Background.Cylinders

/-! # The array that the scheme needs -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace LearningDnf
open Pke

/-- The array Θ has two parts. It is a sum of `rank` products in which one factor ignores m and the other ignores r, and
of at most `cylinders` cylinder intersections in the blocks y. -/
def HasTwoParts {R B Y M : Type} [Fintype B] (rank cylinders : ℕ) (Θ : R → (B → Y) → M → F2) : Prop :=
  ∃ (E : Fin rank → R → (B → Y) → F2) (W : Fin rank → (B → Y) → M → F2),
    ∀ r m, IsCylinderSum cylinders fun y => Θ r y m + ∑ ν, E ν r y * W ν y m

/-- Some random array, indexed by r of n bits, T blocks y of f bits and m of 2n bits, is pseudorandom at level L and
always has two parts. -/
def HasArray (n T f rank cylinders L : ℕ) : Prop :=
  ∃ (Ω : Coins) (Θ : Ω → V n → (Fin T → V f) → V n × V n → F2),
    Pseudorandom (2 ^ L) (1 / 2 ^ L) Θ ∧ ∀ ω, HasTwoParts rank cylinders (Θ ω)

end LearningDnf
