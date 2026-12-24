import AffineExtractors.Election.Construction
import AffineExtractors.Ladder.Time

/-!
# The election takes polynomial time

It loops over all `2 ^ χ` candidates, so that number must be polynomial. The proofs follow the definitions one by one.
-/

noncomputable section

namespace AffineExtractors.Election

open Complexity

universe u

variable {α : Type u} {c : α → Tree} {E : α → Election} {n b R : α → ℕ} {x : ∀ a, BitString (n a)}
  (hχ : PTime c fun a => (E a).χ) (hL : PTime c fun a => (E a).L) (small : PBound c fun a => 2 ^ (E a).χ)
  (hx : PTime c x)
include hχ hL small hx

@[local ptime] theorem ptime_B {ζ : ∀ a, (E a).Seed} (hb : PTime c b) (hR : PTime c R) (hζ : PTime c ζ) :
    PTime c fun a => (E a).B (b a) (R a) (ζ a) (x a) := by
  have : PTime c fun a => (E a).shorten (ζ a) (x a) :=
    PTime.congr (f := fun a j => folded (E a).e (ζ a (finProdFinEquiv.symm j).1) (x a) (finProdFinEquiv.symm j).2)
      (by polytime) fun _ => rfl
  unfold B
  polytime

omit small hx in
@[local ptime] theorem ptime_split {v : ∀ a, BitString (E a).m} (hv : PTime c v) :
    PTime c fun a => (E a).split (v a) := by
  unfold split
  polytime

@[local ptime] theorem ptime_jump {z : ∀ a, (E a).Candidate} (hz : PTime c z) :
    PTime c fun a => (E a).jump (z a) (x a) := by
  unfold jump
  polytime

theorem ptime_extractor : PTime c fun a => (E a).extractor (x a) := by
  have candidates : Listed c fun a => (E a).Candidate := .words hχ small
  have bins : Listed c fun a => (E a).Bin :=
    .words (by polytime) (small.of_le fun _ => Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))
  unfold extractor
  polytime

end AffineExtractors.Election
