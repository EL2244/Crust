import Mod2Mod3.Definitions
import Shared.Probability.Fourier.Cube
import Shared.Probability.Part

/-! # What one linear constraint does to the number of zeros

Give each corner a uniform value modulo 3, mark the corners whose value is zero, flip some of the marks, and apply a function
f to the number of marks. A linear constraint that involves all J corners changes the mean by ±2 · 3^-J times the J-th
finite difference of f. We see this by averaging over the corners one at a time: each of them takes one difference. -/

noncomputable section
namespace Mod2Mod3
open Complexity Finset
open scoped fwdDiff

/-- The bit [y = 0] + flip, as a number. -/
def mark (flip : F2) (y : F3) : ℕ := if (if y = 0 then 1 else 0) + flip = 1 then 1 else 0

/-- Conditioning a uniform residue t on t = 0 multiplies probabilities by 1 + `excess t`. -/
def excess (t : F3) : ℝ := if t = 0 then 2 else -1

/-- Averaging over the value y at one corner takes one difference. The other corners contribute t to the linear form,
and i marks. -/
theorem ex_excess_one_corner {c : F3} (nonzero : c ≠ 0) (flip : F2) (t : F3) (f : ℕ → ℝ) (i : ℕ) :
    ((unif F3).ex fun y => excess (c * y + t) * f (mark flip y + i)) = bitSign flip / 3 * (excess t * Δ_[1] f i) := by
  have residues : ∀ t : F3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  have bits : ∀ b : F2, b = 0 ∨ b = 1 := by decide
  have sum (g : F3 → ℝ) : ∑ y, g y = g 0 + g 1 + g 2 := Fin.sum_univ_three g
  rw [ex_unif, sum, ZMod.card, fwdDiff, add_comm i]
  rcases (residues c).resolve_left nonzero with rfl | rfl <;> rcases residues t with rfl | rfl | rfl <;>
    rcases bits flip with rfl | rfl <;> simp +decide only [excess, mark, bitSign, ite_true, ite_false, zero_add] <;> ring

/-- The effect of a constraint on the corners in s is a finite difference. Each flipped corner changes its sign. -/
theorem ex_excess_eq_fwdDiff {Corner : Type} [Finite Corner] {coeff : Corner → F3} (nonzero : ∀ u, coeff u ≠ 0)
    (flip : Corner → F2) (s : Finset Corner) (f : ℕ → ℝ) :
    ((unif (Corner → F3)).ex fun φ => excess (∑ u ∈ s, coeff u * φ u) * f (∑ u ∈ s, mark (flip u) (φ u))) =
      2 * bitSign (∑ u ∈ s, flip u) / 3 ^ #s * (Δ_[1])^[#s] f 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [excess]
  | insert u s new ih =>
    have split {M : Type} [AddCommMonoid M] (g : Corner → F3 → M) (φ : Corner → F3) (y : F3) :
        ∑ v ∈ insert u s, g v (Function.update φ u y v) = g u y + ∑ v ∈ s, g v (φ v) := by
      rw [sum_insert new, Function.update_self]
      exact congrArg _ (sum_congr rfl fun v mem => by rw [Function.update_of_ne (ne_of_mem_of_not_mem mem new)])
    -- Draw the value at u afresh.
    rw [← ex_unif_comp (law_update u), ex_unif_pair]
    simp only [split fun v y => coeff v * y, split fun v => mark (flip v), ex_excess_one_corner (nonzero u)]
    rw [Law.ex_const_mul, ih, sum_insert new, bitSign_add, card_insert_of_notMem new, Function.iterate_succ_apply]
    ring

end Mod2Mod3
