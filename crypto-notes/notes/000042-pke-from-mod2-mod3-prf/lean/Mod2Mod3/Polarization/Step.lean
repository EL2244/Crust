import Mod2Mod3.Polarization.Source
import Shared.Complexity.Math.F2

/-! # One step of Arıkan's transform

Take two independent copies x and y of a source. The step `minus` keeps the bit x + y. The step `plus` reveals x + y and
keeps y. Together the two results have the entropy of the two copies. But `minus` squares the bias d and raises the
overlap z to at most z(2 - z), while `plus` squares z and raises d to at most d(2 - d). Since z + d ≤ 3/2, the geometric mean
of bias and overlap shrinks on average by a constant factor.

The paper measures progress by the entropy alone and needs Mrs. Gerber's lemma. With this `potential` in its place, every
inequality is elementary. -/

noncomputable section
namespace Mod2Mod3
open Complexity Finset Real

/-- The two ways to make one bit from two. -/
inductive Step : Type
  | minus | plus

namespace Step

/-- The bit that a step adds to the view. -/
def reveal : Step → F2 → F2 → F2
  | minus, _, _ => 0
  | plus, x, y => x + y

/-- The bit that a step keeps. -/
def keep : Step → F2 → F2 → F2
  | minus, x, y => x + y
  | plus, _, y => y

/-- The weight of revealing σ and keeping h, if the two bits have the weights w and w'. -/
def weight {R : Type} [CommSemiring R] (s : Step) (w w' : F2 → R) (σ h : F2) : R :=
  ∑ x, ∑ y, (if s.reveal x y = σ ∧ s.keep x y = h then 1 else 0) * (w x * w' y)

end Step

/-! ## The steps at one pair of views -/

namespace Weights
variable {a b c d : ℝ}

theorem bias_minus : bias (a * c + b * d) (a * d + b * c) = bias a b * bias c d := by
  rw [bias, bias, bias, ← abs_mul]
  congr 1
  ring

theorem bias_plus (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    bias (a * c) (b * d) + bias (b * c) (a * d) ≤ bias a b * (c + d) + (a + b) * bias c d - bias a b * bias c d := by
  have first := abs_le.1 (show |(a - b) * (c + d)| ≤ bias a b * (c + d) by
    rw [abs_mul, abs_of_nonneg (add_nonneg hc hd), bias])
  have second := abs_le.1 (show |(a + b) * (c - d)| ≤ (a + b) * bias c d by
    rw [abs_mul, abs_of_nonneg (add_nonneg ha hb), bias])
  have left := mul_le_mul_of_nonneg_right (bias_le ha hb) (bias_nonneg c d)
  have right := mul_le_mul_of_nonneg_left (bias_le hc hd) (bias_nonneg a b)
  change |a * c - b * d| + |b * c - a * d| ≤ _
  rcases abs_choice (a * c - b * d) with sign | sign <;> rcases abs_choice (b * c - a * d) with sign' | sign' <;>
    rw [sign, sign'] <;> linarith [first.1, first.2, second.1, second.2]

theorem overlap_minus (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    overlap (a * c + b * d) (a * d + b * c) ≤
      overlap a b * (c + d) + (a + b) * overlap c d - overlap a b * overlap c d := by
  obtain ⟨p, q, hp, hq, first, rfl, rfl⟩ := exists_roots ha hb
  obtain ⟨r, s, hr, hs, second, rfl, rfl⟩ := exists_roots hc hd
  have slack : 0 ≤ p * q * (r * s) * ((p - q) * (r - s)) ^ 2 := by positivity
  have root : √((p ^ 2 * r ^ 2 + q ^ 2 * s ^ 2) * (p ^ 2 * s ^ 2 + q ^ 2 * r ^ 2)) ≤
      p * q * (r - s) ^ 2 + (p ^ 2 + q ^ 2) * (r * s) := (sqrt_le_left (by positivity)).2 (by linarith)
  rw [first, second, overlap]
  linarith

theorem overlap_plus (ha : 0 ≤ a) (hb : 0 ≤ b) :
    overlap (a * c) (b * d) + overlap (b * c) (a * d) = overlap a b * overlap c d := by
  unfold overlap
  rw [show a * c * (b * d) = a * b * (c * d) by ring, show b * c * (a * d) = a * b * (c * d) by ring,
    sqrt_mul (mul_nonneg ha hb)]
  ring

/-- The chain rule. -/
theorem entropy_minus_add_plus :
    entropy (a * c + b * d) (a * d + b * c) + (entropy (a * c) (b * d) + entropy (b * c) (a * d)) =
      entropy a b * (c + d) + (a + b) * entropy c d := by
  unfold entropy
  rw [show a * c + b * d + (a * d + b * c) = (a + b) * (c + d) by ring, add_comm (b * c)]
  simp only [negMulLog_mul]
  ring

end Weights

/-! ## The steps on sources -/

namespace Source

/-- Up to the names of the views, S' is what the step s makes from two copies of S. -/
def IsStep (s : Step) (S S' : Source) : Prop :=
  ∀ φ, S'.sum φ = ∑ v, ∑ v', ∑ σ, φ (s.weight (S.weight v) (S.weight v') σ 0) (s.weight (S.weight v) (S.weight v') σ 1)

variable {S Sminus Splus : Source}

theorem IsStep.sum_minus (minus : IsStep .minus S Sminus) {φ : ℝ → ℝ → ℝ} (homogeneous : Weights.Homogeneous φ) :
    Sminus.sum φ = S.sum₂ fun a b c d => φ (a * c + b * d) (a * d + b * c) := by
  have zero : φ 0 0 = 0 := by simpa using homogeneous 0 0 0 le_rfl
  refine (minus φ).trans (sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_)
  simp +decide [Step.weight, F2.sum_univ, zero]

theorem IsStep.sum_plus (plus : IsStep .plus S Splus) (φ : ℝ → ℝ → ℝ) :
    Splus.sum φ = S.sum₂ fun a b c d => φ (a * c) (b * d) + φ (b * c) (a * d) := by
  refine (plus φ).trans (sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_)
  simp +decide [Step.weight, F2.sum_univ]

/-- The potential is small if the bit is either nearly uniform or nearly determined. -/
def potential (S : Source) : ℝ := √(S.overlap * S.bias)

theorem potential_nonneg (S : Source) : 0 ≤ S.potential := sqrt_nonneg _

theorem potential_sq (S : Source) : S.potential ^ 2 = S.overlap * S.bias :=
  sq_sqrt (mul_nonneg S.overlap_nonneg S.bias_nonneg)

theorem potential_le_one (S : Source) : S.potential ≤ 1 := by
  have := mul_le_mul_of_nonneg_right S.overlap_add_bias_le S.bias_nonneg
  exact (sqrt_le_left zero_le_one).2 (by linarith [sq_nonneg (S.bias - 1), S.bias_nonneg])

/-- If bias and overlap change by two factors x and y that are well apart, then the potential changes by less than their
arithmetic mean. -/
theorem potential_le_of_factors {S S' : Source} {x y : ℝ} (hx : 0 ≤ x) (apart : x + 1 / 2 ≤ y) (hy : y ≤ 2)
    (le : S'.overlap * S'.bias ≤ S.overlap * S.bias * (x * y)) : S'.potential ≤ 99 / 200 * (x + y) * S.potential := by
  have means : x * y ≤ (99 / 200 * (x + y)) ^ 2 := by
    have := mul_nonneg (show 0 ≤ 3 * y - 4 * x by linarith) (show 0 ≤ 4 * y - 3 * x by linarith)
    linarith [sq_nonneg (x + y)]
  refine (sqrt_le_left (mul_nonneg (by linarith) S.potential_nonneg)).2 (le.trans ?_)
  rw [← potential_sq, mul_pow _ S.potential, mul_comm]
  exact mul_le_mul_of_nonneg_right means (sq_nonneg _)

variable (minus : IsStep .minus S Sminus) (plus : IsStep .plus S Splus)
include minus plus

/-- **The two steps preserve the entropy on average.** -/
theorem entropy_preserved : Sminus.entropy + Splus.entropy = 2 * S.entropy := by
  unfold entropy
  rw [minus.sum_minus Weights.homogeneous_entropy, plus.sum_plus, ← sum₂_add, ← sum₂_either]
  simp only [Weights.entropy_minus_add_plus]

/-- **The two steps shrink the potential on average.** -/
theorem potential_shrinks : Sminus.potential + Splus.potential ≤ 2 * (99 / 100 * S.potential) := by
  have bias_minus : Sminus.bias ≤ S.bias * S.bias := (minus.sum_minus Weights.homogeneous_bias).trans_le <|
    (S.sum₂_mono fun _ _ _ _ _ _ _ _ => Weights.bias_minus.le).trans_eq S.sum₂_mul
  have overlap_minus : Sminus.overlap ≤ S.overlap * (2 - S.overlap) :=
    (minus.sum_minus Weights.homogeneous_overlap).trans_le <|
      (S.sum₂_mono fun _ _ _ _ => Weights.overlap_minus).trans_eq S.sum₂_union
  have overlap_plus : Splus.overlap ≤ S.overlap * S.overlap := (plus.sum_plus _).trans_le <|
    (S.sum₂_mono fun _ _ _ _ ha hb _ _ => (Weights.overlap_plus ha hb).le).trans_eq S.sum₂_mul
  have bias_plus : Splus.bias ≤ S.bias * (2 - S.bias) := (plus.sum_plus _).trans_le <|
    (S.sum₂_mono fun _ _ _ _ => Weights.bias_plus).trans_eq S.sum₂_union
  have apart := S.overlap_add_bias_le
  have bias_nonneg := S.bias_nonneg
  have overlap_nonneg := S.overlap_nonneg
  have first := potential_le_of_factors (S := S) (S' := Sminus) (y := 2 - S.overlap) bias_nonneg (by linarith) (by linarith)
    ((mul_le_mul overlap_minus bias_minus Sminus.bias_nonneg (Sminus.overlap_nonneg.trans overlap_minus)).trans_eq (by ring))
  have second := potential_le_of_factors (S := S) (S' := Splus) (y := 2 - S.bias) overlap_nonneg (by linarith) (by linarith)
    ((mul_le_mul overlap_plus bias_plus Splus.bias_nonneg (Splus.overlap_nonneg.trans overlap_plus)).trans_eq (by ring))
  linarith

end Source
end Mod2Mod3
