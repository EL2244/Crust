import BackdooredHashes.Parameters
import BackdooredHashes.Information.Divergence
import Shared.Probability.Concentration.Jensen

/-!
# The product of the two tables' extrinsic information

This is the heart of the proof (Section 2.4 and Lemma 8.3). The cost `aⱼ² bⱼ²` of fixing a position is at most
`4 βⱼ(X) βⱼ(Y)`. Each factor is a martingale while other positions are fixed, and the two are independent. So the sum of
these products pays in advance for the whole chain reaction, however long it is.

The second table is here called `Z`. It is the paper's `Ỹ`, which ignores the reprogrammed bits. The symbols are really
drawn from `Y`, and the logarithm in `productTerm` lets us change from one law to the other at the price of their
divergence.
-/

noncomputable section
namespace BackdooredHashes
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] (P : Parameters) (s : ℕ) (X Z : Source I) (U : Finset I)

/-- The sum `∑ⱼ βⱼ(X) βⱼ(Z)` over the free positions. -/
def overlap : ℝ := ∑ j ∈ U, extrinsic P.η X U j * extrinsic P.η Z U j

/-- The part of the potential that pays for unread positions, when `s` read positions are still free. -/
def productTerm : ℝ := Real.log (1 + 32 / P.c * (P.g ^ s * overlap P X Z U))

theorem overlap_nonneg : 0 ≤ overlap P X Z U := by rw [overlap]; positivity

positivity_lemma overlap_nonneg

theorem productTerm_nonneg : 0 ≤ productTerm P s X Z U := Real.log_nonneg (le_add_of_nonneg_right (by positivity))

variable {U} {j : I}

/-- **The martingale.** On average, fixing `j` removes its own term, which covers its cost, and leaves the others as
they are. -/
theorem overlap_fix (hj : j ∈ U) :
    ((symbol P.η X j).ex fun u => (symbol P.η Z j).ex fun w =>
      overlap P (restrict X j u) (restrict Z j w) (U.erase j)) + (bias X j * bias Z j) ^ 2 / 4 ≤ overlap P X Z U := by
  have own :=
    mul_le_mul (bias_sq_le_extrinsic X P.η U j) (bias_sq_le_extrinsic Z P.η U j) (sq_nonneg _) (by positivity)
  simp only [overlap, Law.ex_sum, Law.ex_const_mul, Law.ex_mul_const]
  rw [← sum_erase_add U _ hj]
  refine add_le_add (sum_congr rfl fun i hi => ?_).le (by linarith)
  simp only [extrinsic_martingale _ P.η_nonneg P.η_le_one hj (ne_of_mem_erase hi)]

/-- At a position that has been read nothing is erased, which loses a factor `1 - η`. -/
theorem overlap_reveal (hj : j ∈ U) :
    (1 - P.η) * (X.ex fun x => overlap P (restrict X j (some (x j))) Z (U.erase j)) ≤ overlap P X Z U := by
  simp only [overlap, Law.ex_sum, Law.ex_mul_const, mul_sum, ← mul_assoc]
  rw [← sum_erase_add U _ hj]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_) (by positivity)
  exact mul_le_mul (extrinsic_reveal X P.η_nonneg P.η_le_one hj (ne_of_mem_erase hi))
    (extrinsic_mono Z P.η (erase_subset j U) i) (extrinsic_nonneg ..) (extrinsic_nonneg ..)

/-- Where the logarithm is at most `1`, its slope is at least `1 / 4`. -/
private theorem log_add_le {x y : ℝ} (pos : 0 < x) (le : x ≤ y) (low : Real.log y ≤ 1) :
    Real.log x + (y - x) / 4 ≤ Real.log y := by
  have ypos := pos.trans_le le
  have small : y ≤ 4 := by linarith [(Real.log_le_iff_le_exp ypos).1 low, Real.exp_one_lt_three]
  have tangent := Real.log_le_sub_one_of_pos (div_pos pos ypos)
  rw [Real.log_div pos.ne' ypos.ne', show x / y - 1 = -((y - x) / y) by field_simp; ring] at tangent
  linarith [div_le_div_of_nonneg_left (sub_nonneg.2 le) ypos small]

/-- So the product term drops by the cost of position `j`, less the divergence between the two laws of its symbol. -/
theorem productTerm_fix {Y : Source I} (within : Y.support ⊆ Z.support) (hj : j ∈ U) (low : productTerm P s X Z U ≤ 1) :
    ((symbol P.η X j).ex fun u => (symbol P.η Y j).ex fun w =>
      productTerm P s (restrict X j u) (restrict Z j w) (U.erase j)) + 2 / P.c * (bias X j * bias Z j) ^ 2 ≤
      productTerm P s X Z U + klDiv (symbol P.η Y j) (symbol P.η Z j) := by
  let A (u w) := 1 + 32 / P.c * (P.g ^ s * overlap P (restrict X j u) (restrict Z j w) (U.erase j))
  have pos (u w) : 0 < A u w := by unfold A; positivity
  have change := (symbol P.η X j).ex_mono fun u =>
    ex_log_le_klDiv_add_log (support_symbol_mono P.η within j) (fun w => (pos u w).le) fun w _ => pos u w
  have concave := (symbol P.η X j).jensen_log fun u _ => (symbol P.η Z j).ex_pos (pos u)
  have drop : ((symbol P.η X j).ex fun u => (symbol P.η Z j).ex (A u)) + 4 * (2 / P.c * (bias X j * bias Z j) ^ 2) ≤
      1 + 32 / P.c * (P.g ^ s * overlap P X Z U) := by
    have scale : 0 ≤ P.c⁻¹ := inv_nonneg.2 P.c_pos.le
    simp only [A, Law.ex_add, Law.ex_const, Law.ex_const_mul, div_eq_mul_inv _ P.c]
    linarith [mul_le_mul_of_nonneg_left (overlap_fix P X Z hj) (mul_nonneg scale (pow_pos P.g_pos s).le),
      mul_le_mul_of_nonneg_left (P.one_le_g_pow s) (mul_nonneg scale (sq_nonneg (bias X j * bias Z j)))]
  have cost : 0 ≤ 2 / P.c * (bias X j * bias Z j) ^ 2 := by positivity
  have slope := log_add_le ((symbol P.η X j).ex_pos fun u => (symbol P.η Z j).ex_pos (pos u)) (by linarith) low
  rw [Law.ex_add, Law.ex_const] at change
  unfold productTerm
  linarith

/-- At a position that has been read, the product term does not grow on average. -/
theorem productTerm_reveal (hj : j ∈ U) :
    (X.ex fun x => productTerm P s (restrict X j (some (x j))) Z (U.erase j)) ≤ productTerm P (s + 1) X Z U := by
  refine (X.jensen_log fun _ _ => by positivity).trans (Real.log_le_log (X.ex_pos fun _ => by positivity) ?_)
  have grows := P.le_g_mul (X.ex_nonneg _ fun _ => overlap_nonneg ..) (overlap_reveal P X Z hj)
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, pow_succ, mul_assoc]
  gcongr

/-- **Inequality (2.1).** If no bit of the second table is predictable, the area theorem bounds the whole sum. -/
theorem productTerm_le {s : ℕ} (few : s ≤ P.n) (quiet : ∀ j ∈ U, extrinsic P.η Z U j ≤ P.θ) :
    productTerm P s X Z U ≤ 15 / 2 * P.η / P.n * deficiency X U := by
  calc productTerm P s X Z U ≤ 32 / P.c * (P.g ^ s * overlap P X Z U) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    _ ≤ 32 / P.c * (7 / 6 * ∑ j ∈ U, extrinsic P.η X U j * P.θ) := by
      rw [overlap]
      gcongr with j hj
      exacts [P.g_pow_le few, quiet j hj]
    _ = 112 / 15 * P.η / P.n * (P.η * ∑ j ∈ U, extrinsic P.η X U j) := by
      rw [← sum_mul, Parameters.c, Parameters.θ, ← P.n_mul_η]; field_simp; ring
    _ ≤ 15 / 2 * P.η / P.n * deficiency X U := by
      gcongr ?_ * _ / _ * ?_
      exacts [by norm_num, area_theorem X P.η_nonneg P.η_le_one U]

end BackdooredHashes
