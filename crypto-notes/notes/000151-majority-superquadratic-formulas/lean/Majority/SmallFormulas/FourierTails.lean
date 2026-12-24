import Majority.Approximation
import Majority.SmallFormulas.Degree
import Shared.Probability.Concentration.Binomial

/-!
# The Fourier weight of a formula decays above level √L

Theorem 3.2 approximates a formula of size L within 1/3 by a polynomial of degree O(√L). A majority vote reduces the
error to 2^(-j) at O(j) times the degree. So the Fourier weight above level O(j √L) is at most 4^(-j).
-/

namespace Majority.SmallFormulas
open Complexity Finset
open Cube (coeff DegreeLE)

variable {ι : Type}

/-! ## Reducing the error -/

/-- By Hoeffding's inequality, a majority vote of 18 j coins of bias `y` reduces the error from 1/3 to 2^(-j). -/
private theorem abs_vote_sub_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {b : Bool} (near : |y - if b then 1 else 0| ≤ 1 / 3) (j : ℕ) :
    |(binomial (18 * j) y).pr (9 * j < ·) - if b then 1 else 0| ≤ (1 / 2) ^ j := by
  have sixth : (0 : ℝ) ≤ 1 / 6 := by norm_num
  have j0 := j.cast_nonneg (α := ℝ)
  rw [abs_le] at near
  calc _ ≤ Real.exp (-(2 * (18 * j : ℕ) * (1 / 6) ^ 2)) := by
        split_ifs at near ⊢
        · rw [abs_sub_comm, ← Law.pr_not, abs_of_nonneg (Law.pr_nonneg _ _)]
          refine (Law.pr_mono _ fun k few => ?_).trans (hoeffding_binomial_lower h0 h1 _ sixth)
          rify at few ⊢
          nlinarith [near.1]
        · rw [sub_zero, abs_of_nonneg (Law.pr_nonneg _ _)]
          refine (Law.pr_mono _ fun k many => ?_).trans (hoeffding_binomial_upper h0 h1 _ sixth)
          rify at many ⊢
          nlinarith [near.2]
    _ = Real.exp (-1) ^ j := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    _ ≤ _ := by gcongr; exact Real.exp_neg_one_lt_half.le

variable [Fintype ι] [DecidableEq ι] {g : BoolFn ι} {D : ℕ}

/-- **Corollary 8.1(b).** Error 2^(-j) takes degree O(j √L). -/
theorem exists_approximation (hD : 15 * √(L g) ≤ D) (j : ℕ) :
    ∃ φ, DegreeLE φ (j * (18 * D)) ∧ ∀ x, |φ x - toReal g x| ≤ (1 / 2) ^ j := by
  obtain ⟨F, rfl, smallest⟩ := exists_smallest_formula g
  obtain ⟨G, monotone, size, eval⟩ := exists_monotone_in_literals F
  obtain ⟨a, low, -, near⟩ := low_weight_approximation _ _ monotone
  have le : a.totalDegree ≤ D := Nat.cast_le.1 <| low.trans <| le_trans (by
    rw [size, smallest, Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 (by norm_num)) (Real.sqrt_nonneg _)) hD
  let φ (x : ι → Bool) := MvPolynomial.eval (cubePoint fun l : ι × Bool => x l.1 == l.2) a
  have hφ : DegreeLE φ (D * 1) := (Cube.degreeLE_iff_hasCubeDegreeLE.2 (.of_eval le)).comp
    (g := fun (x : ι → Bool) (l : ι × Bool) => x l.1 == l.2) fun l => Cube.degreeLE_apply (fun b => bitSign (b == l.2)) l.1
  choose h0 h1 near using fun x : ι → Bool => near fun l => x l.1 == l.2
  refine ⟨fun x => (binomial (18 * j) (φ x)).pr (9 * j < ·), ?_, fun x => abs_vote_sub_le (h0 x) (h1 x) (eval x ▸ near x) j⟩
  simp only [Law.pr_eq, fun x => ex_binomial (p := φ x) (h0 x) (h1 x)]
  refine .sum fun i hi => ((((hφ.pow i).mul (((Cube.degreeLE_const 1 _).sub hφ).pow _)).const_mul _).mul_const _).mono ?_
  rw [← add_mul, Nat.add_sub_cancel' (mem_range_succ_iff.1 hi)]
  exact le_of_eq (by ring)

/-! ## Tails and moments -/

/-- The Fourier weight above level O(j √L) is at most 4^(-j). -/
theorem fourier_tail (hD : 15 * √(L g) ≤ D) (j : ℕ) :
    ∑ S : Finset ι with j * (18 * D) < #S, coeff (toReal g) S ^ 2 ≤ (1 / 4) ^ j := by
  obtain ⟨φ, low, near⟩ := exists_approximation hD j
  calc _ = ∑ S : Finset ι with j * (18 * D) < #S, coeff (fun x => φ x - toReal g x) S ^ 2 :=
        sum_congr rfl fun S hS => by rw [Cube.coeff_sub, low S (mem_filter.1 hS).2, zero_sub, neg_sq]
    _ ≤ ∑ S, coeff (fun x => φ x - toReal g x) S ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ ((1 / 2) ^ j) ^ 2 := (Cube.parseval _).trans_le <| Law.ex_le_const _ fun x => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (near x) 2
    _ = _ := by rw [pow_right_comm]; norm_num

/-- A binomial coefficient is bounded by a sum over the multiples of `B` that `s` exceeds. -/
private theorem choose_le_sum {s n d B : ℕ} (hs : s ≤ n) (hd : 1 ≤ d) (hB : 0 < B) :
    (s.choose d : ℝ) ≤ ∑ j ∈ range n, if j * B < s then (B : ℝ) ^ d * 3 ^ (j + 1) else 0 := by
  have nonneg (j : ℕ) (_ : j ∈ range n) : 0 ≤ if j * B < s then (B : ℝ) ^ d * 3 ^ (j + 1) else 0 := by split_ifs <;> positivity
  obtain _ | s := s
  · rw [Nat.choose_eq_zero_of_lt hd, Nat.cast_zero]; exact sum_nonneg nonneg
  refine le_trans ?_ (single_le_sum nonneg (mem_range.2 ((Nat.div_le_self s B).trans_lt hs)))
  have upper : ((s + 1 : ℕ) : ℝ) ≤ B * (s / B + 1 : ℕ) := by exact_mod_cast Nat.lt_mul_div_succ s hB
  rw [ite_eq_left (Nat.lt_succ_of_le (Nat.div_mul_le_self s B))]
  generalize s / B + 1 = m at upper
  calc _ ≤ (B * m : ℝ) ^ d / d.factorial := (Nat.choose_le_pow_div d (s + 1)).trans (by gcongr)
    _ ≤ B ^ d * Real.exp m := by
      rw [mul_pow, mul_div_assoc]; gcongr; exact Real.pow_div_factorial_le_exp (hx := m.cast_nonneg) (n := d)
    _ ≤ _ := by rw [← Real.exp_one_pow]; gcongr; exact Real.exp_one_lt_three.le

/-- The d-th binomial moment of the Fourier weight is O(√L)^d. -/
theorem sum_coeff_sq_mul_choose_le (hD : 15 * √(L g) ≤ D) (pos : 0 < D) {d : ℕ} (hd : 1 ≤ d) :
    ∑ S, coeff (toReal g) S ^ 2 * (#S).choose d ≤ 12 * (18 * D) ^ d :=
  calc _ ≤ ∑ S, coeff (toReal g) S ^ 2 *
          ∑ j ∈ range (Fintype.card ι), if j * (18 * D) < #S then ((18 * D : ℕ) : ℝ) ^ d * 3 ^ (j + 1) else 0 :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (choose_le_sum (card_le_univ S) hd (by omega)) (sq_nonneg _)
    _ = ∑ j ∈ range (Fintype.card ι),
          (∑ S : Finset ι with j * (18 * D) < #S, coeff (toReal g) S ^ 2) * ((18 * D) ^ d * 3 ^ (j + 1)) := by
        simp only [mul_sum, sum_mul, sum_filter]
        rw [sum_comm]
        simp
    _ ≤ ∑ j ∈ range (Fintype.card ι), (1 / 4) ^ j * ((18 * D : ℝ) ^ d * 3 ^ (j + 1)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (fourier_tail hD j) (by positivity)
    _ = 3 * (∑ j ∈ range (Fintype.card ι), (3 / 4 : ℝ) ^ j) * (18 * D) ^ d := by
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun j _ => by rw [div_pow, div_pow, one_pow]; ring
    _ ≤ _ := by
        have := geom_sum_Ico_le_of_lt_one (x := (3 / 4 : ℝ)) (m := 0) (n := Fintype.card ι) (by norm_num) (by norm_num)
        rw [← range_eq_Ico] at this
        norm_num at this
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Majority.SmallFormulas
