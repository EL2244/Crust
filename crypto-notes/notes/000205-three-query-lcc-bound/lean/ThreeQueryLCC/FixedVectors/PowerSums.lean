import Mathlib

/-!
# Power sums cannot all be small

Let some complex numbers have `∑ |z|² ≤ s`, and let one of them be `1`. Then the others cannot cancel it in all small
powers.

The product `∏ (1 - z⁴)` is zero. It expands as `1 - e₁ + e₂ - ⋯`, where `eₖ` is the `k`th elementary symmetric function
of the `z⁴`, so the `eₖ` cannot all be small. Those with `k` above `4 s` are tiny, because `∑ |z|²` is bounded. By
Newton's identities, the others are as small as the power sums.

The paper uses an entire function and Cauchy's estimate. Taking fourth powers in place of squares leaves a polynomial,
whose coefficients can be bounded directly.
-/

namespace ThreeQueryLCC.FixedVectors

open Finset
open MvPolynomial (eval esymm psum)

variable {ι : Type} [Fintype ι] {μ z : ι → ℂ} {s : ℕ}

/-- If one of the numbers is `1`, then their elementary symmetric functions cannot all be small. -/
theorem one_le_sum_norm_esymm {i : ι} (hi : μ i = 1) :
    1 ≤ ∑ k ∈ range (Fintype.card ι), ‖eval μ (esymm ι ℂ (k + 1))‖ := by
  have root : ∏ i, (1 + -μ i) = 0 := prod_eq_zero (mem_univ i) (by simp [hi])
  have signs (k : ℕ) : ∑ t ∈ powersetCard k univ, ∏ i ∈ t, -μ i = (-1) ^ k * eval μ (esymm ι ℂ k) := by
    rw [esymm, map_sum, mul_sum]
    exact sum_congr rfl fun t ht => by simp [prod_neg, mem_powersetCard_univ.1 ht]
  simp only [prod_one_add, sum_powerset, signs, sum_range_succ', add_eq_zero_iff_eq_neg] at root
  simpa using (congrArg norm root).ge.trans (norm_sum_le _ _)

/-- If the first `n` power sums are small, then so are the first `n` elementary symmetric functions. -/
theorem norm_esymm_le_of_power_sums {n : ℕ} {ε : ℝ} (hε : ε ≤ 1) (h : ∀ a, 1 ≤ a → a ≤ n → ‖∑ i, μ i ^ a‖ ≤ ε)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : ‖eval μ (esymm ι ℂ k)‖ ≤ ε := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  have newton := MvPolynomial.mul_esymm_eq_sum ι ℂ k
  rw [sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, ite_eq_right k.lt_irrefl, add_zero,
    sum_ite_of_true fun _ => mem_range.1] at newton
  have term (j) (hj : j ∈ range k) : ‖eval μ ((-1) ^ j * esymm ι ℂ j * psum ι ℂ (k - j))‖ ≤ ε := by
    rw [mem_range] at hj
    have earlier : ‖eval μ (esymm ι ℂ j)‖ ≤ 1 := by
      obtain rfl | pos := j.eq_zero_or_pos
      exacts [by simp, (ih j hj pos (by omega)).trans hε]
    simpa [psum] using (mul_le_of_le_one_left (norm_nonneg _) earlier).trans (h (k - j) (by omega) (by omega))
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk)
  calc k * ‖eval μ (esymm ι ℂ k)‖ = ‖∑ j ∈ range k, eval μ ((-1) ^ j * esymm ι ℂ j * psum ι ℂ (k - j))‖ := by
        simpa using congrArg (‖eval μ ·‖) newton
    _ ≤ k * ε := (norm_sum_le_of_le _ term).trans_eq (by simp)

/-- No elementary symmetric function is larger than the majorant `∏ (1 + |μ| r)` allows. -/
theorem norm_esymm_mul_pow_le {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : ‖eval μ (esymm ι ℂ k)‖ * r ^ k ≤ ∏ i, (1 + ‖μ i‖ * r) :=
  calc _ ≤ (∑ t ∈ powersetCard k univ, ∏ i ∈ t, ‖μ i‖) * r ^ k := by
        gcongr
        simpa [esymm] using norm_sum_le (powersetCard k univ) fun t => ∏ i ∈ t, μ i
    _ = ∑ t ∈ powersetCard k univ, ∏ i ∈ t, ‖μ i‖ * r :=
        (sum_mul ..).trans (sum_congr rfl fun t ht => by simp [prod_mul_distrib, mem_powersetCard_univ.1 ht])
    _ ≤ _ := by
        rw [prod_one_add, powerset_univ]
        exact sum_le_univ_sum_of_nonneg fun _ => by positivity

/-- The elementary symmetric functions of degree above `4 s` decay geometrically. -/
theorem norm_late_esymm_le (hs : ∑ i, ‖z i‖ ^ 2 ≤ s) (k : ℕ) :
    ‖eval (z · ^ 4) (esymm ι ℂ (4 * s + k))‖ ≤ (1 / 4) ^ k := by
  have factor (y : ℝ) : 1 + y ^ 4 * 4 ≤ Real.exp (4 * y ^ 2) := by
    linarith [Real.quadratic_le_exp_of_nonneg (x := 4 * y ^ 2) (by positivity), sq_nonneg y, sq_nonneg (y ^ 2)]
  have majorant := calc ‖eval (z · ^ 4) (esymm ι ℂ (4 * s + k))‖ * 4 ^ (4 * s + k)
    _ ≤ ∏ i, (1 + ‖z i ^ 4‖ * 4) := norm_esymm_mul_pow_le (by norm_num) _
    _ ≤ ∏ i, Real.exp (4 * ‖z i‖ ^ 2) := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
        rw [norm_pow]; exact factor _
    _ ≤ Real.exp 1 ^ (4 * s) := by
        rw [← Real.exp_sum, ← mul_sum, ← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
    _ ≤ 4 ^ (4 * s) := by gcongr; linarith [Real.exp_one_lt_three]
  rw [one_div_pow, le_div_iff₀ (by positivity)]
  rw [pow_add] at majorant
  exact le_of_mul_le_mul_left (a := 4 ^ (4 * s)) (by linarith) (by positivity)

/-- If `∑ |z|² ≤ s` and some `z` is `1`, then one of the first `4 s` power sums of the `z⁴` is large. -/
theorem exists_large_power_sum (hs : ∑ i, ‖z i‖ ^ 2 ≤ s) {i : ι} (hi : z i = 1) :
    ∃ a, 1 ≤ a ∧ a ≤ 4 * s ∧ 1 / (11 * s) < ‖∑ i, z i ^ (4 * a)‖ := by
  by_contra! small
  simp only [pow_mul] at small
  have one_le : (1 : ℝ) ≤ s := by
    simpa [hi] using (single_le_sum (fun i _ => sq_nonneg ‖z i‖) (mem_univ i)).trans hs
  let e (k : ℕ) := ‖eval (z · ^ 4) (esymm ι ℂ k)‖
  have total : 1 ≤ ∑ k ∈ range (4 * s + Fintype.card ι), e (k + 1) :=
    (one_le_sum_norm_esymm (μ := (z · ^ 4)) (i := i) (by simp [hi])).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono le_add_self) fun _ _ _ => norm_nonneg _)
  have early : ∑ k ∈ range (4 * s), e (k + 1) ≤ 4 / 11 := by
    refine (sum_le_sum fun k hk => norm_esymm_le_of_power_sums (div_le_one_of_le₀ (by linarith) (by linarith)) small
      (k + 1) k.succ_pos (mem_range.1 hk)).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have late : ∑ k ∈ range (Fintype.card ι), e (4 * s + k + 1) ≤ 1 / 3 := by
    refine (sum_le_sum fun k _ => norm_late_esymm_le hs (k + 1)).trans ?_
    simp only [pow_succ, ← sum_mul, range_eq_Ico]
    linarith [geom_sum_Ico_le_of_lt_one (m := 0) (n := Fintype.card ι) (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)]
  rw [sum_range_add] at total
  linarith

end ThreeQueryLCC.FixedVectors
