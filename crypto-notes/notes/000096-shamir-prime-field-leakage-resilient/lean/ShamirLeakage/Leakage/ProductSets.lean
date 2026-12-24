import ShamirLeakage.Leakage.Estimate

/-!
# A Reed–Solomon code is spread evenly over product sets (Theorem 8.6)

In a product of density `2 ^ (-C k)`, at most `k / 2` sets are thinner than `4 ^ (-C)`. So a long relation involves many
of the others, and at each of them its term loses a fixed factor against the main term.
-/

namespace ShamirLeakage

open Finset Real

namespace Resilience

variable {n k : ℕ} {μ : Fin n → ℝ} {ν : ℝ}

/-- The parties whose sets have density less than `ν`. -/
noncomputable def thin (μ : Fin n → ℝ) (ν : ℝ) : Finset (Fin n) := {i | μ i < ν}

theorem card_thin_le (nonneg : ∀ i, 0 ≤ μ i) (le_one : ∀ i, μ i ≤ 1) {x : ℝ} (pos : 0 < x) (lt : x < 1)
    (dense : x ^ k ≤ ∏ i, μ i) : 2 * #(thin μ (x ^ 2)) ≤ k := by
  have := dense.trans (prod_le_pow_of_small nonneg le_one (subset_univ (thin μ (x ^ 2)))
    fun i hi => (mem_filter.1 hi).2.le)
  rwa [← pow_mul, pow_le_pow_iff_right_of_lt_one₀ pos lt] at this

/-- Against the main term, a relation loses `1 - ν ^ 2` at each of its parties whose set has density at least `ν`. -/
theorem term_le_mul_main (nonneg : ∀ i, 0 ≤ μ i) (le_one : ∀ i, μ i ≤ 1) (pos : 0 < ν) (half : ν ≤ 1 / 2) {ε : ℝ}
    (hε : 0 ≤ ε) (small : ε ≤ ν ^ 3 / 8) (W : Finset (Fin n)) :
    ∏ i, (if i ∈ W then min (μ i) (sin (π * μ i) / π + ε) else μ i) ≤
      (1 - ν ^ 2) ^ #(W \ thin μ ν) * ∏ i, μ i := by
  rw [← prod_const, ← univ_inter (W \ _), ← prod_ite_mem, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · have nonneg := nonneg i
    have := sin_nonneg_of_mem_Icc (pi_mul_mem_Icc nonneg (le_one i))
    positivity
  by_cases thick : i ∈ W \ thin μ ν
  · obtain ⟨mem, le⟩ : i ∈ W ∧ ν ≤ μ i := by simpa [thin] using thick
    rw [ite_eq_left mem, ite_eq_left thick]
    exact (min_le_right _ _).trans (by nlinarith [sin_pi_mul_le pos.le half le (le_one i), sq_nonneg ν])
  · rw [ite_eq_right thick, one_mul]
    split_ifs
    exacts [min_le_left _ _, le_rfl]

end Resilience

open Resilience

/-- **Theorem 8.6.** -/
theorem product_sets : ProductSets := by
  obtain ⟨a, estimate⟩ := few_long_relations
  obtain ⟨a', large⟩ := (((forLargeK_log a).comp fun _ K => 20 * K).and
    (ForLargeK.le fun _ K => (2 * (2 * (15 * 16 ^ K))) ^ 3)).exists_const
  refine ⟨a', fun n k d C pos le steps hC hk p _ hp z v y hz hv A => ?_⟩
  intro density dense
  obtain ⟨large, large'⟩ := large d k C (one_le_steps (pos.trans le) steps) hC hk
  obtain ⟨r, W, count, long, error⟩ := estimate n k d (2 * C) (1 / 10) pos le steps (by linarith) (by norm_num)
    (by norm_num) (large _ (by push_cast; linarith [Nat.le_ceil C])) p hp z v y hz hv Unit
    (by simpa using one_le_rpow one_le_two (by linarith : 0 ≤ 2 * C)) fun i _ => A i
  -- Every quantity below is a power of `x = 2 ^ (-C)`.
  set x : ℝ := 2 ^ (-C) with hx
  have power (j : ℕ) {y : ℝ} (h : y = C * j) : 2 ^ (-y) = x ^ j := by
    rw [h, ← neg_mul, rpow_mul zero_le_two, rpow_natCast]
  have x_pos : 0 < x := by positivity
  have x_le : x ≤ 1 / 2 :=
    (rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hC)).trans_eq (by rw [rpow_neg_one, one_div])
  have x_pow_le (j : ℕ) : x ^ j ≤ (1 / 2) ^ j := pow_le_pow_left₀ x_pos.le x_le j
  have sixteen : (16 ^ C : ℝ)⁻¹ = x ^ 4 := by
    rw [← power 4 (mul_comm _ _), rpow_neg zero_le_two, rpow_mul zero_le_two, rpow_natCast]
    norm_num
  set μ := fun i => (#(A i) / p : ℝ)
  have nonneg (i : Fin n) : 0 ≤ μ i := by positivity
  have le_one (i : Fin n) : μ i ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.2 ((card_le_univ _).trans_eq (ZMod.card p))) p.cast_nonneg
  have few_thin := card_thin_le nonneg le_one x_pos (by linarith) (power k rfl ▸ dense)
  have margin : ((15 * 16 ^ ⌈C⌉₊ : ℕ) : ℝ)⁻¹ ≤ 15⁻¹ * x ^ 4 := by
    rw [← sixteen, ← mul_inv]
    push_cast
    rw [← rpow_natCast]
    gcongr
    exacts [by norm_num, Nat.le_ceil C]
  have fades : 2⁻¹ ^ k + ∑ j, (1 - (x ^ 2) ^ 2) ^ #(W j \ thin μ (x ^ 2)) ≤ (1 - x ^ 4 / 3) ^ k :=
    sum_pow_le (β := 2 / 5) (by positivity) large' count (by linarith [x_pow_le 4]) (sub_le_self _ (sq_nonneg _))
      (by norm_num) (by norm_num) (fun j => by
        have : 2 * #(W j) ≤ 2 * #(W j \ thin μ (x ^ 2)) + k := by
          linarith only [few_thin, card_le_card_sdiff_add_card (s := W j) (t := thin μ (x ^ 2))]
        have := (Nat.cast_le (α := ℝ)).2 this
        push_cast at this
        linarith [long j]) (by linarith)
  have density_nonneg : 0 ≤ density := prod_nonneg fun i _ => nonneg i
  calc _ ≤ _ := error fun _ => ()
    _ ≤ 2⁻¹ ^ k * density + ∑ j, (1 - (x ^ 2) ^ 2) ^ #(W j \ thin μ (x ^ 2)) * density := by
      refine add_le_add ?_ (sum_le_sum fun j _ =>
        term_le_mul_main nonneg le_one (by positivity) (by linarith [x_pow_le 2]) (by positivity) ?_ (W j))
      · rw [power (k + k) (by push_cast; ring), pow_add, ← one_div]
        exact mul_le_mul (x_pow_le k) (power k rfl ▸ dense) (by positivity) (by positivity)
      · rw [power (14 + 6) (by push_cast; ring), pow_add]
        nlinarith only [x_pow_le 14, pow_pos x_pos 6]
    _ ≤ _ := by
      rw [← sum_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right
        (fades.trans (pow_le_exp (by linarith [x_pow_le 4]) (by rw [mul_inv, sixteen]; linarith) k)) density_nonneg

end ShamirLeakage
