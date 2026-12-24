import Shared.Probability.Gaussian.Modular
import Shared.Probability.Concentration.Chebyshev
/-!
# A random perturbation that can hide a short vector

A Gaussian with standard deviation `σ` in each coordinate has a noticeable overlap with its shift by any vector `v` of
length `σ √(log n)`, while its projection onto `n` dimensions has length only `O(σ √n)`. Half of the time a sample `x`
has `⟨x, v⟩ ≤ 0`, and then `x + v` is at least `1 / n` times as likely as `x`. This takes the place of the overlap of
two balls in the reductions of Peikert and of Lyubashevsky and Micciancio.
-/
noncomputable section
namespace LatticeGap.Perturbation
open Finset Real

variable {σ : ℝ} {N M : ℕ}

/-! ## One coordinate -/

private theorem sum_weight_mul_sq_le (hσ : 0 < σ) (M : ℕ) :
    ∑ x ∈ Icc (-M : ℤ) M, gaussianWeight σ x * x ^ 2 + 4 * σ ^ 2 * (M + 1) * gaussianWeight σ M ≤
      4 * σ ^ 2 * ∑ x ∈ Icc (-M : ℤ) M, gaussianWeight σ x := by
  induction M with
  | zero => simp
  | succ M ih =>
    have ends (f : ℤ → ℝ) : ∑ x ∈ Icc (-(M + 1 : ℕ) : ℤ) (M + 1 : ℕ), f x =
        f (-(M + 1)) + (f (M + 1) + ∑ x ∈ Icc (-M : ℤ) M, f x) := by
      rw [← sum_insert (by simp), ← sum_insert (by simp only [mem_insert, mem_Icc]; omega)]
      exact sum_congr (Finset.ext fun x => by simp only [mem_insert, mem_Icc]; omega) fun _ _ => rfl
    have decay : (M + 1 + 2 * σ ^ 2) * gaussianWeight σ (M + 1) ≤ 2 * σ ^ 2 * gaussianWeight σ M :=
      calc _ = 2 * σ ^ 2 * (((M + 1) / (2 * σ ^ 2) + 1) * gaussianWeight σ (M + 1)) := by field_simp
        _ ≤ 2 * σ ^ 2 * (exp ((M + 1) / (2 * σ ^ 2)) * gaussianWeight σ (M + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le) (by positivity)
        _ ≤ _ := by
          rw [gaussianWeight, gaussianWeight, ← exp_add, ← add_div]
          exact mul_le_mul_of_nonneg_left (exp_le_exp.2
            (div_le_div_of_nonneg_right (by linarith [M.cast_nonneg (α := ℝ)]) (by positivity))) (by positivity)
    rw [ends, ends]
    push_cast
    rw [gaussianWeight_neg]
    linarith [mul_le_mul_of_nonneg_left decay (by positivity : (0 : ℝ) ≤ M + 1),
      mul_nonneg (sq_nonneg σ) (gaussianWeight_pos σ (M + 1)).le]

private theorem total_pos (σ : ℝ) (M : ℕ) : 0 < ∑ x ∈ Icc (-M : ℤ) M, gaussianWeight σ x :=
  sum_pos (fun _ _ => exp_pos _) ⟨0, by simp⟩

theorem ex_sq_le (hσ : 0 < σ) : ((truncatedGaussian σ M).ex fun x => (x : ℝ) ^ 2) ≤ 4 * σ ^ 2 := by
  rw [ex_truncatedGaussian, div_le_iff₀ (total_pos σ M)]
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (exp_pos _).le)).trans (sum_weight_mul_sq_le hσ M)

theorem map_neg (σ : ℝ) (M : ℕ) : ((truncatedGaussian σ M).map fun x => -x) = truncatedGaussian σ M :=
  Law.ext' fun φ => by
    rw [Law.ex_map, ex_truncatedGaussian, ex_truncatedGaussian]
    exact congrArg (· / _) (sum_equiv (Equiv.neg ℤ) (fun x => by simp only [mem_Icc, Equiv.neg_apply]; omega)
      fun x _ => by simp [gaussianWeight])

/-! ## Independent coordinates -/

/-- Independent integer Gaussians with standard deviation `σ`, cut off at `M`. -/
abbrev gaussian (N : ℕ) (σ : ℝ) (M : ℕ) : Law (Fin N → ℤ) := (truncatedGaussian σ M).iid (Fin N)

theorem ex_linear_sq_le (hσ : 0 < σ) (a : Fin N → ℝ) :
    ((gaussian N σ M).ex fun x => (∑ k, a k * x k) ^ 2) ≤ (∑ k, a k ^ 2) * (4 * σ ^ 2) := by
  have mean : ((truncatedGaussian σ M).ex fun x => x) = 0 := by
    have := congrArg (·.ex fun x : ℤ => (x : ℝ)) (map_neg σ M)
    simp only [Law.ex_map, Int.cast_neg, Law.ex_neg] at this
    linarith
  have coordinate (k : Fin N) : ((gaussian N σ M).ex fun x => x k) = 0 :=
    (Law.ex_pi_apply (fun _ => truncatedGaussian σ M) k fun x => x).trans mean
  have := Law.variance_pi_sum (fun _ : Fin N => truncatedGaussian σ M) univ fun k x => a k * x
  simp only [Law.variance_eq, Law.ex_sum, Law.ex_const_mul, mul_pow, mean, coordinate, mul_zero, sum_const_zero,
    zero_pow two_ne_zero, sub_zero] at this
  rw [this, sum_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ex_sq_le hσ) (sq_nonneg _)

/-- By Markov's inequality, the image under a matrix with squared Frobenius norm `r` has length `O(σ √r)`. -/
theorem pr_long_le (hσ : 0 < σ) (P : Fin N → Fin N → ℝ) {r : ℝ} (pos : 0 < r) (hP : ∑ j, ∑ k, P j k ^ 2 ≤ r) :
    ((gaussian N σ M).pr fun x => 32 * r * σ ^ 2 < ∑ j, (∑ k, P j k * x k) ^ 2) ≤ 1 / 8 := by
  refine (Law.pr_gt_le _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity), Law.ex_sum]
  refine (sum_le_sum fun j _ => ex_linear_sq_le hσ (P j)).trans ?_
  rw [← sum_mul]
  linarith [mul_le_mul_of_nonneg_right hP (sq_nonneg σ)]

theorem pr_dot_pos_le (v : Fin N → ℤ) : ((gaussian N σ M).pr fun x => 0 < ∑ j, (x j * v j : ℝ)) ≤ 1 / 2 := by
  have symmetric := Law.pi_map (fun _ : Fin N => truncatedGaussian σ M) fun _ x => -x
  simp only [map_neg] at symmetric
  have le : ((gaussian N σ M).pr fun x => 0 < ∑ j, (x j * v j : ℝ)) ≤
      (gaussian N σ M).pr fun x => ¬0 < ∑ j, (x j * v j : ℝ) := by
    conv_lhs => rw [gaussian, Law.iid, symmetric, Law.pr_map]
    exact Law.pr_mono _ fun x h => not_lt.2 (le_of_lt (by simpa using h))
  rw [Law.pr_not] at le
  linarith

/-- Within the window, a vector that is a little longer is only a little less likely. -/
theorem mass_le (hσ : 0 < σ) {x y : Fin N → ℤ} {L : ℕ} (hx : ∑ j, (x j : ℝ) ^ 2 ≤ M ^ 2)
    (hy : ∑ j, (y j : ℝ) ^ 2 ≤ M ^ 2) (longer : ∑ j, (y j : ℝ) ^ 2 ≤ ∑ j, (x j : ℝ) ^ 2 + L * σ ^ 2) :
    (gaussian N σ M).mass x ≤ 2 ^ L * (gaussian N σ M).mass y := by
  have mass {x : Fin N → ℤ} (h : ∑ j, (x j : ℝ) ^ 2 ≤ M ^ 2) : (gaussian N σ M).mass x =
      exp (-(∑ j, (x j : ℝ) ^ 2) / (2 * σ ^ 2)) / ∏ _j : Fin N, ∑ k ∈ Icc (-M : ℤ) M, gaussianWeight σ k := by
    rw [Law.mass_pi, ← sum_neg_distrib, sum_div, exp_sum, ← prod_div_distrib]
    refine prod_congr rfl fun j _ => ?_
    have := (single_le_sum (f := fun j => (x j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans h
    have inside : x j ∈ Icc (-M : ℤ) M := mem_Icc.2 (abs_le.1 (abs_le_of_sq_le_sq (mod_cast this) (Nat.cast_nonneg _)))
    simp only [Law.mass, Law.pr_eq, ex_truncatedGaussian, mul_ite, mul_one, mul_zero, sum_ite_eq', ite_eq_left inside]
    rfl
  have half : exp (1 / 2) ≤ 2 := by
    have := add_one_le_exp (-(1 / 2))
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)] at this
    linarith
  rw [mass hx, mass hy, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le half L) (exp_pos _).le)) (prod_nonneg fun _ _ => (total_pos σ M).le)
  rw [← exp_nat_mul, ← exp_add, exp_le_exp, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (by positivity)]
  linarith

/-- If a shift by `v` makes no good point much less likely, then a test that accepts one of `x` and `x + v` for every
good `x` accepts with noticeable probability. -/
theorem pr_le_mul_ex {X : Type} [AddCommGroup X] (μ : Law X) {good : X → Prop} {f : X → ℝ} {v : X} {c : ℝ}
    (hc : 0 ≤ c) (nonneg : ∀ x, 0 ≤ f x) (h : ∀ x, good x → μ.mass x ≤ c * μ.mass (x + v) ∧ 1 ≤ f x + f (x + v)) :
    μ.pr good ≤ (c + 1) * μ.ex f := by
  classical
  have shifted : ∑ x ∈ μ.support, μ.mass (x + v) * f (x + v) ≤ μ.ex f := by
    rw [μ.ex_eq_sum_of_subset (subset_union_left (s₂ := μ.support.image (· + v))),
      ← sum_image (f := fun x => μ.mass x * f x) (g := (· + v)) fun _ _ _ _ => add_right_cancel]
    exact sum_le_sum_of_subset_of_nonneg subset_union_right fun x _ _ => mul_nonneg (μ.mass_nonneg x) (nonneg x)
  calc μ.pr good ≤ ∑ x ∈ μ.support, (c * (μ.mass (x + v) * f (x + v)) + μ.mass x * f x) := by
        rw [Law.pr_eq, Law.ex_eq_sum_support]
        refine sum_le_sum fun x _ => ?_
        split_ifs with hx
        · linarith [mul_le_mul_of_nonneg_right (h x hx).1 (nonneg (x + v)),
            mul_le_mul_of_nonneg_left (h x hx).2 (μ.mass_nonneg x)]
        · linarith [mul_nonneg hc (mul_nonneg (μ.mass_nonneg (x + v)) (nonneg (x + v))),
            mul_nonneg (μ.mass_nonneg x) (nonneg x)]
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← Law.ex_eq_sum_support]
        linarith [mul_le_mul_of_nonneg_left shifted hc]

end Perturbation

open Finset Perturbation

/-- The perturbation in `N` dimensions, for a lattice of rank `n`. -/
def perturbation (N n σ : ℕ) : Law (Fin N → ℤ) := gaussian N σ ((32 * (N + 1) + n) * σ)

/-- **The overlap.** Suppose that a test accepts `x` or `x + v` whenever the projection of `x` is short. Then it accepts
a random perturbation with probability `Ω(1 / n)`. -/
theorem le_ex_perturbation {N n σ L : ℕ} (hσ : 0 < σ) (hL : 2 ^ L ≤ n) {P : Fin N → Fin N → ℝ}
    (hP : ∑ j, ∑ k, P j k ^ 2 ≤ n) {v : Fin N → ℤ} (short : ∑ j, (v j : ℝ) ^ 2 ≤ L * σ ^ 2) {f : (Fin N → ℤ) → ℝ}
    (nonneg : ∀ x, 0 ≤ f x)
    (accepts : ∀ x : Fin N → ℤ, ∑ j, (∑ k, P j k * x k) ^ 2 ≤ 32 * n * σ ^ 2 → 1 ≤ f x + f (x + v)) :
    1 / 4 ≤ (n + 1) * (perturbation N n σ).ex f := by
  have pos : (0 : ℝ) < σ := mod_cast hσ
  have small : L < n := Nat.lt_two_pow_self.trans_le hL
  have room : 32 * (N + 1) * σ ^ 2 + L * σ ^ 2 ≤ (((32 * (N + 1) + n) * σ : ℕ) : ℝ) ^ 2 := by
    rw [← add_mul, Nat.cast_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (mod_cast le_trans (by omega) (Nat.le_self_pow two_ne_zero _)) (sq_nonneg _)
  rw [perturbation]
  generalize (32 * (N + 1) + n) * σ = M at room ⊢
  have projected := pr_long_le (M := M) pos P (mod_cast Nat.zero_lt_of_lt small) hP
  have whole : ((gaussian N σ M).pr fun x => 32 * (N + 1) * σ ^ 2 < ∑ j, (x j : ℝ) ^ 2) ≤ 1 / 8 := by
    simpa using pr_long_le (M := M) (r := N + 1) pos (fun j k : Fin N => if j = k then 1 else 0) (by positivity)
      (by simp [apply_ite (· ^ 2)])
  have bad := (Law.pr_or_le _ _ _).trans
    (add_le_add projected ((Law.pr_or_le _ _ _).trans (add_le_add whole (pr_dot_pos_le v))))
  refine le_trans (le_trans (by norm_num) ((sub_le_sub_left bad 1).trans_eq (Law.pr_not _ _).symm))
    (pr_le_mul_ex _ (v := v) n.cast_nonneg nonneg fun x good => ?_)
  simp only [not_or, not_lt] at good
  have longer : ∑ j, ((x + v) j : ℝ) ^ 2 ≤ ∑ j, (x j : ℝ) ^ 2 + L * σ ^ 2 := by
    simp only [Pi.add_apply, Int.cast_add, add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
    linarith [good.2.2]
  have : (0 : ℝ) ≤ L * σ ^ 2 := by positivity
  exact ⟨(mass_le pos (by linarith [good.2.1]) (by linarith [good.2.1]) longer).trans
    (mul_le_mul_of_nonneg_right (mod_cast hL) (Law.mass_nonneg _ _)), accepts x good.1⟩

end LatticeGap
