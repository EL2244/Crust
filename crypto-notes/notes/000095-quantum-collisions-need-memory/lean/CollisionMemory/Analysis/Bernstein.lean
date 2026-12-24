import CollisionMemory.Analysis.Taylor
import Shared.LinearAlgebra.MarkovCoefficients
import Shared.LinearAlgebra.Numerical

/-!
# Slope is the logarithm of size (Lemmas 6.11 and 10.9)

Let `p` be at most 1 on the interval `[-b, b]`, and at most `exp m` on an ellipse around it. The bound on the ellipse makes the
Chebyshev coefficients of `p` decay geometrically, so that `p` is very nearly a polynomial of degree about `m`. Markov's
inequality then bounds its `j`-th derivative by about `(m / b) ^ j`.
-/

noncomputable section
namespace CollisionMemory
open Finset Polynomial Polynomial.Chebyshev

/-- The Bernstein ellipse of `[-b, b]` with the parameter `ϱ`. Its semi-axes are `b (ϱ ± 1/ϱ) / 2`. -/
def ellipse (b ϱ : ℝ) : Set ℂ := {θ | ∃ z : ℂ, ‖z‖ = ϱ ∧ θ = b * ((z + z⁻¹) / 2)}

/-- Markov's inequality for complex coefficients: multiply by a phase and take real parts. -/
theorem norm_coeff_le_of_bounded {p : ℂ[X]} {n : ℕ} {M : ℝ} (degree : p.natDegree ≤ n)
    (h : ∀ x : ℝ, |x| ≤ 1 → ‖p.eval (x : ℂ)‖ ≤ M) (j : ℕ) : ‖p.coeff j‖ ≤ M * (n ^ j / j.factorial) := by
  obtain ⟨u, unit, eq⟩ := Complex.exists_norm_eq_mul_self (p.coeff j)
  let q : ℝ[X] := ∑ k ∈ p.support, monomial k (u * p.coeff k).re
  have coeff (k : ℕ) : q.coeff k = (u * p.coeff k).re := by simp +contextual [q, coeff_monomial, -Complex.mul_re]
  have eval (x : ℝ) : q.eval x = (u * p.eval (x : ℂ)).re := by
    simp only [q, eval_finsetSum, eval_monomial, p.eval_eq_sum, Polynomial.sum, Finset.mul_sum, Complex.re_sum, ← mul_assoc,
      ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have bound := abs_coeff_le_of_bounded (p := q) (n := n) (M := M)
    (natDegree_le_iff_coeff_eq_zero.2 fun k hk => by simp [coeff, natDegree_le_iff_coeff_eq_zero.1 degree k hk])
    (fun x hx => eval x ▸ (Complex.abs_re_le_norm _).trans (by simpa [unit] using h x (abs_le.2 hx))) j
  rwa [coeff, ← eq, Complex.ofReal_re, abs_norm] at bound

theorem exists_chebyshev_expansion {d : ℕ} (p : ℂ[X]) (degree : p.natDegree < d) :
    ∃ c : ℕ → ℂ, p = ∑ k ∈ range d, C (c k) * T ℂ k := by
  have mem : p ∈ degreeLT ℂ d := mem_degreeLT.2 (degree_le_natDegree.trans_lt (mod_cast degree))
  rw [← (chebyshevTsequence ℂ).span_degreeLT (by simp), ← coe_range, Submodule.mem_span_image_finset_iff_exists_fun'] at mem
  exact mem.imp fun c eq => by simp [← eq, chebyshevTsequence, smul_eq_C_mul]

/-- The Chebyshev coefficients of a polynomial that is bounded on an ellipse decay geometrically. -/
theorem norm_chebyshev_coeff_le {c : ℕ → ℂ} {d k : ℕ} {ϱ B : ℝ} (hϱ : 0 < ϱ)
    (h : ∀ z : ℂ, ‖z‖ = ϱ → ‖(∑ k ∈ range d, C (c k) * T ℂ k).eval ((z + z⁻¹) / 2)‖ ≤ B) (pos : 0 < k) (lt : k < d) :
    ‖c k‖ ≤ 2 * B / ϱ ^ k := by
  -- On the ellipse, `T k` is `(z ^ k + z⁻¹ ^ k) / 2`. We clear denominators and use Cauchy's estimate.
  let q : ℂ[X] := ∑ i ∈ range d, C (c i) * (X ^ (d + i) + X ^ (d - i))
  have coefficient : q.coeff (d + k) = c k := by
    have ne (i : ℕ) : d + k ≠ d - i := by omega
    simp [q, finsetSum_coeff, coeff_X_pow, ne, lt]
  have bound (z : ℂ) (hz : ‖z‖ = ϱ) : ‖q.eval z‖ ≤ 2 * ϱ ^ d * B := by
    have ne : z ≠ 0 := norm_pos_iff.1 (hz ▸ hϱ)
    have value := T_eval_eq_of_recurrence (x := (z + z⁻¹) / 2) (fun i => (z ^ i + z⁻¹ ^ i) / 2) (by norm_num) (by simp)
      fun i => by
        have inverse := mul_inv_cancel₀ ne
        generalize z⁻¹ = w at inverse
        linear_combination -(z ^ i + w ^ i) / 2 * inverse
    have eq : q.eval z = 2 * z ^ d * (∑ k ∈ range d, C (c k) * T ℂ k).eval ((z + z⁻¹) / 2) := by
      simp only [q, eval_finsetSum, eval_mul, eval_add, eval_pow, eval_C, eval_X, value, Finset.mul_sum]
      exact sum_congr rfl fun i hi => by rw [pow_sub₀ z ne (mem_range.1 hi).le, inv_pow]; ring
    rw [eq, norm_mul]
    exact mul_le_mul (by simp [hz]) (h z hz) (norm_nonneg _) (by positivity)
  rw [← coefficient, ← taylorCoeff_eval]
  exact (norm_taylorCoeff_le q.differentiable.contDiff hϱ bound _).trans_eq (by rw [pow_add]; field_simp)

theorem norm_sum_le_geometric {a : ℕ → ℂ} {δ x : ℝ} {r : ℕ} (hδ : 0 ≤ δ) (hx : 0 ≤ x) (lt : x < 1)
    (h : ∀ i < r, ‖a i‖ ≤ δ * x ^ (i + 1)) : ‖∑ i ∈ range r, a i‖ ≤ δ * x * (1 / (1 - x)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_zero x ▸ geom_sum_Ico_le_of_lt_one (m := 0) (n := r) hx lt :
    ∑ i ∈ Ico 0 r, x ^ i ≤ 1 / (1 - x)) (mul_nonneg hδ hx))
  rw [← range_eq_Ico, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i (mem_range.1 hi)).trans_eq (by ring))

/-- Beyond the degree `n`, the coefficients of the Chebyshev polynomials grow slowly. -/
theorem norm_coeff_T_le (n s j : ℕ) : ‖(T ℂ (n + s : ℕ)).coeff j‖ ≤ (n + 3 * j) ^ j * (3 / 2) ^ s / j.factorial := by
  rw [← map_T Complex.ofRealHom, coeff_map, Complex.ofRealHom_eq_coe, Complex.norm_real]
  refine (abs_coeff_T_le (n + s) j).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rcases j.eq_zero_or_pos with rfl | pos
  · simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hj : (0 : ℝ) < j := Nat.cast_pos.2 pos
  have third : Real.exp (1 / 3) ≤ 3 / 2 := by numerical
  have step : ((n + s : ℕ) : ℝ) ≤ (n + 3 * j) * Real.exp (s / (3 * j)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    have cancel : (3 * j : ℝ) * (s / (3 * j)) = s := mul_div_cancel₀ _ (by positivity)
    push_cast
    linarith [(by positivity : (0 : ℝ) ≤ n * (s / (3 * j)))]
  refine (pow_le_pow_left₀ (by positivity) step j).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul, show (j : ℝ) * (s / (3 * j)) = s * (1 / 3) by field_simp, Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le third s) (by positivity)

/-- The lemma for a polynomial. Truncating its Chebyshev series at the degree `n` changes it by at most `δ`. -/
theorem bernstein_polynomial {p : ℂ[X]} {ϱ Z B δ : ℝ} {n : ℕ} (hϱ : 2 ≤ ϱ) (hδ : 0 ≤ δ) (decay : 2 * B ≤ δ * ϱ ^ n)
    (real : ∀ x : ℝ, |x| ≤ 1 → ‖p.eval (x : ℂ)‖ ≤ Z) (complex : ∀ z : ℂ, ‖z‖ = ϱ → ‖p.eval ((z + z⁻¹) / 2)‖ ≤ B) (j : ℕ) :
    ‖p.coeff j‖ ≤ (Z + 4 * δ) * ((n + 3 * j) ^ j / j.factorial) := by
  obtain ⟨r, hr⟩ : ∃ r, p.natDegree = r := ⟨_, rfl⟩
  obtain ⟨c, rfl⟩ := exists_chebyshev_expansion (d := n + 1 + r) p (by omega)
  have pos : 0 < ϱ := by linarith
  have small (i : ℕ) (hi : i < r) : ‖c (n + 1 + i)‖ ≤ δ * (1 / 2) ^ (i + 1) := by
    calc _ ≤ 2 * B / ϱ ^ (n + 1 + i) := norm_chebyshev_coeff_le pos complex (by omega) (by omega)
      _ ≤ δ * ϱ ^ n / ϱ ^ (n + 1 + i) := div_le_div_of_nonneg_right decay (by positivity)
      _ = δ * (1 / ϱ) ^ (i + 1) := by rw [div_pow, one_pow, show n + 1 + i = n + (i + 1) by omega, pow_add]; field_simp
      _ ≤ _ := by gcongr
  have head := norm_coeff_le_of_bounded (p := ∑ k ∈ range (n + 1), C (c k) * T ℂ k) (n := n) (M := Z + δ) (j := j)
    (natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_le _ _).trans ((natDegree_T_le ℂ k).trans (mem_range_succ_iff.1 hk))) fun x hx => by
    have whole := real x hx
    rw [sum_range_add, eval_add, eval_finsetSum (range r)] at whole
    have tail := norm_sum_le_geometric (a := fun i => (C (c (n + 1 + i)) * T ℂ (n + 1 + i : ℕ)).eval (x : ℂ)) (x := 1 / 2) hδ
      (by norm_num) (by norm_num) fun i hi => by
        rw [eval_C_mul, norm_mul, ← complex_ofReal_eval_T, Complex.norm_real]
        exact (mul_le_of_le_one_right (norm_nonneg _) (abs_eval_T_real_le_one _ hx)).trans (small i hi)
    exact (norm_le_add_norm_add _ _).trans (add_le_add whole (tail.trans_eq (by ring)))
  have tail := norm_sum_le_geometric (a := fun i => (C (c (n + 1 + i)) * T ℂ (n + 1 + i : ℕ)).coeff j)
    (δ := δ * ((n + 3 * j) ^ j / j.factorial)) (x := 1 / 2 * (3 / 2)) (by positivity) (by norm_num) (by norm_num) fun i hi => by
      have growth := norm_coeff_T_le n (i + 1) j
      rw [show n + (i + 1) = n + 1 + i by omega] at growth
      rw [coeff_C_mul, norm_mul, mul_pow]
      exact (mul_le_mul (small i hi) growth (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (real 0 (by simp))
  have wider : (Z + δ) * ((n : ℝ) ^ j / j.factorial) ≤ (Z + δ) * ((n + 3 * j) ^ j / j.factorial) := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  rw [sum_range_add, coeff_add, finsetSum_coeff (range r)]
  exact (norm_add_le _ _).trans ((add_le_add (head.trans wider) tail).trans_eq (by ring))

/-- The degree at which the Chebyshev series is cut off. -/
theorem exists_degree {ϱ m : ℝ} (two_le : 2 ≤ ϱ) (le_three : ϱ ≤ 3) (hm : 0 ≤ m) (j : ℕ) :
    ∃ n : ℕ, 8000 * Real.exp m ≤ ϱ ^ n ∧ n + 3 * j ≤ (m + 11 + 4 * j) / Real.log ϱ := by
  have pos : 0 < Real.log ϱ := Real.log_pos (by linarith)
  have log_le : Real.log ϱ ≤ 4 / 3 := (Real.log_le_log (by linarith) le_three).trans (by numerical)
  refine ⟨⌈(9 + m) / Real.log ϱ⌉₊, ?_, ?_⟩
  · conv_rhs => arg 1; rw [← Real.exp_log (by linarith : 0 < ϱ)]
    rw [← Real.exp_nat_mul]
    refine le_trans ?_ (Real.exp_le_exp.2 ((div_le_iff₀ pos).1 (Nat.le_ceil _)))
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by numerical) (Real.exp_pos _).le
  · have ceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (9 + m) / Real.log ϱ)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ pos] at ceil
    rw [le_div_iff₀ pos]
    linarith [mul_le_mul_of_nonneg_left log_le (j.cast_nonneg : (0 : ℝ) ≤ j)]

/-- What a unit of `log (size)` on the ellipse costs in slope. -/
def slopeRate (b ϱ : ℝ) : ℝ := 1.001 / (b * Real.log ϱ)

theorem slopeRate_pos {b ϱ : ℝ} (hb : 0 < b) (two_le : 2 ≤ ϱ) : 0 < slopeRate b ϱ :=
  div_pos (by norm_num) (mul_pos hb (Real.log_pos (by linarith)))

/-- **Slope is the logarithm of size.** If `|p| ≤ Z` on the real line and `|p| ≤ Z exp m` on an ellipse, then the `j`-th
derivative of `p` at 0 is at most about `Z (m / b) ^ j`. -/
theorem bernstein_entire {p : ℂ → ℂ} (hp : Entire p) {b ϱ Z m : ℝ} (hb : 0 < b) (two_le : 2 ≤ ϱ) (le_three : ϱ ≤ 3)
    (hm : 0 ≤ m) (real : ∀ x : ℝ, ‖p x‖ ≤ Z) (complex : ∀ θ ∈ ellipse b ϱ, ‖p θ‖ ≤ Z * Real.exp m) (j : ℕ) :
    ‖taylorCoeff j p‖ ≤ Z * ((slopeRate b ϱ * (m + 11 + 4 * j)) ^ j / j.factorial) := by
  rcases j.eq_zero_or_pos with rfl | pos
  · simpa using real 0
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (real 0)
  obtain ⟨n, large, small⟩ := exists_degree two_le le_three hm j
  have main : ‖taylorCoeff j fun z => p (b * z)‖ - Z * (1.001 * (n + 3 * j) ^ j / j.factorial) ≤ 0 := by
    refine nonpos_of_le_mul (C := 1.001 * (n + 3 * j) ^ j / j.factorial) fun ε hε _ => ?_
    obtain ⟨q, coeff, near⟩ := exists_taylor_polynomial (f := fun z => p (b * z)) (by fun_prop) 2 j hε
    have le {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖q.eval z‖ ≤ ‖p (b * z)‖ + ε := by
      linarith [near z hz, norm_sub_norm_le (q.eval z) (p (b * z))]
    have bound := bernstein_polynomial (p := q) (Z := Z + ε) (B := (Z + ε) * Real.exp m) (δ := (Z + ε) / 4000) (n := n)
      two_le (by positivity) (by linarith [mul_le_mul_of_nonneg_left large (add_nonneg hZ hε.le)])
      (fun x hx => (le (by rw [Complex.norm_real]; exact hx.trans one_le_two)).trans (by simpa using real (b * x)))
      (fun z hz => by
        have inverse : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
        refine (le (by rw [norm_div, Complex.norm_ofNat]; linarith [norm_add_le z z⁻¹])).trans ?_
        linarith [complex _ ⟨z, hz, rfl⟩, mul_le_mul_of_nonneg_left (Real.one_le_exp hm) hε.le]) j
    rw [← coeff]
    linear_combination bound
  rw [taylorCoeff_scale hp, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hb.le, sub_nonpos] at main
  have log := Real.log_pos (by linarith : 1 < ϱ)
  have rate : 1.001 * (n + 3 * j : ℝ) ^ j ≤ (b * (slopeRate b ϱ * (m + 11 + 4 * j))) ^ j := by
    rw [show b * (slopeRate b ϱ * (m + 11 + 4 * j)) = 1.001 * ((m + 11 + 4 * j) / Real.log ϱ) by
      unfold slopeRate; field_simp, mul_pow]
    exact mul_le_mul (le_self_pow₀ (by norm_num) pos.ne') (pow_le_pow_left₀ (by positivity) small j) (by positivity)
      (by positivity)
  grw [rate, mul_pow b] at main
  exact le_of_mul_le_mul_left (main.trans_eq (by ring)) (pow_pos hb j)

end CollisionMemory
