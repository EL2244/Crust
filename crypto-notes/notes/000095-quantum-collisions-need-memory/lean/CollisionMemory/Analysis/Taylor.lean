import Mathlib

/-! # The Taylor coefficients of an entire function -/

noncomputable section
namespace CollisionMemory
open Finset Filter Topology ComplexConjugate
variable {f g : ℂ → ℂ} {r B : ℝ}

/-- A function of one or several complex variables is entire if it is analytic everywhere. -/
scoped notation "Entire " f:arg => ContDiff ℂ (⊤ : WithTop ℕ∞) f

/-- The `k`-th Taylor coefficient at 0. -/
def taylorCoeff (k : ℕ) (f : ℂ → ℂ) : ℂ := iteratedDeriv k f 0 / k.factorial

/-! ## Rules for coefficients -/

@[simp] theorem taylorCoeff_zero (f : ℂ → ℂ) : taylorCoeff 0 f = f 0 := by simp [taylorCoeff]

theorem taylorCoeff_add (hf : Entire f) (hg : Entire g) (k : ℕ) :
    taylorCoeff k (fun z => f z + g z) = taylorCoeff k f + taylorCoeff k g := by
  simp only [taylorCoeff, iteratedDeriv_fun_add (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt, add_div]

theorem taylorCoeff_sub (hf : Entire f) (hg : Entire g) (k : ℕ) :
    taylorCoeff k (fun z => f z - g z) = taylorCoeff k f - taylorCoeff k g := by
  simp only [taylorCoeff, iteratedDeriv_fun_sub (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt, sub_div]

theorem taylorCoeff_sum {κ : Type} (s : Finset κ) {f : κ → ℂ → ℂ} (hf : ∀ i, Entire (f i)) (k : ℕ) :
    taylorCoeff k (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorCoeff k (f i) := by
  simp only [taylorCoeff, iteratedDeriv_fun_sum fun i _ => ((hf i).of_le le_top).contDiffAt, sum_div]

theorem taylorCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (k : ℕ) : taylorCoeff k (fun z => c * f z) = c * taylorCoeff k f := by
  simp [taylorCoeff, mul_div_assoc]

theorem taylorCoeff_const (c : ℂ) (k : ℕ) : taylorCoeff k (fun _ => c) = if k = 0 then c else 0 := by
  split_ifs with h <;> simp [taylorCoeff, iteratedDeriv_const, h]

theorem taylorCoeff_pow (k i : ℕ) : taylorCoeff k (· ^ i) = if k = i then 1 else 0 := by
  rw [taylorCoeff, iteratedDeriv_fun_pow_zero]
  split_ifs with h <;> simp [h, Nat.factorial_ne_zero]

theorem taylorCoeff_mul (hf : Entire f) (hg : Entire g) (k : ℕ) :
    taylorCoeff k (fun z => f z * g z) = ∑ i ∈ range (k + 1), taylorCoeff i f * taylorCoeff (k - i) g := by
  simp only [taylorCoeff, iteratedDeriv_fun_mul (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have := k.factorial_ne_zero
  rw [Nat.cast_choose ℂ (mem_range_succ_iff.1 hi)]
  field_simp

theorem taylorCoeff_pow_mul (hf : Entire f) (k i : ℕ) : taylorCoeff (k + i) (fun z => z ^ i * f z) = taylorCoeff k f := by
  simp [taylorCoeff_mul (f := (· ^ i)) (by fun_prop) hf, taylorCoeff_pow]

theorem taylorCoeff_scale (hf : Entire f) (b : ℂ) (k : ℕ) : taylorCoeff k (fun z => f (b * z)) = b ^ k * taylorCoeff k f := by
  simp [taylorCoeff, iteratedDeriv_comp_const_mul (hf.of_le le_top), mul_div_assoc]

theorem taylorCoeff_eval (p : Polynomial ℂ) (k : ℕ) : taylorCoeff k (fun z => p.eval z) = p.coeff k := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  rw [taylorCoeff_sum _ (by fun_prop)]
  simp [taylorCoeff_const_mul, taylorCoeff_pow, eq_comm (a := (0 : ℂ))]

theorem taylorCoeff_conj (f : ℂ → ℂ) (k : ℕ) : taylorCoeff k (conj ∘ f ∘ conj) = conj (taylorCoeff k f) := by
  have : iteratedDeriv k (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv k f ∘ conj := by
    induction k <;> simp_all [iteratedDeriv_succ]
  simp [taylorCoeff, this]

/-- **Cauchy's estimate.** -/
theorem norm_taylorCoeff_le (hf : Entire f) (hr : 0 < r) (h : ∀ z, ‖z‖ = r → ‖f z‖ ≤ B) (k : ℕ) :
    ‖taylorCoeff k f‖ ≤ B / r ^ k := by
  rw [taylorCoeff, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity), ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr (hf.differentiable (by simp)).diffContOnCl
    (by simpa using h)

/-! ## The series -/

theorem hasSum_taylorCoeff (hf : Entire f) (z : ℂ) : HasSum (fun k => taylorCoeff k f * z ^ k) (f z) :=
  (Complex.hasSum_taylorSeries_of_entire (hf.differentiable (by simp)) 0 z).congr_fun fun k => by
    simp only [taylorCoeff, sub_zero, smul_eq_mul]; ring

theorem norm_le_of_taylorCoeff (hf : Entire f) {z : ℂ} (h : ∀ n, ∑ k ∈ range n, ‖taylorCoeff k f‖ * ‖z‖ ^ k ≤ B) :
    ‖f z‖ ≤ B :=
  le_of_tendsto' (hasSum_taylorCoeff hf z).tendsto_sum_nat.norm fun n => (norm_sum_le _ _).trans (by simpa using h n)

/-- On a disk, the Taylor polynomials converge uniformly. -/
theorem exists_taylor_polynomial (hf : Entire f) (R : ℝ) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, p.coeff j = taylorCoeff j f ∧ ∀ z, ‖z‖ ≤ R → ‖p.eval z - f z‖ ≤ ε := by
  have uniform := tendstoUniformlyOn_tsum_nat (f := fun k z => taylorCoeff k f * z ^ k) (s := {z | ‖z‖ ≤ R})
    (hasSum_taylorCoeff hf R).summable.norm fun k z (hz : ‖z‖ ≤ R) => by
      simp only [norm_mul, norm_pow, Complex.norm_real]
      gcongr
      exact hz.trans (Real.le_norm_self R)
  obtain ⟨n, near, large⟩ := ((Metric.tendstoUniformlyOn_iff.1 uniform ε hε).and (eventually_gt_atTop j)).exists
  refine ⟨∑ k ∈ range n, .monomial k (taylorCoeff k f), by simp [Polynomial.coeff_monomial, large], fun z hz => ?_⟩
  simpa [Polynomial.eval_finsetSum, (hasSum_taylorCoeff hf z).tsum_eq, dist_eq_norm'] using (near z hz).le

/-- The remainder of the Taylor series near 0. -/
theorem norm_sub_taylor_le (hf : Entire f) (h : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (n : ℕ) :
    ‖f z - ∑ k ∈ range n, taylorCoeff k f * z ^ k‖ ≤ B * ‖z‖ ^ n * 2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 1 norm_one)
  refine ((hasSum_nat_add_iff' n).2 (hasSum_taylorCoeff hf z)).norm_le_of_bounded (hasSum_geometric_two.mul_left _) fun k => ?_
  rw [norm_mul, norm_pow, mul_assoc, pow_add, mul_comm (‖z‖ ^ k)]
  gcongr
  simpa using norm_taylorCoeff_le hf one_pos h (k + n)

theorem nonpos_of_le_mul {x C : ℝ} (h : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → x ≤ C * r) : x ≤ 0 :=
  ge_of_tendsto (x := 𝓝[>] 0) (((continuous_const_mul C).tendsto' 0 0 (mul_zero C)).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioc_mem_nhdsGT one_half_pos) fun r hr => h r hr.1 hr.2)

/-- At a maximum on the real line, the second derivative is not positive. -/
theorem re_taylorCoeff_two_nonpos (hf : Entire f) (h : ∀ x : ℝ, (f x).re ≤ (f 0).re) : (taylorCoeff 2 f).re ≤ 0 := by
  obtain ⟨B, le⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuous.continuousOn
  have expand (x : ℝ) (hx : |x| ≤ 1 / 2) :
      (taylorCoeff 1 f).re * x + (taylorCoeff 2 f).re * x ^ 2 ≤ B * |x| ^ 3 * 2 := by
    have remainder := (Complex.abs_re_le_norm _).trans
      (norm_sub_taylor_le hf (z := x) (fun z hz => le z (by simpa using hz)) (by simpa using hx) 3)
    simp only [sum_range_succ, sum_range_zero, taylorCoeff_zero, ← Complex.ofReal_pow, Complex.sub_re, Complex.add_re,
      Complex.re_mul_ofReal, Complex.zero_re, Complex.norm_real, Real.norm_eq_abs] at remainder
    linarith [(abs_le.1 remainder).1, h x]
  refine nonpos_of_le_mul (C := 2 * B) fun r pos small => le_of_mul_le_mul_right ?_ (pow_pos pos 2)
  have right := expand r (by rwa [abs_of_pos pos])
  have left := expand (-r) (by rwa [abs_neg, abs_of_pos pos])
  rw [abs_neg] at left
  rw [abs_of_pos pos] at left right
  linarith

end CollisionMemory
