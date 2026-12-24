import DelsarteLimit.Definitions
import Shared.Algebra.Codes.Krawtchouk
import Shared.Probability.Fourier.Cube

/-! # Standard facts about the MacWilliams transform (Section 6)

The dual of a feasible sequence `A` is feasible, has size `2^N / |A|` and has dual `A`. All entries are at most
binomial coefficients, so the program has a finite value. -/

open Finset Polynomial Code

namespace DelsarteLimit

variable {N j w : ℕ} {A : ℕ → ℝ}

/-- The dual sequence in terms of Krawtchouk polynomials, as Delsarte's inequalities are usually written. -/
theorem dual_eq (N : ℕ) (A : ℕ → ℝ) (j : ℕ) :
    dual N A j = (∑ w ∈ range (N + 1), A w * krawtchouk N j w) / size N A := by
  simp only [dual, krawtchouk_eq_coeff, mul_comm ((1 + X : ℝ[X]) ^ _)]

theorem natDegree_term_le (h : w ≤ N) : ((1 - X : ℝ[X]) ^ w * (1 + X) ^ (N - w)).natDegree ≤ N := by
  compute_degree
  omega

/-- A value of a Krawtchouk polynomial is a sum of `N.choose j` signs. -/
theorem krawtchouk_le_choose (h : w ≤ N) : krawtchouk N j w ≤ N.choose j := by
  obtain ⟨x, rfl⟩ := exists_hammingNorm_eq (ι := Fin N) (w := w) (by simpa using h)
  have h₁ := sum_sphere_bitSign x j
  have h₂ := sum_sphere_bitSign (0 : Fin N → ZMod 2) j
  rw [Fintype.card_fin] at h₁ h₂
  rw [hammingNorm_zero, krawtchouk_zero_right] at h₂
  rw [← h₁, ← h₂]
  refine sum_le_sum fun y _ => ?_
  rw [zero_dotProduct, bitSign_zero]
  exact (le_abs_self _).trans (abs_bitSign _).le

/-- The generating function of the Krawtchouk polynomials, in homogeneous form. -/
theorem sum_krawtchouk_mul (h : w ≤ N) (u v : ℂ) :
    ∑ j ∈ range (N + 1), krawtchouk N j w * (u ^ (N - j) * v ^ j) = (u + v) ^ (N - w) * (u - v) ^ w := by
  -- Evaluate the generating polynomial at `v / u`. The case `u = 0` follows by continuity.
  revert u
  refine congrFun (Continuous.ext_on (dense_compl_singleton 0) (by fun_prop) (by fun_prop) fun u (hu : u ≠ 0) => ?_)
  have key := eval₂_eq_sum_range' Complex.ofRealHom (Nat.lt_succ_of_le (natDegree_term_le h)) (v / u)
  simp only [← krawtchouk_eq_coeff] at key
  simp only [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_add, eval₂_one, eval₂_X] at key
  have split (j) (hj : j ≤ N) : u ^ N = u ^ (N - j) * u ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  calc _ = u ^ N * ((1 - v / u) ^ w * (1 + v / u) ^ (N - w)) := by
        rw [key, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [split j (by grind), div_pow]
        change _ = _ * ((krawtchouk N j w : ℂ) * _)
        field_simp
    _ = (u * (1 + v / u)) ^ (N - w) * (u * (1 - v / u)) ^ w := by rw [split w h, mul_pow, mul_pow]; ring
    _ = _ := by congr 2 <;> field_simp

/-- The MacWilliams identity in homogeneous form. -/
theorem macWilliams (N : ℕ) (A : ℕ → ℝ) (u v : ℂ) :
    ∑ j ∈ range (N + 1), dual N A j * (u ^ (N - j) * v ^ j) =
      (∑ w ∈ range (N + 1), A w * ((u + v) ^ (N - w) * (u - v) ^ w)) / size N A := by
  simp only [dual_eq]
  push_cast
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun w hw => ?_
  rw [← sum_krawtchouk_mul (by grind), mul_sum]
  simp only [mul_assoc]

theorem dual_eq_zero (h : N < j) : dual N A j = 0 := by
  rw [dual_eq, sum_eq_zero, zero_div]
  intro w hw
  rw [krawtchouk_eq_coeff, coeff_eq_zero_of_natDegree_lt ((natDegree_term_le (by grind)).trans_lt h), mul_zero]

/-- Transforming twice gives the sequence back, because the Krawtchouk polynomials are orthogonal. -/
theorem sum_dual_mul_krawtchouk (h : w ≤ N) :
    ∑ j ∈ range (N + 1), dual N A j * krawtchouk N w j = 2 ^ N * A w / size N A := by
  have inverse (v) (hv : v ∈ range (N + 1)) :
      ∑ j ∈ range (N + 1), A v * krawtchouk N j v * krawtchouk N w j = if v = w then 2 ^ N * A v else 0 := by
    have pos : (N.choose v : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by grind)).ne'
    apply mul_left_cancel₀ pos
    calc _ = A v * ∑ j ∈ range (N + 1), N.choose j * (krawtchouk N v j * krawtchouk N w j) := by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun j _ => by linear_combination A v * krawtchouk N w j * choose_mul_krawtchouk N j v
      _ = _ := by rw [sum_choose_mul_krawtchouk_mul]; split_ifs <;> ring
  simp only [dual_eq, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm, sum_congr rfl inverse, sum_ite_eq', ite_eq_left (by grind)]

namespace Feasible

variable (h : Feasible N A)
include h

theorem le_size (hw : w ≤ N) : A w ≤ size N A := single_le_sum (fun w _ => h.nonneg w) (by grind)

theorem one_le_size : 1 ≤ size N A := h.zero ▸ h.le_size N.zero_le

theorem size_pos : 0 < size N A := one_pos.trans_le h.one_le_size

theorem dual_zero : dual N A 0 = 1 := by
  simp only [dual_eq, krawtchouk_zero_left, mul_one]
  exact div_self h.size_pos.ne'

theorem size_dual : size N (dual N A) = 2 ^ N / size N A := by
  simpa only [krawtchouk_zero_left, mul_one, h.zero, size] using sum_dual_mul_krawtchouk (A := A) N.zero_le

theorem dual_dual (hw : w ≤ N) : dual N (dual N A) w = A w := by
  have := h.size_pos
  rw [dual_eq, sum_dual_mul_krawtchouk hw, h.size_dual]
  field_simp

theorem feasible_dual : Feasible N (dual N A) where
  zero := h.dual_zero
  nonneg := h.dual_nonneg
  dual_nonneg w := by
    rcases le_or_gt w N with hw | hw
    · exact h.dual_dual hw ▸ h.nonneg w
    · exact (dual_eq_zero hw).ge

theorem dual_le_choose (j : ℕ) : dual N A j ≤ N.choose j := by
  rw [dual_eq, div_le_iff₀' h.size_pos, size, sum_mul]
  exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (krawtchouk_le_choose (by grind)) (h.nonneg w)

theorem le_choose (hw : w ≤ N) : A w ≤ N.choose w := h.dual_dual hw ▸ h.feasible_dual.dual_le_choose w

theorem size_le : size N A ≤ 2 ^ N := (one_le_div h.size_pos).1 (h.size_dual ▸ h.feasible_dual.one_le_size)

theorem size_le_LP {δ : ℝ} (hd : HasDistance A (δ * N)) : size N A ≤ LP N δ :=
  le_csSup ⟨2 ^ N, by rintro _ ⟨B, hB, rfl⟩; exact hB.1.size_le⟩ ⟨A, ⟨h, hd⟩, rfl⟩

end Feasible

theorem HasDistance.mono {d d' : ℝ} (h : HasDistance A d) (hd : d' ≤ d) : HasDistance A d' :=
  fun w h₀ hw => h w h₀ (hw.trans_le hd)

end DelsarteLimit
