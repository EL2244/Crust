import Shared.Probability.Basic

/-! # The random number of passes (Step 2 of Theorem 13.2)

If one pass is caught with probability sin² θ, then j passes are caught with probability sin² (jθ). For the right random j,
this multiplies a small probability by about κ/2 and leaves a large one large.

The paper expands 1/sin² in partial fractions. Here the bound comes from |sin Mθ| ≤ |sin jθ| + |sin (M - j)θ|. -/

noncomputable section
namespace OneWayToHiding.Segments
open Finset Real

/-- The distance between two uniform numbers below M = s + 1. -/
def passes (s : ℕ) : Law ℕ :=
  (unifOn (range (s + 1)) (by simp)).bind fun τ => (unifOn (range (s + 1)) (by simp)).map (Nat.dist τ)

/-- The paper's κ = (M² - 1)/3. -/
def gain (s : ℕ) : ℝ := s * (s + 2) / 3

theorem gain_pos {s : ℕ} (h : 0 < s) : 0 < gain s := by unfold gain; positivity

theorem le_of_mem_passes {s j : ℕ} (h : j ∈ (passes s).support) : j ≤ s := by
  simp only [passes, Law.mem_support_bind, Law.mem_support_map, support_unifOn, mem_range, Nat.dist] at h
  omega

/-- The sum with the triangular weights M - j. -/
def triangle (M : ℕ) (f : ℕ → ℝ) : ℝ := ∑ j ∈ range (M + 1), (M - j) * f j

theorem triangle_succ (M : ℕ) (f : ℕ → ℝ) : triangle (M + 1) f = triangle M f + ∑ j ∈ range (M + 1), f j := by
  rw [triangle, sum_range_succ, sub_self, zero_mul, add_zero, triangle, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by push_cast; ring

theorem sum_dist {f : ℕ → ℝ} (zero : f 0 = 0) (M : ℕ) :
    ∑ τ ∈ range M, ∑ τ' ∈ range M, f (Nat.dist τ τ') = 2 * triangle M f := by
  have edge (M : ℕ) : ∑ τ ∈ range M, f (Nat.dist M τ) = ∑ j ∈ range (M + 1), f j := by
    induction M with
    | zero => simp [zero]
    | succ M ih => rw [sum_range_succ', sum_range_succ f, ← ih]; simp [Nat.dist]
  induction M with
  | zero => simp [triangle]
  | succ M ih =>
    rw [triangle_succ, ← edge]
    simp only [sum_range_succ, sum_add_distrib, ih, Nat.dist_self, zero]
    rw [sum_congr rfl fun τ _ => congrArg f (Nat.dist_comm τ M)]; ring

theorem ex_passes (s : ℕ) {f : ℕ → ℝ} (zero : f 0 = 0) : (passes s).ex f = 2 * triangle (s + 1) f / (s + 1) ^ 2 := by
  simp only [passes, Law.ex_bind, Law.ex_map, ex_unifOn, ← sum_div, sum_dist zero, card_range, div_div, Nat.cast_succ, sq]

theorem triangle_quadratic (M : ℕ) (x y : ℝ) :
    triangle M (fun j => x * j + y * j ^ 2) = M * (M ^ 2 - 1) * (2 * x + M * y) / 12 := by
  have row (M : ℕ) : ∑ j ∈ range (M + 1), (x * j + y * j ^ 2) = M * (M + 1) * (3 * x + (2 * M + 1) * y) / 6 := by
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih]; push_cast; ring
  induction M with
  | zero => simp [triangle]
  | succ M ih => rw [triangle_succ, ih, row]; push_cast; ring

/-- Fejér's kernel in closed form. -/
theorem fejer (M : ℕ) (θ : ℝ) : sin θ ^ 2 * (M ^ 2 - 4 * triangle M fun j => sin (j * θ) ^ 2) = sin (M * θ) ^ 2 := by
  have second (x : ℝ) : sin (x + θ) ^ 2 + sin (x - θ) ^ 2 - 2 * sin x ^ 2 = sin θ ^ 2 * (2 - 4 * sin x ^ 2) := by
    rw [sin_add, sin_sub]
    linear_combination 2 * sin x ^ 2 * sin_sq_add_cos_sq θ + 2 * sin θ ^ 2 * sin_sq_add_cos_sq x
  have dirichlet (M : ℕ) : sin θ ^ 2 * (2 * M + 1 - 4 * ∑ j ∈ range (M + 1), sin (j * θ) ^ 2) =
      sin (M * θ + θ) ^ 2 - sin (M * θ) ^ 2 := by
    induction M with
    | zero => simp
    | succ M ih =>
      have := second (M * θ + θ)
      rw [add_sub_cancel_right] at this
      rw [sum_range_succ, Nat.cast_succ, add_one_mul]
      linear_combination ih - this
  induction M with
  | zero => simp [triangle]
  | succ M ih => rw [triangle_succ, Nat.cast_succ, add_one_mul]; linear_combination ih + dirichlet M

theorem abs_sin_add_le (x y : ℝ) : |sin (x + y)| ≤ |sin x| + |sin y| := by
  rw [sin_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  · exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

theorem ex_sin_sq_le (s : ℕ) (θ : ℝ) : 2 * (passes s).ex (fun j => sin (j * θ) ^ 2) ≤ gain s * sin θ ^ 2 := by
  have linear (j : ℕ) : |sin (j * θ)| ≤ j * |sin θ| := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ, add_one_mul]; linarith [abs_sin_add_le (j * θ) θ]
  have : (passes s).ex (fun j => sin (j * θ) ^ 2) ≤ (passes s).ex fun j => 0 * j + sin θ ^ 2 * j ^ 2 :=
    (passes s).ex_mono fun j => by
      have := pow_le_pow_left₀ (abs_nonneg _) (linear j) 2
      rw [mul_pow, sq_abs, sq_abs] at this; linarith
  refine (mul_le_mul_of_nonneg_left this two_pos.le).trans_eq ?_
  rw [ex_passes s (by simp), triangle_quadratic, gain]
  push_cast; field_simp; ring

theorem le_triangle (M : ℕ) (θ : ℝ) :
    M * ((M ^ 2 - 1) / 3 * sin (M * θ) ^ 2) ≤ M * (4 * triangle M fun j => sin (j * θ) ^ 2) := by
  have pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x * y * sin ((x + y) * θ) ^ 2 ≤ (x + y) * (y * sin (x * θ) ^ 2 + x * sin (y * θ) ^ 2) := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_sin_add_le (x * θ) (y * θ)) 2) (mul_nonneg hx hy)
    rw [← sq_abs (sin (x * θ)), ← sq_abs (sin (y * θ)), ← sq_abs (sin ((x + y) * θ)), add_mul x y θ]
    linarith [sq_nonneg (y * |sin (x * θ)| - x * |sin (y * θ)|)]
  have mirror : ∑ j ∈ range (M + 1), j * sin ((M - j) * θ) ^ 2 = triangle M fun j => sin (j * θ) ^ 2 := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hj)), sub_sub_cancel]
  have : triangle M (fun j => sin (M * θ) ^ 2 * j + 0 * j ^ 2) ≤
      M * ((triangle M fun j => sin (j * θ) ^ 2) + ∑ j ∈ range (M + 1), j * sin ((M - j) * θ) ^ 2) := by
    simp only [triangle, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have := pair (Nat.cast_nonneg j) (y := M - j) (sub_nonneg.2 (Nat.cast_le.2 (Nat.lt_succ_iff.1 (mem_range.1 hj))))
    rw [add_sub_cancel] at this; linarith
  rw [mirror, triangle_quadratic] at this; linarith

theorem le_ex_sin_sq (s : ℕ) (θ : ℝ) :
    gain s * sin θ ^ 2 / (1 + gain s * sin θ ^ 2) ≤ 2 * (passes s).ex fun j => sin (j * θ) ^ 2 := by
  have := le_of_mul_le_mul_left (le_triangle (s + 1) θ) (Nat.cast_pos.2 s.succ_pos)
  rw [← fejer, Nat.cast_succ] at this
  rw [ex_passes s (by simp), gain, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end OneWayToHiding.Segments
