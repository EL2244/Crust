import Shared.LinearAlgebra.Means
import Shared.LinearAlgebra.MeanValue
import Shared.LinearAlgebra.Numerical

/-!
# The account of one mixed face

The two calculations of Lemma 6.2, for the exponent q = 2 + δ: what the top of a face needs, and what the face collects.
-/

namespace Majority.Moment
open Real

variable {δ θ : ℝ}

/-- Condition (6.1) on the exponent 2 + δ and on the factor θ by which a weight may fall in one step. -/
structure Admissible (δ θ : ℝ) : Prop where
  half_le : 1 / 2 ≤ δ
  le_one : δ ≤ 1
  θ_pos : 0 < θ
  θ_le_one : θ ≤ 1
  margin : (2 + δ) * δ ^ (δ / (1 + δ)) ≤ 2 * θ ^ 2

/-- At the exponent 5/2 there is enough margin to tilt the average. -/
theorem admissible_half : Admissible (1 / 2) 0.9961 := ⟨le_rfl, by norm_num, by norm_num, by norm_num, by numerical⟩

/-- Without a tilt, the exponent can be 2.51. -/
theorem admissible_beyond_half : Admissible (51 / 100) 1 := ⟨by norm_num, by norm_num, one_pos, le_rfl, by numerical⟩

/-- What a top needs from each of its faces, if the two functions have the sensitivities `A` and `B` there. -/
noncomputable def need (δ A B : ℝ) : ℝ := (2 + δ) * (1 + δ) * ((A + B) / 2) ^ δ

/-! ## The deficit -/

/-- Since s^δ is concave, its mean over an interval is at most its value at the midpoint. -/
private theorem first_difference_le (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {M t : ℝ} (ht : 0 ≤ t) (htM : t < M) :
    (M + t) ^ (1 + δ) - (M - t) ^ (1 + δ) ≤ 2 * (1 + δ) * M ^ δ * t := by
  refine le_of_hasDerivAt_le (f := fun t => (M + t) ^ (1 + δ) - (M - t) ^ (1 + δ)) (g := fun t => 2 * (1 + δ) * M ^ δ * t)
    (f' := fun s => (1 + δ) * ((M + s) ^ δ + (M - s) ^ δ)) (g' := fun _ => (1 + δ) * (2 * M ^ δ)) ht
    (fun s ⟨_, _⟩ => ?_) (fun s _ => by differentiate; ring) (by simp) fun s ⟨_, _⟩ => ?_
  · have : 0 < M + s := by linarith
    have : 0 < M - s := by linarith
    differentiate
    rw [add_sub_cancel_left]; ring
  · have := (concaveOn_rpow h0 h1).le_map_add_div_two (x := M + s) (y := M - s)
      (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith))
    rw [show (M + s + (M - s)) / 2 = M by ring] at this
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- **Inequality (6.2).** A top with `a` and `b` private variables and `m` common ones lies in `a * b` mixed faces, and
what it needs from them covers its deficit. -/
theorem deficit_le (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) :
    (a + b + m) ^ (2 + δ) ≤ (a + m) ^ (2 + δ) + (b + m) ^ (2 + δ) + a * b * need δ (a + m) (b + m) := by
  unfold need
  wlog hab : b ≤ a generalizing a b
  · have := this hb ha (by linarith)
    rw [add_comm b a, add_comm (b + m) (a + m)] at this
    linarith
  generalize hM : (a + m + (b + m)) / 2 = M
  have decreasing := ge_of_hasDerivAt_nonpos' (a := (a - b) / 2) (b := (a + b) / 2)
    (f := fun t => (M + t) ^ (2 + δ) + (M - t) ^ (2 + δ) - (2 + δ) * (1 + δ) * M ^ δ * t ^ 2)
    (f' := fun t => (2 + δ) * ((M + t) ^ (1 + δ) - (M - t) ^ (1 + δ) - 2 * (1 + δ) * M ^ δ * t)) (by linarith)
    (Continuous.continuousOn (by fun_prop (disch := positivity)))
    (fun t ⟨_, _⟩ => by
      have : 0 < M + t := by linarith
      have : 0 < M - t := by linarith
      differentiate
      rw [show 2 + δ - 1 = 1 + δ by ring]; push_cast; ring)
    (fun t ⟨_, _⟩ => mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (sub_nonpos.2 (first_difference_le h0 h1 (by linarith) (by linarith))))
  rw [show M + (a + b) / 2 = a + b + m by linarith, show M - (a + b) / 2 = m by linarith,
    show M + (a - b) / 2 = a + m by linarith, show M - (a - b) / 2 = b + m by linarith] at decreasing
  linarith [rpow_nonneg hm (2 + δ)]

/-! ## What a face collects

At the bottom, the two functions have `u` and `v` private variables, with quadratic mean `r`. We take the weighted
inequality of arithmetic and geometric means in the form log t ≤ t - 1. -/

variable {A B M u v r : ℝ}

/-- What one side gives is above its tangent plane at A = M and v = r, as a function of A and v². -/
private theorem side_ge (hδ : 1 / 2 ≤ δ) (hA : 0 < A) (hM : 0 < M) (hv : 0 < v) (hr : 0 < r) :
    M ^ δ * M / r * ((1 + δ) * (A / M) - v ^ 2 / r ^ 2 / 2 - (δ - 1 / 2)) ≤ A ^ (1 + δ) / v := by
  obtain ⟨a, ha, rfl⟩ : ∃ a > 0, A = a * M := ⟨A / M, by positivity, by field_simp⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s > 0, v = s * r := ⟨v / r, by positivity, by field_simp⟩
  have h₁ := log_le_sub_one_of_pos (x := a ^ δ / s) (by positivity)
  have h₂ := log_le_sub_one_of_pos (x := s ^ 2 / a) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.2 ha)) (sub_nonneg.2 hδ)
  rw [log_div (by positivity) (by positivity)] at h₁ h₂
  rw [log_rpow ha] at h₁
  rw [log_pow, Nat.cast_ofNat] at h₂
  rw [log_inv] at h₃
  calc _ = M ^ δ * M / r * a * (1 + δ - s ^ 2 / a / 2 - (δ - 1 / 2) * a⁻¹) := by field_simp
    _ ≤ M ^ δ * M / r * a * (a ^ δ / s) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [rpow_add hA, rpow_one, mul_rpow ha.le hM.le]; field_simp

private theorem sides_ge (hδ : 1 / 2 ≤ δ) (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v) (hr : 0 < r)
    (hM : A + B = 2 * M) (mean : u ^ 2 + v ^ 2 = 2 * r ^ 2) : 2 * (M ^ δ * M / r) ≤ A ^ (1 + δ) / v + B ^ (1 + δ) / u := by
  have M_pos : 0 < M := by linarith
  have h₁ : A / M + B / M = 2 := by rw [← add_div, hM]; field_simp
  have h₂ : u ^ 2 / r ^ 2 + v ^ 2 / r ^ 2 = 2 := by rw [← add_div, mean]; field_simp
  refine le_of_eq_of_le ?_ (add_le_add (side_ge hδ hA M_pos hv hr) (side_ge hδ hB M_pos hu hr))
  linear_combination M ^ δ * M / r / 2 * h₂ - M ^ δ * M / r * (1 + δ) * h₁

private theorem bottom_ge (hδ : 0 ≤ δ) (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) (mean : u ^ 2 + v ^ 2 = 2 * r ^ 2) :
    2 * r ^ δ ≤ u ^ (1 + δ) / v + v ^ (1 + δ) / u := by
  have power {t : ℝ} (ht : 0 < t) : (t ^ 2) ^ (1 + δ / 2) = t ^ 2 * t ^ δ := by
    rw [rpow_add (by positivity), rpow_one, ← rpow_natCast_mul ht.le]; congr 2; push_cast; ring
  have convex := (convexOn_rpow (p := 1 + δ / 2) (by linarith)).map_add_div_two_le
    (Set.mem_Ici.2 (sq_nonneg u)) (Set.mem_Ici.2 (sq_nonneg v))
  rw [show (u ^ 2 + v ^ 2) / 2 = r ^ 2 by linarith, power hu, power hv, power hr] at convex
  have product := mul_le_mul_of_nonneg_right (show u * v ≤ r ^ 2 by linarith [sq_nonneg (u - v)]) (rpow_nonneg hr.le δ)
  rw [div_add_div _ _ hv.ne' hu.ne', le_div_iff₀ (by positivity), rpow_add hu, rpow_add hv, rpow_one, rpow_one]
  linarith

/-- When `r` is small the sides give enough, and when it is large the bottom does. -/
private theorem sides_or_bottom (hδ : 0 < δ) (hM : 0 < M) (hr : 0 < r) :
    (1 + δ) * M ^ δ ≤ δ ^ (δ / (1 + δ)) * (M ^ δ * M / r + r ^ δ) := by
  have hK : 0 < δ ^ (δ / (1 + δ)) := by positivity
  have logK : (1 + δ) * log (δ ^ (δ / (1 + δ))) = δ * log δ := by rw [log_rpow hδ]; field_simp
  generalize δ ^ (δ / (1 + δ)) = K at hK logK
  obtain ⟨s, hs, rfl⟩ : ∃ s > 0, r = s * M := ⟨r / M, by positivity, by field_simp⟩
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (x := K / (s * δ)) (by positivity)) hδ.le
  have h₂ := log_le_sub_one_of_pos (x := K * s ^ δ) (by positivity)
  rw [log_div hK.ne' (by positivity), log_mul hs.ne' hδ.ne'] at h₁
  rw [log_mul hK.ne' (by positivity), log_rpow hs] at h₂
  calc _ ≤ (δ * (K / (s * δ)) + K * s ^ δ) * M ^ δ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [mul_rpow hs.le hM.le]; field_simp

/-- **Inequality (6.4).** Whatever `u` and `v` are, the face collects what its top needs, with a factor θ² to spare. -/
theorem Admissible.need_le (h : Admissible δ θ) (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v) :
    need δ A B ≤ θ ^ 2 * ((u ^ (1 + δ) + A ^ (1 + δ)) / v + (v ^ (1 + δ) + B ^ (1 + δ)) / u) := by
  have hδ : 0 < δ := by linarith [h.half_le]
  obtain ⟨r, hr, mean⟩ : ∃ r > (0 : ℝ), u ^ 2 + v ^ 2 = 2 * r ^ 2 :=
    ⟨√((u ^ 2 + v ^ 2) / 2), by positivity, by rw [sq_sqrt (by positivity)]; ring⟩
  unfold need
  generalize hM : (A + B) / 2 = M
  have M_pos : 0 < M := by linarith
  calc _ = (2 + δ) * ((1 + δ) * M ^ δ) := by ring
    _ ≤ (2 + δ) * (δ ^ (δ / (1 + δ)) * (M ^ δ * M / r + r ^ δ)) :=
      mul_le_mul_of_nonneg_left (sides_or_bottom hδ M_pos hr) (by positivity)
    _ ≤ 2 * θ ^ 2 * (M ^ δ * M / r + r ^ δ) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h.margin (by positivity)
    _ = θ ^ 2 * (2 * (M ^ δ * M / r) + 2 * r ^ δ) := by ring
    _ ≤ θ ^ 2 * (A ^ (1 + δ) / v + B ^ (1 + δ) / u + (u ^ (1 + δ) / v + v ^ (1 + δ) / u)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (sides_ge h.half_le hA hB hu hv hr (by linarith) mean) (bottom_ge hδ.le hu hv hr mean)) (sq_nonneg θ)
    _ = _ := by ring

end Majority.Moment
