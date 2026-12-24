import HyperbolicNonsofic.Definitions

/-!
# The hyperbolic plane

We calculate on the hyperboloid, which is isometric to Mathlib's upper half-plane. There the hyperbolic cosine of the
distance is bilinear, and the points between two given ones are their nonnegative linear combinations, so most proofs
are algebra.
-/

noncomputable section

namespace HyperbolicNonsofic

open Real

/-! ## The functions sinh and cosh -/

section

variable {a b c : ℝ}

theorem cosh_le_cosh_iff (ha : 0 ≤ a) (hb : 0 ≤ b) : cosh a ≤ cosh b ↔ a ≤ b := cosh_strictMonoOn.le_iff_le ha hb

/-- A vector inside the light cone is a multiple of a vector on the unit hyperbola. -/
theorem exists_mul_sinh_mul_cosh (ha : 0 ≤ a) (h : a < b) : ∃ k > 0, ∃ r ≥ 0, k * sinh r = a ∧ k * cosh r = b := by
  have hb := ha.trans_lt h
  have slope : 0 ≤ a / b := by positivity
  refine ⟨b / cosh (artanh (a / b)), by positivity, _, artanh_nonneg slope, ?_, div_mul_cancel₀ _ (cosh_pos _).ne'⟩
  rw [div_mul_comm, ← tanh_eq_sinh_div_cosh, tanh_artanh ⟨by linarith, (div_lt_one hb).2 h⟩, div_mul_cancel₀ _ hb.ne']

end

/-- The upper sheet of the hyperboloid [BH, I.2]. -/
@[ext] structure Hyperboloid where
  (x y t : ℝ)
  on_hyperboloid : x ^ 2 + y ^ 2 - t ^ 2 = -1
  t_pos : 0 < t

namespace Hyperboloid

variable {P Q R : Hyperboloid}

/-! ## The metric -/

/-- The Lorentz form. -/
def form (P Q : Hyperboloid) : ℝ := P.t * Q.t - P.x * Q.x - P.y * Q.y

theorem form_self (P : Hyperboloid) : form P P = 1 := by unfold form; linear_combination -P.on_hyperboloid

theorem form_comm (P Q : Hyperboloid) : form P Q = form Q P := by unfold form; ring

theorem t_sub_x_pos (P : Hyperboloid) : 0 < P.t - P.x := by nlinarith [P.on_hyperboloid, P.t_pos, sq_nonneg P.y]

/-- The usual identification with the upper half-plane. -/
def toHalfPlane : Hyperboloid ≃ UpperHalfPlane where
  toFun P := ⟨⟨P.y / (P.t - P.x), 1 / (P.t - P.x)⟩, one_div_pos.2 P.t_sub_x_pos⟩
  invFun z :=
    { x := (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)
      y := z.re / z.im
      t := (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im)
      on_hyperboloid := by field_simp; ring
      t_pos := by positivity }
  left_inv P := by
    have := P.t_sub_x_pos
    ext <;> simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im] <;> field_simp <;>
      linear_combination P.on_hyperboloid
  right_inv z := by
    have := z.im_pos
    apply UpperHalfPlane.ext_re_im <;> simp [← sub_div] <;> field_simp <;> ring

instance : MetricSpace Hyperboloid := .induced toHalfPlane toHalfPlane.injective inferInstance

theorem dist_toHalfPlane (P Q : Hyperboloid) : dist (toHalfPlane P) (toHalfPlane Q) = dist P Q := rfl

theorem cosh_dist (P Q : Hyperboloid) : cosh (dist P Q) = form P Q := by
  have := P.t_sub_x_pos
  have := Q.t_sub_x_pos
  rw [← dist_toHalfPlane, UpperHalfPlane.cosh_dist']
  simp only [toHalfPlane, Equiv.coe_fn_mk, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, form]
  field_simp
  linear_combination (Q.t - Q.x) ^ 2 * P.on_hyperboloid + (P.t - P.x) ^ 2 * Q.on_hyperboloid

theorem dist_eq (P Q : Hyperboloid) : dist P Q = arcosh (form P Q) := by rw [← cosh_dist, arcosh_cosh dist_nonneg]

theorem one_le_form (P Q : Hyperboloid) : 1 ≤ form P Q := cosh_dist P Q ▸ one_le_cosh _

theorem eq_of_form_eq_one (h : form P Q = 1) : P = Q := by rw [← dist_eq_zero, dist_eq, h, arcosh_zero]

/-! ## Segments -/

/-- A nonnegative combination of two points is between them. -/
theorem between_of_combination {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ S, form S Q = a * form S P + b * form S R) :
    Between P Q R := by
  have hP : form P Q = a + b * form P R := by rw [h, form_self, mul_one]
  have hR : form Q R = a * form P R + b := by rw [form_comm, h, form_self, mul_one, form_comm]
  have unit := h Q
  rw [form_self, form_comm, hP, hR] at unit
  have sinh_eq {S T : Hyperboloid} {c : ℝ} (hc : 0 ≤ c) (h : form S T ^ 2 - 1 = c ^ 2 * (form P R ^ 2 - 1)) :
      sinh (dist S T) = c * sinh (dist P R) := by
    rw [← sq_eq_sq₀ (sinh_nonneg_iff.2 dist_nonneg) (mul_nonneg hc (sinh_nonneg_iff.2 dist_nonneg))]
    simpa only [mul_pow, sinh_sq, cosh_dist] using h
  refine cosh_injOn (add_nonneg dist_nonneg dist_nonneg) dist_nonneg ?_
  rw [cosh_add, sinh_eq (S := P) (T := Q) hb (by rw [hP]; linear_combination -unit),
    sinh_eq (S := Q) ha (by rw [hR]; linear_combination -unit), mul_mul_mul_comm, ← sq, sinh_sq]
  simp only [cosh_dist, hP, hR]
  linear_combination -form P R * unit

/-- The combination of `P` and `R` that divides their segment into lengths `a` and `b`. -/
theorem exists_combination {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b = dist P R) :
    ∃ Q : Hyperboloid, Q.x = (P.x * sinh b + R.x * sinh a) / sinh (a + b) ∧
      Q.y = (P.y * sinh b + R.y * sinh a) / sinh (a + b) ∧
      ∀ S, form S Q * sinh (a + b) = form S P * sinh b + form S R * sinh a := by
  have pos := sinh_pos_iff.2 (add_pos ha hb)
  have square : sinh (a + b) ^ 2 = sinh a ^ 2 + sinh b ^ 2 + 2 * sinh a * sinh b * form P R := by
    rw [← cosh_dist, ← h, sinh_add, cosh_add]
    linear_combination sinh a ^ 2 * cosh_sq b + sinh b ^ 2 * cosh_sq a
  let mix (s t : ℝ) := (s * sinh b + t * sinh a) / sinh (a + b)
  refine ⟨⟨mix P.x R.x, mix P.y R.y, mix P.t R.t, ?_, ?_⟩, rfl, rfl, fun S => ?_⟩
  · simp only [mix, div_pow, ← add_div, ← sub_div]
    rw [div_eq_iff (by positivity), square, form]
    linear_combination sinh b ^ 2 * P.on_hyperboloid + sinh a ^ 2 * R.on_hyperboloid
  · exact div_pos (add_pos (mul_pos P.t_pos (sinh_pos_iff.2 hb)) (mul_pos R.t_pos (sinh_pos_iff.2 ha))) pos
  · simp only [form, mix]
    field_simp
    ring

end Hyperboloid

end HyperbolicNonsofic
