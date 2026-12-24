import Mathlib

/-!
# A central extension of the triangle group `(2, 3, n)`

The paper gets Lemma 3.1(d) from the geometry of the Brieskorn manifolds. This is the piece of that geometry that it
needs. For `n ≥ 7`, the triangle group acts on the hyperbolic disc, with `μ` a rotation by `2π/n` and `α` a half turn
about a nearby point. We let it act on the boundary circle and keep a running total of angles. Going once around a
triangle adds an angle that is not zero, because the triangle has an area. This gives `μ` infinite order.
-/
namespace FourSphere

open Complex Real

/-- The arguments of three numbers in the right half-plane add up to the argument of their product, if that lies in the
right half-plane too. -/
theorem arg_add_arg_add_arg {x y z : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (hz : 0 < z.re) (h : 0 < (x * y * z).re) :
    x.arg + y.arg + z.arg = (x * y * z).arg := by
  have two {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) : (x * y).arg = x.arg + y.arg := by
    obtain ⟨_, _⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hx))
    obtain ⟨_, _⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hy))
    exact arg_mul (ne_zero_of_re_pos hx) (ne_zero_of_re_pos hy) ⟨by linarith, by linarith⟩
  have ne := ne_zero_of_re_pos hz
  have inv : 0 < z⁻¹.re := inv_re z ▸ div_pos hz (normSq_pos.2 ne)
  have product := two h inv
  have cancel := two hz inv
  rw [mul_inv_cancel_right₀ ne, two hx hy] at product
  rw [mul_inv_cancel₀ ne, arg_one] at cancel
  linarith

/-- The rotation `ζ` and the point `t` of the hyperbolic triangle with the angles `π/2`, `π/3` and `π/n`. -/
theorem exists_triangle {n : ℕ} (large : 7 ≤ n) : ∃ (ζ : ℂ) (t : ℝ), ‖ζ‖ = 1 ∧ ζ ^ n = 1 ∧ |t| < 1 ∧
    ζ * t ^ 2 = ζ ^ 2 - ζ + 1 ∧ 0 < ((ζ - 1) ^ 3).re ∧ ((ζ - 1) ^ 3).im ≠ 0 := by
  have seven : (7 : ℝ) ≤ n := by exact_mod_cast large
  obtain ⟨θ, turn⟩ : ∃ θ : ℝ, n * θ = 2 * π := ⟨2 * π / n, by field_simp⟩
  have pos : 0 < θ := by nlinarith [pi_pos]
  have lt : θ < π / 3 := by nlinarith
  have half : 1 / 2 < Real.cos θ := cos_pi_div_three ▸ cos_lt_cos_of_nonneg_of_le_pi pos.le (by linarith) lt
  have one : Real.cos θ < 1 := Real.cos_zero ▸ cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) pos
  have sin : 0 < Real.sin θ := sin_pos_of_pos_of_lt_pi pos (by linarith)
  have circle := Real.sin_sq_add_cos_sq θ
  obtain ⟨t, sq⟩ : ∃ t : ℝ, t ^ 2 = 2 * Real.cos θ - 1 := ⟨_, sq_sqrt (by linarith)⟩
  refine ⟨cexp (θ * I), t, norm_exp_ofReal_mul_I θ, ?_, abs_lt.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
  · rw [← Complex.exp_nat_mul, ← mul_assoc, show (n : ℂ) * θ = 2 * π by exact_mod_cast turn, exp_two_pi_mul_I]
  have re := exp_ofReal_mul_I_re θ
  have im := exp_ofReal_mul_I_im θ
  generalize cexp (θ * I) = ζ at re im
  generalize Real.cos θ = c at *
  generalize Real.sin θ = s at *
  have cube_re : ((ζ - 1) ^ 3).re = (1 - c) * (1 - c) * (4 * c + 2) := by
    simp [pow_succ, re, im]
    linear_combination 3 * (1 - c) * circle
  have cube_im : ((ζ - 1) ^ 3).im = -(s * (1 - c) * (4 * c - 2)) := by
    simp [pow_succ, re, im]
    linear_combination -s * circle
  refine ⟨?_, cube_re ▸ ?_, cube_im ▸ neg_ne_zero.2 (ne_of_gt ?_)⟩
  · rw [← ofReal_pow, sq]
    apply Complex.ext <;> simp [pow_succ, re, im] <;> linarith
  all_goals exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

/-- For `n ≥ 7` there are elements with `α² = (μα)³ = 1` such that `μⁿ` is central and yet `μ` has infinite order. -/
theorem exists_triangle_extension {n : ℕ} (large : 7 ≤ n) :
    ∃ (G : Type) (_ : Group G) (α μ : G), α * α = 1 ∧ (μ * α) ^ 3 = 1 ∧ Commute (μ ^ n) α ∧ ¬IsOfFinOrder μ := by
  obtain ⟨ζ, t, unit, order, small, triangle, right, area⟩ := exists_triangle large
  let j (z : Circle) : ℂ := 1 - t * z.1
  have pos (z) : 0 < (j z).re := sub_pos.2 ((re_le_norm _).trans_lt (by simpa [z.norm_coe] using small))
  have ne (z) : j z ≠ 0 := fun e => by simpa [e] using pos z
  have det : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.1 small]
  -- The half turn `A z = (t - z) / (1 - t z)`, and the rotation `M`.
  obtain ⟨A, hA⟩ : ∃ A : Circle → Circle, ∀ z, (A z).1 * j z = t - z.1 := by
    refine ⟨fun z => ⟨(t - z.1) / j z, mem_sphere_zero_iff_norm.2 ?_⟩, fun z => div_mul_cancel₀ _ (ne z)⟩
    have : z.1 * (starRingEnd ℂ) z.1 = 1 := by simp [mul_conj]
    have : t - z.1 = -z.1 * (starRingEnd ℂ) (j z) := by simp [j]; linear_combination -t * this
    rw [this, norm_div, norm_mul, norm_neg, z.norm_coe, norm_conj, one_mul, div_self (norm_ne_zero_iff.2 (ne z))]
  let M : Equiv.Perm Circle := Equiv.mulLeft (G := Circle) ⟨ζ, mem_sphere_zero_iff_norm.2 unit⟩
  -- Both also act on a running total of angles.
  let c : ℝ := ((ζ - 1) ^ 3).arg / 3
  let a (p : Circle × ℝ) : Circle × ℝ := (A p.1, p.2 + (j p.1).arg)
  have two (p) : a (a p) = p := by
    obtain ⟨z, s⟩ := p
    have product : j z * j (A z) * 1 = (1 - t ^ 2 : ℝ) := by have := hA z; simp only [j] at this ⊢; push_cast; grind
    have angles := arg_add_arg_add_arg (pos z) (pos (A z)) (z := 1) one_pos (product ▸ det)
    rw [product, arg_one, arg_ofReal_of_nonneg det.le] at angles
    refine Prod.ext (Circle.ext (mul_right_cancel₀ (mul_ne_zero (ne z) (ne (A z))) ?_)) (by simp only [a]; linarith)
    have := And.intro (hA z) (hA (A z))
    simp only [a, j] at this ⊢
    grind
  let α : Equiv.Perm (Circle × ℝ) := ⟨a, a, two, two⟩
  let μ : Equiv.Perm (Circle × ℝ) := M.prodCongr (Equiv.subRight c)
  have step (p) : μ p = (M p.1, p.2 - c) := rfl
  have power (k : ℕ) (p) : ((μ ^ k) p).1.1 = ζ ^ k * p.1.1 ∧ ((μ ^ k) p).2 = p.2 - k * c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, step]
      exact ⟨show ζ * _ = _ by rw [ih.1]; ring, by simp only [ih.2]; push_cast; ring⟩
  have full (p) : (μ ^ n) p = (p.1, p.2 - n * c) := Prod.ext (Circle.ext (by simp [power, order])) (power n p).2
  refine ⟨_, inferInstance, α, μ, Equiv.ext two, Equiv.ext fun ⟨z, s⟩ => ?_, Equiv.ext fun p => ?_, fun finite => ?_⟩
  · obtain ⟨B, hB, eq⟩ : ∃ B : Circle → Circle, (∀ z, (B z).1 * j z = ζ * (t - z.1)) ∧
        ∀ p, (μ * α) p = (B p.1, p.2 + (j p.1).arg - c) :=
      ⟨fun z => M (A z), fun z => (mul_assoc ..).trans (congrArg _ (hA z)), fun _ => rfl⟩
    have orbit : j z * j (B z) * j (B (B z)) = (ζ - 1) ^ 3 ∧
        (B (B (B z))).1 * (j z * j (B z) * j (B (B z))) = z.1 * (ζ - 1) ^ 3 := by
      have next {w : Circle} {J N : ℂ} (h : w.1 * J = N) :
          J * j w = J - t * N ∧ (B w).1 * (J * j w) = ζ * (t * J - N) :=
        ⟨by simp only [← h, j]; ring, by rw [← h]; linear_combination J * hB w⟩
      obtain ⟨J₂, N₂⟩ := next (hB z)
      obtain ⟨J₃, N₃⟩ := next N₂
      rw [N₃, J₃, J₂, show j z = 1 - t * z.1 from rfl]
      exact ⟨by linear_combination (t * z.1 + ζ - 2) * triangle,
        by linear_combination (2 * ζ * z.1 - ζ * t - z.1) * triangle⟩
    have angles := arg_add_arg_add_arg (pos z) (pos (B z)) (pos (B (B z))) (orbit.1 ▸ right)
    rw [orbit.1] at angles
    show (μ * α) ((μ * α) ((μ * α) (z, s))) = (z, s)
    simp only [eq]
    exact Prod.ext (Circle.ext (mul_right_cancel₀ (by simp [ne]) (orbit.2.trans (congrArg _ orbit.1.symm))))
      (by simp only [c]; linarith)
  · show (μ ^ n) (a p) = a ((μ ^ n) p)
    simp only [full, a, sub_add_eq_add_sub]
  · obtain ⟨k, pos, one⟩ := finite.exists_pow_eq_one
    simpa [one, c, arg_eq_zero_iff, area, pos.ne'] using (power k (1, 0)).2

end FourSphere
