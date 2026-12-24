import HyperbolicNonsofic.Metric.Polar
import HyperbolicNonsofic.Metric.Stewart
import HyperbolicNonsofic.Statements

/-!
# Tests of the definition of CAT(−1)

Comparison triangles exist, the hyperbolic plane passes the test, and the Euclidean plane fails it at every scale.
-/

namespace HyperbolicNonsofic

open Real Hyperboloid

namespace MarkedTriangle

variable {M : Type} [MetricSpace M] (Δ : MarkedTriangle M)

/-- The two marked sides, drawn in the hyperbolic plane with the angle `θ` between them. -/
noncomputable def hinge (θ : ℝ) : MarkedTriangle UpperHalfPlane :=
  have ray {p y : M} (h : Between Δ.x p y) (θ) :
      Between (polar 0 0).toHalfPlane (polar (dist Δ.x p) θ).toHalfPlane (polar (dist Δ.x y) θ).toHalfPlane := by
    simp only [Between, dist_toHalfPlane]
    rw [dist_origin dist_nonneg, dist_origin dist_nonneg, ← h, add_right_inj]
    refine cosh_injOn dist_nonneg dist_nonneg ?_
    simp [cosh_dist, form_polar, ← cosh_sub]
  ⟨_, _, _, _, _, ray Δ.p_between 0, ray Δ.q_between θ⟩

/-- By the triangle inequality, some angle gives the third side its length. -/
theorem exists_hinge : ∃ θ, Δ.IsComparison (Δ.hinge θ) := by
  have upper := (cosh_le_cosh_iff dist_nonneg (by positivity)).2 (dist_triangle_left Δ.y Δ.z Δ.x)
  have lower := (cosh_le_cosh_iff (abs_nonneg _) dist_nonneg).2 (abs_dist_sub_le Δ.y Δ.z Δ.x)
  rw [cosh_add] at upper
  rw [cosh_abs, cosh_sub, dist_comm Δ.y, dist_comm Δ.z] at lower
  have cosine {a b : ℝ} (h : |a| ≤ b) : ∃ θ, b * cos θ = a := by
    obtain rfl | pos := ((abs_nonneg a).trans h).eq_or_lt
    · exact ⟨0, by simpa [eq_comm] using h⟩
    obtain ⟨_, _⟩ := abs_le.1 h
    exact ⟨arccos (a / b), by rw [cos_arccos ((le_div_iff₀ pos).2 (by linarith)) ((div_le_one pos).2 ‹_›)]; field_simp⟩
  obtain ⟨θ, hθ⟩ := cosine (a := cosh (dist Δ.x Δ.y) * cosh (dist Δ.x Δ.z) - cosh (dist Δ.y Δ.z))
    (b := sinh (dist Δ.x Δ.y) * sinh (dist Δ.x Δ.z)) (abs_le.2 ⟨by linarith, by linarith⟩)
  exact ⟨θ, dist_origin dist_nonneg, dist_origin dist_nonneg,
    cosh_injOn dist_nonneg dist_nonneg (by simp [hinge, dist_toHalfPlane, cosh_dist, form_polar, hθ]),
    dist_origin dist_nonneg, dist_origin dist_nonneg⟩

/-- In a CAT(−1) space, the midline of an isosceles triangle is not half as long as its base. -/
theorem midline_ne (cat : CATMinusOne M) {t : ℝ} (xy : dist Δ.x Δ.y = 2 * t) (xz : dist Δ.x Δ.z = 2 * t)
    (xp : dist Δ.x Δ.p = t) (xq : dist Δ.x Δ.q = t) (pos : 0 < dist Δ.p Δ.q) (lt : dist Δ.p Δ.q < 2 * t) :
    dist Δ.y Δ.z ≠ 2 * dist Δ.p Δ.q := fun yz => by
  obtain ⟨θ, comparison⟩ := Δ.exists_hinge
  have base := congrArg cosh comparison.yz
  have midline := (cosh_le_cosh_iff dist_nonneg dist_nonneg).2 (cat.thin _ _ comparison)
  simp only [hinge, dist_toHalfPlane, cosh_dist, form_polar, xy, xz, xp, xq, yz] at base midline
  generalize dist Δ.p Δ.q = d at *
  have one_lt : 1 < cosh d := one_lt_cosh.2 pos.ne'
  have lt' : cosh d < cosh (2 * t) := cosh_strictMonoOn pos.le (pos.trans lt).le lt
  have double (s) : cosh (2 * s) = 2 * cosh s ^ 2 - 1 := by rw [cosh_two_mul, sinh_sq]; ring
  simp only [← sq, double, sinh_two_mul, mul_pow, sinh_sq] at base midline lt'
  linarith [mul_pos (sub_pos.2 one_lt) (sub_pos.2 lt'), mul_le_mul_of_nonneg_left midline (sq_nonneg (cosh t))]

end MarkedTriangle

/-- A right-angled triangle in the Euclidean plane, marked at the midpoints of its two short sides. -/
noncomputable def rightTriangle : MarkedTriangle ℂ :=
  ⟨0, 2, 2 * .I, 1, .I, by norm_num [Between, dist_eq_norm], by
    rw [Between, dist_eq_norm' Complex.I, show 2 * Complex.I - .I = .I by ring]; norm_num⟩

theorem dist_rightTriangle : dist rightTriangle.x rightTriangle.p = 1 ∧ dist rightTriangle.p rightTriangle.q = √2 := by
  norm_num [rightTriangle, dist_eq_norm, Complex.norm_def, Complex.normSq_apply]

theorem comparison_triangles_exist : ComparisonTrianglesExist := fun _ _ Δ => let ⟨_, h⟩ := Δ.exists_hinge; ⟨_, h⟩

theorem catMinusOne_halfPlane : CATMinusOne UpperHalfPlane :=
  HasStewartPoints.catMinusOne fun _ _ _ _ ha hb sum => (exists_stewart_halfPlane ha hb sum).imp fun _ h S => (h S).le

open Complex in
theorem not_locallyCATMinusOne_complex : ¬ LocallyCATMinusOne ℂ := fun h => by
  obtain ⟨r, hr, cat⟩ := h 0
  obtain ⟨t, ht, small⟩ : ∃ t > 0, t * 2 < r := ⟨r / 3, by positivity, by linarith⟩
  let point (w : ℂ) (hw : ‖w‖ ≤ 2) : Metric.ball (0 : ℂ) r :=
    ⟨t * w, by simpa [abs_of_pos ht] using (mul_le_mul_of_nonneg_left hw (le_of_lt ht)).trans_lt small⟩
  have scaled (w w' hw hw') : dist (point w hw) (point w' hw') = t * ‖w' - w‖ := by
    rw [Subtype.dist_eq, dist_eq_norm', ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (le_of_lt ht)]
  have diagonal : ‖I - 1‖ = √2 := by rw [norm_def]; norm_num [normSq_apply]
  have twice (w : ℂ) : 2 * w - w = w := by ring
  refine MarkedTriangle.midline_ne ⟨point 0 (by simp), point (2 * 1) (by simp), point (2 * I) (by simp),
    point 1 (by simp), point I (by simp), ?_, ?_⟩ cat (t := t) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [Between, scaled, twice, ← mul_sub, norm_mul, diagonal]; norm_num
  all_goals nlinarith [sq_sqrt (zero_le_two (α := ℝ)), sqrt_pos.2 (two_pos (α := ℝ)), sq_nonneg (√2 - 2)]

theorem cat_minus_one_examples : CATMinusOneExamples := ⟨catMinusOne_halfPlane, not_locallyCATMinusOne_complex⟩

end HyperbolicNonsofic
