import HyperbolicNonsofic.Metric.Polar

/-!
# The triangle with angles π/4, π/3 and π/3

A point of a hyperbolic triangle is given by barycentric weights: combine the corners linearly and scale the result back
onto the hyperboloid. The triangle is placed in the plane in three ways, one with each corner at the origin.
-/

noncomputable section

namespace HyperbolicNonsofic

open Real Finset Hyperboloid

/-! ## Barycentric coordinates -/

/-- Weights on the three corners of a triangle. -/
abbrev Barycentric : Type := stdSimplex ℝ (Fin 3)

namespace Barycentric

variable (P : Fin 3 → Hyperboloid) (b c : Barycentric)

/-- The same weights, listed from the corner `i`. -/
def rotate (i : Fin 3) : Barycentric := stdSimplex.map (-i + ·) b

@[simp] theorem rotate_apply (i j : Fin 3) : b.rotate i j = b (i + j) := by
  simp [rotate, FunOnFinite.linearMap_apply_apply, neg_add_eq_iff_eq_add, sum_filter]

theorem one_le_average {f : Fin 3 → ℝ} (h : ∀ j, 1 ≤ f j) : 1 ≤ ∑ j, b j * f j :=
  (stdSimplex.sum_eq_one b).ge.trans (sum_le_sum fun j _ => le_mul_of_one_le_right (stdSimplex.zero_le b j) (h j))

/-- The Lorentz form of two combinations of the corners `P`. -/
def gram : ℝ := ∑ j, b j * ∑ k, c k * form (P j) (P k)

theorem gram_pos : 0 < gram P b c :=
  one_pos.trans_le (b.one_le_average fun _ => c.one_le_average fun _ => one_le_form ..)

/-- The point with weights `b` in the triangle with corners `P`. -/
def point : Hyperboloid where
  x := (∑ j, b j * (P j).x) / √(gram P b b)
  y := (∑ j, b j * (P j).y) / √(gram P b b)
  t := (∑ j, b j * (P j).t) / √(gram P b b)
  on_hyperboloid := by
    simp only [div_pow, ← add_div, ← sub_div, sq_sqrt (gram_pos P b b).le]
    rw [div_eq_iff (gram_pos P b b).ne']
    simp only [gram, form, Fin.sum_univ_three]
    ring
  t_pos := div_pos (one_pos.trans_le (b.one_le_average fun _ => one_le_t _)) (sqrt_pos.2 (gram_pos P b b))

theorem form_point : form (point P b) (point P c) = gram P b c / (√(gram P b b) * √(gram P c c)) := by
  simp only [form, point, div_mul_div_comm, ← sub_div]
  congr 1
  simp only [gram, form, Fin.sum_univ_three]
  ring

theorem dist_point : dist (point P b) (point P c) = arcosh (gram P b c / (√(gram P b b) * √(gram P c c))) := by
  rw [Hyperboloid.dist_eq, form_point]

theorem continuous_point : Continuous (point P) := by
  have weight (j) : Continuous fun b : Barycentric => b j := (continuous_apply j).comp continuous_subtype_val
  have average (g : Fin 3 → ℝ) : Continuous fun b : Barycentric => ∑ j, b j * g j :=
    continuous_finsetSum _ fun j _ => (weight j).mul_const _
  have size : Continuous fun b => gram P b b := continuous_finsetSum _ fun j _ => (weight j).mul (average _)
  have coordinate (g : Fin 3 → ℝ) := (average g).div₀ size.sqrt fun _ => (sqrt_pos.2 (gram_pos ..)).ne'
  exact continuous_of_coordinates (coordinate _) (coordinate _) (coordinate _)

end Barycentric

/-! ## A triangle with a corner at the origin -/

/-- A triangle, given by two sides and the angle between them. -/
structure Wedge where
  (s s' α : ℝ)
  s_pos : 0 < s
  s'_pos : 0 < s'
  α_pos : 0 < α
  α_lt : α < π

namespace Wedge

open Barycentric

variable (W : Wedge) {b : Barycentric} {r θ : ℝ}

def corners : Fin 3 → Hyperboloid := ![polar 0 0, polar W.s 0, polar W.s' W.α]

/-- The coefficients of a point as a linear combination of the corners. -/
def coeff (P : Hyperboloid) : Fin 3 → ℝ :=
  let c₁ := (P.x * sin W.α - P.y * cos W.α) / (sinh W.s * sin W.α)
  let c₂ := P.y / (sinh W.s' * sin W.α)
  ![P.t - c₁ * cosh W.s - c₂ * cosh W.s', c₁, c₂]

/-- The open half-plane that contains the origin and is bounded by the opposite side. -/
def halfPlane : Set Hyperboloid := {P | 0 < W.coeff P 0}

theorem sin_pos : 0 < sin W.α := sin_pos_of_pos_of_lt_pi W.α_pos W.α_lt

theorem continuous_coeff (j : Fin 3) : Continuous (W.coeff · j) := by
  obtain ⟨_, _, _⟩ := continuous_coordinates
  fin_cases j <;> simp [coeff] <;> fun_prop

theorem isOpen_halfPlane : IsOpen W.halfPlane := isOpen_lt continuous_const (W.continuous_coeff 0)

theorem coeff_point (b : Barycentric) : ∃ k > 0, ∀ j, W.coeff (point W.corners b) j = b j / k := by
  refine ⟨_, sqrt_pos.2 (gram_pos W.corners b b), fun j => ?_⟩
  have := W.sin_pos
  have := sinh_pos_iff.2 W.s_pos
  have := sinh_pos_iff.2 W.s'_pos
  have := sqrt_pos.2 (gram_pos W.corners b b)
  simp only [coeff, point]
  generalize √(gram W.corners b b) = k at *
  fin_cases j <;> simp [corners, polar, Fin.sum_univ_three] <;> field_simp <;> ring

/-- The weights can be read off from the point. -/
theorem weight_eq (b : Barycentric) (j : Fin 3) : ∑ k, W.coeff (point W.corners b) k ≠ 0 ∧
    b j = W.coeff (point W.corners b) j / ∑ k, W.coeff (point W.corners b) k := by
  obtain ⟨k, hk, h⟩ := W.coeff_point b
  simp [h, ← sum_div, hk.ne']

theorem point_mem_halfPlane : point W.corners b ∈ W.halfPlane ↔ 0 < b 0 := by
  obtain ⟨k, hk, h⟩ := W.coeff_point b
  rw [halfPlane, Set.mem_ofPred_eq, h, div_pos_iff_of_pos_right hk]

theorem form_eq_sum (S P : Hyperboloid) : form S P = ∑ j, W.coeff P j * form S (W.corners j) := by
  have := W.sin_pos
  have := sinh_pos_iff.2 W.s_pos
  have := sinh_pos_iff.2 W.s'_pos
  simp [form, coeff, corners, polar, Fin.sum_univ_three]
  field_simp
  ring

theorem coeff_polar : W.coeff (polar r θ) 1 = sinh r * sin (W.α - θ) / (sinh W.s * sin W.α) ∧
    W.coeff (polar r θ) 2 = sinh r * sin θ / (sinh W.s' * sin W.α) :=
  ⟨by simp [coeff, polar, sin_sub]; ring, rfl⟩

/-- The triangle lies in the sector. -/
theorem exists_polar (b : Barycentric) : ∃ r ≥ 0, ∃ θ ∈ Set.Icc 0 W.α, point W.corners b = polar r θ := by
  have nonneg {s} (j) (hs : 0 < s) : 0 ≤ b j * sinh s / √(gram W.corners b b) :=
    div_nonneg (mul_nonneg (stdSimplex.zero_le b j) (sinh_pos_iff.2 hs).le) (sqrt_nonneg _)
  obtain ⟨r, hr, θ, hθ, e, -⟩ := exists_polar_in_sector (P := point W.corners b) (nonneg 1 W.s_pos) (nonneg 2 W.s'_pos)
    W.α_pos.le W.α_lt.le (by simp [point, corners, polar, Fin.sum_univ_three]; ring)
    (by simp [point, corners, polar, Fin.sum_univ_three]; ring)
  exact ⟨r, hr, θ, hθ, e⟩

/-- The part of the sector in the half-plane lies in the triangle. -/
theorem exists_point (hr : 0 ≤ r) (hθ : 0 ≤ θ ∧ θ ≤ W.α) (h : polar r θ ∈ W.halfPlane) :
    ∃ b, point W.corners b = polar r θ := by
  have ratio {s t} (hs : 0 < s) (h₀ : 0 ≤ t) (h₁ : t ≤ W.α) : 0 ≤ sinh r * sin t / (sinh s * sin W.α) :=
    div_nonneg (mul_nonneg (sinh_nonneg_iff.2 hr) (sin_nonneg_of_nonneg_of_le_pi h₀ (h₁.trans W.α_lt.le)))
      (mul_pos (sinh_pos_iff.2 hs) W.sin_pos).le
  have nonneg : ∀ j, 0 ≤ W.coeff (polar r θ) j
    | 0 => le_of_lt h
    | 1 => W.coeff_polar.1 ▸ ratio W.s_pos (by linarith) (by linarith)
    | 2 => W.coeff_polar.2 ▸ ratio W.s'_pos hθ.1 hθ.2
  generalize polar r θ = P at *
  have pos : 0 < ∑ j, W.coeff P j := lt_of_lt_of_le h (single_le_sum (fun j _ => nonneg j) (mem_univ 0))
  generalize hk : ∑ j, W.coeff P j = k at pos
  obtain ⟨b, hb⟩ : ∃ b : Barycentric, ∀ j, b j = W.coeff P j / k :=
    ⟨⟨(W.coeff P · / k), fun j => div_nonneg (nonneg j) pos.le, by rw [← sum_div, hk, div_self pos.ne']⟩, fun _ => rfl⟩
  have average (S) : ∑ j, b j * form S (W.corners j) = form S P / k := by
    simp only [hb, div_mul_eq_mul_div, ← sum_div, ← form_eq_sum]
  have size : gram W.corners b b = (1 / k) ^ 2 := by
    simp only [gram, average]
    simp only [form_comm _ P, ← mul_div_assoc, ← sum_div, average, form_self]
    ring
  refine ⟨b, (eq_of_form_eq_one ?_).symm⟩
  calc _ = (∑ j, b j * form P (W.corners j)) / √(gram W.corners b b) := by
        simp only [form, point, Fin.sum_univ_three]; ring
    _ = 1 := by rw [average, size, sqrt_sq (by positivity), form_self, div_self (by positivity)]

/-- The two sides at the origin, in both systems of coordinates. -/
theorem weight_eq_zero (hθ : 0 ≤ θ ∧ θ ≤ W.α) (h : point W.corners b = polar r θ) :
    (b 1 = 0 ↔ r = 0 ∨ θ = W.α) ∧ (b 2 = 0 ↔ r = 0 ∨ θ = 0) := by
  obtain ⟨k, hk, coeff⟩ := W.coeff_point b
  have ratio {s t j} (hs : 0 < s) (h₀ : 0 ≤ t) (h₁ : t ≤ W.α)
      (e : W.coeff (polar r θ) j = sinh r * sin t / (sinh s * sin W.α)) : b j = 0 ↔ r = 0 ∨ t = 0 := by
    rw [← h, coeff] at e
    simpa [hk.ne', (sinh_pos_iff.2 hs).ne', W.sin_pos.ne',
      sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (h₁.trans_lt W.α_lt)] using congrArg (· = 0) e
  exact ⟨by rw [ratio W.s_pos (by linarith) (by linarith) W.coeff_polar.1, sub_eq_zero, eq_comm (b := θ)],
    ratio W.s'_pos hθ.1 hθ.2 W.coeff_polar.2⟩

end Wedge

/-! ## The paper's triangle -/

/-- The angle at a vertex of type `i`. -/
def cornerAngle (i : Fin 3) : ℝ := if i = 0 then π / 4 else π / 3

/-- The triangle exists: there are side lengths that satisfy the law of cosines at all three corners. -/
theorem exists_sides : ∃ side : Fin 3 → ℝ, ∀ i, 0 < side i ∧ cosh (side i) =
    cosh (side (i + 2)) * cosh (side (i + 1)) - sinh (side (i + 2)) * sinh (side (i + 1)) * cos (cornerAngle i) := by
  have two : √2 ^ 2 = 2 := sq_sqrt two_pos.le
  -- The two long sides have `sinh² = k` and the short one has `cosh = k + 1/3`, where `k = 2√2/3`.
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * √2 / 3 := ⟨_, rfl⟩
  have k_sq : k ^ 2 = 8 / 9 := by rw [hk]; linear_combination 4 / 9 * two
  have k_gt : 2 / 3 < k := by linarith [lt_sqrt_of_sq_lt (show (1 : ℝ) ^ 2 < 2 by norm_num)]
  have length {c : ℝ} (h : 1 < c) : ∃ a > 0, cosh a = c := ⟨_, arcosh_pos h, cosh_arcosh h.le⟩
  obtain ⟨a, ha, cosh_a⟩ := length (c := k + 1 / 3) (by linarith)
  obtain ⟨b, hb, cosh_b⟩ := length (c := √(k + 1)) (lt_sqrt_of_sq_lt (by linarith))
  replace cosh_b : cosh b ^ 2 = k + 1 := by rw [cosh_b, sq_sqrt (by linarith)]
  have product : sinh a * sinh b = cosh b * (2 * k - 4 / 3) := by
    rw [← sq_eq_sq₀ (by positivity) (mul_pos (cosh_pos b) (by linarith)).le, mul_pow, mul_pow, sinh_sq, sinh_sq, cosh_a,
      cosh_b]
    linear_combination (2 - 3 * k) * k_sq
  refine ⟨![a, b, b], fun i => ?_⟩
  fin_cases i <;> simp [cornerAngle, ha, hb]
  · rw [← sq, ← sq, sinh_sq, cosh_a, cosh_b, hk]
    linear_combination 1 / 3 * two
  all_goals rw [cosh_a]; linear_combination 1 / 2 * product

/-- The triangle, with its corner of type `i` at the origin. -/
def wedge (i : Fin 3) : Wedge where
  s := exists_sides.choose (i + 2)
  s' := exists_sides.choose (i + 1)
  α := cornerAngle i
  s_pos := (exists_sides.choose_spec _).1
  s'_pos := (exists_sides.choose_spec _).1
  α_pos := by unfold cornerAngle; split_ifs <;> linarith [pi_pos]
  α_lt := by unfold cornerAngle; split_ifs <;> linarith [pi_pos]

/-- The point with weights `b`, when the corner of type `i` is at the origin. -/
def Barycentric.place (b : Barycentric) (i : Fin 3) : Hyperboloid := (b.rotate i).point (wedge i).corners

theorem Barycentric.continuous_place (i : Fin 3) : Continuous (place · i) :=
  (continuous_point _).comp (stdSimplex.continuous_map _)

/-- The three placements are congruent. -/
theorem Barycentric.dist_place (i : Fin 3) (b c : Barycentric) :
    dist (b.place i) (c.place i) = dist (b.place 0) (c.place 0) := by
  have table (i j k) : form ((wedge i).corners j) ((wedge i).corners k) =
      if j = k then 1 else cosh (exists_sides.choose (i + 2 * (j + k))) := by
    have := (exists_sides.choose_spec i).2
    split_ifs with h
    · rw [h, form_self]
    fin_cases j <;> fin_cases k <;> simp [Wedge.corners, form_polar, wedge] at h ⊢ <;> linarith
  have (b c : Barycentric) : gram (wedge i).corners (b.rotate i) (c.rotate i) =
      gram (wedge 0).corners (b.rotate 0) (c.rotate 0) := by
    simp only [gram, table, rotate_apply]
    fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
  simp only [place, dist_point, this]

end HyperbolicNonsofic
