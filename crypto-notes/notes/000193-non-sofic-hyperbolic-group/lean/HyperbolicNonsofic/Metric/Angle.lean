import HyperbolicNonsofic.Metric.Link

/-!
# Angles

The angle between two points of a link is their distance in the graph, or `π` if that is less. Along a shortest path the
wrapping onto the circle does not fold back, which is how the link condition enters the geometry of the cone.
-/

noncomputable section

namespace HyperbolicNonsofic.Link

open Real

variable {V : Type} {L : Link V} {x y z : L.Point} {ℓ t : ℝ}

/-- The length of a shortest path, or `π` if that is less: see `Path.angle_le` and `path_angle`. -/
def angle (x y : L.Point) : ℝ := |position x y|

theorem angle_nonneg (x y : L.Point) : 0 ≤ angle x y := abs_nonneg _

theorem angle_le_pi (x y : L.Point) : angle x y ≤ π := abs_position_le x y

@[simp] theorem angle_self (x : L.Point) : angle x x = 0 := by simp [angle]

theorem path_angle (h : angle x y < π) : Path x y (angle x y) := path_position h

theorem Path.angle_le (p : Path x y ℓ) : angle x y ≤ ℓ := by
  have : ‖(position x y : AddCircle (2 * π))‖ = angle x y :=
    (AddCircle.norm_coe_eq_abs_iff _ two_pi_pos.ne').2 (by linarith [abs_position_le x y, le_abs_self (2 * π)])
  simpa [this] using p.dist_position_le x

theorem angle_comm (x y : L.Point) : angle x y = angle y x :=
  have (x y : L.Point) : angle x y ≤ angle y x :=
    (lt_or_ge (angle y x) π).elim (fun h => (path_angle h).symm.angle_le) (angle_le_pi x y).trans
  (this x y).antisymm (this y x)

theorem angle_triangle (x y z : L.Point) : angle x z ≤ angle x y + angle y z := by
  by_contra! h
  have := angle_le_pi x z
  have xy : angle x y < π := by linarith [angle_nonneg y z]
  have yz : angle y z < π := by linarith [angle_nonneg x y]
  exact h.not_ge ((path_angle xy).trans (path_angle yz)).angle_le

theorem cos_le_cos_angle (h : angle x y ≤ |t|) (ht : |t| ≤ π) : cos t ≤ cos (angle x y) :=
  cos_abs t ▸ cos_le_cos_of_nonneg_of_le_pi (angle_nonneg x y) ht h

theorem cos_angle_le_cos (h : |t| ≤ angle x y) : cos (angle x y) ≤ cos t :=
  cos_abs t ▸ cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (angle_le_pi x y) h

/-- Induction along a shortest path from `x`. -/
theorem angle_induction {motive : L.Point → Prop} (h : angle x z < π) (base : motive x)
    (step : ∀ y z, SameEdge y z → angle x z = angle x y + |y.θ - z.θ| → motive y → motive z) : motive z := by
  suffices ∀ {z ℓ}, Path x z ℓ → ℓ ≤ angle x z → motive z from this (path_angle h) le_rfl
  intro z ℓ p short
  induction p with
  | nil => exact base
  | @snoc y z _ _ p near le ih =>
    have := p.angle_le
    have := near.path.angle_le
    have := angle_triangle x y z
    exact step y z near (by linarith) (ih (by linarith))

/-! ## Wrappings -/

/-- Read modulo `2π`, the map `ρ` keeps all angles from `c` and increases no angle. -/
structure IsWrapping (c : L.Point) (ρ : L.Point → ℝ) : Prop where
  keeps : ∀ w, cos (angle w c) = cos (ρ w - ρ c)
  shrinks : ∀ w w', cos (angle w w') ≤ cos (ρ w - ρ w')

theorem IsWrapping.reflect {c : L.Point} {ρ} (h : IsWrapping c ρ) (t : ℝ) : IsWrapping c fun w => t - ρ w := by
  have (a b : ℝ) : cos (t - a - (t - b)) = cos (a - b) := by rw [← cos_neg]; congr 1; ring
  exact ⟨by simpa only [this] using h.keeps, by simpa only [this] using h.shrinks⟩

/-- The wrapping that ignores the difference between left and right. -/
theorem isWrapping_angle (c : L.Point) : IsWrapping c (angle c) where
  keeps w := by rw [angle_self, sub_zero, angle_comm]
  shrinks w w' := cos_angle_le_cos <| abs_le.2
    ⟨by linarith [angle_triangle c w w'], by linarith [angle_triangle c w' w, angle_comm w w']⟩

theorem isWrapping_position (c : L.Point) : IsWrapping c (position c) where
  keeps w := by rw [position_self, sub_zero, angle_comm, angle, cos_abs]
  shrinks w w' := by
    obtain far | close := (angle_le_pi w w').eq_or_lt
    · rw [far, cos_pi]; exact neg_one_le_cos _
    have short := (path_angle close).dist_position_le c
    rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at short
    exact (cos_angle_le_cos short).trans_eq (cos_sub_int_mul_two_pi ..)

/-- The piece `w₁w₂` of an edge that a shortest path from `y` to `z` runs along at time `t`. -/
theorem exists_piece (close : angle y z < π) (h₀ : 0 ≤ t) : t < angle y z →
    ∃ w₁ w₂, SameEdge w₁ w₂ ∧ angle y w₂ = angle y w₁ + |w₁.θ - w₂.θ| ∧
      angle y w₁ ≤ t ∧ t < angle y w₂ ∧ angle y w₂ + angle w₂ z ≤ angle y z := by
  apply angle_induction close
  · intro h; exact (h.not_ge (by simpa using h₀)).elim
  intro w z near sum ih h
  obtain before | after := lt_or_ge t (angle y w)
  · obtain ⟨w₁, w₂, near', h₁, h₂, h₃, h₄⟩ := ih before
    exact ⟨w₁, w₂, near', h₁, h₂, h₃, by linarith [angle_triangle w₂ w z, near.path.angle_le]⟩
  · exact ⟨w, z, near, sum, after, h, by simp⟩

/-- Seen from a point of a shortest path, its two ends are on opposite sides. -/
theorem exists_opposite (close : angle y z < π) (h₀ : 0 ≤ t) (h : t < angle y z) : ∃ c : L.Point,
    position c y = t ∧ position c z = t - angle y z ∨ position c y = -t ∧ position c z = angle y z - t := by
  obtain ⟨w₁, w₂, near, sum, h₁, h₂, h₃⟩ := exists_piece close h₀ h
  have ⟨ha, hb⟩ : w₁.a = w₂.a ∧ w₁.b = w₂.b := by
    rcases near with same | ⟨-, e₁, e₂⟩ | ⟨-, e₁, e₂⟩
    exacts [same, by simp [e₁, e₂] at sum; linarith, by simp [e₁, e₂] at sum; linarith]
  -- From `w₁` to `w₂` the point `y` recedes and `z` approaches, both at full speed.
  have := angle_triangle y w₁ z
  have := angle_triangle w₁ w₂ z
  have := near.path.angle_le
  have := angle_nonneg w₂ z
  have := angle_nonneg y w₁
  have z₁ : angle w₁ z = angle w₂ z + |w₁.θ - w₂.θ| := by linarith
  have z₂ : angle y z = angle y w₂ + angle w₂ z := by linarith
  have behind (c : L.Point) (ha' : c.a = w₁.a) (hb' : c.b = w₁.b) (le : |w₁.θ - c.θ| ≤ |w₁.θ - w₂.θ|) :=
    position_shift (w := y) ha' hb' (by rw [← angle, angle_comm]; linarith)
  have ahead (c : L.Point) (ha' : c.a = w₂.a) (hb' : c.b = w₂.b) (le : |w₂.θ - c.θ| ≤ |w₁.θ - w₂.θ|) :=
    position_shift (w := z) ha' hb' (by rw [← angle]; linarith)
  have y₂ := behind w₂ ha.symm hb.symm le_rfl
  have z₃ := ahead w₁ ha hb (abs_sub_comm _ _).le
  -- So `y` is behind and `z` is ahead of the point that is reached at time `t`.
  obtain ⟨θ, mem, hθ₁, hθ₂⟩ : ∃ θ, (0 ≤ θ ∧ θ ≤ L.α) ∧ |w₁.θ - θ| = t - angle y w₁ ∧ |w₂.θ - θ| = angle y w₂ - t := by
    have := w₁.θ_mem
    have := w₂.θ_mem
    obtain le | le := le_total w₁.θ w₂.θ
    exacts [⟨w₁.θ + (t - angle y w₁), by grind⟩, ⟨w₁.θ - (t - angle y w₁), by grind⟩]
  let c : L.Point := { w₁ with θ, θ_mem := mem }
  refine ⟨c, ?_⟩
  rw [behind c rfl rfl (hθ₁.trans_le (by linarith)), ahead c ha hb (hθ₂.trans_le (by linarith)), z₂]
  simp only [c, angle_comm y] at sum h₁ h₂ hθ₁ hθ₂ ⊢
  simp only [angle] at sum h₁ h₂ hθ₁ hθ₂ z₁ ⊢
  clear * - sum h₁ h₂ hθ₁ hθ₂ z₁ y₂ z₃
  obtain le | le := le_total w₁.θ w₂.θ
  exacts [.inr (by grind), .inl (by grind)]

/-- **Shortest paths can be laid flat.** At time `t` on the way from `y` to `z` there is a point with a wrapping that
keeps the angle between `y` and `z` as well. If that angle is `π`, the time must be at one of the two ends. -/
theorem exists_isWrapping (h₀ : 0 ≤ t) (h₁ : t ≤ angle y z) (h : t = 0 ∨ t = angle y z ∨ angle y z < π) :
    ∃ c ρ, IsWrapping c ρ ∧ ρ y = 0 ∧ ρ c = t ∧ ρ z = angle y z := by
  obtain rfl | pos := h₀.eq_or_lt
  · exact ⟨y, _, isWrapping_angle y, by simp⟩
  obtain rfl | lt := h₁.eq_or_lt
  · exact ⟨z, _, (isWrapping_angle z).reflect (angle y z), by simp [angle_comm y z]⟩
  obtain ⟨c, ⟨hy, hz⟩ | ⟨hy, hz⟩⟩ := exists_opposite ((h.resolve_left pos.ne').resolve_left lt.ne) h₀ lt
  · exact ⟨c, _, (isWrapping_position c).reflect t, by simp [hy, hz]⟩
  · exact ⟨c, _, ((isWrapping_position c).reflect 0).reflect t, by simp [hy, hz]⟩

end HyperbolicNonsofic.Link
