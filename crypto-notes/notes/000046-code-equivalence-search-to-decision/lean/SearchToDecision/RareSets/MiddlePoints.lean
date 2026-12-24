import SearchToDecision.Analysis.Gowers

/-!
# The middle points of two steps

Two steps of width `m` lead from `x` to some `y`, and there are other ways to get there in two steps. We exhibit one *middle
point* for each field element. The steps from `x` to the middle points form a uniformly random line in the vector space of
steps, and so do the steps from `y` to them. Hence any two middle points are independent neighbors of `x`, and where a
function is Gowers-uniform it cannot tell three of them from independent neighbors. This is inequality (11.1) of the paper.
-/

noncomputable section
namespace SearchToDecision
namespace RareSets

/-! ## Random lines -/

section
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [Finite G] {c d e : F}

/-- Two points of a random line are independent. -/
theorem mean_two_points (hcd : c ≠ d) (Φ : G → G → ℝ) :
    𝔼 ℓ : G × G, Φ (ℓ.1 + c • ℓ.2) (ℓ.1 + d • ℓ.2) = 𝔼 s : G, 𝔼 t : G, Φ s t := by
  let through (p : G × G) : G × G := (p.1 - c • (d - c)⁻¹ • (p.2 - p.1), (d - c)⁻¹ • (p.2 - p.1))
  have determined (ℓ : G × G) : through (ℓ.1 + c • ℓ.2, ℓ.1 + d • ℓ.2) = ℓ := by
    simp [through, ← sub_smul, sub_ne_zero.2 hcd.symm]
  exact (mean_of_leftInverse _ through determined fun p => Φ p.1 p.2).trans (ex_unif_pair _)

/-- A function of small Gowers norm at one point of a random line is uncorrelated with functions of two other points. -/
theorem pow_four_three_points_le (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) (φ : G → ℝ) {g h : G → ℝ} (hg : ∀ u, |g u| ≤ 1)
    (hh : ∀ v, |h v| ≤ 1) : (𝔼 ℓ : G × G, φ (ℓ.1 + c • ℓ.2) * g (ℓ.1 + d • ℓ.2) * h (ℓ.1 + e • ℓ.2)) ^ 4 ≤ gowers φ := by
  -- The first point is a combination of the other two, with nonzero coefficients.
  obtain ⟨a, b, ha, hb, combination⟩ : ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ ∀ u w : G, a • (u + d • w) + b • (u + e • w) = u + c • w :=
    ⟨(e - c) / (e - d), (c - d) / (e - d), by grind, by grind, fun u w => by match_scalars <;> grind⟩
  have rescale {a : F} (ha : a ≠ 0) (f : G → ℝ) : 𝔼 s : G, f (a • s) = 𝔼 s, f s :=
    mean_of_leftInverse _ (a⁻¹ • ·) (inv_smul_smul₀ ha) f
  refine le_of_eq_of_le (congrArg (· ^ 4) ?_) (pow_four_le_gowers φ (fun u => hg (a⁻¹ • u)) fun v => hh (b⁻¹ • v))
  calc _ = 𝔼 s : G, 𝔼 t : G, φ (a • s + b • t) * g s * h t := by
        simpa only [combination] using mean_two_points hde fun s t => φ (a • s + b • t) * g s * h t
    _ = 𝔼 u : G, 𝔼 v : G, φ (u + v) * g (a⁻¹ • u) * h (b⁻¹ • v) := by
        refine .trans (Law.ex_congr _ fun s => ?_) (rescale ha fun u => 𝔼 v : G, φ (u + v) * g (a⁻¹ • u) * h (b⁻¹ • v))
        simpa only [inv_smul_smul₀ ha, inv_smul_smul₀ hb] using rescale hb fun v => φ (a • s + v) * g s * h (b⁻¹ • v)

end

/-! ## Middle points -/

variable {F ρ ι : Type} [Field F] {m : ℕ}

variable (F ρ ι m) in
/-- A step `(D, B)` of width `m`. -/
abbrev Move : Type := Matrix ρ (Fin m) F × Matrix (Fin m) ι F

variable (F ρ ι m) in
/-- A line of steps, given by a point and a direction. -/
abbrev Line : Type := Move F ρ ι m × Move F ρ ι m

/-- Where the step `s` leads from `x`. -/
def move (x : Matrix ρ ι F) (s : Move F ρ ι m) : Matrix ρ ι F := x + s.1 * s.2

/-- The middle point that belongs to the field element `c`. -/
def middle (x : Matrix ρ ι F) (ℓ : Line F ρ ι m) (c : F) : Matrix ρ ι F := move x (ℓ.1 + c • ℓ.2)

/-- The common neighbor `y` of the middle points, two steps away from `x`. -/
def far (x : Matrix ρ ι F) (ℓ : Line F ρ ι m) : Matrix ρ ι F := move (move x ℓ.1) (ℓ.2 + (ℓ.1.1, -ℓ.1.2))

/-- The steps from the far end to the middle points form a parallel line. -/
theorem middle_far (x : Matrix ρ ι F) (ℓ : Line F ρ ι m) : middle (far x ℓ) (ℓ.1 + (ℓ.2.1, -ℓ.2.2), ℓ.2) = middle x ℓ := by
  funext c
  obtain ⟨⟨D, B⟩, D', B'⟩ := ℓ
  show x + D * B + (D' + D) * (B' + -B) + (D + D' + c • D') * (B + -B' + c • B') = x + (D + c • D') * (B + c • B')
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul]
  module

variable [Fintype F] [Fintype ρ] [Fintype ι] {c d e : F}

theorem T_eq_move (m : ℕ) (f : Matrix ρ ι F → ℝ) (x : Matrix ρ ι F) : T m f x = 𝔼 s : Move F ρ ι m, f (move x s) :=
  (ex_unif_pair fun s : Move F ρ ι m => f (move x s)).symm

/-- The path from `x` through a middle point to the far end consists of two independent steps. -/
theorem mean_two_steps (Φ : Matrix ρ ι F → Matrix ρ ι F → ℝ) (x : Matrix ρ ι F) :
    𝔼 ℓ : Line F ρ ι m, Φ (middle x ℓ 0) (far x ℓ) = T m (fun z => T m (Φ z) z) x := by
  rw [ex_unif_pair, T_eq_move]
  refine Law.ex_congr _ fun s => ?_
  simp only [middle, far, zero_smul, add_zero, T_eq_move]
  exact mean_add_right (s.1, -s.2) fun t : Move F ρ ι m => Φ (move x s) (move (move x s) t)

/-- For a uniform starting point, the middle points look the same from both ends. -/
theorem mean_reverse (Φ : Matrix ρ ι F → (F → Matrix ρ ι F) → ℝ) :
    𝔼 x : Matrix ρ ι F, 𝔼 ℓ : Line F ρ ι m, Φ (far x ℓ) (middle x ℓ) =
      𝔼 y : Matrix ρ ι F, 𝔼 ℓ : Line F ρ ι m, Φ y (middle y ℓ) := by
  refine (Law.ex_comm ..).trans (.trans ?_ (Law.ex_comm ..))
  refine .trans (Law.ex_congr _ fun ℓ => ?_) (mean_of_leftInverse (fun ℓ : Line F ρ ι m => (ℓ.1 + (ℓ.2.1, -ℓ.2.2), ℓ.2))
    (fun ℓ => (ℓ.1 - (ℓ.2.1, -ℓ.2.2), ℓ.2)) (fun ℓ => Prod.ext (add_sub_cancel_right ..) rfl) _)
  refine .trans (Law.ex_congr _ fun x => ?_) (mean_add_right (far 0 ℓ) _)
  have translate : x + far 0 ℓ = far x ℓ := by simp only [far, move, zero_add, add_assoc]
  simp only [translate, middle_far]

/-- Two middle points are independent neighbors of `x`. -/
theorem mean_two_middles (hcd : c ≠ d) (f g : Matrix ρ ι F → ℝ) (x : Matrix ρ ι F) :
    𝔼 ℓ : Line F ρ ι m, f (middle x ℓ c) * g (middle x ℓ d) = T m f x * T m g x := by
  refine (mean_two_points hcd fun s t : Move F ρ ι m => f (move x s) * g (move x t)).trans ?_
  simp only [T_eq_move, Law.ex_const_mul, Law.ex_mul_const]

/-- **Inequality (11.1).** If `f` is Gowers-uniform at `x`, three middle points behave like independent neighbors of `x`. -/
theorem mean_three_middles (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) {f g h : Matrix ρ ι F → ℝ} {x : Matrix ρ ι F} {θ : ℝ}
    (hθ : 0 ≤ θ) (uniform : UniformAt θ m f x) (hg : ∀ z, |g z| ≤ 1) (hh : ∀ z, |h z| ≤ 1) :
    |(𝔼 ℓ : Line F ρ ι m, f (middle x ℓ c) * g (middle x ℓ d) * h (middle x ℓ e)) - T m f x * T m g x * T m h x| ≤ θ := by
  have small : (𝔼 ℓ : Line F ρ ι m, (f (middle x ℓ c) - T m f x) * g (middle x ℓ d) * h (middle x ℓ e)) ^ 4 ≤ θ ^ 4 :=
    (pow_four_three_points_le hcd hce hde (fun s : Move F ρ ι m => f (move x s) - T m f x) (fun s => hg (move x s))
      fun s => hh (move x s)).trans uniform
  simp only [sub_mul, Law.ex_sub, mul_assoc (T m f x), Law.ex_const_mul, mean_two_middles hde] at small
  rwa [mul_assoc, ← pow_le_pow_iff_left₀ (abs_nonneg _) hθ four_ne_zero, Even.pow_abs (by decide)]

end RareSets

end SearchToDecision
