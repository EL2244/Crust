import CollisionMemory.Short.Weights

/-!
# Choosing the weights

The real rates lie `μ` above and below the natural one. A query then raises the weight `γ` on each particle by
`ε = 8 (Im θ)² / μ`, and costs about `2μ + 2ν (μ² + γ²)/μ`. The rest of this file is the tracking of smaller terms: `x` is
`|Im θ|` with some room to spare, and `κ` moves by a tiny amount at each query.
-/

noncomputable section
namespace CollisionMemory.Short
open ComplexConjugate

/-- The relations between the small numbers. -/
structure Scales (θ : ℂ) (x μ ε η : ℝ) : Prop where
  θ_pos : 0 < ‖θ‖
  θ_le : 17 * ‖θ‖ ^ 2 ≤ μ
  μ_le : μ ≤ 0.00018
  le_x : |θ.im| + 5 * (‖θ‖ * μ) ≤ x
  ε_nonneg : 0 ≤ ε
  le_ε : 8 * x ^ 2 ≤ ε * μ
  η_nonneg : 0 ≤ η
  le_η : 2.001 * (‖θ‖ * x) ≤ η * μ
  η_le : η ≤ 0.001

variable {θ : ℂ} {x μ ε η γ : ℝ}

theorem Scales.μ_pos (h : Scales θ x μ ε η) : 0 < μ := by linarith [h.θ_le, pow_pos h.θ_pos 2]

theorem Scales.small (h : Scales θ x μ ε η) : ‖θ‖ ^ 2 ≤ 1 / 3 := by linarith [h.θ_le, h.μ_le]

/-- Completing one square changes the weight by at most `ε/2`, and hardly changes `κ`. -/
theorem Scales.tilt_bounds (h : Scales θ x μ ε η) (γ_nonneg : 0 ≤ γ) (γ_le : γ ≤ 2.56 * μ) {r p g : ℝ}
    (hr : r * ‖θ‖ ^ 2 = 1 + γ) (hg : |gap θ r p| = g) (le_g : μ ≤ g) (g_le : g ≤ 4 * μ) :
    ‖θ‖ ^ 2 * (‖tilt θ r p‖ ^ 2 / g) ≤ ε / 2 ∧ ‖hit θ * (tilt θ r p / gap θ r p)‖ ≤ η := by
  have ρ_pos := h.θ_pos
  have g_pos := h.μ_pos.trans_le le_g
  have r_nonneg : 0 ≤ r := by rw [eq_div_of_mul_eq (by positivity) hr]; positivity
  have bound : ‖θ‖ * ‖tilt θ r p‖ ≤ 2 * x := calc
    _ ≤ ‖θ‖ * (g + r * (‖θ‖ * (2 * |θ.im|) + 12 * (‖θ‖ ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hg ▸ norm_tilt_le h.small r_nonneg p) ρ_pos.le
    _ = ‖θ‖ * g + (1 + γ) * (2 * |θ.im| + 12 * ‖θ‖ ^ 3) := by rw [← hr]; ring
    _ ≤ _ := by
      linarith [h.le_x, mul_le_mul_of_nonneg_left g_le ρ_pos.le, mul_le_mul_of_nonneg_left h.θ_le ρ_pos.le,
        mul_le_mul (Complex.abs_im_le_norm θ) γ_le γ_nonneg ρ_pos.le, pow_pos ρ_pos 3,
        mul_le_mul_of_nonneg_left (show γ ≤ 0.1 by linarith [h.μ_le]) (pow_pos ρ_pos 3).le]
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ g_pos]
    linarith [pow_le_pow_left₀ (by positivity) bound 2, h.le_ε, mul_le_mul_of_nonneg_left le_g h.ε_nonneg]
  · have hit_le : ‖hit θ‖ ≤ 1.0005 * ‖θ‖ ^ 2 := by
      linarith [norm_sub_norm_le (hit θ) (θ ^ 2), norm_hit_sub h.small, norm_pow θ 2,
        mul_le_mul_of_nonneg_left (show ‖θ‖ ^ 2 ≤ 0.0005 by linarith [h.θ_le, h.μ_le]) (sq_nonneg ‖θ‖)]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, hg, ← mul_div_assoc, div_le_iff₀ g_pos]
    linarith [mul_le_mul_of_nonneg_right hit_le (norm_nonneg (tilt θ r p)), mul_le_mul_of_nonneg_left bound ρ_pos.le,
      h.le_η, mul_le_mul_of_nonneg_left le_g h.η_nonneg]

/-- The linear equation for the next `κ` has a solution close to the present one. -/
theorem exists_κ {a w w' κ p p' : ℂ} {B : ℝ} (hw : ‖a * w‖ ≤ η) (hw' : ‖a * w'‖ ≤ η) (small : η ≤ 0.001)
    (hp : ‖p - κ * a‖ ≤ B) (hp' : ‖p' - κ * a‖ ≤ B) :
    ∃ κ', κ + (p - κ * a) * w = κ' + (p' - κ' * a) * w' ∧ ‖κ' * a - κ * a‖ ≤ 2.01 * (B * η) := by
  have large : 0.999 ≤ ‖1 - a * w'‖ := by linarith [norm_sub_norm_le 1 (a * w'), norm_one (α := ℂ)]
  have ne : 1 - a * w' ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨κ + ((p - κ * a) * w - (p' - κ * a) * w') / (1 - a * w'), ?_, ?_⟩
  · linear_combination -div_mul_cancel₀ ((p - κ * a) * w - (p' - κ * a) * w') ne
  have B_nonneg := (norm_nonneg _).trans hp
  have nonneg := mul_nonneg B_nonneg ((norm_nonneg _).trans hw)
  rw [show (κ + ((p - κ * a) * w - (p' - κ * a) * w') / (1 - a * w')) * a - κ * a =
    ((p - κ * a) * (a * w) - (p' - κ * a) * (a * w')) / (1 - a * w') by ring, norm_div, div_le_iff₀ (by linarith)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul (p - κ * a), norm_mul (p' - κ * a)]
  linarith [mul_le_mul hp hw (norm_nonneg _) B_nonneg, mul_le_mul hp' hw' (norm_nonneg _) B_nonneg,
    mul_le_mul_of_nonneg_left large nonneg]

/-- The two drifts are `γ ± μ`, up to an error `e`. -/
theorem drifts_le {z z' : ℂ} {e : ℝ} (γ_nonneg : 0 ≤ γ) (γ_le : γ ≤ 2.56 * μ) (e_le : e ≤ 0.8 * μ)
    (hz : ‖z - (γ + μ : ℝ)‖ ≤ e) (hz' : ‖z' - (γ + -μ : ℝ)‖ ≤ e) :
    ‖z‖ ^ 2 + ‖z'‖ ^ 2 ≤ 2 * γ ^ 2 + (2 * μ + 16 * e) * μ := by
  have e_nonneg := (norm_nonneg _).trans hz
  have one {z : ℂ} {c : ℝ} (near : ‖z - c‖ ≤ e) (le : |c| ≤ 3.56 * μ) : ‖z‖ ^ 2 ≤ c ^ 2 + 8 * (e * μ) := by
    have triangle := norm_sub_norm_le z c
    rw [Complex.norm_real, Real.norm_eq_abs] at triangle
    linarith [pow_le_pow_left₀ (norm_nonneg z) (show ‖z‖ ≤ |c| + e by linarith) 2, sq_abs c, sq_nonneg e,
      mul_le_mul_of_nonneg_left le e_nonneg, mul_le_mul_of_nonneg_left e_le e_nonneg]
  linarith [one hz (abs_le.2 ⟨by linarith, by linarith⟩), one hz' (abs_le.2 ⟨by linarith, by linarith⟩)]

theorem Scales.step (h : Scales θ x μ ε η) (γ_nonneg : 0 ≤ γ) (γ_le : γ + ε ≤ 2.56 * μ) {κ : ℂ} {δ : ℝ}
    (near : ‖κ * hit θ - 1‖ ≤ δ) (δ_le : δ + 9 * (η * μ) ≤ ‖θ‖ ^ 2 + 0.002 * μ) :
    ∃ κ', ‖κ' * hit θ - 1‖ ≤ δ + 9 * (η * μ) ∧
      Step θ ((1 + γ) / ‖θ‖ ^ 2) κ ((1 + (γ + ε)) / ‖θ‖ ^ 2) κ' (2.372 * μ + 38 * ‖θ‖ ^ 2 + 0.365 * (γ ^ 2 / μ)) := by
  have sq_pos := pow_pos h.θ_pos 2
  have μ_pos := h.μ_pos
  have θ_le := h.θ_le
  have μ_le := h.μ_le
  have ε_nonneg := h.ε_nonneg
  have hr := div_mul_cancel₀ (1 + γ) sq_pos.ne'
  have hr' := div_mul_cancel₀ (1 + (γ + ε)) sq_pos.ne'
  generalize (1 + γ) / ‖θ‖ ^ 2 = r at hr ⊢
  generalize (1 + (γ + ε)) / ‖θ‖ ^ 2 = r' at hr' ⊢
  -- The natural rate `r * hitNorm θ` is close to `1 + γ`.
  obtain ⟨b, hb⟩ : ∃ b, hitNorm θ = ‖θ‖ ^ 2 + b * ‖θ‖ ^ 2 :=
    ⟨(hitNorm θ - ‖θ‖ ^ 2) / ‖θ‖ ^ 2, by rw [div_mul_cancel₀ _ sq_pos.ne']; ring⟩
  have b_le : |b| ≤ 11 * ‖θ‖ ^ 2 := by
    have := abs_hitNorm_sub h.small
    rw [hb, add_sub_cancel_left, abs_mul, abs_of_pos sq_pos] at this
    exact le_of_mul_le_mul_right (by linarith) sq_pos
  have natural : |r * hitNorm θ - (1 + γ)| ≤ 12 * ‖θ‖ ^ 2 := by
    rw [show r * hitNorm θ - (1 + γ) = (1 + γ) * b by rw [hb, ← hr]; ring, abs_mul, abs_of_nonneg (by linarith)]
    linarith [mul_le_mul_of_nonneg_right (show γ ≤ 0.01 by linarith) (abs_nonneg b)]
  obtain ⟨le_natural, natural_le⟩ := abs_le.1 natural
  have gap_high : gap θ r (r * hitNorm θ + μ) = μ := add_sub_cancel_left _ _
  have gap_low : μ ≤ -gap θ r' (r * hitNorm θ + -μ) ∧ -gap θ r' (r * hitNorm θ + -μ) ≤ 4 * μ := by
    rw [show -gap θ r' (r * hitNorm θ + -μ) = μ + ε + ε * b by rw [gap, hb]; linear_combination (1 + b) * (hr' - hr)]
    obtain ⟨lower, upper⟩ := abs_le.1 (show |b| ≤ 0.1 by linarith)
    constructor <;> linarith [mul_le_mul_of_nonneg_left lower ε_nonneg, mul_le_mul_of_nonneg_left upper ε_nonneg]
  have drift_near (κ : ℂ) (s : ℝ) (near : ‖κ * hit θ - 1‖ ≤ ‖θ‖ ^ 2 + 0.002 * μ) :
      ‖drift θ κ (r * hitNorm θ + s) - (γ + s : ℝ)‖ ≤ 13 * ‖θ‖ ^ 2 + 0.002 * μ := by
    rw [show drift θ κ (r * hitNorm θ + s) - (γ + s : ℝ) = (r * hitNorm θ - (1 + γ) : ℝ) - (κ * hit θ - 1) by
      rw [drift]; push_cast; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have near₀ : ‖κ * hit θ - 1‖ ≤ ‖θ‖ ^ 2 + 0.002 * μ := by linarith [mul_nonneg h.η_nonneg μ_pos.le]
  have drift_le (s : ℝ) (lower : -μ ≤ s) (upper : s ≤ μ) : ‖drift θ κ (r * hitNorm θ + s)‖ ≤ 4.4 * μ := by
    have := (norm_sub_norm_le _ _).trans (drift_near κ s near₀)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith [show |γ + s| ≤ 3.56 * μ from abs_le.2 ⟨by linarith, by linarith⟩]
  obtain ⟨up, w_up⟩ := h.tilt_bounds γ_nonneg (by linarith) hr (p := r * hitNorm θ + μ)
    (by rw [gap_high, abs_of_pos μ_pos]) le_rfl (by linarith)
  obtain ⟨down, w_down⟩ := h.tilt_bounds (by linarith) γ_le hr' (abs_of_neg (by linarith [gap_low.1])) gap_low.1 gap_low.2
  obtain ⟨κ', solves, close⟩ := exists_κ w_up w_down h.η_le (drift_le μ (by linarith) le_rfl)
    (drift_le (-μ) le_rfl (by linarith))
  have near' : ‖κ' * hit θ - 1‖ ≤ δ + 9 * (η * μ) := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (κ' * hit θ) (κ * hit θ) 1, mul_nonneg h.η_nonneg μ_pos.le]
  refine ⟨κ', near', r * hitNorm θ + -μ, r * hitNorm θ + μ, by linarith, by linarith, ?_, by rwa [gap_high],
    by linarith [gap_low.1], ?_, solves, ?_⟩
  · linarith [show 2 ≤ r from le_of_mul_le_mul_right (by linarith) sq_pos]
  · rw [newR, newR, gap_high]
    rw [div_neg] at down
    exact le_of_mul_le_mul_right (by linarith only [up, down, hr, hr']) sq_pos
  · have ratio : (r * hitNorm θ + μ) / (r * hitNorm θ + -μ) ≤ 1 + 2.001 * μ := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left (show 0.9996 ≤ r * hitNorm θ + -μ by linarith) μ_pos.le]
    have drifts := div_le_div_of_nonneg_right (drifts_le γ_nonneg (by linarith) (by linarith) (drift_near κ μ near₀)
      (drift_near κ' (-μ) (near'.trans δ_le))) μ_pos.le
    rw [add_div, add_div, mul_div_cancel_right₀ _ μ_pos.ne', mul_div_assoc] at drifts
    rw [gap_high]
    linarith only [ratio, drifts, μ_pos, sq_pos,
      div_le_div_of_nonneg_left (sq_nonneg ‖drift θ κ' (r * hitNorm θ + -μ)‖) μ_pos gap_low.1]

end CollisionMemory.Short
