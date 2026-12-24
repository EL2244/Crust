import EKEX.Masks.Layers

/-! # A function that is sometimes small and changes slowly is small

The second half of the argument is about a function `Θ` of the base. Two shortenings of one code have nearly the same value of
`Θ`, or else we could tell them apart. They are also far from perfectly correlated, so `Θ` cannot vary much. -/

noncomputable section
namespace EKEX.Masks
variable {α β : Type} {μ : Law α} {ν : Law β} {Θ : α → ℝ} {Δ : β → ℝ} {κ q q' y y' ω m B : ℝ}

/-- The steps `2 Δ` bound the variance of every function of `Θ` that has values in [0, 1] and slope at most `1 / 2X`. -/
def Controls (ν : Law β) (Δ : β → ℝ) (κ : ℝ) (μ : Law α) (Θ : α → ℝ) : Prop :=
  ∀ X > 0, ∀ χ : ℝ → ℝ, (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) → (∀ s t, 2 * X * |χ s - χ t| ≤ |s - t|) →
    (2 * κ * (μ.variance fun a => χ (Θ a)) - 1 / 2 ^ 100) * X ^ 2 ≤ ν.ex fun b => min |Δ b| X ^ 2

/-- The function that rises from 0 at `m` to 1 at `m + w`. -/
def ramp (m w t : ℝ) : ℝ := min (max (t - m) 0) w / w

theorem ramp_mem {w : ℝ} (pos : 0 < w) (t : ℝ) : 0 ≤ ramp m w t ∧ ramp m w t ≤ 1 :=
  ⟨div_nonneg (le_min (le_max_right _ _) pos.le) pos.le, (div_le_one pos).2 (min_le_right _ _)⟩

theorem ramp_slope {w : ℝ} (pos : 0 < w) (s t : ℝ) : 2 * (w / 2) * |ramp m w s - ramp m w t| ≤ |s - t| := by
  rw [ramp, ramp, ← sub_div, abs_div, abs_of_pos pos, mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ pos.ne']
  exact (abs_min_sub_min_le_max ..).trans (by simpa using abs_max_sub_max_le_abs (s - m) (t - m) 0)

/-- If `Θ` is sometimes below `m`, then seven eighths of it are not far above `m`. -/
theorem Controls.quantile (controls : Controls ν Δ κ μ Θ) (small : SmallOrRare ν Δ q y) (low : ω ≤ μ.pr fun a => Θ a < m)
    {ε : ℝ} (κ0 : 0 ≤ κ) (ω0 : 0 ≤ ω) (ω1 : ω ≤ 1 / 1000) (q0 : 1 / 2 ^ 60 ≤ q) (q1 : q ≤ 1.97 * κ * ω) (ε0 : 0 < ε)
    (loss : 4 * y ^ 2 < q * ε ^ 2) : (μ.pr fun a => m + ε < Θ a) ≤ 1 / 8 := by
  classical
  refine not_lt.1 fun high => ?_
  have spread : 0.99 * ω ≤ μ.variance fun a => ramp m ε (Θ a) := by
    rw [Law.variance]
    generalize (μ.ex fun a => ramp m ε (Θ a)) = x
    calc 0.99 * ω ≤ ω * x ^ 2 + 1 / 8 * (1 - x) ^ 2 := by
          nlinarith only [mul_nonneg ω0 (sq_nonneg (126 * x - 125)), mul_nonneg (sub_nonneg.2 ω1) (sq_nonneg (1 - x)), ω0]
      _ ≤ (μ.pr fun a => Θ a < m) * x ^ 2 + (μ.pr fun a => m + ε < Θ a) * (1 - x) ^ 2 := by gcongr
      _ ≤ _ := by
        rw [Law.pr_eq, Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_mul_const, ← Law.ex_add]
        refine μ.ex_mono fun a => ?_
        split_ifs with below above above
        · linarith
        · rw [ramp, max_eq_right (by linarith), min_eq_left ε0.le]; simp
        · rw [ramp, min_eq_right (le_max_of_le_left (by linarith)), div_self ε0.ne']; simp
        · simpa using sq_nonneg _
  have frequent : q * (ε / 2) ^ 2 ≤ ν.ex fun b => min |Δ b| (ε / 2) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left spread κ0]) (sq_nonneg _))
      (controls (ε / 2) (by positivity) (ramp m ε) (ramp_mem ε0) (ramp_slope ε0))
  linarith [small (ε / 2) (by positivity) frequent]

/-- The excess of `Θ` over such a bound is small or rare if the steps are. -/
theorem Controls.excess (controls : Controls ν Δ κ μ Θ) (small : SmallOrRare ν Δ q' y') (rare : (μ.pr fun a => m < Θ a) ≤ 1 / 8)
    (κ0 : 0 < κ) (q0 : 1 / 2 ^ 60 ≤ q') (q1 : q' ≤ 1.74 * κ * q) (loss : 4 * y' ^ 2 ≤ 1.74 * κ * y ^ 2) :
    SmallOrRare μ (fun a => max (Θ a - m) 0) q y := by
  classical
  intro X X0 frequent
  rcases (show 0 ≤ X from X0).eq_or_lt with rfl | pos
  · simpa using sq_nonneg y
  have scaled : (μ.ex fun a => min |max (Θ a - m) 0| X ^ 2) = (μ.ex fun a => ramp m X (Θ a) ^ 2) * X ^ 2 := by
    rw [← Law.ex_mul_const]
    exact μ.ex_congr fun a => by rw [abs_of_nonneg (le_max_right _ _), ramp]; field_simp
  rw [scaled] at frequent ⊢
  have often := le_of_mul_le_mul_right frequent (by positivity)
  have spread : 7 / 8 * (μ.ex fun a => ramp m X (Θ a) ^ 2) ≤ μ.variance fun a => ramp m X (Θ a) := by
    have schwarz := μ.ex_mul_sq_le (fun a => if m < Θ a then 1 else 0) fun a => ramp m X (Θ a)
    rw [μ.ex_congr (ψ := fun a => ramp m X (Θ a)) fun a => by
        split_ifs with h
        · exact one_mul _
        · rw [zero_mul, ramp, max_eq_right (by linarith), min_eq_left X0, zero_div],
      μ.ex_congr (φ := fun a => (if m < Θ a then (1 : ℝ) else 0) ^ 2) (ψ := fun a => if m < Θ a then 1 else 0)
        fun a => by split_ifs <;> norm_num, ← Law.pr_eq] at schwarz
    rw [Law.variance_eq]
    linarith [mul_le_mul_of_nonneg_right rare (μ.ex_nonneg _ fun a => sq_nonneg (ramp m X (Θ a)))]
  have often' := mul_le_mul_of_nonneg_left often κ0.le
  have steps : 1.74 * κ * (μ.ex fun a => ramp m X (Θ a) ^ 2) * (X / 2) ^ 2 ≤ ν.ex fun b => min |Δ b| (X / 2) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left spread κ0.le]) (sq_nonneg _))
      (controls (X / 2) (by positivity) (ramp m X) (ramp_mem pos) (ramp_slope pos))
  have bound := small (X / 2) (by positivity) (le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) steps)
  exact le_of_mul_le_mul_left (a := κ) (by linarith) κ0

/-- **The second half of the argument.** -/
theorem Controls.ex_le (controls : Controls ν Δ κ μ Θ) (rare : (μ.pr fun a => m < Θ a) ≤ 1 / 8) (κ0 : 0 < κ) (m0 : 0 ≤ m)
    (B0 : 0 ≤ B) (bound : ∀ a, Θ a ≤ B) {P : ℝ → ℝ → Prop} {ε : ℝ} (small : ∀ q y, P q y → SmallOrRare ν Δ q y)
    (layers : Layers (fun q y => ∃ q' y', P q' y' ∧ 1 / 2 ^ 60 ≤ q' ∧ q' ≤ 1.74 * κ * q ∧ 4 * y' ^ 2 ≤ 1.74 * κ * y ^ 2) (1 / 8) q ε) :
    μ.ex Θ ≤ m + (q * B + ε) := by
  have above := (layers.mostlySmall fun q y ⟨q', y', holds, q0, q1, loss⟩ =>
    controls.excess (small q' y' holds) rare κ0 q0 q1 loss).ex_le (B := B) (fun _ => le_max_right _ _) (fun _ => le_abs_self _)
      ((μ.pr_mono fun a h => by simpa using h).trans rare) fun a => max_le (by linarith [bound a]) B0
  have := μ.ex_mono fun a => le_max_left (Θ a - m) 0
  rw [Law.ex_sub, Law.ex_const] at this
  linarith

end EKEX.Masks
