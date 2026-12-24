import KRW.Towers.Secure
import KRW.Towers.Growth
import KRW.Towers.CookMertz
import KRW.Inversion.Paths

/-! # A tower is one inversion, so deep towers make inversion deep -/

noncomputable section

namespace KRW

open Filter Real

variable {M : Measure}

/-- **Lemma 8.6.** This is the source of every lower bound on `Δ`. -/
theorem IsTower.of_le_Δ {k h n u : ℕ} {f : BoolFn (Fin n)} (tower : IsTower k h f) (hk : 2 ≤ k) (hh : h ≤ k)
    (hu : 10 * k * lg k ≤ u) : M.of f ≤ Δ M u := by
  obtain ⟨S, _, B, start, accept, small, computes⟩ := tower.exists_program hk hh
  rw [← funext computes]
  exact of_program_le_Δ B start accept (small.trans (lg_le_natCast_iff.1 (by rw [lg_pow]; exact_mod_cast hu)))

theorem tower_is_one_inversion : TowerIsOneInversion := fun _ _ _ _ _ _ => IsTower.of_le_Δ

/-- Every large number is within a constant factor of the `r`-th power of a large number. -/
theorem eventually_exists_root {r : ℝ} (hr : 0 < r) {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P k) :
    ∀ᶠ m : ℕ in atTop, ∃ k : ℕ, P k ∧ (k : ℝ) ^ r ≤ m ∧ m ≤ 2 ^ r * (k : ℝ) ^ r := by
  have grows : Tendsto (fun m : ℕ => ⌊(m : ℝ) ^ r⁻¹⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (inv_pos.2 hr)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [grows.eventually h, grows.eventually_ge_atTop 1] with m hP one
  have nonneg := rpow_nonneg m.cast_nonneg r⁻¹
  have root : ((m : ℝ) ^ r⁻¹) ^ r = m := by rw [← rpow_mul m.cast_nonneg, inv_mul_cancel₀ hr.ne', rpow_one]
  have one : (1 : ℝ) ≤ ⌊(m : ℝ) ^ r⁻¹⌋₊ := by exact_mod_cast one
  refine ⟨_, hP, (rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le nonneg) hr.le).trans root.le, root.ge.trans ?_⟩
  rw [← mul_rpow zero_le_two (Nat.cast_nonneg _)]
  exact rpow_le_rpow nonneg (by linarith [Nat.lt_floor_add_one ((m : ℝ) ^ r⁻¹)]) hr.le

/-- Take `m ≈ kʳ` for an exponent with `1/θ < r < e`. Then a tower on `k` bits is much deeper than `m`, and fits into an
inversion of dimension `2^(m^θ)`. -/
theorem DeepTowers.secure {e θ : ℝ} (deep : DeepTowers M e) (hθ : 0 < θ) (h : 1 < e * θ) : Secure M θ := by
  intro K
  obtain ⟨c, hc, towers⟩ := deep
  obtain ⟨r, above, below⟩ := exists_between ((div_lt_iff₀ hθ).2 h)
  have hr : 0 < r := lt_trans (by positivity) above
  have fits := eventually_rpow_mul_lg_le ((div_lt_iff₀ hθ).1 above) one_pos 10 1
  have deeper := eventually_rpow_le below hc (|K| * 2 ^ r)
  filter_upwards [eventually_exists_root hr (towers.and (fits.and (deeper.and (eventually_ge_atTop 2))))]
    with m ⟨k, ⟨⟨h, hh, n, f, tower, deep⟩, fits, deeper, two⟩, lower, upper⟩
  rw [rpow_one, pow_one, rpow_mul k.cast_nonneg] at fits
  have fits : 10 * k * lg k ≤ ⌈(m : ℝ) ^ θ⌉₊ := by
    linarith [rpow_le_rpow (rpow_nonneg k.cast_nonneg r) lower hθ.le, Nat.le_ceil ((m : ℝ) ^ θ)]
  calc K * m ≤ |K| * (2 ^ r * (k : ℝ) ^ r) := mul_le_mul (le_abs_self K) upper m.cast_nonneg (abs_nonneg K)
    _ ≤ M.of f := by linarith
    _ ≤ _ := tower.of_le_Δ two hh fits

end KRW
