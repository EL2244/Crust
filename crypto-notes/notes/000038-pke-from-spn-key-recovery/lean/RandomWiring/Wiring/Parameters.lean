import RandomWiring.Wiring.Setting
import Shared.LinearAlgebra.GrowthTactic

/-! # The inequalities hold for all large block lengths -/

namespace RandomWiring.Exploration
open Filter

variable {a : ℕ}

/-- The neighbourhood of a double path grows by a factor `(2 a - 1) ^ 2 < a ^ 3` every two steps. -/
theorem eventually_small_ball (three_le : 3 ≤ a) (C : ℕ) : ∀ᶠ H in atTop, C * (2 * a - 1) ^ (2 * H) ≤ a ^ (3 * H) := by
  have slower : (2 * a - 1) ^ 2 < a ^ 3 := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le three_le
    rw [show 2 * (3 + b) - 1 = 2 * b + 5 by omega]
    ring_nf
    omega
  have pos : (0 : ℝ) < ((2 * a - 1) ^ 2 : ℕ) := Nat.cast_pos.2 (Nat.pow_pos (by omega))
  have grows := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div pos).2 (Nat.cast_lt.2 slower))
  filter_upwards [grows.eventually_ge_atTop C] with H large
  rw [div_pow, le_div_iff₀ (pow_pos pos H)] at large
  rw [pow_mul, pow_mul]
  exact_mod_cast large

theorem floor_diffusion {h : ℕ} (two_le : 2 ≤ a) (pos : 0 < h) : ∃ d : ℕ,
    (d ≤ diffusion a h ∧ diffusion a h < d + 1) ∧ a ^ d ≤ h * a ∧ h * a ≤ a ^ (d + 1) :=
  ⟨Nat.log a (h * a), ⟨Real.natLog_le_logb _ _, Real.natFloor_logb_natCast a _ ▸ Nat.lt_floor_add_one _⟩,
    Nat.pow_log_le_self a (by positivity), (Nat.lt_pow_succ_log_self two_le _).le⟩

theorem levels_of_fit {P : Windows} {D : ℝ} {d g : ℕ} (fit : P.Fit D) (floor : d ≤ D ∧ D < d + 1)
    (root : (10 * g) ^ 2 ≤ d) :
    P.ℓ₁ + 7 * P.H₁ ≤ d ∧ d ≤ P.ℓ₁ + 8 * P.H₁ ∧ d + 10 * g ≤ P.ℓ₂ ∧ P.ℓ₂ ≤ d + P.H₂ ∧
      10 * P.H₂ ≤ P.H₁ ∧ 30 * P.H₁ ≤ d ∧ 10 * P.H₁ ≤ P.J ∧ 2 * P.J ≤ d ∧ P.L = 8 * P.H₂ := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨heights, _⟩, ⟨meeting, _⟩⟩ := fit
  obtain ⟨_, lt⟩ := floor
  have le_floor {n : ℕ} (k : ℕ) (le : n ≤ D + k) : n ≤ d + k :=
    Nat.le_of_lt_succ ((Nat.cast_lt (α := ℝ)).1 (by push_cast; linarith))
  have root : (10 * g : ℝ) ≤ √D := Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast root) ‹d ≤ D›)
  refine ⟨le_floor 0 ?_, (Nat.cast_le (α := ℝ)).1 ?_, (Nat.cast_le (α := ℝ)).1 ?_, le_floor _ ?_, heights,
    le_floor 0 ?_, meeting, le_floor 0 ?_, rfl⟩ <;> push_cast <;> linarith

/-- For large `h`, windows that fit meet the conditions `Large` for some integer exponents `d` and `g`. -/
theorem eventually_exponents (three_le : 3 ≤ a) (n₀ g₀ : ℕ) :
    ∀ᶠ h in atTop, ∀ P : Windows, P.Fit (diffusion a h) → ∃ d g, g₀ ≤ g ∧ ∀ n ≤ n₀, Large a h P n d g := by
  have two_le : 2 ≤ a := by omega
  have absorbs : ∀ᶠ g : ℕ in atTop, 4 * a * (n₀ + 2 * (2 * (10 * g + 10) ^ 2 + 1)) ^ 2 ≤ 2 ^ g := by growth
  obtain ⟨g₁, large⟩ :=
    eventually_atTop.1 (absorbs.and (eventually_small_ball three_le ((n₀ + 2 * (n₀ * (a + a))) * a)))
  filter_upwards [eventually_ge_atTop (a ^ ((10 * (g₀ + g₁ + n₀ + 10)) ^ 2 + 1))] with h many P fit
  obtain ⟨d, floor, pow_le, le_pow⟩ := floor_diffusion two_le ((Nat.pow_pos (by omega)).trans_le many)
  have d_large := (Nat.pow_le_pow_iff_right two_le).1 ((many.trans (Nat.le_mul_of_pos_right h (by omega))).trans le_pow)
  have root_large := Nat.le_sqrt'.2 (Nat.le_of_succ_le_succ d_large)
  obtain ⟨g, tenth⟩ : ∃ g, g = d.sqrt / 10 := ⟨_, rfl⟩
  have d_le : d ≤ (10 * g + 10) ^ 2 := (Nat.sqrt_lt'.1 (by omega)).le
  refine ⟨d, g, by omega, fun n few => ⟨two_le, pow_le, le_pow,
    ⟨by omega, levels_of_fit fit floor (Nat.le_sqrt'.1 (by omega))⟩, by omega, ?_, fun H tall => ?_⟩⟩
  · exact le_trans (by gcongr) ((large g (by omega)).1.trans (Nat.pow_le_pow_left two_le g))
  · refine le_trans ?_ (large H (by omega)).2
    have n_le : n ≤ n₀ * (2 * a - 1) ^ (2 * H) := few.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    calc _ ≤ (n₀ * (2 * a - 1) ^ (2 * H) + 2 * (n₀ * (a + a)) * (2 * a - 1) ^ (2 * H)) * a := by gcongr
      _ = _ := by rw [← add_mul, mul_right_comm]

end RandomWiring.Exploration
