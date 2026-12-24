import RandomWiring.Wiring.Controls

/-! # Placing the gadgets between the levels with random constants -/

namespace RandomWiring
open Filter

theorem eventually_mul_rpow_le (K : ℝ) {c p q : ℝ} (c_pos : 0 < c) (lt : p < q) :
    ∀ᶠ D : ℝ in atTop, K * D ^ p ≤ c * D ^ q := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 lt)).eventually_ge_atTop (K / c), eventually_gt_atTop 0]
    with D large pos
  rwa [Real.rpow_sub pos, div_le_div_iff₀ c_pos (Real.rpow_pos_of_pos pos p), mul_comm _ c] at large

/-- For large `D`, each of `1`, `√D`, `D ^ (2/3)` and `s D` is much smaller than the next. -/
theorem eventually_scales {s : ℝ} (s_pos : 0 < s) : ∀ᶠ D : ℝ in atTop,
    1 ≤ √D ∧ 1000 * √D ≤ D ^ (2 / 3 : ℝ) ∧ 1000 * D ^ (2 / 3 : ℝ) ≤ s * D := by
  filter_upwards [eventually_mul_rpow_le 1 one_pos (p := 0) (q := 1 / 2) (by norm_num),
    eventually_mul_rpow_le 1000 one_pos (p := 1 / 2) (q := 2 / 3) (by norm_num),
    eventually_mul_rpow_le 1000 s_pos (p := 2 / 3) (q := 1) (by norm_num)] with D first second third
  rw [Real.sqrt_eq_rpow]
  exact ⟨by simpa using first, by simpa using second, by simpa using third⟩

/-- The four end levels of the two gadgets. -/
def Windows.ends (P : Windows) : Finset ℕ := {P.ℓ₁, P.ℓ₁ + P.H₁, P.ℓ₂, P.ℓ₂ + P.H₂}

/-- The five levels leave room for a lower gadget of height about `0.02 s D`, and for an upper gadget that is short
(`H = D ^ (2/3)`) or tall (`H = 0.001 s D`), as we wish. This is (15.1), up to constant factors. -/
theorem exists_windows {s : ℝ} (s_pos : 0 < s) (s_lt : s < 1) : ∀ᶠ D : ℝ in atTop, ∀ random : ℕ → Prop,
    (∀ x ∈ fiveLevels s D, ∃ ℓ, random ℓ ∧ |ℓ - x| ≤ √D) → ∀ H, H = D ^ (2 / 3 : ℝ) ∨ H = s * D / 1000 →
    ∃ P : Windows, P.Fit D ∧ P.J = 10 * P.H₁ ∧ (∀ ℓ ∈ P.ends, random ℓ) ∧
      (s * D ≤ 60 * P.H₁ ∧ 25 * P.H₁ ≤ s * D) ∧ H ≤ 2 * P.H₂ ∧ P.H₂ ≤ H := by
  filter_upwards [eventually_scales s_pos, eventually_gt_atTop 0] with D ⟨one, root, short⟩ D_pos random near H kind
  have sD : s * D ≤ D := by nlinarith
  obtain ⟨_, _⟩ : D ^ (2 / 3 : ℝ) ≤ H ∧ H ≤ s * D / 1000 := by rcases kind with rfl | rfl <;> constructor <;> linarith
  simp only [fiveLevels, List.forall_mem_cons, abs_le] at near
  obtain ⟨⟨ℓ₁, random₁, _, _⟩, ⟨ℓ₁', random₁', _, _⟩, ⟨ℓ₂, random₂, _, _⟩, near_short, near_tall, -⟩ := near
  obtain ⟨ℓ₂', random₂', _, _⟩ : ∃ ℓ, random ℓ ∧ -√D ≤ ℓ - (D + H) ∧ ℓ - (D + H) ≤ √D := by
    rcases kind with rfl | rfl
    · exact near_short
    · rwa [show (1 + 0.001 * s) * D = D + s * D / 1000 by ring] at near_tall
  obtain ⟨H₁, rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.1 (by linarith : (ℓ₁ : ℝ) ≤ ℓ₁'))
  obtain ⟨H₂, rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.1 (by linarith : (ℓ₂ : ℝ) ≤ ℓ₂'))
  push_cast at *
  refine ⟨⟨ℓ₁, H₁, ℓ₂, H₂, 10 * H₁⟩, ⟨?_, ?_, ?_, ?_⟩, rfl,
    by simp [Windows.ends, random₁, random₁', random₂, random₂'], ?_, ?_⟩ <;> dsimp only
  · constructor <;> linarith
  · constructor <;> linarith
  · exact ⟨by exact_mod_cast (by linarith : (10 * H₂ : ℝ) ≤ H₁), by linarith⟩
  · exact ⟨le_rfl, by push_cast; linarith⟩
  · constructor <;> linarith
  · constructor <;> linarith

/-- For the attack with one gadget we keep the upper window, make the unused lower one as small as we can, and put `J`
at `D / 2`. -/
theorem Windows.Fit.exists_halfway {P : Windows} {D : ℝ} (fit : P.Fit D) (pos : 0 < P.H₂) :
    ∃ P' : Windows, P'.Fit D ∧ P'.ℓ₂ = P.ℓ₂ ∧ P'.H₂ = P.H₂ ∧ P'.ℓ₂ ≤ 2 * P'.J + P'.H₁ ∧
      (P'.J + 6 * P'.H₁ : ℕ) ≤ D / 2 + 60 * P.H₂ := by
  have one_le : (1 : ℝ) ≤ P.H₂ := by exact_mod_cast pos
  have small : (10 * P.H₂ : ℝ) ≤ D / 30 := le_trans (by exact_mod_cast fit.heights.1) fit.heights.2
  have ℓ_le := Nat.floor_le (by linarith : 0 ≤ D - 70 * P.H₂)
  have le_ℓ := Nat.lt_floor_add_one (D - 70 * P.H₂)
  have J_le := Nat.floor_le (by linarith : 0 ≤ D / 2)
  have le_J := Nat.lt_floor_add_one (D / 2)
  refine ⟨⟨⌊D - 70 * P.H₂⌋₊, 10 * P.H₂, P.ℓ₂, P.H₂, ⌊D / 2⌋₊⟩,
    ⟨?_, fit.upper, ⟨le_rfl, ?_⟩, ?_, J_le⟩, rfl, rfl, ?_, ?_⟩ <;> dsimp only
  · push_cast
    constructor <;> linarith
  · exact_mod_cast small
  · exact Nat.le_floor (by push_cast; linarith)
  · exact_mod_cast (by linarith [fit.upper.2] : (P.ℓ₂ : ℝ) ≤ 2 * ⌊D / 2⌋₊ + 10 * P.H₂)
  · push_cast
    linarith

end RandomWiring
