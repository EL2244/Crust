import Foundations.Math.Growth
import ManyRounds.Definitions.Security

/-! # Matching the sizes

The assumption has real exponents and is indexed by the word length. The scheme has integer exponents and its own scales. -/

noncomputable section
namespace ManyRounds
open Pke Filter

theorem pow_le_plaintexts {θ : ℝ} {b e D : ℕ} (hb : 1 ≤ θ * b) (he : e * b ≤ D ^ 2) (pos : 0 < θ) (u : ℕ) :
    (4 ^ u) ^ e ≤ plaintexts θ D u := by
  refine Nat.le_floor ?_
  have he : (e * b : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast he
  push_cast
  rw [← Real.rpow_natCast _ e]
  refine Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ?_
  nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) e), mul_le_mul_of_nonneg_left he pos.le]

theorem exists_two_pow_div_le {ε : ℝ} (pos : 0 < ε) : ∃ s > 0, ∀ u : ℕ, 2 ^ (u / s) ≤ ⌊((4 : ℝ) ^ u) ^ ε⌋₊ := by
  obtain ⟨s, hs⟩ := exists_nat_gt (1 / ε)
  refine ⟨s, by exact_mod_cast (one_div_pos.2 pos).trans hs, fun u =>
    (Nat.pow_le_pow_left (show 2 ≤ 4 by decide) _).trans (Nat.le_floor ?_)⟩
  have below : ((u / s : ℕ) * s : ℝ) ≤ u := by exact_mod_cast Nat.div_mul_le_self u s
  generalize u / s = v at *
  rw [div_lt_iff₀ pos] at hs
  push_cast
  rw [← Real.rpow_natCast _ v, ← Real.rpow_natCast _ u, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  nlinarith [mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg (α := ℝ) v), mul_le_mul_of_nonneg_left below pos.le]

theorem eventually_le_two_pow_div (c : ℕ) {m : ℕ} (pos : 0 < m) :
    ∀ᶠ y in atTop, c * (2 ^ (y / (m * 2)) + y) ≤ 2 ^ (y / m) := by
  have ev : ∀ᶠ v : ℕ in atTop, c * (1 + m * 2 * (v + 1)) ≤ 2 ^ v := by growth
  obtain ⟨v₀, ev⟩ := eventually_atTop.1 ev
  refine eventually_atTop.2 ⟨v₀ * (m * 2), fun y hy => ?_⟩
  have pos' : 0 < m * 2 := by omega
  have large := ev _ ((Nat.le_div_iff_mul_le pos').2 hy)
  have above := (Nat.lt_mul_div_succ y pos').le
  have twice : y / (m * 2) + y / (m * 2) ≤ y / m := by rw [← Nat.div_div_eq_div_mul]; omega
  generalize y / (m * 2) = v at *
  calc _ ≤ c * (2 ^ v + m * 2 * (v + 1) * 2 ^ v) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (above.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos v))) _)
    _ = c * (1 + m * 2 * (v + 1)) * 2 ^ v := by ring
    _ ≤ 2 ^ v * 2 ^ v := Nat.mul_le_mul_right _ large
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos twice

theorem exists_factors (c : ℕ) {θ : ℝ} (pos : 0 < θ) :
    ∃ b ρ J : ℕ, 1 ≤ θ * b ∧ 0 < b ∧ 0 < ρ ∧ 1 ≤ J ∧ 2 ^ J = 16 * (ρ * b) ∧ c * 2 ^ J ≤ ρ ^ 2 := by
  obtain ⟨i, hi⟩ := exists_nat_gt (1 / θ)
  obtain ⟨l, hl⟩ : ∃ l, c * 16 * 2 ^ i ≤ 2 ^ l := ⟨_, Nat.lt_two_pow_self.le⟩
  refine ⟨2 ^ i, 2 ^ l, 4 + (l + i), ?_, Nat.two_pow_pos _, Nat.two_pow_pos _, by omega, by ring, ?_⟩
  · rw [mul_comm, ← div_le_iff₀ pos]
    exact hi.le.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  · rw [pow_two]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (2 ^ l) hl)

theorem eventually_few_examples {k ρ b : ℕ} (factors : k = 16 * (ρ * b)) :
    ∀ᶠ D in atTop, 2 * (ρ * (4 * D ^ 2 / k + 1) * b) < D ^ 2 := by
  filter_upwards [eventually_ge_atTop (4 * (ρ * b) + 1)] with D wide
  have square : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
  have below := Nat.mul_div_le (4 * D ^ 2) k
  generalize 4 * D ^ 2 / k = a at *
  rw [factors, Nat.mul_assoc] at below
  rw [show ρ * (a + 1) * b = ρ * b * a + ρ * b by ring]
  omega

end ManyRounds
