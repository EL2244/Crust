import Shared.Complexity.Math.Counting
import RandomShortening.Basic.Parameters

/-! # Small sets of list entries, and some arithmetic -/

namespace RandomShortening.Kernel

open Finset

variable {F V : Type} {Ω B : Finset V} {D t : ℕ}

theorem half_pow (n : ℕ) : (2⁻¹ : ℝ) ^ n = 2 ^ (-n : ℝ) := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]

/-- Each power of `D` swamps the one before. -/
theorem powers (p : Params F) {e : ℕ} (he : 1 ≤ e) : p.D ≤ e * p.D ∧ 1000 * e ≤ e * p.D ∧
    1000 * (e * p.D) ≤ e * p.D ^ 2 ∧ 1000 * (e * p.D ^ 2) ≤ e * p.D ^ 3 ∧ 1000 * (e * p.D ^ 3) ≤ e * p.D ^ 4 := by
  have step (x : ℕ) : x * 1000 ≤ x * p.D := Nat.mul_le_mul_left x (by have := p.D_large; omega)
  exact ⟨Nat.le_mul_of_pos_left _ he, by linarith [step e], by linarith [step (e * p.D)],
    by linarith [step (e * p.D ^ 2)], by linarith [step (e * p.D ^ 3)]⟩

/-- The list entries that a step divides by are cheap to name. -/
theorem entries_cheap (p : Params F) {e : ℕ} (he : 1 ≤ e) : (p.D + 1) * (e * p.D ^ 2) + p.g ≤ e * p.D ^ 4 := by
  have := p.sizes
  have := powers p he
  rw [show (p.D + 1) * (e * p.D ^ 2) = e * p.D ^ 3 + e * p.D ^ 2 by ring]
  omega

/-- All the ways in which a run of `b` rows can be untypical are together negligible. -/
theorem negligible_lt_chance (p : Params F) {b : ℕ} (hb : b ≤ 2 ^ p.κ) : (2 * b + 7) * p.β + p.β < p.chance ^ 3 := by
  have sizes := p.sizes
  have hb : (b : ℝ) ≤ 2 ^ p.κ := by exact_mod_cast hb
  calc (2 * b + 7) * p.β + p.β = (2 * b + 8) * p.β := by ring
    _ < 2 ^ (p.κ + 4) * 2⁻¹ ^ (p.κ + 4 + 3 * p.κ * 3) :=
        mul_lt_mul (by rw [pow_add]; linarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := p.κ)])
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) p.β_pos (by positivity)
    _ = p.chance ^ 3 := by rw [pow_add 2⁻¹, ← mul_assoc, ← mul_pow, pow_mul, Params.chance]; norm_num

/-- The losses of a step, added up. -/
theorem loss_le (p : Params F) {f h : ℝ} (hf : 0 ≤ f) :
    h + 1 + 22 / p.ℓ ^ 6 * (f + 1 + 3 * p.g) + 4 ≤ h + 100 * (f + p.g) / p.ℓ ^ 6 := by
  have sizes := p.sizes
  have one : (1 : ℝ) ≤ p.ℓ ^ 6 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
  have le : (p.ℓ : ℝ) ^ 6 ≤ p.g := by exact_mod_cast (Nat.le_mul_of_pos_left _ (by omega)).trans p.le_g
  have : 5 ≤ (100 * (f + p.g) - 22 * (f + 1 + 3 * p.g)) / p.ℓ ^ 6 := (le_div_iff₀ (by linarith)).2 (by linarith)
  rw [sub_div, ← div_mul_eq_mul_div 22] at this
  linarith

/-- The sets of at most `t` entries of the list `Ω`. -/
def smallSubsets (Ω : Finset V) (t : ℕ) : Finset (Finset V) := {B ∈ Ω.powerset | #B ≤ t}

theorem mem_smallSubsets : B ∈ smallSubsets Ω t ↔ B ⊆ Ω ∧ #B ≤ t := by simp [smallSubsets]

/-- Such a set is named at `D + 1` bits for each entry. -/
theorem card_smallSubsets_le (short : #Ω ≤ 2 ^ D) : (#(smallSubsets Ω t) : ℝ) ≤ 2 ^ ((D + 1) * t) := by
  classical
  have : #Ω + 1 ≤ 2 ^ (D + 1) := by have := Nat.one_le_two_pow (n := D); rw [pow_add]; omega
  rw [pow_mul]
  exact_mod_cast (Complexity.card_filter_powerset_card_le Ω t).trans (Nat.pow_le_pow_left this t)

theorem card_smallSubsets_mul_le (short : #Ω ≤ 2 ^ D) {m n : ℕ} (h : (D + 1) * t + m ≤ n) :
    #(smallSubsets Ω t) * (2⁻¹ : ℝ) ^ n ≤ 2⁻¹ ^ m :=
  calc _ ≤ 2 ^ ((D + 1) * t) * (2⁻¹ : ℝ) ^ ((D + 1) * t + m) :=
        mul_le_mul (card_smallSubsets_le short) (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
          (by positivity) (by positivity)
    _ = 2⁻¹ ^ m := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

end RandomShortening.Kernel
