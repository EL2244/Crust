import EvaluationWithoutOT.Statements

/-!
# Beating the square root (Section 1.2)

Theorems 1.2 and 1.3 give a bias of `o(1 / √R)` when `L` grows slowly enough.
-/

namespace EvaluationWithoutOT
open Asymptotics Filter

/-- If `L⁸ ≤ R / w²`, then `L³ w / R` is smaller than `1 / √R` by a factor of `L`. -/
private theorem bias_le {C c L R w : ℝ} {d : ℕ} (hd : d ≤ 3) (hc : 0 < c) (hR : 0 < R) (one : 1 ≤ L)
    (large : |C| ≤ L * c) (slow : L ^ 8 ≤ R / w ^ 2) : |C * L ^ d * w / R| ≤ c / √R := by
  have root : L ^ 4 * |w| ≤ √R := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs, ← pow_mul]
    exact mul_le_of_le_div₀ hR.le (sq_nonneg _) slow
  calc |C * L ^ d * w / R| = |C * L ^ d * w| / R := by rw [abs_div, abs_of_pos hR]
    _ = |C| * L ^ d * |w| / R := by rw [abs_mul, abs_mul, abs_of_pos (a := L ^ d) (by positivity)]
    _ ≤ L * c * L ^ 3 * |w| / R := by gcongr
    _ = c * (L ^ 4 * |w| / R) := by ring
    _ ≤ c / √R := by grw [root, Real.sqrt_div_self', mul_one_div]

/-- If `R / w²` tends to infinity, then so does some `L` with `L³ w / R = o(1 / √R)`. We take the eighth root. -/
private theorem exists_slow {R : ℕ → ℕ} {w : ℕ → ℝ} (pos : ∀ κ, 0 < R κ)
    (h : Tendsto (fun κ => R κ / w κ ^ 2) atTop atTop) : ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧
      ∀ C : ℝ, ∀ d ≤ 3, (fun κ => C * (L κ : ℝ) ^ d * w κ / R κ) =o[atTop] fun κ => 1 / √(R κ) := by
  let L (κ : ℕ) := Nat.nthRoot 8 ⌊R κ / w κ ^ 2⌋₊
  have le_iff (n κ : ℕ) : n ≤ L κ ↔ (n : ℝ) ^ 8 ≤ R κ / w κ ^ 2 := by
    rw [Nat.le_nthRoot_iff (by norm_num), Nat.le_floor_iff (by positivity), Nat.cast_pow]
  have large (n : ℕ) : ∀ᶠ κ in atTop, n ≤ L κ := (h.eventually_ge_atTop _).mono fun κ => (le_iff n κ).2
  refine ⟨L, tendsto_atTop.2 large, fun C d hd => .of_bound fun c hc => ?_⟩
  filter_upwards [large ⌈|C| / c⌉₊, large 1] with κ big one
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_one_div]
  exact bias_le hd hc (mod_cast pos κ) (mod_cast one) ((div_le_iff₀ hc).1 (Nat.ceil_le.1 big)) ((le_iff _ κ).1 le_rfl)

theorem BeatsSquareRoot.of_theorems (withoutOT : FairCoinWithoutOT) (withoutKeys : FairCoinWithoutKeyAgreement) :
    BeatsSquareRoot := by
  intro R pos poly grows
  by_cases many : Tendsto (fun κ : ℕ => R κ / Real.logb 2 κ ^ 2) atTop atTop
  · obtain ⟨L, slow, small⟩ := exists_slow pos many
    obtain ⟨C, h⟩ := withoutKeys
    obtain ⟨O, ⟨P, coin, bias, -⟩, noOT, noKeys⟩ := h R L pos poly slow
    exact ⟨O, ⟨P, _, coin, bias, small C 3 le_rfl⟩, noOT, fun _ => noKeys⟩
  · obtain ⟨L, slow, small⟩ := exists_slow (w := fun _ => 1) pos
      (by simp only [one_pow, div_one]; exact tendsto_natCast_atTop_atTop.comp grows)
    obtain ⟨C, h⟩ := withoutOT
    obtain ⟨O, ⟨P, coin, bias, -⟩, noOT⟩ := h R L pos poly slow
    exact ⟨O, ⟨P, _, coin, bias, by simpa only [mul_one] using small C 2 (by omega)⟩, noOT, fun h => absurd h many⟩

end EvaluationWithoutOT
