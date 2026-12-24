import Mathlib
/-! # The inequalities between real numbers in the proof of Lemma 10.2 -/
namespace FregeModP.Overlap
open Finset Real

/-- The inequalities of Minkowski and Jensen. If `Y ≤ Z + c` and the quadratic mean of `Y` is at least `x + c`, then
that of `Z` is at least `x`, and so is its mean of any order `b ≥ 2`. -/
theorem pow_le_moment {ι : Type} [Fintype ι] {w Y Z : ι → ℝ} {x c : ℝ} {b : ℕ} (hb : 2 ≤ b) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (hY : ∀ i, 0 ≤ Y i) (hZ : ∀ i, 0 ≤ Z i) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (le : ∀ i, Y i ≤ Z i + c) (second : (x + c) ^ 2 ≤ ∑ i, w i * Y i ^ 2) : x ^ b ≤ ∑ i, w i * Z i ^ b := by
  obtain ⟨s, hs, square⟩ : ∃ s, 0 ≤ s ∧ s ^ 2 = ∑ i, w i * Z i ^ 2 :=
    ⟨_, sqrt_nonneg _, sq_sqrt (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))⟩
  have mean : ∑ i, w i * Z i ≤ s := le_of_pow_le_pow_left₀ two_ne_zero hs <|
    square ▸ pow_arith_mean_le_arith_mean_pow univ w Z (fun i _ => hw i) total (fun i _ => hZ i) 2
  have minkowski : x + c ≤ s + c := le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg hs hc) <|
    calc (x + c) ^ 2
        ≤ ∑ i, w i * (Z i + c) ^ 2 :=
          second.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hY i) (le i) 2) (hw i))
      _ = ∑ i, w i * Z i ^ 2 + 2 * c * ∑ i, w i * Z i + c ^ 2 * ∑ i, w i := by
          simp only [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ (s + c) ^ 2 := by
          rw [← square, total]
          linarith [mul_le_mul_of_nonneg_left mean hc]
  have half {y : ℝ} (hy : 0 ≤ y) : (y ^ 2) ^ (b / 2 : ℝ) = y ^ b := by
    rw [← rpow_natCast, ← rpow_mul hy, ← rpow_natCast]
    congr 1
    push_cast
    ring
  have jensen := rpow_arith_mean_le_arith_mean_rpow (p := b / 2) univ w (Z · ^ 2) (fun i _ => hw i) total
    (fun i _ => sq_nonneg _) ((one_le_div two_pos).2 (mod_cast hb))
  simp only [← square, half hs, half (hZ _)] at jensen
  exact (pow_le_pow_left₀ hx (le_of_add_le_add_right minkowski) b).trans jensen

/-- The choice of L = ⌈δ r⌉, where δ² = b/√r. It loses a share δ because r + L exceeds `r`, and as much again because
the quadratic mean L/√(r + L) has to be lowered by `b`. -/
theorem exists_length {r b : ℕ} {δ : ℝ} (hr : 1 ≤ r) (hb : 1 ≤ b) (pos : 0 ≤ δ) (small : δ ≤ 1 / 2)
    (hδ : δ ^ 2 * √r = b) : ∃ L : ℕ, b ≤ L ∧ (L * ((1 - 2 * δ) / √r) + b) ^ 2 ≤ (L : ℝ) ^ 2 / (r + L) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, √r = ρ := ⟨_, rfl⟩
  have one_le : 1 ≤ ρ := hρ ▸ one_le_sqrt.2 (mod_cast hr)
  have square : (r : ℝ) = ρ ^ 2 := hρ ▸ (sq_sqrt r.cast_nonneg).symm
  rw [hρ] at hδ ⊢
  rw [square]
  have hb' : (1 : ℝ) ≤ b := mod_cast hb
  have b_le : b ≤ δ * ρ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show δ ≤ ρ by linarith) (show 0 ≤ δ * ρ by positivity)
    linarith
  obtain ⟨L, lower, upper⟩ : ∃ L : ℕ, δ * ρ ^ 2 ≤ L ∧ L < δ * ρ ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  refine ⟨L, mod_cast b_le.trans lower, ?_⟩
  have ρ_pos : 0 < ρ := by linarith
  have lowered : b ≤ L * (δ / ρ) := by
    rw [← hδ, ← mul_div_assoc, le_div_iff₀ ρ_pos]
    linarith [mul_le_mul_of_nonneg_left lower pos]
  have longer : (1 - δ) ^ 2 / ρ ^ 2 ≤ 1 / (ρ ^ 2 + L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have first := mul_le_mul_of_nonneg_left (show L ≤ 2 * (δ * ρ ^ 2) by linarith) (sq_nonneg (1 - δ))
    have second := mul_nonneg (sq_nonneg (δ * ρ)) (show 0 ≤ 3 - 2 * δ by linarith)
    linarith
  have : 0 ≤ 1 - 2 * δ := by linarith
  calc (L * ((1 - 2 * δ) / ρ) + b) ^ 2
      ≤ (L * ((1 - 2 * δ) / ρ) + L * (δ / ρ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = L ^ 2 * ((1 - δ) ^ 2 / ρ ^ 2) := by ring
    _ ≤ L ^ 2 * (1 / (ρ ^ 2 + L)) := mul_le_mul_of_nonneg_left longer (sq_nonneg _)
    _ = L ^ 2 / (ρ ^ 2 + L) := mul_one_div _ _

end FregeModP.Overlap
