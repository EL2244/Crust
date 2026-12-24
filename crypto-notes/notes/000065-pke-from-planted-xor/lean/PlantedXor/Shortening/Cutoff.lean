import PlantedXor.Lookup.Shifts
import Shared.LinearAlgebra.Binomial

/-!
# Where to stop Taylor's formula

The more terms we keep, the smaller is the error and the longer is the new coefficient vector. A small constant fraction
of the full degree serves both purposes: the number of monomials is the square root of the old length, and the relative
rank of the error is a negative power of that length.
-/

noncomputable section
namespace PlantedXor
open Finset Lookup

/-- The paper's `1 / c`: a coefficient vector needs this many digits for each digit that is saved in the rank. -/
def shorteningCost (D : ℕ) : ℕ := 2 ^ 13 * D ^ 3

theorem le_shorteningCost (D : ℕ) : 32 * D ≤ shorteningCost D :=
  Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) D)

variable {ι : Type} [Fintype ι]

/-- The usual bound `(e p / n) ^ n` on the number of monomials of degree at most `n` in `p` variables. -/
theorem card_monomials_le {n c : ℕ} (pos : 0 < n) (le : n ≤ Fintype.card ι) (ratio : Fintype.card ι ≤ c * n) :
    #(monomials ι n) ≤ (3 * c) ^ n := by
  rw [card_monomials]
  rify at ratio ⊢
  grw [Nat.sum_choose_le_exp_mul_div_pow le, Real.exp_one_lt_three, ratio]
  rw [mul_div_assoc, mul_div_cancel_right₀ _ (by positivity)]

theorem exp_neg_mul_two_pow_le {p k s : ℕ} (pos : 0 < p) (far : s * (2 * p) ≤ k ^ 2) :
    Real.exp (-(k : ℝ) ^ 2 / (2 * p)) * 2 ^ s ≤ 1 := by
  have far : (s : ℝ) ≤ k ^ 2 / (2 * p) := (le_div_iff₀ (by positivity)).2 (mod_cast far)
  grw [neg_div, ← far, Real.exp_one_gt_two]
  simp [← Real.exp_add]

/-- For addresses of `2 D (w + 1)` digits we keep `k u` derivatives, where `k = w / 16 D`. -/
theorem exists_cutoff {D w g : ℕ} (two : 2 ≤ D) (long : shorteningCost D * (g + 1) ≤ w) :
    ∃ k : ℕ, ∀ (u : ℕ) (ι : Type) [Fintype ι], 0 < u → Fintype.card ι = D * (2 * (w + 1)) * u →
      #(monomials ι (2 * (k * u))) ≤ (2 ^ u) ^ w ∧
      Real.exp (-((k * u : ℕ) : ℝ) ^ 2 / (2 * Fintype.card ι)) * 2 ^ (u * (g + 3)) ≤ 1 := by
  have posD : 0 < D := by omega
  obtain ⟨k, below, above, big⟩ : ∃ k, 16 * D * k ≤ w ∧ w < 16 * D * (k + 1) ∧ 512 * D ^ 2 * (g + 1) ≤ k :=
    ⟨w / (16 * D), Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (by omega),
      (Nat.le_div_iff_mul_le (by omega)).2 (le_of_eq_of_le (by rw [shorteningCost]; ring) long)⟩
  have posk : 0 < k := lt_of_lt_of_le (by positivity) big
  have digits : D * (2 * (w + 1)) ≤ 64 * D ^ 2 * k :=
    calc D * (2 * (w + 1)) ≤ D * (2 * (16 * D * (k + 1))) := by gcongr; exact above
      _ ≤ D * (2 * (16 * D * (k + k))) := by gcongr; exact posk
      _ = 64 * D ^ 2 * k := by ring
  have degree : 2 * k ≤ D * (2 * (w + 1)) := by nlinarith only [below, two]
  have base : 3 * (32 * D ^ 2) ≤ 2 ^ (8 * D) :=
    calc 3 * (32 * D ^ 2) ≤ 2 ^ 7 * (2 ^ D) ^ 2 := by
          have := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := D)).le 2
          omega
      _ = 2 ^ (7 + D * 2) := by ring
      _ ≤ 2 ^ (8 * D) := Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨k, fun u ι _ posu card => ?_⟩
  have bits : Fintype.card ι ≤ 64 * D ^ 2 * k * u := card ▸ Nat.mul_le_mul_right u digits
  constructor
  · calc #(monomials ι (2 * (k * u))) ≤ (3 * (32 * D ^ 2)) ^ (2 * (k * u)) :=
          card_monomials_le (by positivity) (by grw [card, ← degree, mul_assoc]) (bits.trans_eq (by ring))
      _ ≤ (2 ^ (8 * D)) ^ (2 * (k * u)) := by gcongr
      _ = (2 ^ u) ^ (16 * D * k) := by ring
      _ ≤ (2 ^ u) ^ w := Nat.pow_le_pow_right (Nat.two_pow_pos u) below
  · refine exp_neg_mul_two_pow_le (by rw [card]; positivity) ?_
    calc u * (g + 3) * (2 * Fintype.card ι) ≤ u * (4 * (g + 1)) * (2 * (64 * D ^ 2 * k * u)) := by gcongr; omega
      _ = 512 * D ^ 2 * (g + 1) * (k * u ^ 2) := by ring
      _ ≤ k * (k * u ^ 2) := by gcongr
      _ = (k * u) ^ 2 := by ring

end PlantedXor
