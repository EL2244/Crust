import Shared.Cryptography.Definitions.Algorithms
import Shared.Complexity.PolyTime
import Shared.Probability.Basic
import Shared.LinearAlgebra.Binomial

/-!
# The midpoint of a random path

A path climbs by 0 or 1 at each step. If it is drawn uniformly among those with given ends, its height half way is
hypergeometric.
-/

noncomputable section
namespace LossyFunctions.Permutable
open Complexity Cryptography Finset

/-- A path can climb from `a` to `b` in `n` steps. -/
def Climbs (n a b : ℕ) : Prop := a ≤ b ∧ b ≤ a + n

/-- The number of ways to do so. -/
def ways (n a b : ℕ) : ℕ := if a ≤ b then n.choose (b - a) else 0

instance (n a b : ℕ) : Decidable (Climbs n a b) := inferInstanceAs (Decidable (_ ∧ _))

theorem ways_eq_zero_iff {n a b : ℕ} : ways n a b = 0 ↔ ¬ Climbs n a b := by
  simp only [ways, Climbs, ite_eq_right_iff, Nat.choose_eq_zero_iff]
  omega

/-- Of `2 * n` points, `t` are marked at random. This is the number of marks among the first `n`. -/
def hypergeometric (n t : ℕ) (h : t ≤ 2 * n) : Law ℕ :=
  .ofFinset (range (t + 1)) (fun j => (n.choose j * n.choose (t - j) : ℕ) / (2 * n).choose t)
    (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) <| by
      rw [← sum_div, ← Nat.cast_sum, ← Nat.add_choose_eq_sum_range, ← two_mul]
      exact div_self (Nat.cast_ne_zero.2 (Nat.choose_pos h).ne')

/-- The height after `n` steps of a uniform path that climbs from `a` to `b` in `2 * n` steps. -/
def midpoint (n a b : ℕ) : Law ℕ :=
  if h : Climbs (2 * n) a b then (hypergeometric n (b - a) (Nat.sub_le_iff_le_add'.2 h.2)).map (a + ·)
  else .pure ((a + b) / 2)

theorem ways_mul_ex_midpoint (n a : ℕ) {b B : ℕ} (h : b < B) (φ : ℕ → ℝ) :
    ways (2 * n) a b * (midpoint n a b).ex φ = ∑ v ∈ range B, ways n a v * ways n v b * φ v := by
  have zero (v : ℕ) (no : ¬ (Climbs n a v ∧ Climbs n v b)) : ways n a v * ways n v b * φ v = 0 := by
    rcases not_and_or.1 no with no | no <;> simp [ways_eq_zero_iff.2 no]
  by_cases climbs : Climbs (2 * n) a b
  · have between : (range (b - a + 1)).image (a + ·) ⊆ range B := image_subset_iff.2 fun j hj => by
      have := climbs.1
      rw [mem_range] at *
      omega
    rw [← sum_subset between fun v _ outside => zero v fun ⟨⟨low, _⟩, high, _⟩ =>
        outside (mem_image.2 ⟨v - a, mem_range.2 (by omega), by omega⟩),
      sum_image fun _ _ _ _ => Nat.add_left_cancel, midpoint, dite_eq_left climbs, Law.ex_map, hypergeometric,
      Law.ex_ofFinset, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨low, high⟩ := climbs
    have inside : a + j ≤ b := by rw [mem_range] at hj; omega
    have total : ((2 * n).choose (b - a) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    simp only [ways, low, inside, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, Nat.sub_sub, Nat.cast_mul]
    field_simp
  · rw [ways_eq_zero_iff.2 climbs, Nat.cast_zero, zero_mul]
    exact (sum_eq_zero fun v _ => zero v (by unfold Climbs at *; omega)).symm

/-- An algorithm that draws the midpoint of an exponentially long path, with an exponentially small error. -/
structure MidpointSampler where
  coins : ℕ → ℕ
  draw : ∀ k, (n a b : ℕ) → Str (coins k) → ℕ
  le_max : ∀ k n a b r, draw k n a b r ≤ max a b
  climbs : ∀ k n a b r, Climbs (2 * n) a b → Climbs n a (draw k n a b r) ∧ Climbs n (draw k n a b r) b
  close : ∀ k n a b, n ≤ 2 ^ k → Close (1 / 2 ^ k) (law (draw k n a b)) (midpoint n a b)
  ptime_coins ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃k : γ → ℕ⦄ : PTime e k → PTime e fun c => coins (k c)
  btime_draw ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃k n a b : γ → ℕ⦄ ⦃r : ∀ c, Str (coins (k c))⦄ :
    PTime e k → BTime e n → BTime e a → BTime e b → PTime e r → BTime e fun c => draw (k c) (n c) (a c) (b c) (r c)

end LossyFunctions.Permutable
