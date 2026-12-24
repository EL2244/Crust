import Shared.Cryptography.Noise.Sampling

/-! # Biased bits from a fixed number of fair coins -/

namespace OTThreshold
open Complexity Cryptography

variable {k : ℕ}

/-- On fair coins, `e` is `1` with probability `β`. -/
def HasRate (e : Str k → F2) (β : ℝ) : Prop :=
  ∀ φ : F2 → ℝ, ((unif (Str k)).ex fun r => φ (e r)) = β * φ 1 + (1 - β) * φ 0

theorem hasRate_num_lt {n : ℕ} (le : n ≤ 2 ^ k) : HasRate (fun r : Str k => if num r < n then 1 else 0) (n / 2 ^ k) :=
  fun φ => (congrArg (Law.ex · φ) (Noise.bernoulliBit_dyadic n k)).symm.trans <|
    ex_bernoulliBit (by positivity) ((div_le_one (by positivity)).2 (mod_cast le)) φ

theorem exists_rate_between {x y : ℝ} (nonneg : 0 ≤ x) (lt : x < y) (le_one : y ≤ 1) :
    ∃ (k : ℕ) (e : Str k → F2) (β : ℚ), HasRate e β ∧ x < β ∧ β < y := by
  obtain ⟨k, fine⟩ := pow_unbounded_of_one_lt (1 / (y - x)) one_lt_two
  rw [div_lt_iff₀ (sub_pos.2 lt)] at fine
  have pos : (0 : ℝ) < 2 ^ k := by positivity
  let n := ⌊x * 2 ^ k⌋₊ + 1
  have above : x * 2 ^ k < n := by simpa [n] using Nat.lt_floor_add_one (x * 2 ^ k)
  have below : n < y * 2 ^ k := by
    push_cast [n]
    linarith [Nat.floor_le (mul_nonneg nonneg pos.le)]
  have le : (n : ℝ) ≤ 2 ^ k := below.le.trans (mul_le_of_le_one_left pos.le le_one)
  refine ⟨k, fun r => if num r < n then 1 else 0, n / 2 ^ k, ?_⟩
  push_cast
  exact ⟨hasRate_num_lt (mod_cast le), (lt_div_iff₀ pos).2 above, (div_lt_iff₀ pos).2 below⟩

end OTThreshold
