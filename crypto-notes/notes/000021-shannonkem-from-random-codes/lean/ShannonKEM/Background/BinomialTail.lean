import ShannonKEM.Background.SumsOverSubsets
/-! This file defines `Bh`, the lower tail of the binomial distribution Bin(m, 1/2), and proves that
it is nonnegative (`Bh_nonneg`). -/
noncomputable section
namespace ShannonKEM
open Classical Counting
/-- `Bh m t` is the probability that a random variable with distribution Bin(m, 1/2) is at most
`t`. -/
def Bh (m t : ℕ) : ℚ := Bn (1 / 2) (1 / 2) m fun j => ind (j ≤ t)
theorem Bh_nonneg (m t : ℕ) : 0 ≤ Bh m t := by
  have := Bn_le (u := 1 / 2) (v := 1 / 2) (by norm_num) (by norm_num) m (f := fun _ => 0) (g := fun j => ind (j ≤ t)) fun _ _ => ind_nonneg _
  rwa [Bn_const, Rat.mul_zero] at this
end ShannonKEM
