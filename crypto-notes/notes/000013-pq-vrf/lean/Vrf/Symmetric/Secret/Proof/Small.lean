import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # The figure for hiding after 2^64 calls and proofs -/
namespace Vrf.Symmetric.AsconVrf
theorem work_small {N : ℝ} {q c n v : ℕ} (hq : q ≤ 2 ^ 64) (hc : c ≤ 2 ^ 12) (hn : n ≤ 2 ^ 64) (hv : v ≤ 2 ^ 23)
    (e : N = q + c + 3 * n * v) : 0 + N / 2 ^ 131 + ((4 : ℕ) * N / 2 ^ 128) ^ 2 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 42 := by
  have a : (q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
  have b : (c : ℝ) ≤ 2 ^ 12 := by exact_mod_cast hc
  have c : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have d : (v : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hv
  have N0 : 0 ≤ N := by rw [e]; positivity
  have : N ≤ 2 ^ 64 + 2 ^ 12 + 3 * 2 ^ 64 * 2 ^ 23 := by rw [e]; gcongr
  calc _ ≤ 0 + (2 ^ 64 + 2 ^ 12 + 3 * 2 ^ 64 * 2 ^ 23) / 2 ^ 131 + ((4 : ℕ) * (2 ^ 64 + 2 ^ 12 + 3 * 2 ^ 64 * 2 ^ 23) / 2 ^ 128) ^ 2 +
      (1 / 2 ^ 60 : ℝ) := by gcongr
    _ ≤ _ := by norm_num
end Vrf.Symmetric.AsconVrf
