import ShannonKEM.Background.Circuits.BinaryAddition
import ShannonKEM.Background.Powers
import ShannonKEM.SquareRootBound.Trial.BothRates
import ShannonKEM.Background.KeepTactic
import ShannonKEM.ClassicalSecurity.LocatingErrors.LinearSystem
import ShannonKEM.SquareRootBound.Hybrid.OneAtATime
import ShannonKEM.Background.CloseNumbers
/-!
# The steps of the hybrid argument

After `j` of the uniform strings have become syndromes, the square root of the acceptance probability
will be at most `x + hybridLevel j * d`. The steps are slightly longer than `d`, most of all the first
ones, so that the two probabilities of a step differ by at least `2 s d`, where `s` is the larger root.
-/
namespace ShannonKEM

/-- Slightly more than `j + 1`. -/
def hybridLevel : ℕ → ℚ
  | 0 => 1
  | j + 1 => hybridLevel j + 1 + (2 * (j + 1 : ℚ))⁻¹

/-- Level `j` is at least `j + 1`, and the next step exceeds 1 by `1 / (2 (j + 1))`. -/
theorem hybridLevel_spec (j : ℕ) : (j : ℚ) + 1 ≤ hybridLevel j ∧
    ∃ i, 0 < i ∧ 2 * (j + 1 : ℚ) * i = 1 ∧ hybridLevel (j + 1) = hybridLevel j + 1 + i := by
  refine ⟨?_, (2 * (j + 1 : ℚ))⁻¹, by positivity, mul_inv_cancel₀ (by positivity), rfl⟩
  induction j with
  | zero => simp [hybridLevel]
  | succ j ih =>
    have : 0 < (2 * (j + 1 : ℚ))⁻¹ := by positivity
    rw [hybridLevel, Nat.cast_succ]
    linarith

namespace Search

theorem hybridLevel_positive (j : ℕ) : 0 < hybridLevel j := j.cast_add_one_pos.trans_le (hybridLevel_spec j).1

/-- The acceptance probabilities `p₀` and `p₁` have square roots that are about `d` apart, or more. -/
structure RatesApart (p₀ p₁ s d : ℚ) : Prop where
  root_pos : 0 < s
  step_nonneg : 0 ≤ d
  nonneg : 0 ≤ p₀
  below : p₀ + 2 * (s * d) ≤ s * s
  above : s * s ≤ p₁
  le_one : p₁ ≤ 1

/-- Two probabilities on either side of a step of the hybrid argument are apart. -/
theorem RatesApart.of_step {p₀ p₁ x d : ℚ} {j : ℕ} (hx : 0 ≤ x) (hd : 0 < d) (nonneg : 0 ≤ p₀)
    (low : p₀ ≤ (x + hybridLevel j * d) * (x + hybridLevel j * d))
    (high : (x + hybridLevel (j + 1) * d) * (x + hybridLevel (j + 1) * d) ≤ p₁) (le_one : p₁ ≤ 1) :
    RatesApart p₀ p₁ (x + hybridLevel (j + 1) * d) d := by
  have := hybridLevel_positive (j + 1)
  refine ⟨by positivity, hd.le, nonneg, ?_, high, le_one⟩
  obtain ⟨large, i, hi, excess, next⟩ := hybridLevel_spec j
  have root : d * (j + 1) ≤ x + hybridLevel j * d := by linarith [mul_le_mul_of_nonneg_left large hd.le]
  rw [next]
  linarith [mul_le_mul_of_nonneg_left root (mul_pos hi hd).le, mul_self_nonneg (i * d),
    congrArg (d * d * ·) excess]

end Search
end ShannonKEM
