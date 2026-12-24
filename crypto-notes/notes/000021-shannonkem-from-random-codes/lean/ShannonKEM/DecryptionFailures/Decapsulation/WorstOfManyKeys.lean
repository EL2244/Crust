import ShannonKEM.ClassicalSecurity.ManyCiphertexts.RealKeys
import ShannonKEM.ClassicalSecurity.ManyCiphertexts.AdvantagePerStep
/-! This file simplifies the bound on the failure probability for the worst of `U` keys. Given
numerical conditions on the constants, `FailuresAndSampling.steps` replaces a minimum of three
bounds by `C.worstFailure U + U / 2 ^ 384`. Here `C.worstFailure U` is `1 / 2 ^ C.f` for at most one
key, `1 / 2 ^ C.f'` for two to `2 ^ 32` keys, and `1 / 2 ^ C.f''` for more. -/
namespace ShannonKEM.Scheme
variable [Coding] {R : Parameters}
set_option exponentiation.threshold 1000
/-- The first of the three bounds serves for one key, the second for up to 2^32 keys, and the third
for any number. -/
theorem FailuresAndSampling.steps {C : Constants} {δ δ' δ'' ε ca cb : ℚ} (rd : FailuresAndSampling R (fun U => min (U * δ) (min (δ'' + U * (ε * δ' + 1 / 2 ^ 384)) (δ' + U / 2 ^ 384))) ca cb)
    (ok : (0 ≤ δ ∧ δ ≤ 1 / 2 ^ C.f) ∧ (0 ≤ ε * δ' ∧ δ'' + 2 ^ 32 * (ε * δ') ≤ 1 / 2 ^ C.f') ∧ δ' ≤ 1 / 2 ^ C.f'') : FailuresAndSampling R (fun U => C.worstFailure U + U / 2 ^ 384) ca cb := by
  refine ⟨fun U => (rd.1 U).imp fun D q => ⟨q.1, q.2.1, Rat.le_trans q.2.2 ?_⟩, rd.2⟩
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ := ok
  have u : 0 ≤ (U : ℚ) / 2 ^ 384 := by positivity
  dsimp only [Constants.worstFailure]
  split_ifs with one few
  · have := mul_le_of_le_one_left a (show (U : ℚ) ≤ 1 from mod_cast one)
    exact min_le_of_left_le (by linarith)
  · have := mul_le_mul_of_nonneg_right (show (U : ℚ) ≤ 2 ^ 32 from mod_cast few) c
    exact min_le_of_right_le (min_le_of_left_le (by linarith))
  · exact min_le_of_right_le (min_le_of_right_le (by linarith))
end ShannonKEM.Scheme
