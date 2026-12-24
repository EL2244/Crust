import CipherToDecoding.Rates.Iterate
import CipherToDecoding.Rates.LPN

/-!
# From few checks to every noise rate

Section 14. The garbling gave a hard decoding problem with `N` columns and only `N ^ d` rows. Four steps lead from there
to every noise rate `N ^ (-φ)`.

1. The errors of the cipher's equations give a very sparse noise that hides linear dependence (`exists_noiseFills`).
2. With this noise, a few exact equations become any number of noisy ones (`NoiseFills.more_samples`). This already
   makes LPN hard at one polynomial rate, and from that we get many syndromes with a common support
   (`exists_commonSupport`).
3. With both, noisy equations become more exact equations for a longer secret (`NoiseFills.steps`).
4. A recursion over 2 and 3 lets the length grow much faster than the weight (`growsAtRatio`).

Standard reductions then turn noisy equations into LPN and syndrome decoding (`lowNoiseDecodingHard_of_errorRates`).
Throughout, `λ = 2 ^ s`, and a size is given by its exponent to the base `λ`. The notions of exact and noisy equations
are defined in `Rates/Shapes.lean`.
-/

namespace CipherToDecoding
open Cryptography

namespace Rates

/-- **Equation (14.1).** LPN is hard at some polynomial rate. -/
theorem NoiseFills.first_lpn {K : ℕ} (noise : NoiseFills K) (few : FewChecks) :
    ∃ d : ℕ, 0 < d ∧ DecisionLPN Polynomially fun k => (k : ℝ) ^ (-(1 / d : ℝ)) := by
  obtain ⟨a, exact⟩ := exists_exact few
  obtain ⟨S, length, weight, exact⟩ := exact (K + 4)
  generalize a * (K + 4 + 1) = d at length
  have d0 := Nat.cast_nonneg (α := ℝ) d
  have hard : ErrorRateHard (1 / (d + 2)) :=
    (noise.more_samples (n := 1) weight exact (by omega)).errorRateHard (length.weaken d.le_succ) d.succ_pos
      (by positivity) (by rw [one_div_mul_eq_div]; push_cast; exact (div_lt_one (by positivity)).2 (by linarith))
  refine ⟨d + 3, by omega, (hard.searchLPN (by positivity) ?_ ?_).decision⟩
  · exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  · exact (div_lt_one (by positivity)).2 (by push_cast; linarith)

/-- If the secret grows for long enough, only the ratio matters for the noise rate. -/
theorem GrowsAtRatio.errorRateHard {q i : ℕ} (grows : GrowsAtRatio q (q + i)) (few : FewChecks) {φ : ℝ} (nonneg : 0 ≤ φ)
    (below : φ * (q + i) < i) : ErrorRateHard φ := by
  obtain ⟨loss, unit, unit_pos, grows⟩ := grows
  obtain ⟨a, exact⟩ := exists_exact few
  obtain ⟨S, length, weight, exact⟩ := exact (loss + 2)
  generalize a * (loss + 2 + 1) = d at length
  obtain ⟨j, long⟩ := exists_nat_gt (φ * (d + loss + 3) / (i - φ * (q + i)))
  replace long := (div_lt_iff₀ (sub_pos.2 below)).1 (long.trans_le (Nat.cast_le.2 (Nat.le_mul_of_pos_left j unit_pos)))
  obtain ⟨T, ⟨_, -, added⟩, -, noisy⟩ := grows S _ _ weight exact (by omega) j
  generalize unit * j = m at *
  refine (noisy.weaken (n' := i * m) (by rw [add_mul]; omega)).errorRateHard (d := d + loss + 3 + (q + i) * m)
    ((length.add added).of_le fun s => by omega).weaken (by omega) nonneg ?_
  push_cast
  linarith

end Rates

open Rates in
/-- **Section 14.** Given the cipher's masks, decoding with few checks makes low-noise decoding hard. -/
theorem FewChecks.lowNoiseDecodingHard (few : FewChecks) {E : Secure} (M : Masks E) : LowNoiseDecodingHard := by
  obtain ⟨K, noise⟩ := exists_noiseFills M few
  obtain ⟨d, pos, lpn⟩ := noise.first_lpn few
  obtain ⟨q, q_pos, L, support⟩ := exists_commonSupport few pos lpn
  refine lowNoiseDecodingHard_of_errorRates fun φ hφ => ?_
  obtain ⟨i, large⟩ := exists_nat_gt (φ * q / (1 - φ))
  rw [div_lt_iff₀ (sub_pos.2 hφ.2)] at large
  exact (growsAtRatio noise (noise.steps support q_pos) q_pos i).errorRateHard few hφ.1.le (by linarith)

end CipherToDecoding
