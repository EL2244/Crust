import AlekhnovichSize.Size.ManyVectors.Decoder
import Shared.Cryptography.Noise.LPN

/-!
# Many vectors: the recipient would be a decoder (Section 3.2 and Appendix A.4)

A public key with more than `λ / lg² λ` syndromes fits in `λ^(5/2)` bits only if the syndromes are short. Security then forces
an error rate of about `λ^(-1/2)` or more. At that rate, low-noise LPN makes decoding hard in a random code of dimension
`λ / lg² λ`. But the recipient is a decoder for such codes.
-/

noncomputable section
namespace AlekhnovichSize
open Cryptography Filter Real

/-- A small KEM with many vectors has length at most `d³` and an error rate of at least `d^(-1/2-ε)`. -/
theorem eventually_high_rate (c : ℕ) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) : ∀ᶠ lam : ℕ in atTop, ∀ P : Exchange, P.Sound lam c →
    lam / logb 2 lam ^ 2 < P.ℓA → P.ℓA * P.kA + P.ℓB * P.kB ≤ γ * (lam : ℝ) ^ (5 / 2 : ℝ) →
      P.n ≤ smallDimension lam ^ 3 ∧ (smallDimension lam : ℝ) ^ (-1 / 2 - ε) ≤ P.tB / P.n := by
  filter_upwards [eventually_spread c 1,
    show ∀ᶠ lam : ℕ in atTop, γ * (lam : ℝ) ^ (5 / 2 : ℝ) ≤ (smallDimension lam : ℝ) ^ 3 by growth,
    show ∀ᶠ lam : ℕ in atTop,
      (smallDimension lam : ℝ) ^ (-1 / 2 - ε) * (γ * (lam : ℝ) ^ (5 / 2 : ℝ)) < (lam / logb 2 lam ^ 2) ^ 2 by growth]
    with lam spread short rate P h many small
  have length : (P.n : ℝ) ≤ P.ℓA * P.kA + P.ℓB * P.kB := by
    exact_mod_cast add_le_add (Nat.le_mul_of_pos_left P.kA h.positive.1) (Nat.le_mul_of_pos_left P.kB h.positive.2.1)
  refine ⟨by exact_mod_cast length.trans (small.trans short), (lt_of_mul_lt_mul_right (rate.trans_le ?_) (by positivity)).le⟩
  calc (lam / logb 2 lam ^ 2 : ℝ) ^ 2 ≤ P.tB * P.kA / P.n * P.ℓA :=
        (sq _).trans_le (mul_le_mul (by simpa only [one_mul] using (spread P h).2) many.le (by positivity) (by positivity))
    _ = P.tB / P.n * (P.ℓA * P.kA) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity)).trans small) (by positivity)

/-- LPN makes decoding hard at every higher error rate. Take `n` of the samples, add noise until the rate is `t / n`, and hope
that there are exactly `t` errors. -/
theorem decoding_hard_of_lpn {d m n t S T : ℕ} {η ε : ℝ} (hard : (lpn d m η).SearchHard T ε) (length : n ≤ m) (rate : η ≤ t / n)
    (light : 2 * t ≤ n) (size : S + 2 * n * (d + 1) + d ≤ T) : (decoding n d t).SearchHard S ((n + 1) * ε) :=
  decoding_of_lpn_at_mean (lpn_search_mono hard le_rfl length rate
    (div_le_of_le_mul₀ n.cast_nonneg (by norm_num) (by linarith [show (2 * t : ℝ) ≤ n by exact_mod_cast light])) size) (by omega)

/-- If low-noise LPN is hard, then a recipient with many vectors cannot bring the size down to `O(λ^(5/2))`. -/
theorem many_vectors (lpnHard : LowNoiseLPN) (c : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ lam : ℕ in atTop, ∀ (P : Exchange) (K : AlekhnovichKEM P), K.Achieves lam c → K.failure ≤ 1 / 2 →
      lam / logb 2 lam ^ 2 < P.ℓA → γ * (lam : ℝ) ^ (5 / 2 : ℝ) < P.ℓA * P.kA + P.ℓB * P.kB := by
  obtain ⟨ε, hε, lpnHard⟩ := lpnHard
  obtain ⟨a, decodes⟩ := eventually_decodes c
  have large : Tendsto (fun lam => smallDimension lam) atTop atTop := by growth
  filter_upwards [decodes, eventually_sound c, eventually_high_rate c hγ hε, large.eventually (lpnHard (2 * a + 5)),
    show ∀ᶠ lam : ℕ in atTop, lam ^ a + 2 * smallDimension lam ^ 3 * (smallDimension lam + 1) + smallDimension lam ≤
      smallDimension lam ^ (2 * a + 5) by growth,
    show ∀ᶠ lam : ℕ in atTop,
      (((smallDimension lam ^ 3 : ℕ) + 1) * (1 / (smallDimension lam ^ (2 * a + 5) : ℕ)) : ℝ) ≤ 1 / (lam ^ a : ℕ) by growth]
    with lam decodes sound highRate hard size loss P K h works many
  by_contra! small
  obtain ⟨length, rate⟩ := highRate P (sound P K h) many small
  have decodingHard := decoding_hard_of_lpn (S := lam ^ a) hard length rate (by linarith [h.admissible.weights.2])
    (le_trans (by gcongr) size)
  exact decodes P K h works (Unpredictable.mono decodingHard le_rfl (le_trans (by gcongr) loss))

end AlekhnovichSize
