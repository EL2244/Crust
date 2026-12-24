import SpnFromLpn.Statements
import SpnFromLpn.Decoder
import SpnFromLpn.WeakPRF.ManyDecks
import Shared.Cryptography.Noise.Sanity
import Shared.LinearAlgebra.Growth

/-!
# Shuffling and cutting is a weak pseudorandom function (Theorem 7.1)

The decoder gives a plan that survives `t` errors (`noise_cancellation`). With it the reduction turns noisy samples into
decks whose final orders are exact (`weaklyPseudorandom_of_plan`), by a small circuit (`deal_hasCirc`).
-/

namespace SpnFromLpn
open Complexity Cryptography Reduction Shared

/-- **Theorem 7.1.** -/
theorem shuffleAndCut_isWeakPRF : ShuffleAndCutIsWeakPRF := by
  intro Γ ρ _ _ _ _ τ hτ
  have := Fintype.ofFinite ρ
  obtain ⟨c, plans⟩ := noise_cancellation hτ
  obtain ⟨K, circuit⟩ := deal_hasCirc τ
  let r := Nat.card ρ
  have card : Fintype.card ρ = r := Nat.card_eq_fintype_card.symm
  obtain ⟨C, size⟩ := PolyBounded.exists_le_pow
    (f := fun x => x ^ c * K + (x ^ c * r * x + x ^ c * r) * ((r + 1) * x ^ c * x + (r + 1) * x ^ c + 1)) (by fun_prop)
  refine ⟨c, C, fun t N q S ht hN => ?_⟩
  intro M₀
  have fromLPN (η ε : ℝ) (low : η ≤ 1 / (2 * M₀)) (hard : (lpn N (q * M₀) η).DecisionHard (S + q * (t * N) ^ C) ε) :
      WeaklyPseudorandom (shuffleAndCut τ N (t ^ c)) q S (ε + 2 * q / 2 ^ t) := by
    obtain ⟨ι, _, plan, few, good⟩ := plans t ht
    refine weaklyPseudorandom_of_plan hτ good (s := (t * N) ^ C) (η := η) (fun p => (circuit p).mono ?_) ?_
      (NoisyEquations.DecisionHard.fewer hard (by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_le_mul_left q few))
    · have h1 : t ≤ t * N := Nat.le_mul_of_pos_right _ hN
      have h2 : N ≤ t * N := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : Fintype.card ι ≤ (r + 1) * (t * N) ^ c := few.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 c))
      refine le_trans ?_ (size (t * N) (ht.trans h1))
      simp only [len_prod, len_matrix, len_fun, len_F2, Fintype.card_prod, Fintype.card_fin, mul_one, card]
      gcongr
    · have pos : (0 : ℝ) < M₀ := Nat.cast_pos.2 (Nat.mul_pos r.succ_pos (Nat.pow_pos (by omega)))
      calc Fintype.card ι * η ≤ Fintype.card ι * (1 / (2 * M₀)) := by gcongr
        _ ≤ M₀ * (1 / (2 * M₀)) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) (by positivity)
        _ = 1 / 2 := by field_simp
  -- With a long enough key the samples are truly uniform, even without noise.
  refine ⟨fromLPN, fun long => fromLPN 0 _ (by positivity) (Indist.mono lpn_few_equations le_rfl ?_)⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) long

end SpnFromLpn
