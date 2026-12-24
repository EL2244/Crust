import OTThreshold.Channels.Unfair
import OTThreshold.PlainCommunication
import OTThreshold.Threshold

/-! # The threshold meets the limit of plain communication (Sections 2 and 10.4) -/

namespace OTThreshold
open Complexity

variable {S : Source F2 F2} {γ : ℝ}

theorem Source.givesOT {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (alice : adv₂ S.forAlice ≤ a) (bob : adv₂ S.forBob ≤ b)
    (past : √(a * b) < S.correlation) : S.GivesOT := by
  obtain ⟨Amp, works, -⟩ := threshold_for_sources _ a b ha hb past
  refine ⟨Amp, _, .inv_two_pow, fun κ => ?_⟩
  obtain ⟨error, sender, receiver⟩ := works κ S le_rfl
  exact ⟨sender alice, receiver bob, error⟩

theorem threshold_is_exact : ThresholdIsExact := fun a b a0 a1 b0 b1 => by
  have rate {x : ℝ} (le : x ≤ 1) : 0 ≤ (1 - √x) / 2 ∧ (1 - √x) / 2 ≤ 1 :=
    ⟨by linarith [Real.sqrt_le_one.2 le], by linarith [Real.sqrt_nonneg x]⟩
  have mean (x : ℝ) : 1 - 2 * ((1 - x) / 2) = x := by ring
  refine ⟨?_, ?_, ?_, (Source.RevealsMore.refl _).not_givesOT (isPlain_noisyCopies _ _)⟩
  · rw [(noisyCopies_forAlice _ (rate a1).1 (rate a1).2).adv₂_eq, mean, Real.sq_sqrt a0]
  · rw [(noisyCopies_forBob _ (rate b1).1 (rate b1).2).adv₂_eq, mean, Real.sq_sqrt b0]
  · rw [correlation_noisyCopies (rate b1).1 (rate b1).2 (rate a1).1 (rate a1).2, mean, mean, Real.sqrt_mul a0, mul_comm]

theorem rabins_channel : RabinsChannel := by
  obtain ⟨correlation, alice, bob⟩ := rabinChannel_parameters
  refine ⟨correlation, alice, bob, Source.givesOT (by norm_num) (by norm_num) alice.le bob.le ?_⟩
  rw [correlation]
  exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

/-! ## Parties who are at most `1 - γ` sure

Both mean-square advantages are then at most `(1 - 2γ)²`, so the threshold stands at disagreement `2γ(1 - γ)`. -/

namespace Source.AtMostSure

theorem adv₂_le (h : S.AtMostSure (1 - γ)) : adv₂ S.forAlice ≤ (1 - 2 * γ) ^ 2 ∧ adv₂ S.forBob ≤ (1 - 2 * γ) ^ 2 := by
  have sq_le {x : ℝ} (h : (1 + |x|) / 2 ≤ 1 - γ) : x ^ 2 ≤ (1 - 2 * γ) ^ 2 :=
    sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg x) (by linarith) 2
  exact ⟨S.views.ex_le_const_support fun v hv => sq_le (h v hv).1, S.views.ex_le_const_support fun v hv => sq_le (h v hv).2⟩

/-- The amplifier depends on `γ` and `δ` alone, and not on the form of the views. -/
theorem exists_amplifier {δ : ℝ} (lt : γ < 1 / 2) (past : δ < 2 * γ * (1 - γ)) :
    ∃ Amp : Amplifier F2 F2, ∀ S : Source F2 F2, S.AtMostSure (1 - γ) → 1 - S.agreement ≤ δ →
      ∀ κ, (Amp.run κ S).IsWeakOT (1 / 2 ^ κ) (1 / 2 ^ κ) (1 / 2 ^ κ) := by
  have pos : 0 < (1 - 2 * γ) ^ 2 := pow_pos (by linarith) 2
  obtain ⟨Amp, works, -⟩ := threshold_for_sources (1 - 2 * δ) _ _ pos pos (by rw [Real.sqrt_mul_self pos.le]; linarith)
  refine ⟨Amp, fun S sure agree κ => ?_⟩
  obtain ⟨error, sender, receiver⟩ := works κ S (by rw [correlation_eq_agreement]; linarith)
  exact ⟨sender sure.adv₂_le.1, receiver sure.adv₂_le.2, error⟩

theorem givesOT (h : S.AtMostSure (1 - γ)) (lt : γ < 1 / 2) (past : 1 - S.agreement < 2 * γ * (1 - γ)) : S.GivesOT :=
  let ⟨Amp, works⟩ := exists_amplifier lt past
  ⟨Amp, _, .inv_two_pow, works S h le_rfl⟩

theorem le_of_isPlain (h : S.AtMostSure (1 - γ)) (plain : IsPlain S.views) : 2 * γ * (1 - γ) ≤ 1 - S.agreement := by
  have le := plain.correlation_le.trans
    (Real.sqrt_le_sqrt (mul_le_mul h.adv₂_le.1 h.adv₂_le.2 (adv₂_nonneg _) (sq_nonneg _)))
  rw [Real.sqrt_mul_self (sq_nonneg _), correlation_eq_agreement] at le
  linarith

end Source.AtMostSure

theorem eighty_two_percent : EightyTwoPercent := by
  have h0 : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have h1 : (1 / 10 : ℝ) ≤ 1 := by norm_num
  rw [EightyTwoPercent, show (0.9 : ℝ) = 1 - 1 / 10 by norm_num, show (0.1 : ℝ) = 1 / 10 by norm_num,
    show (0.82 : ℝ) = 82 / 100 by norm_num]
  refine ⟨⟨fun v hv => ⟨?_, ?_⟩, ?_⟩, fun π sure => ?_, fun S sure above => sure.givesOT (by norm_num) (by linarith)⟩
  · exact ((noisyCopies_forAlice _ h0 h1).confidence_eq (by norm_num) hv).le
  · exact ((noisyCopies_forBob _ h0 h1).confidence_eq (by norm_num) hv).le
  · linarith [correlation_noisyCopies h0 h1 h0 h1, (noisyCopies (1 / 10) (1 / 10)).correlation_eq_agreement]
  · linarith [sure.le_of_isPlain (isPlain_source π)]

theorem unfair_channels : UnfairChannels := fun γ δ pos le lt S channel => by
  constructor
  · intro gives
    by_contra! trivial
    obtain ⟨S', channel', plain⟩ := exists_plain_unfairChannel pos.le le lt trivial
    exact (channel.revealsMore channel' pos.le (le.trans_lt lt)).not_givesOT plain gives
  · intro past
    have agreement := channel.agreement_eq (by linarith) (by linarith)
    exact channel.atMostSure.givesOT (by linarith) (by linarith)

end OTThreshold
