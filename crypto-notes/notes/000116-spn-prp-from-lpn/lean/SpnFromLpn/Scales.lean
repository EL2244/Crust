import SpnFromLpn.Cipher
import SpnFromLpn.Scales.Choice
import SpnFromLpn.Estimates
import SpnFromLpn.Scales.Losses
import Shared.Cryptography.Monotonic

/-!
# A scale makes the cipher secure (Section 9.4)

A scale is one of the trees in the cipher. We put the parameters of a scale that suits the attacker (`Scales/Choice`) into
Theorem 9.15, and find that its bound is small (`Scales/Losses`).
-/

namespace SpnFromLpn
open Cryptography Filter Shared

/-- **The cipher is secure at every size `s ≥ R` for which there is a scale.** -/
theorem secure_of_scale : ∃ C : ℕ, ∀ {η : ℕ → ℝ} {N R s : ℕ}, HasScale C η N s → (4 * words N) ^ 2 ≤ R → R ≤ s →
    StrongPRP (spn toffoli (wiring N) R) s (1 / s) := by
  obtain ⟨c, secure⟩ := secure_of_lpn
  obtain ⟨C, fits, large⟩ := (scale_fits.and (eventually_ge_atTop (9 * c + 3))).exists
  refine ⟨C, fun {η N R s} ⟨i, j, scale⟩ rounds outlasts => ?_⟩
  have two : 2 ≤ s := le_trans (by have := lt_words N; omega) ((Nat.le_self_pow (by omega) _).trans (rounds.trans outlasts))
  obtain ⟨tall, size, advantage⟩ := scale_losses large two scale.long
  refine (secure (fits tall scale.fits) rounds outlasts (scale.low.trans ?_) (scale.hard.mono size le_rfl)).mono le_rfl
    advantage
  rw [Nat.cast_pow, ← pow_mul]
  exact one_div_natCast_pow_le le_rfl (by linarith [Nat.mul_le_mul_right (i + j) (show 2 * c ≤ C by omega)])

/-- The same for all large `N` and any sizes `S N`. Where `S N < R N`, we prove security at a larger polynomial size. -/
theorem secure_of_scales : ∃ C : ℕ, ∀ {η : ℕ → ℝ} {R S : ℕ → ℕ}, EnoughRounds words R →
    (∀ c, ∀ᶠ N in atTop, HasScale C η N (N ^ c)) → (∀ᶠ N in atTop, HasScale C η N (S N)) →
    AtSize S fun N => StrongPRP (spn toffoli (wiring N) (R N)) := by
  obtain ⟨C, secure⟩ := secure_of_scale
  refine ⟨C, fun {η R S} ⟨few, enough⟩ polynomial scales => ?_⟩
  obtain ⟨a, few⟩ := polyBounded_iff_eventually.1 few
  filter_upwards [polynomial a, scales, few, enough] with N polynomial scale few enough
  obtain small | large := le_total (S N) (N ^ a)
  · exact (secure polynomial enough few).mono small (one_div_natCast_le scale.pos small)
  · exact secure scale enough (few.trans large)

end SpnFromLpn
