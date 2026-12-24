import BeyondAlekhnovich.Main
import BeyondAlekhnovich.Sanity
import Shared.Cryptography.Noise.Encryption
import WorstCaseCodes.Alekhnovich.NoisierLPN
import WorstCaseCodes.Alekhnovich.Scheme
import WorstCaseCodes.Converse
import WorstCaseCodes.Hardness
import WorstCaseCodes.Reduction

/-!
# The results of the introduction

They follow from the reduction `decoder_from_solver` (Section 3) and the converse `decoding_from_lpn` (Section 4).
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Filter Shared

/-- **Theorem 1.2.** -/
theorem lpn_from_decoding : LPNFromDecoding := lpn_from_decoding_of decoder_from_solver

theorem breaking_lpn_decodes : BreakingLPNDecodes := breaking_lpn_decodes_of decoder_from_solver

/-- **Footnote 1.** -/
theorem noisier_lpn_hard : NoisierLPNHard := fun a φ a_pos φ_pos lt hard _ _ poly noise =>
  (lpn_from_decoding a φ a_pos φ_pos lt hard).noisier φ_pos (fun k => k) (.of_forall (Nat.le_self_pow two_ne_zero))
    poly noise

/-- A slightly larger `φ` pays for halving the number of unknowns. -/
theorem alekhnovich_secure_of_not_easy {a φ : ℝ} (a_pos : 0 < a) (φ_pos : 0 < φ) (lt : φ < 1 - 2 * a)
    (hard : ¬DecodingEasy a) (errors : ∀ k, Law (Str (2 * k)))
    (noise : ∀ᶠ k : ℕ in atTop, NoiseAtLeast ((k : ℝ) ^ (-φ)) (errors k)) :
    Polynomially fun k => (alekhnovichScheme k (errors k)).Hides := by
  have lpn {φ : ℝ} (pos : 0 < φ) (lt : φ < 1 - 2 * a) : LPNHard φ :=
    by_contra fun broken => hard (breaking_lpn_decodes a φ a_pos pos lt broken)
  obtain ⟨φ', larger, lt'⟩ := exists_between lt
  have φ'_pos := φ_pos.trans larger
  have lower : ∀ᶠ k : ℕ in atTop, ((k / 2 : ℕ) : ℝ) ^ (-φ') ≤ (k : ℝ) ^ (-φ) := by growth
  exact alekhnovichScheme_hides
    ((lpn φ_pos lt).noisier φ_pos (fun k => k) (.of_forall (Nat.le_self_pow two_ne_zero)) (by fun_prop) noise)
    ((lpn φ'_pos lt').noisier φ'_pos (· / 2) (by growth) (by fun_prop)
      ((noise.and lower).mono fun _ both => both.1.mono both.2))

/-- **Alekhnovich's scheme is secure.** -/
theorem alekhnovich_secure : AlekhnovichSecure := fun _ _ a_pos φ_pos lt hard =>
  alekhnovich_secure_of_not_easy a_pos φ_pos lt hard.not_easy

/-- **The front page.** -/
theorem breaking_alekhnovich_decodes : BreakingAlekhnovichDecodes := fun errors noise broken => by_contra fun hard =>
  broken (alekhnovich_secure_of_not_easy (φ := 0.51) (by norm_num) (by norm_num) (by norm_num) hard errors noise)

theorem breaking_alekhnovich_at_weight_decodes : BreakingAlekhnovichAtWeightDecodes := by
  intro a ε a_pos ε_pos lt broken
  obtain ⟨φ, above, below⟩ := exists_between (by linarith : 1 / 2 + ε < 1 - 2 * a)
  have range : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-φ) * (2 * k : ℕ) ≤ ⌈(k : ℝ) ^ (1 / 2 - ε)⌉₊ ∧
      2 * ⌈(k : ℝ) ^ (1 / 2 - ε)⌉₊ ≤ 2 * k := by growth
  exact by_contra fun hard => broken (alekhnovich_secure_of_not_easy a_pos (by linarith) below hard _
    (range.mono fun k both => .inr ⟨_, both.1, both.2, rfl⟩))

/-- **Public-key encryption for `a < 1/4`.** -/
theorem public_keys_below_quarter : PublicKeysBelowQuarter := by
  intro a a_pos lt hard
  obtain ⟨φ, above, below⟩ := exists_between (by linarith : 1 / 2 < 1 - 2 * a)
  exact DecisionLPN.encryptionExists (C := 1) (lpn_from_decoding a φ a_pos (by linarith) below hard) (by growth)

/-- By Theorem 1.2 of the note `pke-from-lpn-beyond-alekhnovich`. -/
theorem public_keys_or_decoder : PublicKeysOrDecoder := by
  intro a a_pos lt
  obtain ⟨φ, above, below⟩ := exists_between (by linarith : 0 < 1 - 2 * a)
  exact (em (LPNHard φ)).imp (BeyondAlekhnovich.encryption_from_lpn.encryptionExists above)
    (breaking_lpn_decodes a φ a_pos above below)

/-- **Public-key encryption for `a < 1/2`.** -/
theorem public_keys_below_half : PublicKeysBelowHalf := fun a a_pos lt hard =>
  (public_keys_or_decoder a a_pos lt).resolve_right hard.not_easy

/-- **The corollary of Theorems 1.2 and 1.3.** -/
theorem lpn_iff_decoding : LPNIffDecoding := by
  constructor
  · intro lpn a a_pos lt
    obtain ⟨φ, above, below⟩ := exists_between (by linarith : 1 - a / 2 < 1)
    exact decoding_from_lpn a φ lt above below (lpn φ (by linarith) below)
  · intro hard φ φ_pos lt
    obtain ⟨a, above, below⟩ := exists_between (by linarith : 0 < (1 - φ) / 2)
    exact lpn_from_decoding a φ above φ_pos (by linarith) (hard a above (by linarith))

end WorstCaseCodes
