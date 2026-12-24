import AlekhnovichSize.Size.Recipient.Syndromes
import AlekhnovichSize.Size.Recipient.UniformNoise

/-!
# An efficient recipient is no better than a channel decoder (Section 3.1)

Call a noise pattern *manageable* if the recipient often copes with it even when it is given random strings in place of the
sender's syndromes.

* Few patterns are manageable, because the recipient cannot cope with uniform noise. This uses the security of the KEM.
* The real noise is usually manageable, because the real syndromes are of no more use to the recipient than random strings. This
  uses the hardness of decoding.

Together these say that the noise is `Correctable`, a statement in which no circuit occurs.
-/

noncomputable section
namespace AlekhnovichSize
open Cryptography Filter Finset Real

namespace AlekhnovichKEM
variable {P : Exchange} (K : AlekhnovichKEM P) {s ρ : ℝ}

open Classical in
/-- The noise patterns that the recipient can cope with when it does not see the syndromes. -/
def manageable (e : Fin P.ℓA → Str P.n) : Finset P.Table := {Z | 1 / 8 ≤ K.blindAgreement (e, Z)}

/-- Few patterns are manageable. -/
theorem card_manageable_le {e} (rare : ((unif P.Table).ex fun Z => K.blindAgreement (e, Z)) ≤ 1 / 8 / 2 ^ s) :
    (#(K.manageable e) : ℝ) ≤ 2 ^ (P.ℓA * P.ℓB - s) := by
  classical
  have markov := (unif P.Table).pr_ge_le (fun Z => K.blindAgreement_nonneg (e, Z)) (c := 1 / 8) (by norm_num)
  have tables : (Fintype.card P.Table : ℝ) = 2 ^ (P.ℓA * P.ℓB : ℝ) := by rw [← Nat.cast_mul, rpow_natCast]; simp [pow_mul]
  rw [pr_unif, tables, div_le_iff₀ (by positivity)] at markov
  calc (#(K.manageable e) : ℝ) ≤ 1 / 8 / 2 ^ s / (1 / 8) * 2 ^ (P.ℓA * P.ℓB : ℝ) := markov.trans (by gcongr)
    _ = _ := by rw [rpow_sub two_pos]; ring

/-- If the syndromes are of little use, then noise that is not manageable makes the recipient fail three times in four. -/
theorem pr_not_manageable_le
    (useless : ∀ e Z, (∀ j, ρ ≤ (P.column e).mass (Z j)) → K.realAgreement e Z ≤ K.blindAgreement (e, Z) + 1 / 8) :
    (P.recipientErrors.ex fun e => ((P.column e).iid (Fin P.ℓB)).pr fun Z =>
      Z ∉ K.manageable e ∧ ∀ j, ρ ≤ (P.column e).mass (Z j)) ≤ 4 / 3 * K.failure := by
  simp only [K.failure_eq, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun e => Law.pr_le_ex _ (fun Z => by linarith [K.realAgreement_le_one e Z]) fun Z ⟨out, likely⟩ => ?_
  have : K.blindAgreement (e, Z) < 1 / 8 := by simpa [manageable] using out
  linarith [useless e Z likely]

end AlekhnovichKEM

/-- The hardness that keeps the eavesdropper out also limits the recipient: it corrects a fraction `2^(-λ + o(λ))` of all noise
patterns, and which ones does not depend on the sender's syndromes. -/
theorem eventually_correctable (c : ℕ) : ∀ᶠ lam : ℕ in atTop, ∀ (P : Exchange) (K : AlekhnovichKEM P), K.Achieves lam c →
    P.Correctable (nearly lam) (2 ^ (-lam / 2 : ℝ)) (4 / 3 * K.failure) := by
  filter_upwards [eventually_blind_uniform_noise c, eventually_ge_atTop 1000,
    show ∀ᶠ lam : ℕ in atTop, 64 * (lam : ℝ) ^ c ≤ 2 ^ logb 2 lam ^ 2 by growth,
    show ∀ᶠ lam : ℕ in atTop, (((lam : ℝ) ^ (10 * c + 1)) ^ 138) ^ 2 ≤ 2 ^ (lam / 2 : ℝ) by growth]
    with lam uniformNoise large loss room P K h
  refine ⟨K.manageable, fun e => K.card_manageable_le ((uniformNoise P K h e).trans ?_),
    K.pr_not_manageable_le fun e Z => (h.fits large).realAgreement_le h.senderHard ?_⟩
  · rw [nearly, rpow_sub two_pos, rpow_natCast, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rwa [← rpow_add two_pos, show (-lam / 2 + lam : ℝ) = lam / 2 by ring, Nat.cast_pow]

end AlekhnovichSize
