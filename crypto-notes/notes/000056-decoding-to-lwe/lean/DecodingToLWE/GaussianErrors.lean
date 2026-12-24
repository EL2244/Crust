import DecodingToLWE.GaussianErrors.AddingNoise
import DecodingToLWE.GaussianErrors.Deconvolution
import DecodingToLWE.Samples.SmallErrors
import DecodingToLWE.Statements

/-! # Gaussian errors (Section 11.3)

The small errors are occasionally positive and never negative, so their sum with Gaussian noise would be a slightly skewed
Gaussian. The reduction adds noise that is skewed the opposite way (`exists_noise`). This can be done at any width s ≥ 1. -/

namespace DecodingToLWE
open Cryptography Filter
variable {𝒜 : Attackers} {ε : ℝ}

/-- **Gaussian errors with a regular secret.** Add the noise of Lemma 11.4 to the errors of Proposition 11.1. -/
theorem SmallErrorsAreHard.gaussian (h : SmallErrorsAreHard 𝒜) (hε : 0 < ε) : ForPolynomials fun n K =>
    ∀ (J m w l : ℕ) (s : ℝ), 2 ^ J ≤ (n : ℝ) ^ (1 / 2 - ε) → m ≤ K → 1 ≤ s → (n : ℝ) ^ ε ≤ w → 2 * w ≤ n →
      l ≤ (n : ℝ) ^ (1 - ε) → 𝒜.DecisionHard (regularLWE (2 ^ J) n m s w l) K (1 / K) := by
  for_polynomials [(h.forPolynomials hε).pow 50, (exists_noise hε).pow 50, .small_modulus (1 / 2 - ε), .rpow_le (1 - ε)]
    with n K small noise modulus rows J m w l s hJ hm hs many few hl
  have bounds := (modulus J hJ).2
  obtain ⟨χ, tail, hard⟩ := small J hJ
  obtain ⟨ν, gaussian⟩ := noise χ tail (2 ^ J) s hs
  have noisier := hard_with_more_noise (hard m w l (hm.trans (Nat.le_self_pow (by omega) K)) many few hl) ν bounds hm (rows l hl)
  exact hard_with_close_errors noisier gaussian bounds.two hm

/-- The case of a secret with ⌈n ^ ε⌉ ones and no error-free samples. -/
theorem SmallErrorsAreHard.gaussian_sparse_secret (h : SmallErrorsAreHard 𝒜) (hε : 0 < ε) (small : ε < 1) :
    ForPolynomials fun n K => ∀ (J : ℕ) (s : ℝ), 2 ^ J ≤ (n : ℝ) ^ (1 / 2 - ε) → 1 ≤ s →
      𝒜.CannotLearn (regular _ n ⌈(n : ℝ) ^ ε⌉₊) (plusError (discreteGaussianMod (2 ^ J) s)) K := by
  for_polynomials [(h.gaussian hε).pow 50, .few_blocks hε small, .small_modulus (1 / 2 - ε)] with n K hard few bounds J s hJ hs
  exact cannotLearn_regular (bounds J hJ).2 fun m hm =>
    hard J m _ 0 s hJ hm hs (Nat.le_ceil _) few (by rw [Nat.cast_zero]; positivity)

/-- **Theorem 6.4 (b).** -/
theorem lwe_modulo_powers_of_two (h : SmallErrorsAreHard 𝒜) : LWEModuloPowersOfTwo 𝒜 := fun ε hε c => by
  obtain ⟨θ, hθ, between⟩ := exists_between (lt_min hε one_pos)
  obtain ⟨smaller, small⟩ := lt_min_iff.1 between
  have wider : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 2 - ε) ≤ (n : ℝ) ^ (1 / 2 - θ) := by growth
  refine ForPolynomials.polynomially ?_
  for_polynomials [h.gaussian hε, (h.gaussian_sparse_secret hθ small).pow 50, .small_modulus (1 / 2 - ε), .pow_le c,
    .of_eventually wider] with n K regular sparse bounds samples wider S δ size advantage J m s hJ hm hs
  have uniform := (sparse J s (hJ.trans wider) hs).uniform_secret (bounds J hJ).2
  exact ⟨Attackers.Indist.mono (uniform.decisionHard (hm.trans samples)) size advantage,
    fun w l many few hl => Attackers.Indist.mono (regular J m w l s hJ (hm.trans samples) hs many few hl) size advantage⟩

end DecodingToLWE
