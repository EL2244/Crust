import EquivalenceEncryption.Statements
import EquivalenceEncryption.Scheme.Decryption

/-! # The scheme (Section 8)

The noise is designed in the Fourier domain (`Scheme/Noise`). That gives a formula for the bias of every weighted sum of a noisy
table (`Scheme/Fourier`), and at the secret sum the bias is large enough to decrypt with (`Scheme/Decryption`). -/

noncomputable section
namespace EquivalenceEncryption

theorem noise_is_band_limited : NoiseIsBandLimited := by
  intro p B wide small transform
  have pos : 0 < B := by omega
  have eq (a : ℤ) : transform a = noiseBias B (a : 𝔽 p) := sum_χ_mul_stdAddChar B _
  simp only [eq, Complex.ofReal_ne_zero, Complex.ofReal_re, Int.cast_one]
  exact ⟨fun y => ⟨mass_noise pos small y, χ_neg B y, χ_le B y⟩, fun _ => small_of_noiseBias_ne_zero,
    congrArg _ (noiseBias_one pos small), le_noiseBias pos small⟩

theorem any_solution_decrypts : AnySolutionDecrypts := fun _ _ _ _ _ _ => pr_decrypt_wrongly

end EquivalenceEncryption
