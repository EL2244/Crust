import DecodingToLWE.FewerErrors
import DecodingToLWE.Main
import OneHardCode.Main

/-! # Exponentially hard decoding is enough

The main theorem asks for Exp-Decoding together with All-Weights. The companion note *one-hard-code-suffices* derives the second from the
first, for classical circuits. `FewerErrors.lean` puts that result in our words, and this is the only file that uses its proof. -/

namespace DecodingToLWE
open Cryptography

/-- **Corollary 6.5.** -/
theorem exp_decoding_suffices : ExpDecodingSuffices := fun h =>
  have assumption : DecodingAssumption .classical := .inr ⟨h, h.allWeights OneHardCode.fewer_errors⟩
  ⟨assumption, main_theorem _ assumption⟩

/-- **Theorem 1.1** is the case b = 1/2. -/
theorem hard_decoding_implies_lwe : HardDecodingImpliesLWE := fun γ pos h => by
  refine (exp_decoding_suffices ⟨1 / 2, ⟨by norm_num, by norm_num⟩, γ, pos, ?_⟩).2.highNoiseLWE
  simp only [Real.sqrt_eq_rpow] at h
  exact h

end DecodingToLWE
