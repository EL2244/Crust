import Shared.Cryptography.PublicKey.Conversions
import VariableDensity.Asymptotics
import VariableDensity.Conjectures
import VariableDensity.Conjectures.MatrixForm
import VariableDensity.ImmenseSizes
import VariableDensity.Reduction
import VariableDensity.Scheme.Time

/-!
# Variable-density LPN implies public-key encryption

The proof is a chain of four steps.

1. The conjecture of Boyle et al. says that `F` is exponentially hard (`Conjectures`).
2. The reduction turns samples of `F` into samples of LPN with a sparse secret and low noise (`reduction_to_lpn`, in
   `Reduction`). This is most of the work.
3. Rows of length `N` have room for the function at `n = Θ(log² N / (log log N)³)`, and inherit its hardness (`Asymptotics`).
4. Alekhnovich's scheme with these parameters is fast, correct, and nearly as secure as LPN is hard (`scheme_is_fast`,
   `scheme_is_correct` and `security_from_lpn`, in the folder `Scheme`).
-/

noncomputable section
namespace VariableDensity

/-- **Theorem 3.5, for LPN.** -/
theorem hardness_of_lpn : HardnessOfLPN := reduction_to_lpn.hardnessOfLPN

/-- **Theorem 1.1, and Theorem 3.5 for the scheme.** -/
theorem main_theorem : MainTheorem := ⟨scheme_is_fast, scheme_is_correct, hardness_of_lpn.scheme_secure⟩

/-- **The title.** -/
theorem gives_public_keys : GivesPublicKeys := fun assumption => by
  obtain ⟨ε', pos, secure⟩ := hardness_of_lpn.scheme_secure assumption
  have encryption := encryptionExists_of_secure (resists_polynomials pos (secure.mono fun _ ⟨_, hides, _⟩ => hides))
  exact ⟨encryption, encryption.keyAgreementExists⟩

theorem less_hardness_suffices : LessHardnessSuffices := reduction_to_lpn.lessHardnessSuffices

theorem subexponential_hardness_suffices : SubexponentialHardnessSuffices := less_hardness_suffices _ (by growth)

theorem exact_security : ExactSecurity := reduction_to_lpn.exactSecurity

theorem conjecture_suffices : ConjectureSuffices := by
  rintro (first | matrices | second)
  exacts [first.variableDensityLPN, matrices.variableDensityLPN, second.variableDensityLPN]

end VariableDensity
