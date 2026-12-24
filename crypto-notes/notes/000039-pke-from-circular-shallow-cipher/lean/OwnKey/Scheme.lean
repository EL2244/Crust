import BlockCiphers.Scheme
import OwnKey.Scheme.KeyDependentMessages
import OwnKey.Scheme.TruthTables
import OwnKey.Scheme.UniversalMap

/-! # What we take from the companion paper (note 000023)

The public-key scheme is that of *Public-Key Encryption from Shallow Block Ciphers*. It is secure if no natural property
recognizes the truth tables of shallow functions, and if the hint problem is hard (`Scheme.Requirements`). A secret-key
scheme that can encrypt the bits of its own key may take the place of the hint problem.

The running time and the security of the scheme are proved in the project `block-ciphers`, and we use two theorems of
its module `BlockCiphers.Scheme`. The files in the folder `Scheme` show that our hypotheses imply those of the two
theorems, and that their conclusion implies ours. Most of the companion's definitions have the prefix `ThreeXors`, after
the paper on which it builds, and the project `bridges` relates them to those of the shared library. -/

namespace OwnKey
open Filter

/-- **Fact 7.7(a).** The two requirements give PKE(β) for every β. -/
theorem encryption_from_hint_problem (no_property : ¬NaturalPropertiesExist) (hard : HintProblemIsHard) (β : ℝ) :
    PKE β :=
  let ⟨_, above⟩ := exists_gt (max 1 β)
  pke_of_fractions (max_lt_iff.1 above).1 (max_lt_iff.1 above).2
    (BlockCiphers.scheme_from_hint_problem (not_existAgainstNC1 no_property))
    fun g _ pos _ _ => hard.universal g pos

/-- **Fact 7.7(b).** In place of the hint problem, let some secret-key scheme of size m be affine-KDM secure against
size 2^((log m)^γ), for all large m. Then PKE(β) holds for all β < γ. -/
theorem encryption_from_kdm (no_property : ¬NaturalPropertiesExist) {γ : ℝ} (one_lt : 1 < γ)
    (secure : ∀ᶠ m in atTop, ∃ T ≤ m, ∃ S : SecretKeyScheme T, S.AffineKDMSecure (quasiPolynomial γ m)) :
    ∀ β < γ, PKE β := fun _ lt =>
  pke_of_fractions one_lt lt (BlockCiphers.scheme_from_key_dependent_messages (not_existAgainstNC1 no_property))
    fun _ _ pos above_one below => projectionKDM_of_affineKDM pos above_one below secure

end OwnKey
