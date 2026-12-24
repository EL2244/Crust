import ShannonKEM.ClassicalSecurity.ManyCiphertexts.ProgrammingTheMatrix
import ShannonKEM.GeneralForm.Transform
/-!
# What the security proof needs to know about a parameter set

The secret vectors are nearly uniform, and decryption rarely fails. Both are proved in
`DecryptionFailures.lean`.
-/
noncomputable section
namespace ShannonKEM.Scheme
open Basic Transform
variable [Coding]

/-- The vectors of a key and those of the sender have the right weights. They are at most `ca` and `cb`
times as likely to take any value as uniform vectors of these weights are. -/
def VectorsNearlyUniform (R : Parameters) (ca cb : ℚ) : Prop :=
  ∃ (wa : R.encryption.Sk → Secret R.shape)
    (wb : (Fin R.encryption.coinBlocks → Block) → Noise R.shape),
    (∀ x : R.encryption.Sk, R.keyVectors x = fun i => (wa x i).1) ∧ SamplesSender R wb ∧
      NearlyUniform ca wa ∧ NearlyUniform cb wb

/-- In addition, the worst of `U` keys has a mean failure probability of at most `δ U`. -/
def FailuresAndSampling (R : Parameters) (δ : ℕ → ℚ) (ca cb : ℚ) : Prop :=
  (∀ U, R.encryption.withLongTag.WorstKeyFailure U (δ U)) ∧ VectorsNearlyUniform R ca cb

end ShannonKEM.Scheme
