import ThreeXors.KinderWorld.Definitions
import ThreeXors.Paper.Definitions

/-! # A kinder world: the theorems -/

noncomputable section
namespace ThreeXors.KinderWorld
open Filter Complexity Cryptography BeyondAlekhnovich

/-- The noise D suits the scheme with J = n^d and N = n^m. -/
structure IsGoodNoise (d m : ℕ) (D : ∀ n, Law (Fin (n ^ d + 1) → Mat (n ^ m))) : Prop where
  /-- Anyone can draw it. -/
  samplable : Samplable D
  /-- It is always a product of inner dimension below N/4. -/
  low_rank : ∀ᶠ n in atTop, ∀ E ∈ (D n).support, ∃ u v, IsBorderNoise u v E ∧ 4 * (u + v) < n ^ m
  /-- (T, T(s) + E) is pseudorandom for uniform T and s that are independent of E. -/
  hides : Polynomially fun n => HidesSecret (D n) (n ^ d)

/-- With any such noise, the three-line scheme runs in polynomial time and, for large n, never errs. The public key and the
ciphertext together look uniform, whatever the message μ is. -/
def SchemeWorks : Prop := ∀ d m D, IsGoodNoise d m D →
  let E n := scheme (n ^ d) (n ^ m) (D n)
  Encryption.IsEfficient E ∧ (∀ᶠ n in atTop, (E n).Correct 0) ∧
    Polynomially fun n S ε => ∀ μ, Pseudorandom ((E n).view fun _ => μ) S ε

/-- **Garbling makes the noise independent.** Pads and labels give such a noise. -/
def IndependentNoise : Prop := LowRankPadsExist → HardHintProblemsExist → ∃ d m D, IsGoodNoise d m D

/-- **Pads and labels give public-key encryption.** -/
def PadsAndLabelsGiveEncryption : Prop := LowRankPadsExist → HardHintProblemsExist → EncryptionExists Polynomially

/-- **Section 3.** If Goldreich's function is one-way, for a balanced predicate and a polynomial stretch, then the assumption on labels
holds. -/
def GoldreichGivesLabels : Prop := ∀ k (P : Str k → F2) m, Paper.IsBalanced P → Paper.HasPolynomialStretch m →
  Paper.HardToInvert P m Polynomially → HardHintProblemsExist

/-- The two assumptions are consistent if LPN is hard at some inverse-polynomial noise rate. This is only a check on the
definitions. Its proof starts from `BorderNoiseHides` of note 000053 on LPN, where the noise is already independent, so it is no new
route from LPN to encryption. -/
def KindUnderLPN : Prop := ∀ δ > (0 : ℝ), LPN δ → LowRankPadsExist ∧ HardHintProblemsExist

end ThreeXors.KinderWorld
