import PathHiding.Definitions.FunctionalEncryption
import PathHiding.Definitions.Obfuscators
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# Public-key encryption from an obfuscator smaller than the truth table

These are the results of the paper's introduction. `Polynomially` means security against circuits of polynomial size, and
no more. `CCAEncryptionExists` means a polynomial-time scheme for bits that is secure against adaptive chosen-ciphertext
attacks, and in which all but a negligible fraction of the keys decrypt without error.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

/-- **Theorem 1.1.** A one-way function and a compressing obfuscator give public-key encryption. -/
def MainTheorem : Prop :=
  OneWayFunctionExists Polynomially → CompressingObfuscatorExists Polynomially → CCAEncryptionExists Polynomially

/-- The same holds for subexponential security. -/
def SubexponentialForm : Prop :=
  OneWayFunctionExists Subexponentially → CompressingObfuscatorExists Subexponentially →
    CCAEncryptionExists Subexponentially

/-- It is enough that the obfuscator has `T ^ 0.99` gates for a table with `T` entries, or any other power below 1. -/
def AnyPowerBelowOne : Prop :=
  ∀ γ < (1 : ℝ), OneWayFunctionExists Polynomially → ObfuscatorWithWork (fun _ T => T ^ γ) Polynomially →
    CCAEncryptionExists Polynomially

/-- **Corollary 1.2.** Secret-key functional encryption gives public-key encryption. -/
def FromFunctionalEncryption : Prop := FunctionalEncryptionExists Polynomially → CCAEncryptionExists Polynomially

/-- The reason is that it gives both hypotheses of Theorem 1.1. -/
def FunctionalEncryptionGivesBoth : Prop :=
  FunctionalEncryptionExists Polynomially → OneWayFunctionExists Polynomially ∧ CompressingObfuscatorExists Polynomially

/-- SXiO is a special case of the hypothesis of Theorem 1.1. -/
def SXiOIsCompressing : Prop := SXiOExists Polynomially → CompressingObfuscatorExists Polynomially

/-- The answer to the question of Liu and Zhandry. An obfuscator that covers only efficiently checkable equivalences
gives public-key encryption. -/
def CheckableEquivalencesSuffice : Prop :=
  OneWayFunctionExists Polynomially → LogInputObfuscationExists Polynomially → CCAEncryptionExists Polynomially

/-! ## Tests of the definitions -/

/-- Descriptions are circuits, up to a polynomial (Lemma 7.4). -/
def DescriptionsAreCircuits : Prop :=
  ∀ l s, 0 < l → (∀ f : Str l → Str s, HasCirc f s → ∃ c : Description l s, c.run = f) ∧
    ∀ c : Description l s, HasCirc c.run ((l + s + s) ^ 2)

/-- For every power above 1 the obfuscator exists unconditionally, since it can print the truth table. So the saving in
work is all that is assumed. -/
def AnyPowerAboveOneIsFree : Prop := ∀ γ > (1 : ℝ), ObfuscatorWithWork (fun _ T => T ^ γ) Polynomially

/-- Each polynomial hypothesis above follows from ordinary error-free indistinguishability obfuscation and a one-way
function. -/
def HypothesesFollowFromObfuscation : Prop :=
  PerfectObfuscationExists Polynomially →
    LogInputObfuscationExists Polynomially ∧ SXiOExists Polynomially ∧ CompressingObfuscatorExists Polynomially ∧
      (∀ γ > (0 : ℝ), ObfuscatorWithWork (fun _ T => T ^ γ) Polynomially) ∧
      (OneWayFunctionExists Polynomially → FunctionalEncryptionExists Polynomially)

/-- So does the subexponential hypothesis, from subexponentially secure obfuscation. -/
def SubexponentialHypothesisFollows : Prop :=
  PerfectObfuscationExists Subexponentially → CompressingObfuscatorExists Subexponentially

end PathHiding
