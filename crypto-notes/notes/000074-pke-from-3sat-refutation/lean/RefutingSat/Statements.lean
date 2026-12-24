import RefutingSat.Definitions
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.Obfuscation
import Shared.Cryptography.Definitions.NoisyEquations

/-! # The two theorems of the introduction -/

noncomputable section
namespace RefutingSat
open Cryptography

/-- A dense formula has `n ^ 1.499` clauses. -/
def dense (n : ℝ) : ℝ := n ^ (1.499 : ℝ)

/-- A sparse formula has `2 ^ (log n) ^ a` clauses per variable. For `a < 1` this is less than any power of `n`. -/
def sparse (a n : ℝ) : ℝ := n * 2 ^ Real.logb 2 n ^ a

/-- **Theorem 1.1.** If circuits of polynomial size cannot refute dense random 3-SAT formulas, then there is public-key
encryption that is secure against chosen-ciphertext attacks. -/
def EncryptionFromDenseFormulas : Prop :=
  ∀ model, (∀ c : ℕ, RefutationIsHard model 3 dense fun n => n ^ c) → CCAEncryptionExists Polynomially

/-- **Theorem 1.1, second part.** If circuits of some subexponential size cannot refute them, then there is also an
indistinguishability obfuscator. Both it and the encryption scheme are `2 ^ t`-secure at the security parameter `t`. -/
def ObfuscationFromDenseFormulas : Prop :=
  ∀ model, ∀ δ > (0 : ℝ), RefutationIsHard model 3 dense (fun n => 2 ^ n ^ δ) →
    ObfuscationExists (AtSize (2 ^ ·)) ∧ CCAEncryptionExists (AtSize (2 ^ ·))

/-- LPN is hard for circuits of polynomial size at every constant noise rate, with any polynomial number of samples. -/
def ConstantNoiseLPNIsHard : Prop := ∀ η : ℝ, 0 < η → η < 1 / 2 → DecisionLPN Polynomially fun _ => η

/-- **Theorem 1.2,** which is the case `a = σ = 0.51`. If circuits of size `2 ^ n ^ σ` cannot refute sparse random 3-SAT
formulas, then LPN is hard, and there is public-key encryption that is secure against chosen-plaintext attacks. -/
def LPNFromSparseFormulas : Prop :=
  ∀ model, ∀ a > (1 / 2 : ℝ), ∀ σ > (1 / 2 : ℝ), RefutationIsHard model 3 (sparse a) (fun n => 2 ^ n ^ σ) →
    ConstantNoiseLPNIsHard ∧ EncryptionExists Polynomially

end RefutingSat
