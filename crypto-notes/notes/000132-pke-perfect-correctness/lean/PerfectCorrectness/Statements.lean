import PerfectCorrectness.Definitions
import PerfectCorrectness.Relativized

/-! # The results of "Perfect Correctness from Subexponential Security" -/

namespace PerfectCorrectness
open Complexity Cryptography

/-- Encryption, key encapsulation and key agreement that are secure at the level `L`, and fail at most a quarter of the
time, can be made perfectly correct and polynomially secure. The number of messages does not increase: a nondecreasing
bound `μ` on it holds for the new protocol too. -/
structure ErrorsCanBeRemoved (L : Level) : Prop where
  encryption : FaultyEncryptionExists L → PerfectEncryptionExists
  encapsulation : FaultyKEMExists L → PerfectKEMExists
  keyAgreement : ∀ μ, Monotone μ → FaultyKeyAgreementIn μ L → PerfectKeyAgreementIn μ

/-- **The result of the title.** A subexponentially secure one-way function gives a non-interactive commitment, and
subexponentially secure schemes can be made perfectly correct. -/
def SubexponentialSecuritySuffices : Prop :=
  (OneWayFunctionExists Subexponentially → CommitmentExists) ∧ ErrorsCanBeRemoved Subexponentially

/-- **Theorem 4.3.** Somewhat more than half-exponential security is enough. -/
def SuperHalfExponentialSecuritySuffices : Prop :=
  ∀ s, SizeBound s → SuperHalfExponential s →
    (OneWayFunctionExists (AtSize s) → CommitmentExists) ∧ ErrorsCanBeRemoved (AtSize s)

/-- **Theorem 4.4.** Given a one-way function and the circuit lower bound that derandomizes BPP, polynomial security is
enough, and the method extends to obfuscation. -/
def CircuitLowerBoundSuffices : Prop :=
  OneWayFunctionExists Polynomially → ERequiresExponentialCircuits →
    CommitmentExists ∧ ErrorsCanBeRemoved Polynomially ∧ (FaultyObfuscationExists → PerfectObfuscationExists Polynomially)

/-- **Corollary 4.5.** A one-way function that is exponentially secure in its input length has the same consequences. -/
def ExponentialOneWayFunctionSuffices : Prop :=
  OneWayFunctionExists Exponentially →
    CommitmentExists ∧ ErrorsCanBeRemoved Polynomially ∧ (FaultyObfuscationExists → PerfectObfuscationExists Polynomially)

/-- **Theorem 5.1.** For encryption, no relativizing proof can start from less security than Theorem 4.3 does. The schemes
that are ruled out are those that work at all large security parameters, as everywhere in the paper. -/
def LessSecurityFailsRelativeToAnOracle : Prop :=
  ∀ s, SizeBound s → ¬SuperHalfExponential s → ∃ O : Oracle,
    O.HasEncryption (fun n => 1 / 2 ^ n) (AtSize s) ∧
    ¬O.HasCommitment ∧ ¬O.HasEncryption (fun _ => 0) Polynomially ∧ ¬O.HasPerfectKeyAgreement ∧
    ¬O.HasInjectiveOneWayFunction

/-- **In particular** (Section 6), no relativizing proof gets commitments or perfect correctness from polynomially secure
encryption with negligible error. -/
def PolynomialSecurityFailsRelativeToAnOracle : Prop :=
  ∃ O : Oracle, O.HasEncryption (fun n => 1 / 2 ^ n) Polynomially ∧
    ¬O.HasCommitment ∧ ¬O.HasEncryption (fun _ => 0) Polynomially ∧ ¬O.HasPerfectKeyAgreement

/-- **Proposition 8.7.** With commitments and one more message, key agreement needs no hard function. -/
def OneMoreMessageSuffices : Prop :=
  ∀ μ, CommitmentExists → FaultyKeyAgreementIn μ Polynomially → PerfectKeyAgreementIn fun n => μ n + 1

end PerfectCorrectness
