import LpnObfuscation.Definitions

/-! # Obfuscation from LPN alone: the theorems of the introduction

`lpn D Q μ` has a secret of `D` bits, `Q` samples and the noise rate `μ`. A claim about attackers holds
* `Subexponentially` if, for some `ε > 0` and all large `D`, size `2 ^ D ^ ε` gives advantage at most `2 ^ -D ^ ε`;
* `AtSize S` if, for all large `n`, size `S n` gives advantage at most `1 / S n`;
* `Polynomially` if it holds at every polynomial size.

The same bounds apply to the probability that an obfuscator or a key errs. -/

noncomputable section
namespace LpnObfuscation
open Cryptography Shared.Quantum

/-- **Theorem 1.1.** If LPN with polynomially many samples is subexponentially hard at the noise rate `D ^ -δ`, then there is
a polynomial-time indistinguishability obfuscator. On circuits of size `n` it resists attackers of size `2 ^ n`, and errs with
probability at most `2 ^ -n`. -/
def MainTheorem : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℕ,
  (Subexponentially fun D => (lpn D (D ^ C) (D ^ (-δ))).DecisionHard) → ObfuscationExists (AtSize (2 ^ ·))

/-- **Theorem 1.1 for quantum attackers,** with classical or with quantum advice. They may use any fixed finite set of unitary
gates that contains NOT, CNOT, Toffoli and Hadamard. -/
def QuantumMainTheorem : Prop := ∀ gates advice, IsGateSet gates → ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℕ,
  (Subexponentially fun D => QuantumHard gates advice (lpn D (D ^ C) (D ^ (-δ)))) →
    QObfuscationExists gates advice (AtSize (2 ^ ·))

/-- **Encryption needs only polynomial hardness,** and it is secure against chosen ciphertexts. -/
def EncryptionTheorem : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℕ,
  (Polynomially fun D => (lpn D (D ^ C) (D ^ (-δ))).DecisionHard) → CCAEncryptionExists Polynomially

/-- **Theorem 1.2.** Consider LPN with `2 ^ (log D) ^ A` samples, at any constant noise rate below 1/2.
(a) If it is subexponentially hard, then there is an obfuscator as above, with running time `2 ^ O((log n) ^ A)`. Quantum
hardness gives quantum security.
(b) If it is hard at size `2 ^ (log D) ^ (A + 1)`, then there is polynomial-time encryption secure against chosen
ciphertexts.

`A` is not named, so in effect each part assumes hardness for every `A`. The same holds for `C` above. The paper's proofs
fix one value of `A`, and one of `C` for each `δ`. -/
def ConstantRateTheorem : Prop := ∃ A : ℕ, ∀ μ : ℝ, 0 ≤ μ → μ < 1 / 2 →
  let problem D := lpn D (quasiPolynomial A D) μ
  ((Subexponentially fun D => (problem D).DecisionHard) → ObfuscationExistsIn (quasiPolynomial A) (AtSize (2 ^ ·))) ∧
  (∀ gates advice, IsGateSet gates → (Subexponentially fun D => QuantumHard gates advice (problem D)) →
    QObfuscationExistsIn gates advice (quasiPolynomial A) (AtSize (2 ^ ·))) ∧
  ((AtSize (quasiPolynomial (A + 1)) fun D => (problem D).DecisionHard) → CCAEncryptionExists Polynomially)

end LpnObfuscation
