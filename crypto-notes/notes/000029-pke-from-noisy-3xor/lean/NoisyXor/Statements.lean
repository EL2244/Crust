import Shared.Cryptography.Definitions.LocalFunctions
import Shared.Quantum.Definitions.PublicKey

/-! # Public-key encryption from noisy 3-XOR: the theorem and its main idea (Sections 1 and 2)

Circuits, encryption, obfuscation and quantum attackers are those of the shared library. The theorems for other
predicates are in `ExactStatements`. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Shared.Quantum Filter

/-! ## The theorem -/

/-- Noisy 3-XOR: `m` left sides of three uniform positions, and their right sides with noise of rate `μ`, together with the
uniform secret of `n` bits. Positions may repeat; for distinct positions see `ThreeXorInBothModels` in `ExactStatements`. -/
def equations (μ : ℝ) (n m : ℕ) [NeZero n] : Law ((Tuples n m 3 × Str m) × Str n) :=
  plantedLocal (unif _) (noisyXor μ)

/-- For all large `n`, circuits of size `S n` find the secret from `⌈n ^ (1 + ε)⌉` equations with probability at most 1/2. -/
def SecretIsHard (ε μ : ℝ) (S : ℕ → ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Unpredictable (equations μ n ⌈(n : ℝ) ^ (1 + ε)⌉₊) (S n) (1 / 2)

/-- **Theorem 1.1.** If noisy 3-XOR at a constant noise rate is hard for circuits of polynomial size, then there is
public-key encryption of one bit, secure against chosen ciphertexts. If it is hard for size `2 ^ n ^ δ`, then there is an
indistinguishability obfuscator, and both resist attackers of size `2 ^ t`, with keys and running times polynomial in `t`. -/
def MainTheorem : Prop := ∀ ε μ : ℝ, 0 < ε → 0 ≤ μ → μ < 1 / 2 →
  ((∀ c : ℕ, SecretIsHard ε μ (· ^ c)) → CCAEncryptionExists Polynomially) ∧
  ∀ δ : ℝ, 0 < δ → SecretIsHard ε μ (fun n => 2 ^ ⌊(n : ℝ) ^ δ⌋₊) →
    CCAEncryptionExists (AtSize (2 ^ ·)) ∧ ObfuscationExists (AtSize (2 ^ ·))

/-- `SecretIsHard`, for quantum circuits. -/
def SecretIsQuantumHard (gates : Set QGate) (advice : Advice) (ε μ : ℝ) (S : ℕ → ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], QUnpredictable gates advice (equations μ n ⌈(n : ℝ) ^ (1 + ε)⌉₊) (S n) (1 / 2)

/-- **Theorem 1.1 for quantum attackers,** in the assumption and in the conclusion, with any finite set of gates and
either kind of advice. Decryption queries are classical. -/
def QuantumMainTheorem : Prop := ∀ gates advice, IsGateSet gates → ∀ ε μ : ℝ, 0 < ε → 0 ≤ μ → μ < 1 / 2 →
  ((∀ c : ℕ, SecretIsQuantumHard gates advice ε μ (· ^ c)) → PostQuantumCCAEncryptionExists gates advice Polynomially) ∧
  ∀ δ : ℝ, 0 < δ → SecretIsQuantumHard gates advice ε μ (fun n => 2 ^ ⌊(n : ℝ) ^ δ⌋₊) →
    PostQuantumCCAEncryptionExists gates advice (AtSize (2 ^ ·)) ∧ QObfuscationExists gates advice (AtSize (2 ^ ·))

/-! ## Many secrets make the noise rare -/

section
variable {h : ℕ} {W : Type} (die : Str h → Law W)

/-- There are `h` secrets, so `σ` has a word of `h` bits at each position, and the `h` true values of an equation are the
sum of three words. They determine a coin or a die, which is tossed once. The result is `m` left sides and their tosses,
together with the secrets. -/
def tosses (n m : ℕ) [NeZero n] : Law ((Tuples n m 3 × (Fin m → W)) × (Fin n → Str h)) := do
  let left ← unif (Tuples n m 3)
  let σ ← unif (Fin n → Str h)
  let toss ← Law.pi fun i => die (∑ j, σ (left i j))
  return ((left, toss), σ)

/-- Except with probability `δ`, a toss is the function `dec` of the sum of its three words. -/
def RarelyErrs (dec : Str h → W) (δ : ℝ) : Prop := ∀ (n m : ℕ) [NeZero n] (i : Fin m),
  ((tosses die n m).pr fun ((left, toss), σ) => toss i ≠ dec (∑ j, σ (left i j))) ≤ δ

/-- The tosses look uniform if the right sides of noisy 3-XOR at the rate 1/4 do. The advantage grows by the factor `h`,
and the reduction costs, for each equation, one lookup in a table of `2 n ^ 3` entries, at `3 (n + len W)` gates an
entry. -/
def TossesLookUniform [Bits W] [Finite W] [Nonempty W] : Prop := ∀ (n m S : ℕ) [NeZero n] (ε : ℝ),
  (equations (1 / 4) n m).map Prod.fst ≈[S + m * (6 * n ^ 3 * (n + len W)), ε] unif _ →
    (tosses die n m).map Prod.fst ≈[S, h * ε] unif _

/-- A coin shows 1 with probability `p`, so its underdog has the probability `min p (1 - p)`. Tilting the coin toward the
true value `a` multiplies this by 3/2 if `a` is the underdog, and halves it otherwise. -/
def tilt (p : ℝ) (a : F2) : ℝ := if a = 1 then p + min p (1 - p) / 2 else p - min p (1 - p) / 2

/-- The probability of 1 for a coin that starts fair and is tilted toward each bit of `ξ` in turn. -/
def chance (ξ : Str h) : ℝ := Fin.foldl h (fun p i => tilt p (ξ i)) (1 / 2)

/-- The more likely side of that coin. -/
def favorite (ξ : Str h) : F2 := if 1 / 2 < chance ξ then 1 else 0

end

/-- **The coins** (Sections 2.1 and 2.2). After `h` secrets a coin lands on its underdog with probability at most
`0.97 ^ h`, and yet the tosses look uniform. -/
def CoinsRemoveNoise : Prop := ∀ h : ℕ,
  let coin (ξ : Str h) := bernoulliBit (chance ξ)
  RarelyErrs coin favorite ((97 / 100) ^ h) ∧ TossesLookUniform coin

/-- **The dice** (Section 2.3). For whole words of `h'` bits with the error `2 ^ -q`, `16 h' + 32 q` secrets are enough.
Feeding such words back is a step of the proof, `WordGenerator.iterate`. -/
def DiceRemoveNoise : Prop := ∀ h' q : ℕ,
  ∃ (die : Str (16 * h' + 32 * q) → Law (Str h')) (dec : _), RarelyErrs die dec (1 / 2 ^ q) ∧ TossesLookUniform die

end NoisyXor
