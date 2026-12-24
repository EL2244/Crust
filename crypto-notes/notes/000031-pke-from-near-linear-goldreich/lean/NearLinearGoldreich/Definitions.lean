import Mathlib
import ThreeXors.Paper.Definitions

/-! # The two assumptions

Circuits, Goldreich's function (`localFunction`), sparse LPN (`plantedLocal`, `noisyXor`) and encryption are those of the shared
library. `HardToInvert` is the assumption of Three XORs. The key has n = 2^v bits. Each of m outputs reads it at k public positions,
which are uniform and independent, so they may repeat. -/

noncomputable section
namespace NearLinearGoldreich
open Filter Complexity Cryptography
open Real (logb)
open ThreeXors.Paper (AtPowersOfTwo HardToInvert)

/-- The level of security that allows the size S = 2^((log n)^A) and the advantage 1/S, for every A. The assumptions take only the
size from it, and let an attacker succeed with probability 1/2. -/
def QuasiPolynomially : Level := fun claim => ∀ A : ℕ, AtSize (fun n => 2 ^ Nat.log 2 n ^ A) claim

/-- No circuit of size S finds the key with probability above 1/2, given m parities of k bits that are each flipped with
probability η. If k is even, then the complement of the key has the same parities, and finding it counts too. -/
def KeyHidden (n : ℕ) [NeZero n] (m k : ℕ) (η : ℝ) (S : ℕ) : Prop :=
  ∀ attacker : Tuples n m k × Str m → Str n, HasCirc attacker S →
    ((plantedLocal (unif _) (noisyXor η)).pr fun (shown, key) =>
      attacker shown = key ∨ Even k ∧ attacker shown = key + 1) ≤ 1 / 2

/-! ## A fixed predicate, or parities of a fixed length with a fixed noise rate

Here the number of outputs is a function of n. -/

/-- The counterpart of `HardToInvert` for sparse LPN. -/
def HardToFindKey (k : ℕ) (η : ℝ) (m : ℕ → ℕ) (L : Level) : Prop := AtPowersOfTwo L fun n _ S => KeyHidden n (m n) k η S

/-- The number m(n) of outputs is between n^(1 + ε(n)) and n². -/
def HasStretch (ε : ℕ → ℝ) (m : ℕ → ℕ) : Prop := ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + ε n) ≤ m n ∧ m n ≤ n ^ 2

/-- The stretch n^ε suffices for public keys. That is, if Goldreich's function or sparse LPN is quasi-polynomially hard with so many
outputs, then there is polynomial-time public-key encryption of one bit that resists chosen-ciphertext attacks of quasi-polynomial
size. Parities of k = 0 bits are excluded because they hide the key for free. -/
def StretchSuffices (ε : ℕ → ℝ) : Prop := ∀ m, HasStretch ε m → ∀ k, 0 < k →
  (∃ P : Str k → F2, HardToInvert P m QuasiPolynomially) ∨ (∃ η < 1 / 2, 0 ≤ η ∧ HardToFindKey k η m QuasiPolynomially) →
    CCAEncryptionExists QuasiPolynomially

/-! ## Parameters that vary with the length of the key

Here all parameters are functions of v. -/

/-- The paper's M(v). It is n^(1 + ε) for ε = 1/(log n)^ξ, rounded down to a power of two. -/
def outputs (ξ : ℝ) (v : ℕ) : ℕ := 2 ^ (v + ⌊(v : ℝ) ^ (1 - ξ)⌋₊)

/-- **Assumption 6.1.** Goldreich's function is quasi-polynomially hard to invert, for some number of outputs between M(v) and n²,
and some predicates on at most max(k₀, (ξ/4) log v) bits. -/
def LocalFunctionAssumption (ξ : ℝ) : Prop := ∃ (k₀ : ℕ) (k m : ℕ → ℕ) (P : ∀ v, Str (k v) → F2),
  (∀ᶠ v : ℕ in atTop, m v ∈ Set.Icc (outputs ξ v) ((2 ^ v) ^ 2) ∧ k v ≤ max (k₀ : ℝ) (ξ / 4 * logb 2 v)) ∧
  ∀ A : ℕ, ∀ᶠ v in atTop, OneWayFamily (unif (Tuples (2 ^ v) (m v) (k v))) (localFunction (P v)) (2 ^ v ^ A) (1 / 2)

/-- **Assumption 6.2.** The key is quasi-polynomially hard to find, for some number of parities between M(v) and n², of at most v^k₀
bits each, and some noise rate η whose bias 1 - 2η is at least v^(-ξ/4). -/
def SparseLpnAssumption (ξ : ℝ) : Prop := ∃ (k₀ : ℕ) (k m : ℕ → ℕ) (η : ℕ → ℝ),
  (∀ᶠ v : ℕ in atTop, m v ∈ Set.Icc (outputs ξ v) ((2 ^ v) ^ 2) ∧ k v ∈ Set.Icc 1 (v ^ k₀) ∧
    1 - 2 * η v ∈ Set.Icc ((v : ℝ) ^ (-ξ / 4)) 1) ∧
  ∀ A : ℕ, ∀ᶠ v in atTop, KeyHidden (2 ^ v) (m v) (k v) (η v) (2 ^ v ^ A)

end NearLinearGoldreich
