import ConstantDepthEncryption.Definitions
import Shared.Complexity.Definitions.CircuitClasses

/-! # The statements of Parts I and II: encryption in AC⁰ against AC⁰[p], and where it stops -/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Filter Real

/-- A non-uniform family of schemes for one bit. Their public keys, secret keys and ciphertexts are plain strings, of the
lengths `pk n`, `sk n` and `ct n`. -/
abbrev Family (pk sk ct : ℕ → ℕ) : Type := ∀ n, Encryption (Str (pk n)) (Str (sk n)) Bool (Str (ct n))

/-- The three properties that Theorem 1.1 claims. -/
structure IsConstantDepthEncryption {pk sk ct : ℕ → ℕ} (E : Family pk sk ct) : Prop where
  /-- The three algorithms have depth 9 and at most `n + 1` gates and wires. The paper also charges for negations and
  constants, and allows `(n + 2)³`. `Sanity/NotGates` shows that this follows. -/
  shallow : ∀ n, SchemeInAC0 (E n) (n + 1) 9
  /-- Decryption never errs. -/
  correct : ∀ n, (E n).Correct 0
  /-- For every prime `p`, circuits of AC⁰[p] of any constant depth and any quasi-polynomial size have a negligible advantage. -/
  secure : ∀ p d A : ℕ, p.Prime → ∀ᶠ n : ℕ in atTop,
    Secure (E n) (.andOrMod p) ⌊(2 : ℝ) ^ (logb 2 n ^ A)⌋₊ d ((n : ℝ) ^ (-logb 2 n))

/-- **Theorem 1.1.** There is public-key encryption in AC⁰ that is unconditionally secure against AC⁰[p]. -/
def Statements.EncryptionInConstantDepth : Prop := ∃ (pk sk ct : ℕ → ℕ) (E : Family pk sk ct), IsConstantDepthEncryption E

/-- **Proposition 4.1.** One and the same family, which in the proof is the tree scheme, has the properties of Theorem 1.1 and
falls to circuits that are only a little deeper, or only a little larger. Its secret key can be computed from its public key
* with `n` gates in depth `log log n`, and
* with `2 ^ (log n) ^ (log log n)` gates in depth 3.

`Limits/Attacks` also states both attacks for the tree scheme by name. -/
def Statements.Attacks : Prop :=
  ∃ (pk sk ct : ℕ → ℕ) (E : Family pk sk ct), IsConstantDepthEncryption E ∧ ∀ᶠ n : ℕ in atTop,
    KeyRecovered (E n) n n.log2.log2 ∧ KeyRecovered (E n) (2 ^ n.log2 ^ n.log2.log2) 3

/-- **Why Eve gets only one prime** (Section 4). Suppose that a perfectly correct family in AC⁰ resists the circuits of AC⁰[m] of
polynomial size, if only by keeping their advantage down to 1/2. Then NP is not contained in AC⁰[m]. The paper's case is `m = 6`,
since an Eve who counts modulo both 2 and 3 can count modulo 6 (see `two_primes_need_lower_bound`). -/
def Statements.SecurityNeedsLowerBound : Prop :=
  ∀ (m : ℕ) (pk sk ct : ℕ → ℕ) (E : Family pk sk ct),
    (∃ c d, ∀ n, SchemeInAC0 (E n) (n ^ c + c) d) → (∀ n, (E n).Correct 0) →
    (∀ c d : ℕ, ∀ᶠ n in atTop, Secure (E n) (.andOrMod m) (n ^ c) d (1 / 2)) → ¬NP ⊆ AC0Mod m

/-- **Prime powers** (Section 5). A family with the properties of Theorem 1.1 also resists gates that count modulo a power of a
prime. -/
def Statements.PrimePowers : Prop :=
  ∀ (pk sk ct : ℕ → ℕ) (E : Family pk sk ct), IsConstantDepthEncryption E →
    ∀ q d A : ℕ, IsPrimePow q → ∀ᶠ n : ℕ in atTop,
      Secure (E n) (.andOrMod q) ⌊(2 : ℝ) ^ (logb 2 n ^ A)⌋₊ d ((n : ℝ) ^ (-logb 2 n))

/-- **Many bits under one key** (Section 5). A family with the properties of Theorem 1.1 also hides strings of `n ^ c` bits. The
advantage grows by the factor `n ^ c`, so it is still negligible. -/
def Statements.ManyBits : Prop :=
  ∀ (pk sk ct : ℕ → ℕ) (E : Family pk sk ct), IsConstantDepthEncryption E →
    ∀ p d A c : ℕ, p.Prime → ∀ᶠ n : ℕ in atTop, ∀ k ≤ n ^ c, ∀ m m' : Fin k → Bool,
      LookAlike (.andOrMod p) ⌊(2 : ℝ) ^ (logb 2 n ^ A)⌋₊ d ((n : ℝ) ^ (c - logb 2 n))
        (viewOfString (E n) m) (viewOfString (E n) m')

end ConstantDepthEncryption
