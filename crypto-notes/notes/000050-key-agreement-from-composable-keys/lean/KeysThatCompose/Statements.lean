import KeysThatCompose.Definitions

/-!
# Three routes from a cipher to key agreement

`KeyAgreementIn R L` says that two probabilistic polynomial-time machines agree on a bit in at most `R n` messages, and
that both their error and the advantage of an eavesdropping circuit are small at the level `L`. At the level
`Polynomially`, both are negligible against every polynomial size. The level `AsLongAs` stands for the paper's
quantitative bounds: it keeps the number of letters fixed, and says of the loss only that it is polynomial.
-/

namespace KeysThatCompose
open Complexity Cryptography Filter

/-- **The main theorem** (Theorem 1.1). A plaintext is a block that is sampled in polynomial time and then encrypted
under a uniform key. If no circuit of polynomial size finds a working key from `161 n` known plaintexts, then key
agreement exists. -/
def MainTheorem : Prop :=
  ∀ (C : ∀ n, Cipher (Key n)) (ν : ∀ n, Law (C n).Block), Cipher.IsEfficient C → Samplable ν →
    (∀ c : ℕ, ∀ᶠ n in atTop, ResistsKeyRecovery (Key n) (plaintexts (Key n) (ν n)) (161 * n) (n ^ c)) →
    KeyAgreementExists Polynomially

/-! ## The rows of Table 1 -/

/-- **Two samples suffice** (Corollary 6.3). There is a key agreement with `2 n - 1` messages, as long as two random
plaintexts differ at least half of the time, and their ciphertexts look like fresh plaintexts. -/
def TwoSamples : Prop :=
  ∀ (C : ∀ n, Cipher (Key n)) (μ : ∀ n, Law (C n).Block), Cipher.IsEfficient C → Drawable μ →
    KeyAgreementIn (fun n => 2 * n - 1)
      (AsLongAs fun n S => (μ n).collision ≤ 1 / 2 ∧ PseudorandomOn (Key n) (μ n) 2 S (1 / S))

/-- **One orbit** (from Theorem 6.4). The keys are the even permutations, and a plaintext is a random encryption of one
public block `x`, which is computed or drawn in polynomial time. There is a key agreement with `2 n - 3` messages, as
long as no circuit, even one made for this `x`, finds a working key from as many known plaintexts as it has gates. -/
def OneOrbit : Prop :=
  ∀ (C : ∀ n, Cipher (EvenKey n)) (ν : ∀ n, Law (C n).Block), Cipher.IsEfficient C → Drawable ν →
    KeyAgreementIn (fun n => 2 * n - 3) (AsLongAs fun n S => NearlyAll (ν n) (1 / S) fun x =>
      ResistsKeyRecovery (EvenKey n) (randomEncryption (EvenKey n) x) S S)

/-- **Linearly many known pairs** (Theorem 10.1). There is a key agreement with `O(n⁵ log n)` messages, as long as no
circuit finds a working key from `161 n` known plaintexts. -/
def LinearlyManyPairs : Prop :=
  ∃ K : ℕ, ∀ (C : ∀ n, Cipher (Key n)) (ν : ∀ n, Law (C n).Block), Cipher.IsEfficient C → Samplable ν →
    KeyAgreementIn (fun n => K * n ^ 5 * Nat.log 2 n)
      (AsLongAs fun n => ResistsKeyRecovery (Key n) (plaintexts (Key n) (ν n)) (161 * n))

/-- Each row gives key agreement in the usual sense, if its assumption holds against every polynomial size. -/
def UsualSecurity : Prop :=
  ∀ (R : ℕ → ℕ) (Hard : ℕ → ℕ → Prop), KeyAgreementIn R (AsLongAs Hard) → (∀ c : ℕ, ∀ᶠ n in atTop, Hard n (n ^ c)) →
    KeyAgreementIn R Polynomially

/-! ## The two halves of the theorem on one orbit -/

/-- **A protocol that Eve can break only by comparing keys.** There is a key agreement with `2 n - 3` messages, as long
as some key changes the public block, and keys cannot be compared on its orbit. -/
def AgreementUnlessKeysAreCompared : Prop :=
  ∀ (C : ∀ n, Cipher (EvenKey n)) (ν : ∀ n, Law (C n).Block), Cipher.IsEfficient C → Drawable ν →
    KeyAgreementIn (fun n => 2 * n - 3) (AsLongAs fun n S => NearlyAll (ν n) (1 / S) fun x =>
      (∃ g : EvenKey n, g • x ≠ x) ∧ ResistsComparison (EvenKey n) (randomEncryption (EvenKey n) x) S (1 / S))

/-- **Whoever can compare keys can find them.** A circuit of size `S` that compares keys with advantage above `1 / S`
gives a circuit of size polynomial in `S` that finds any key, exactly, from `O(n² S² log n)` known plaintexts. -/
def ComparingKeysFindsThem : Prop :=
  ∀ C : ∀ n, Cipher (EvenKey n), Cipher.IsEfficient C → ∃ c > 0, ∀ n ≥ 7, ∀ S ≥ n, ∀ x : (C n).Block,
    let μ := randomEncryption (EvenKey n) x
    ¬ResistsComparison (EvenKey n) μ S (1 / S) → ∀ t ≥ 6400 * n ^ 2 * S ^ 2 * Nat.log 2 n,
      ∃ A : (Fin t → (C n).Block × (C n).Block) → EvenKey n, HasCirc A (S ^ c) ∧
        ∀ g : EvenKey n, 2 / 3 ≤ (knownPairs μ t g).pr fun pairs => A pairs = g

/-- **The two halves together** (Theorem 6.4, for the key itself). There is a key agreement with `2 n - 3` messages, as
long as some key changes the public block, and every circuit fails to name some key a third of the time. This asks for
less than `OneOrbit`, where any working key counts. -/
def AgreementUnlessKeysAreFound : Prop :=
  ∀ (C : ∀ n, Cipher (EvenKey n)) (ν : ∀ n, Law (C n).Block), Cipher.IsEfficient C → Drawable ν →
    KeyAgreementIn (fun n => 2 * n - 3) (AsLongAs fun n S => NearlyAll (ν n) (1 / S) fun x =>
      (∃ g : EvenKey n, g • x ≠ x) ∧ ∀ A : (Fin S → (C n).Block × (C n).Block) → EvenKey n, HasCirc A S →
        ∃ g : EvenKey n, ((knownPairs (randomEncryption (EvenKey n) x) S g).pr fun pairs => A pairs = g) < 2 / 3)

end KeysThatCompose
