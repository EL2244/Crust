import SecretSBoxes.Definitions

/-!
# The theorems of *Public-Key Encryption from CBC-MAC with a Secret S-Box*

`∀ᶠ n in atTop` means "for all large `n`".
-/

set_option synthInstance.maxSize 4096 -- the types of keys are deeply nested
namespace SecretSBoxes
open Complexity Filter

/-! ## Public keys from either puzzle -/

/-- **Theorem 1.1.** Let `r` be large and `ρ ≥ r ^ (1/2 + ε)`. If it is hard to fit a permutation to the tags of `N ^ ρ`
random messages of `r` words under a uniform S-box, then public-key encryption exists. If it is subexponentially hard,
then so does obfuscation. The range of interest is `ρ < r/2`, since above it the puzzle is easy. -/
def MacGivesPublicKeys : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ ρ ≥ (r : ℝ) ^ (1 / 2 + ε), GivesPublicKeys (Mac.HardOnAverage r) ρ

/-- **Theorem 4.1.** The same holds for finding a key of the three-layer cipher on `K × K` words from `N ^ ρ` random
plaintexts, where `K` is large and `ρ ≥ K ^ ε`. The mixing may be any choice of MDS matrices for each large `N`. The
range of interest is `ρ` well below `K/2`, since above `(K + 1)/2` the puzzle is easy. -/
def CipherGivesPublicKeys : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ K : ℕ in atTop, ∀ ρ ≥ (K : ℝ) ^ ε, ∀ Λ : ∀ w, Cipher.Mixing K w,
    (∀ᶠ w in atTop, ∀ round k, Cipher.IsMDS (Λ w round k)) → GivesPublicKeys (fun w => Cipher.HardOnAverage (Λ w)) ρ

/-- **Theorem 8.2.** For the MAC, it is enough that each circuit fails on some S-box. -/
def MacWorstCaseSuffices : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ ρ ≥ (r : ℝ) ^ (1 / 2 + ε), GivesPublicKeys (Mac.HardForSomeKey r) ρ

/-- **Theorem 9.2.** For the cipher, it is enough that each circuit fails on some key, either to find an equivalent key
or to compute the cipher. -/
def CipherWorstCaseSuffices : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ K : ℕ in atTop, ∀ ρ ≥ (K : ℝ) ^ ε,
    GivesPublicKeys (Cipher.HardForSomeKey K) ρ ∧ GivesPublicKeys (Cipher.CodebookIsHard K) ρ

/-! ## The narrow state behind each theorem -/

/-- **Section 2.2.** Cut the chain in `k` places, into segments of at most `l` words. Any bit of the tag is a sum of `N ^ k`
products, with one lookup for each segment. The tables are secret and have `N ^ l` bits, but each is read at a public
position. Both numbers are about `N ^ √r` when `k` and `l` are about `√r`. -/
def TagIsASumOfProducts : Prop :=
  ∀ (r w k l : ℕ) (S : SBox w) (j : Fin w), r ≤ (k + 1) * l →
    ∃ T : (cuts : Fin k → Word w) → Fin (k + 1) → Mac.Message l w → F2,
      ∀ x : Mac.Message r w, Mac.tag S x j = ∑ cuts, ∏ a, T cuts a (Mac.segment l a x)

/-- **Equation (4.1).** The layers are numbered from 0, so `S 1` is the middle one. Each of its S-boxes ties a diagonal of the
plaintext (number `k + i`) to a column of the ciphertext (number `k`), through one sum of lookups on each side. -/
def MiddleSBoxLinksTwoSums : Prop :=
  ∀ (K w : ℕ) (Λ : Cipher.Mixing K w) (S : Cipher.Key K w) (k i : Fin K), Cipher.Admissible Λ →
    ∃ A B : Fin K → SBox w, ∀ x : Cipher.Block K w,
      S 1 (k + i) i (∑ j, A j (x (k + i + j) j)) = ∑ j, B j (Cipher.encrypt Λ S x k j)

/-- **Section 4.1.** So the cipher too has a short sum of products. Take any diagonal `d` of the plaintext and any column `k`
of the ciphertext. A bit of one word of the column is a sum of `(K + 1) ^ (2 w) = N ^ (2 log₂ (K + 1))` products, with one lookup
at each word of the diagonal and at each other word of the column. The tables are secret and have `N` bits. A typical
function of these words would need about `N ^ (2 K - 2)` products. -/
def LinkIsASumOfProducts : Prop :=
  ∀ (K w : ℕ) (Λ : Cipher.Mixing K w) (S : Cipher.Key K w) (d k i : Fin K) (b : Fin w), Cipher.Admissible Λ →
    ∃ T U : Fin ((K + 1) ^ (2 * w)) → Fin K → Word w → F2, ∀ x : Cipher.Block K w,
      let y := Cipher.encrypt Λ S x
      y k i b = ∑ p, (∏ j, T p j (x (d + j) j)) * ∏ j with j ≠ i, U p j (y k j)

/-! ## Evidence that the MAC is hard -/

/-- **Theorem 3.1.** With `N ^ ρ` samples, where `ρ < r/2 - 1`, tests of degree `N ^ s` cannot tell the tags under a
uniform S-box from uniform tags, for any `s < 1 - ρ/(r - 1)`: the two means differ by a polynomially small fraction of a
standard deviation. -/
def LowDegreeTestsFail : Prop :=
  ∀ (r : ℕ) (ρ s : ℝ), 0 < ρ → ρ < r / 2 - 1 → s < 1 - ρ / (r - 1) → ∃ γ > (0 : ℝ), ∀ᶠ w in atTop,
    let M := ⌊(N w : ℝ) ^ ρ⌋₊
    let real : Law (Mac.Data r w M) := (unif (SBox w)).bind fun S => samples (Mac.tag S) M
    let ideal := unif (Mac.Data r w M)
    ∀ φ, HasDegree ⌊(N w : ℝ) ^ s⌋₊ φ → |real.ex φ - ideal.ex φ| ≤ (N w : ℝ) ^ (-γ) * √(ideal.variance φ)

/-! ## The limits of the two assumptions -/

/-- **Lemma 8.4.** The only obstacle is computation. Except with probability `1 / 2 ^ N`, `N ^ 3` samples determine the S-box, up
to adding a constant word. -/
def SamplesDetermineTheSBox : Prop :=
  ∀ r ≥ 2, ∀ (w M : ℕ) (S : SBox w), N w ^ 3 ≤ M →
    ((samples (Mac.tag S) M).pr fun data : Mac.Data r w M =>
      ∀ T, Mac.Consistent T data → ∃ d, ∀ v, T v = S v + d) ≥ 1 - 1 / 2 ^ N w

/-- **Section 3.1, chosen messages.** From the tags of `2 N` fixed messages, a circuit of polynomial size computes the
S-box up to a constant word. -/
def ChosenMessagesRevealTheSBox : Prop :=
  ∀ r ≥ 2, ∃ c : ℕ, ∀ᶠ w in atTop, ∃ (x : Fin (2 * N w) → Mac.Message r w) (A : (Fin (2 * N w) → Word w) → Table w),
    HasCirc A (N w ^ c) ∧ ∀ (S : SBox w) v, A (fun i => Mac.tag S (x i)) v = S v + S 0

/-- **Section 3.1, making the chain cancel.** For `ρ > r/2`, a circuit of polynomial size solves the puzzle. -/
def ManySamplesRevealTheSBox : Prop :=
  ∀ (r : ℕ) (ρ : ℝ), 2 ≤ r → r / 2 < ρ → ∃ c : ℕ, ∀ᶠ w in atTop, ∃ A : Mac.Data r w ⌊(N w : ℝ) ^ ρ⌋₊ → Table w,
    HasCirc A (N w ^ c) ∧ ∀ S, Mac.success A S ≥ 1 - 1 / N w

/-- **Section 3.1, guessing part of the table.** With fewer samples, size `2 ^ N ^ s` is enough for any positive
`s > 1 - (ρ - 1)/(r - 2)`. So both exponents in Theorem 3.1 are nearly matched by attacks. -/
def GuessingRevealsTheSBox : Prop :=
  ∀ (r : ℕ) (ρ s : ℝ), 3 ≤ r → 1 < ρ → 0 < s → 1 - (ρ - 1) / (r - 2) < s →
    ∀ᶠ w in atTop, ∃ A : Mac.Data r w ⌊(N w : ℝ) ^ ρ⌋₊ → Table w,
      HasCirc A (2 ^ ⌊(N w : ℝ) ^ s⌋₊) ∧ ∀ S, Mac.success A S ≥ 1 - 1 / N w

/-- **Lemma 9.11, first claim.** A circuit of polynomial size turns the whole codebook of the cipher into an equivalent key. -/
def CodebookRevealsAKey : Prop :=
  ∀ K ≥ 2, ∃ c : ℕ, ∀ᶠ w in atTop, ∀ Λ : Cipher.Mixing K w, Cipher.Admissible Λ →
    ∃ A : (Cipher.Block K w → Cipher.Block K w) → Cipher.Tables K w,
      HasCirc A (N w ^ c) ∧ ∀ S, Cipher.Equivalent Λ (A (Cipher.encrypt Λ S)) S

/-- **Section 4.2.** The second puzzle too is easy with enough data, namely for `ρ > (K + 1)/2`. -/
def ManyPlaintextsRevealAKey : Prop :=
  ∀ (K : ℕ) (ρ : ℝ), 3 ≤ K → (K + 1) / 2 < ρ → ∃ c : ℕ, ∀ᶠ w in atTop, ∀ Λ : Cipher.Mixing K w, Cipher.Admissible Λ →
    ∃ A : Cipher.Data K w ⌊(N w : ℝ) ^ ρ⌋₊ → Cipher.Tables K w,
      HasCirc A (N w ^ c) ∧ ∀ S, Cipher.success Λ A S ≥ 1 - 1 / N w

end SecretSBoxes
