import CipherToDecoding.Definitions

/-!
# What is proved

The proofs are collected in `Main.lean`. The numbers are those of the paper.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Filter Matrix Set

/-! ## The security of the cipher makes decoding hard -/

/-- Alekhnovich's scheme is secure against circuits of polynomial size, whenever its number of errors is at least a
fixed power of the length and at most half of it. -/
def AlekhnovichIsSecure : Prop :=
  ∀ (w : ℕ → ℕ) (θ : ℝ), 0 < θ → (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ θ ≤ w n ∧ w n ≤ n) →
    Polynomially fun n => (alekhnovichScheme n (w n)).Hides

/-- **Theorem 1.1.** Suppose that, for all large `n`, no circuit of size `2 ^ n ^ 0.61` that is given the matrices and
as many known pairs finds the key of the simple cipher with probability above `9 / 10`. Then random codes are hard to
decode, LPN is hard, Alekhnovich's scheme is secure, and public-key encryption exists. -/
def SimpleCipherMakesDecodingHard : Prop :=
  (∀ᶠ i in atTop, let E := simpleCipher i
    Unpredictable (E.keyRecovery (unif _) (subexp 0.61 E.n)) (subexp 0.61 E.n) (9 / 10)) →
  LowNoiseDecodingHard ∧ AlekhnovichIsSecure ∧ EncryptionExists Polynomially

/-- The assumption of Theorem 7.4: key recovery costs `2 ^ n ^ γ`, for an exponent above `(1 + 2 y) / 5`. -/
def Family.HardAtOneExponent {y : ℝ} (E : Family y) (matrices : ∀ i, Law (E.member i).Matrices) : Prop :=
  y ∈ Ioo (1 / 3) 2 ∧ ∃ γ ∈ Ioo ((1 + 2 * y) / 5) 1, KeyRecoveryHard E.member (subexp γ) (subexp γ) matrices

/-- **Theorem 7.4,** for `y log n + O(1)` rounds and any shallow key schedule. -/
def KeyRecoveryMakesDecodingHard : Prop :=
  ∀ (y : ℝ) (E : Family y), E.HardAtOneExponent (fun _ => unif _) → LowNoiseDecodingHard

/-- The assumption of Theorem 7.5: the key costs `2 ^ n ^ α` from many pairs, and `2 ^ n ^ β` from `n / 4` pairs. -/
def Family.HardAtTwoExponents {y : ℝ} (E : Family y) (matrices : ∀ i, Law (E.member i).Matrices) : Prop :=
  0 < y ∧ ∃ α ∈ Ioo 0 1, ∃ β ∈ Ioo 0 1, 1 / β + y / α < 3 ∧
    KeyRecoveryHard E.member (subexp α) (subexp α) matrices ∧ KeyRecoveryHard E.member (· / 4) (subexp β) matrices

/-- **Theorem 7.5,** with an assumption at two amounts of data. -/
def TwoAmountsOfDataMakeDecodingHard : Prop :=
  ∀ (y : ℝ) (E : Family y), E.HardAtTwoExponents (fun _ => unif _) → LowNoiseDecodingHard

/-- **Theorem 7.6.** Draw the matrices once for each block length. With probability one, both theorems remain true when
their assumptions are made for these fixed matrices, against circuits that may depend on them. -/
def AlmostAllFixedMatricesServe : Prop :=
  ∀ (y : ℝ) (E : Family y), ∀ᵐ L ∂E.drawMatrices,
    E.HardAtOneExponent (fun i => .pure (L i)) ∨ E.HardAtTwoExponents (fun i => .pure (L i)) → LowNoiseDecodingHard

/-- **One random matrix is enough,** as the paper remarks after Definition 7.1. Theorems 7.4 and 7.5 remain true if only
the last matrix is uniform. The others may be fixed in any way, or drawn from any distribution. -/
def OneRandomMatrixIsEnough : Prop :=
  ∀ (y : ℝ) (E : Family y) (others : ∀ i, Law (E.member i).Matrices),
    let matrices i := (E.member i).withRandomLast (others i)
    E.HardAtOneExponent matrices ∨ E.HardAtTwoExponents matrices → LowNoiseDecodingHard

/-- The conclusion of these theorems in terms of codewords: it is hard to find the message in a word of a random code of
length `N` and rate `c`, after `N ^ θ` of its bits have been flipped. -/
def CodewordsAreHardToDecode : Prop :=
  LowNoiseDecodingHard → ∀ c ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioo (0 : ℝ) 1,
    Polynomially fun N => (decoding N ⌊c * N⌋₊ ⌊(N : ℝ) ^ θ⌋₊).SearchHard

/-- **Alekhnovich's theorem.** The same conclusion makes the scheme secure as it stands. It also gives public-key
encryption in the usual sense, in polynomial time on fair coins and with negligible error, by a repeated variant of the
scheme. -/
def DecodingGivesEncryption : Prop := LowNoiseDecodingHard → AlekhnovichIsSecure ∧ EncryptionExists Polynomially

/-! ## The cipher is a noisy code -/

/-- **Equation (2.2),** a simple form of Lemma 8.2. Split the rounds as `R₁ + R₂`. Under every instance, some
combination of the monomials of degree at most `2 ^ R₁` in the plaintext is balanced. For each `T` there are `W 2 ^ T`
easily computed features of the ciphertext such that this combination is the sum of at most `W` features, on all but a
fraction `W / 2 ^ T` of the pairs. -/
def CipherIsNoisyCode : Prop :=
  ∀ (E : Cipher) (R₁ R₂ : ℕ), R₁ + R₂ = E.rounds → let W := E.n ^ (3 * 2 ^ R₂)
    ∃ ψ : E.Instance → Monomial E.n (2 ^ R₁) → F2,
      (∀ ω, ((unif (Block E.n)).pr fun P => mon (2 ^ R₁) P ⬝ᵥ ψ ω = 1) = 1 / 2) ∧ ∀ T, 2 * T + 4 ≤ E.n →
        ∃ M ≤ W * 2 ^ T, ∃ feat : Block E.n → Str M, HasCirc feat (M * (3 * E.n)) ∧ ∀ ω, ∃ σ, hammingNorm σ ≤ W ∧
          ((unif (Block E.n)).pr fun P => mon (2 ^ R₁) P ⬝ᵥ ψ ω ≠ feat (E.encrypt ω P) ⬝ᵥ σ) ≤ (W : ℝ) / 2 ^ T

/-! ## The limits of the assumption -/

/-- **Corollary 16.3(a).** If `y < max(α, 2 α + β - 1)`, a circuit of size `2 ^ n ^ β` tells `2 ^ n ^ α` known pairs
from uniform ones. It works for every instance and does not look at the matrices. -/
def KnownPairsCanBeDistinguished : Prop :=
  ∀ (y α β : ℝ) (E : Family y), 0 < α → α ≤ β → β < 1 → y < max α (2 * α + β - 1) →
    ∀ᶠ i in atTop, let E := E.member i
      ∃ D : E.Pairs (subexp α E.n) → F2, HasCirc D (subexp β E.n) ∧
        (∀ ω, (E.knownPairs ω _).pr (D · = 1) = 1) ∧ (unif _).pr (D · = 1) ≤ 1 / 100

/-- **Corollary 16.3(b), the best attack.** The assumption is false for every exponent above `min(y, (1 + y) / 3)`: at
all large block lengths, some circuit finds the key with probability above `1 - δ`. For `log n` rounds this bound is
`2 / 3`. -/
def KeyCanBeRecovered : Prop :=
  ∀ (y γ δ : ℝ) (E : Family y), 0 < y → γ ∈ Ioo (min y ((1 + y) / 3)) 1 → 0 < δ → ∀ᶠ i in atTop, let E := E.member i
    ¬Unpredictable (E.keyRecovery (unif _) (subexp γ E.n)) (subexp γ E.n) (1 - δ)

/-- **Proposition 16.4.** The decryptions of a fixed list of `2 ^ O(n ^ (y / 2) log n)` ciphertexts let a circuit of
that size tell the cipher from a random permutation. -/
def ChosenCiphertextsDistinguish : Prop :=
  ∀ (y : ℝ) (E : Family y), y ∈ Ioo 0 2 → ∃ c : ℝ, ∀ᶠ i in atTop, let E := E.member i
    ∃ (q : ℕ) (C : Fin q → Block E.n) (D : (Fin q → Block E.n) → F2) (size : ℕ),
      HasCirc D size ∧ (q + size : ℝ) ≤ 2 ^ (c * (E.n : ℝ) ^ (y / 2) * Real.logb 2 E.n) ∧
      1 / 2 < ((unif E.Instance).pr fun ω => D (Function.invFun (E.encrypt ω) ∘ C) = 1) -
        (unif (Equiv.Perm (Block E.n))).pr fun π => D (π ∘ C) = 1

/-- An attacker proposes, for each list of texts, at most `2 ^ n ^ β` linear models with at least `n` features and few
errors. The models may not depend on the matrices. -/
def Cipher.FewModels (E : Cipher) (β : ℝ) {q : ℕ} (models : (Fin q → Block E.n) → List (LinearModel q)) : Prop :=
  ∀ texts, (models texts).length ≤ subexp β E.n ∧ ∀ M ∈ models texts, E.n ≤ M.N ∧ M.η * M.N ≤ (E.n : ℝ) ^ β

/-- The probability that, on `q` known pairs, the inner bit `b` is fitted by a model chosen from the plaintexts alone
and also by one chosen from the ciphertexts alone. -/
def Cipher.InnerBit.prFitted {E : Cipher} (b : E.InnerBit) {q : ℕ}
    (fromPlain fromCipher : (Fin q → Block E.n) → List (LinearModel q)) : ℝ :=
  (unif (E.Instance × (Fin q → Block E.n))).pr fun (ω, P) =>
    (∃ M ∈ fromPlain P, M.Fits (b.value ω ∘ P)) ∧ ∃ M ∈ fromCipher (E.encrypt ω ∘ P), M.Fits (b.value ω ∘ P)

/-- **Corollary 17.3: interpolating a fixed bit cannot beat the best attack.** With `2 ^ n ^ α` known pairs, it is
unlikely that a given inner bit is fitted from both ends. -/
def FixedBitCannotBeInterpolated : Prop :=
  ∀ (y α β : ℝ) (E : Family y), α ∈ Ioo 0 1 → β ∈ Ioo 0 1 → α < y → 3 * α < 1 + y → β < 1 + y - 2 * α →
    ∀ᶠ i in atTop, let E := E.member i; let q := 2 ^ ⌊(E.n : ℝ) ^ α⌋₊
      ∀ (b : E.InnerBit) (fromPlain fromCipher : (Fin q → Block E.n) → List (LinearModel q)),
        E.FewModels β fromPlain → E.FewModels β fromCipher → b.prFitted fromPlain fromCipher ≤ 1 / 2 ^ (E.n : ℝ) ^ β

/-! ## The definitions behave as they should -/

/-- Under every instance, encryption is a permutation. -/
def EncryptionIsPermutation : Prop := ∀ (E : Cipher) (ω : E.Instance), Function.Bijective (E.encrypt ω)

/-- Whatever the matrices, circuits of polynomial size take the key and a text, and encrypt or decrypt it. -/
def CipherIsEfficient : Prop :=
  ∀ (y : ℝ) (E : Family y), ∃ c : ℕ, ∀ i, let E := E.member i
    ∀ L, HasCirc (fun (K, P) => E.encrypt (K, L) P) (E.n ^ c) ∧
      HasCirc (fun (K, C) => Function.invFun (E.encrypt (K, L)) C) (E.n ^ c)

/-- The simple cipher is a family with `y = 1`. -/
def SimpleCipherIsFamily : Prop := ∃ E : Family 1, E.member = simpleCipher

/-- The attacker's view reveals the key only through the pairs: without them, key recovery is hard at any size. -/
def KeyIsHiddenWithoutPairs : Prop := ∀ (E : ℕ → Cipher) (B : ℕ → ℕ), KeyRecoveryHard E (fun _ => 0) B

/-- The assumption is a computational one: `n / 4` pairs determine the key, so that large enough circuits find it. -/
def FewPairsDetermineKey : Prop :=
  ∀ (y : ℝ) (E : Family y), ∃ B : ℕ → ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, let E := E.member i
    ¬Unpredictable (E.keyRecovery (unif _) (E.n / 4)) (B E.n) (1 - δ)

/-- Alekhnovich's scheme carries information if its number of errors is at most, say, half the square root of the
length. An encryption of 0 then usually decrypts to 0, while an encryption of 1 decrypts to a fair coin. -/
def AlekhnovichDecrypts : Prop :=
  ∀ n w : ℕ, 0 < w → w ≤ 2 * n → let E := alekhnovichScheme n w
    ∀ keys ∈ E.gen.support, E.error keys 0 ≤ (w : ℝ) ^ 2 / (2 * n) ∧ E.error keys 1 = 1 / 2

/-- The class of Corollary 17.3 contains the best attack: above its bound on `β`, the models of Proposition 16.2(b)
often fit an inner bit from both ends. -/
def FixedBitCanBeInterpolated : Prop :=
  ∀ (y α β : ℝ) (E : Family y), α ∈ Ioo 0 1 → β ∈ Ioo 0 1 → α ≤ y → 1 + y - 2 * α < β →
    ∀ᶠ i in atTop, let E := E.member i; let q := 2 ^ ⌊(E.n : ℝ) ^ α⌋₊
      ∃ (b : E.InnerBit) (fromPlain fromCipher : (Fin q → Block E.n) → List (LinearModel q)),
        E.FewModels β fromPlain ∧ E.FewModels β fromCipher ∧ 1 / 3 ≤ b.prFitted fromPlain fromCipher

end CipherToDecoding
