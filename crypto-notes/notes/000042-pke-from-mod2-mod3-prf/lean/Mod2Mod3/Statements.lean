import Mod2Mod3.Definitions
import ThreeXors.Paper.StatementsInFull

/-! # The theorems

First the theorems on the mod-2/mod-3 function, then two statements about the idea of their proof, and then the theorems on
functions of low depth with short keys. -/

noncomputable section
namespace Mod2Mod3
open Complexity Cryptography BlockCiphers.Standard Filter Function
open ThreeXors.Paper (Description hintInstance)

/-! ## Encryption from the mod-2/mod-3 function -/

/-- **Theorem 1.2.** Let m = O(n). If the mod-2/mod-3 function is a weak pseudorandom function against circuits of size
2^(εn) with as many examples, even with the advantage 1/2, then public-key encryption exists. -/
def MainTheorem : Prop :=
  ∀ (m : ℕ → ℕ) (C : ℕ) (ε : ℝ), 0 < ε →
    (∀ᶠ n : ℕ in atTop, m n ≤ C * n) →
    (∀ᶠ n : ℕ in atTop, WeakPRF (darkMatter (m n) n) ⌊(2 : ℝ) ^ (ε * n)⌋₊ ⌊(2 : ℝ) ^ (ε * n)⌋₊ (1 / 2)) →
    ∃ β > 1, PKE β

/-- Any β > 1 gives the usual security against chosen-ciphertext attacks by all circuits of polynomial size. -/
def BeyondPolynomial : Prop := ∀ β > 1, PKE β → CCAEncryptionExists Polynomially

/-- **Corollary 7.3.** The same with the parameters as the designers give them: n and m are functions of a security
parameter l, which need not take all values. -/
def FromTheConjecture : Prop :=
  ∃ β > 1, ∀ (c : ℕ) (L : Set ℕ) (m n : ℕ → ℕ), HasNoLongGaps L →
    (∀ᶠ l : ℕ in atTop, l ∈ L → l ≤ c * n l ∧ n l ≤ c * l ∧ m l ≤ c * l) →
    (∀ᶠ l : ℕ in atTop, l ∈ L → WeakPRF (darkMatter (m l) (n l)) (2 ^ (l / c)) (2 ^ (l / c)) (1 / 2)) →
    PKE β

/-- **Theorem 7.2.** Less is needed. The key may have n^(11/6) rows, and it is enough that the function is hard to
predict from uniform inputs for the worst key, at an exponent s above an absolute constant s₀ < 1. -/
def FromUnpredictability : Prop :=
  ∃ s₀ : ℝ, 11 / 12 ≤ s₀ ∧ s₀ < 1 ∧ ∀ (s : ℝ) (m : ℕ → ℕ), s₀ < s → s < 1 →
    (∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ (n : ℝ) ^ (11 / 6 : ℝ)) →
    HardToPredict (fun n => darkMatter (m n) n) (fun n => {unif (Str n)}) s →
    ∀ β < s / s₀, PKE β

/-! ## Circular security -/

/-- The four corners of a square carry random values, and one uniform corner is ours. This is the Shannon entropy, in bits, of
whether our value is zero, to someone who knows all four values. -/
def entropyAtOurCorner (values : Law (Fin 4 → F3)) : ℝ :=
  (values.prod (unif (Fin 4))).condEntropy (fun (φ, ours) => φ ours = 0) fun (φ, _) => φ

/-- **The gap for a square,** as in the first two rows of Table 1. For uniform values the entropy is 0.697 bits. If their
alternating sum is zero, it is 0.685. -/
def GapForASquare : Prop :=
  round (1000 * entropyAtOurCorner (unif _)) = 697 ∧
  round (1000 * entropyAtOurCorner ((unif _).cond fun φ => φ 0 - φ 1 + φ 2 - φ 3 = 0)) = 685

/-- Definition 10.1(b). The hint problem is (y, L)-hard. There are M = 2^y hidden bits x, each with two labels of M bits. The
label that a bit selects is computed from x by a public circuit g with M³ inner wires, and the other label is uniform
(`hintInstance`). No probabilistic circuit of size 2^L guesses the first hidden bit with advantage 2^-L for all g and x. -/
def HintIsHard (y L : ℕ) : Prop :=
  ∀ (r : ℕ) (A : Fin (r + 1) → _ → F2), (∀ j, HasCirc (A j) (2 ^ L)) →
    ∃ (g : Description (2 ^ y) ((2 ^ y) ^ 3) (2 ^ y * 2 ^ y)) (x : Str (2 ^ y)),
      ((unif (Fin (r + 1))).ex fun j => (law (hintInstance g x)).pr fun view => A j view = x 0) < 1 / 2 + 1 / 2 ^ L

/-- **Proposition 10.12, circular security.** If the function with m ≥ n rows is hard to predict, then the hint problem is
(y, L)-hard for all y ≤ L between √m and n^s, up to an absolute constant. For m = n and s > 1/2 we can take L of order y^(2s),
so that the solver's size is superpolynomial in that of the instance. -/
def HintProblemIsHard : Prop :=
  ∃ C : ℕ, ∀ (s : ℝ) (m : ℕ → ℕ), s < 1 → (∀ᶠ n : ℕ in atTop, n ≤ m n) →
    HardToPredict (fun n => darkMatter (m n) n) (fun n => {unif (Str n)}) s →
    ∀ᶠ n : ℕ in atTop, ∀ y L : ℕ, C * √(m n) ≤ y → y ≤ L → C * L ≤ (n : ℝ) ^ s → HintIsHard y L

/-! ## Short keys -/

/-- **Theorem 3.1.** Let a weak pseudorandom function have keys and inputs of n bits, and depth d log n in the two
together; no uniformity is required. If circuits of size 2^(n^s) have advantage at most 1/4 against it, with s close enough
to 1, then public-key encryption exists. -/
def FromShallowWeakPRF : Prop :=
  ∀ d : ℕ, ∃ s₀ < (1 : ℝ), ∀ s > s₀, ∀ F : ∀ n, Str n → Str n → F2,
    (∀ᶠ n : ℕ in atTop, HasDepth (uncurry (F n)) (d * Nat.log 2 n)) →
    (∀ᶠ n : ℕ in atTop, WeakPRF (F n) (sizeBound s n) (sizeBound s n) (1 / 4)) →
    ∃ β > 1, PKE β

/-- **Theorem 12.2.** Let F be layered, with keys of n bits and inputs of p(n) ≤ n^c bits. It is enough that F is hard to predict
for the worst pair of a key and a distribution of inputs. Hardness on any smaller set of pairs, as in the paper, implies this. -/
def FromShortKeys : Prop :=
  ∀ r c : ℕ, ∃ s₀ : ℝ, 11 / 12 ≤ s₀ ∧ s₀ < 1 ∧ ∀ s, s₀ < s → s < 1 →
    ∀ (p : ℕ → ℕ) (F : ∀ n, Str n → Str (p n) → F2),
    (∀ᶠ n : ℕ in atTop, p n ≤ n ^ c ∧ Layered (uncurry (F n)) r (n ^ c) ⌈(n : ℝ) ^ (1 / 12 : ℝ)⌉₊) →
    HardToPredict F (fun _ => Set.univ) s →
    ∀ β < s / s₀, PKE β

/-- **Corollary 12.3(a).** Let a block cipher E have blocks of n bits, ℓ(n) ≤ n^(1 + o(1)) bits of round keys and depth
d log n. It is enough that each probabilistic circuit of size 2^(n^s), given known plaintexts, fails for some key to encrypt
a further uniform plaintext with probability 0.99. -/
def FromBlockCipher : Prop :=
  ∀ d : ℕ, ∃ s₀ : ℝ, 11 / 12 ≤ s₀ ∧ s₀ < 1 ∧ ∀ s, s₀ < s → s < 1 →
    ∀ (L : Set ℕ) (ℓ : ℕ → ℕ) (E : ∀ n, Str (ℓ n) → Str n → Str n), HasNoLongGaps L →
    (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, n ∈ L → (ℓ n : ℝ) ≤ (n : ℝ) ^ (1 + δ)) →
    (∀ᶠ n : ℕ in atTop, n ∈ L → ∀ i, HasDepth (fun kx => uncurry (E n) kx i) (d * Nat.log 2 n)) →
    (∀ᶠ n : ℕ in atTop, n ∈ L → ¬Predictable (E n) {unif (Str n)} (sizeBound s n) (1 / 100)) →
    ∀ β < s / s₀, PKE β

/-- **Corollary 12.3(b).** Secret-key encryption gives public-key encryption if decryption has depth d log n and the
scheme is secure against circuits of size 2^(n^s). -/
def FromSecretKeyEncryption : Prop :=
  ∀ d : ℕ, ∃ s₀ : ℝ, 11 / 12 ≤ s₀ ∧ s₀ < 1 ∧ ∀ s, s₀ < s → s < 1 →
    (∀ᶠ n : ℕ in atTop, ∃ (c : ℕ) (S : SecretKeyScheme n c),
      HasDepth (uncurry S.dec) (d * Nat.log 2 n) ∧ S.Secure (sizeBound s n)) →
    ∀ β < s / s₀, PKE β

end Mod2Mod3
