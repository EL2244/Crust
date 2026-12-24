import AESIndependence.Definitions.AES
import AESIndependence.Definitions.AESLike
import Shared.Cryptography.Definitions.Queries

/-!
# The statements

`t` is the number of inputs, `r` the number of rounds, and `2 ^ (-s)` the relative error.
-/

noncomputable section
namespace AESIndependence
open Equiv Cryptography

/-! ## AES -/

/-- **Theorem 1.1.** AES with independent round keys is almost `t`-wise independent after a number of rounds that is
linear in `t`. -/
def AESIsAlmostIndependent : Prop :=
  ∀ (t r : ℕ) (s : ℝ), 2 ≤ t → t ≤ 2 ^ 128 - 2 → 0 < s → 3 + 47 * (128 * (t - 1) + s) ≤ r →
    PointwiseClose (AES.rounds r) t (2 ^ (-s))

/-- **Table 1.** Numbers of rounds that suffice for the relative error 2⁻¹²⁸. -/
def AESRoundCounts : Prop :=
  let Suffice (t rounds : ℕ) := ∀ r ≥ rounds, PointwiseClose (AES.rounds r) t (2 ^ (-128 : ℝ))
  Suffice 3 1401 ∧ Suffice 4 3587 ∧ Suffice 16 26627 ∧ ∀ t, 2 ≤ t → t ≤ 2 ^ 128 - 2 → Suffice t (6016 * t + 3)

/-- The reason for Theorem 1.1: whatever `t` is, the bias of the `t` states is halved once in 47 rounds. -/
def AESHalvesBias : Prop :=
  ∀ t r : ℕ, 2 ≤ t → t ≤ 2 ^ 128 - 2 → 2 ≤ r → ShrinksBias (AES.rounds r) t (2 ^ (-((r - 2) / 47 : ℝ)))

/-- Each of these relative errors also bounds the advantage of an attacker with unlimited time and `t` adaptive queries
to AES and its inverse. Here `E keys` is AES as a permutation, so that it has an inverse. -/
def AESResistsAdaptiveQueries : Prop :=
  ∀ r : ℕ, ∃ E : (Fin (r + 1) → AES.State) → Perm AES.State, (∀ keys, ⇑(E keys) = AES.encrypt r keys) ∧
    ∀ (t : ℕ) (ε : ℝ), t ≤ 2 ^ 128 → PointwiseClose (AES.rounds r) t ε →
      QueryIndist t ε (law fun keys => bothWays (E keys)) (idealPermutation AES.State)

/-- The range of `t` in Theorem 1.1 is as large as it can be. -/
def AESRangeIsLargest : Prop :=
  ∀ (r : ℕ) (s : ℝ), 0 < s → ¬PointwiseClose (AES.rounds r) (2 ^ 128 - 1) (2 ^ (-s))

/-- Linear growth is the best possible: AES needs about one round for each input. -/
def AESNeedsLinearlyManyRounds : Prop :=
  ∀ (t r : ℕ) (s : ℝ), 2 ≤ t → t ≤ 2 ^ 128 - 2 → 0 < s → PointwiseClose (AES.rounds r) t (2 ^ (-s)) →
    (1 - 1.45 / 128) * t ≤ (r + 1 : ℝ)

/-- Neither limit comes from asking for a relative error. On all inputs but one, the outputs are at statistical distance
one half or more from those of a uniform permutation, and even that distance needs about one round for each input. -/
def AESLimitsInStatisticalDistance : Prop :=
  let Near (t r : ℕ) (ε : ℝ) := ∀ x : Fin t → AES.State, Function.Injective x →
    Close ε ((AES.rounds r).map (· ∘ x)) ((uniformPermutation AES.State).map (· ∘ x))
  (∀ r ε, Near (2 ^ 128 - 1) r ε → 1 / 2 ≤ ε) ∧
    ∀ t r, 2 ≤ t → t ≤ 2 ^ 128 → Near t r (1 / 2) → (1 - 1.45 / 128) * t ≤ (r + 1 + 1 / 128 : ℝ)

/-! ## Other ciphers of the same design -/

/-- The standing conventions of Section 7: an AES-like cipher with `m` columns of `a` words of `b` bits, a number `t` of
inputs, and a relative error `2 ^ (-s)`. -/
structure Setting where
  (F : Type) [field : Field F] [fintype : Fintype F] [decEq : DecidableEq F]
  (m a b t : ℕ) (s : ℝ)
  cipher : Cipher F m a
  card_word : Fintype.card F = 2 ^ b
  four_le_b : 4 ≤ b
  two_le_a : 2 ≤ a
  two_le_t : 2 ≤ t
  t_le : t ≤ 2 ^ (m * a * b) - 2
  s_pos : 0 < s

namespace Setting

attribute [instance] field fintype decEq

variable (σ : Setting)

/-- The number of words. -/
def k : ℕ := σ.m * σ.a

/-- The number of bits. -/
def n : ℕ := σ.k * σ.b

/-- The number `B_t` of times that the bias has to be halved. -/
def halvings : ℝ := σ.n * (σ.t - 1) + σ.s

/-- With `rounds` or more rounds, the cipher is pointwise `2 ^ (-s)`-close to `t`-wise independent. -/
def CloseAfter (rounds : ℝ) : Prop := ∀ r : ℕ, rounds ≤ r → PointwiseClose (σ.cipher.rounds r) σ.t (2 ^ (-σ.s))

/-- The hypotheses of Theorem 7.6. -/
structure InversionBased : Prop where
  sbox : ∀ c i, IsInversionThenAffine (σ.cipher.sbox c i)
  fieldLinear : ∀ c, IsFieldLinear (σ.cipher.mix c)
  mds : ∀ c, IsMDS (σ.cipher.mix c)
  connected : Connected σ.cipher.shuffle

end Setting

/-- **Theorem 7.5 (General S-boxes).** -/
def GeneralSBoxes : Prop :=
  ∀ (σ : Setting) (S : Perm σ.F), (∀ c i, σ.cipher.sbox c i = S) →
    (∀ c, InvertibleBlocks (σ.cipher.mix c)) → Connected σ.cipher.shuffle → Generation S →
    σ.CloseAfter (2 + 890 * σ.halvings / spectralGap S) ∧
    (10 ≤ σ.b → σ.CloseAfter (2 + 27 * σ.halvings / spectralGap S)) ∧
    (10 ≤ σ.b → (∀ c, IsFieldLinear (σ.cipher.mix c)) → σ.CloseAfter (2 + 10 * σ.halvings / spectralGap S))

/-- **Theorem 7.6(a).** With inversion, `O(nt + s)` rounds suffice. The absolute constant is `2 ^ 30`, and for
large words it is small. -/
def InversionAllInputs : Prop :=
  ∀ σ : Setting, σ.InversionBased → σ.CloseAfter (2 ^ 30 * (σ.n * σ.t + σ.s)) ∧
    (3 ≤ σ.a → 10 ≤ σ.b → σ.CloseAfter (2 + 39 * σ.halvings)) ∧
    (σ.a = 2 → 28 ≤ σ.b → σ.CloseAfter (2 + 86 * σ.halvings))

/-- **Theorem 7.6(b).** With inversion and few inputs, three rounds shrink the bias by a power of `t / 2 ^ b`. The
absolute constant in the number of rounds is `2 ^ 21`, and for large words it is small. -/
def InversionFewInputs : Prop :=
  (∀ σ : Setting, σ.InversionBased → 3 ≤ σ.a →
    ShrinksBias (σ.cipher.rounds 3) σ.t (4 * (σ.t / 2 ^ σ.b : ℝ) ^ (1 / 4 : ℝ)) ∧
    (σ.m = 1 → ShrinksBias (σ.cipher.rounds 2) σ.t (4 * (σ.t / 2 ^ σ.b : ℝ) ^ (1 / 4 : ℝ)))) ∧
  ∀ σ : Setting, σ.InversionBased → 3 ≤ σ.a → ∀ δ : ℝ, 0 < δ → σ.t ≤ (2 ^ σ.b : ℝ) ^ (1 - δ) →
    σ.CloseAfter (2 ^ 21 * (σ.k * σ.t + σ.s / σ.b) / δ) ∧
    (16 ≤ δ * σ.b → σ.CloseAfter (3 + 24 * σ.halvings / (δ * σ.b)))

/-- **Theorem 7.6(c).** With inversion and columns of four bytes, however many columns there are. -/
def InversionFourBytes : Prop :=
  ∀ σ : Setting, σ.InversionBased → σ.a = 4 → σ.b = 8 →
    (σ.t ≤ 4 → σ.CloseAfter (3 + 7 * σ.halvings)) ∧ (σ.t ≤ 16 → σ.CloseAfter (3 + 13 * σ.halvings)) ∧
    σ.CloseAfter (3 + 47 * σ.halvings)

/-- **Proposition 7.7 (Three inputs).** -/
def ThreeInputs : Prop :=
  ∀ σ : Setting, σ.m = 4 → σ.a = 4 → σ.b = 8 → σ.t = 3 → σ.s = 128 →
    (∀ c i, IsEquivalentToInversion (σ.cipher.sbox c i)) →
    (∀ c, IsFieldLinear (σ.cipher.mix c) ∧ InvertibleBlocks (σ.cipher.mix c)) → Connected σ.cipher.shuffle →
    σ.CloseAfter 1401

/-- **Proposition 7.8 (Lower bounds).** Whatever permutations of `n` bits stand between the keys, there must be as many
keys as tuples of outputs, and so about `t` rounds. There must also be `s / n` rounds. -/
def LowerBounds : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Fintype V] (n t r : ℕ) (s : ℝ) (π : ℕ → Perm V), Fintype.card V = 2 ^ n →
    2 ≤ t → t ≤ 2 ^ n - 2 → 0 < s → PointwiseClose (withRandomKeys π r) t (2 ^ (-s)) →
    (2 ^ n).descFactorial t ≤ (2 ^ n) ^ (r + 1) ∧ (1 - 1.45 / n) * t ≤ (r + 1 : ℝ) ∧ s / n ≤ r

/-- **Section 7.1.** The range of `t` is as large as it can be, for every AES-like cipher. -/
def RangeIsLargest : Prop :=
  ∀ (σ : Setting) (r : ℕ), ¬PointwiseClose (σ.cipher.rounds r) (2 ^ σ.n - 1) (2 ^ (-σ.s))

/-! ## The conditions -/

/-- An MDS matrix satisfies (Invertible-blocks). -/
def MDSHasInvertibleBlocks : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Fintype W] (a : ℕ) (M : (Fin a → W) ≃+ (Fin a → W)),
    0 < a → IsMDS M → InvertibleBlocks M

/-- An S-box has a positive spectral gap exactly if it satisfies (Generation). -/
def GapIffGeneration : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (b : ℕ), Fintype.card F = 2 ^ b → 4 ≤ b →
    ∀ S : Perm F, 0 < spectralGap S ↔ Generation S

/-- **Proposition 11.5(c).** The gap is `1 - λ²`, where `λ` is the cosine between the two keys. For inversion on a word
with `q ≥ 32` values, with any affine maps around it, `λ` is exactly `1 - 4 / q`. For `q = 16` it is at most 0.9. -/
def GapOfInversion : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (b : ℕ), Fintype.card F = 2 ^ b →
    ∀ S : Perm F, IsEquivalentToInversion S →
      (5 ≤ b → spectralGap S = 1 - (1 - 4 / 2 ^ b) ^ 2) ∧ (b = 4 → 1 - 0.9 ^ 2 ≤ spectralGap S)

end AESIndependence
