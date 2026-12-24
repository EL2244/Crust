import OptimalRounds.Definitions
import AESIndependence.Definitions.AES
import Shared.Complexity.Definitions.Bits

/-!
# The statements

Throughout, the block has `n` bits, `t` is the number of inputs, `r` the number of rounds, and `2 ^ (-s)` the error.
-/

noncomputable section
namespace OptimalRounds
open Equiv Function AESIndependence
open Real (logb)

/-- The paper's standing conventions for `t` and `s`, on a block of `n` bits. -/
structure InRange (n t : ℕ) (s : ℝ) : Prop where
  two_le : 2 ≤ t
  add_two_le : t + 2 ≤ 2 ^ n
  pos : 0 < s

/-! ## Security against queries, and the lower bounds -/

/-- **Remark 7.2.** For a random permutation, each of the four notions implies the next. -/
def ClosenessGivesSecurity : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (E : Law (V → V)) (t : ℕ) (ε : ℝ),
    (∀ e ∈ E.support, Bijective e) → t ≤ Fintype.card V →
    (PointwiseClose E t ε → SeparationAtMost E t ε) ∧ (SeparationAtMost E t ε → ResistsQueries E t ε) ∧
    (ResistsQueries E t ε → StatisticallyClose E t ε)

/-- **Proposition 7.5, and Remark 11.3.** About `t` rounds are necessary, whatever the round functions `π` are, and even
for the weakest of these notions. -/
def RoundsAreNecessary : Prop :=
  ∀ (V : Type) [Fintype V] [AddCommGroup V] (n t r : ℕ) (s : ℝ) (π : ℕ → Perm V),
    Fintype.card V = 2 ^ n → InRange n t s →
    let E := withRandomKeys π r
    (PointwiseClose E t (2 ^ (-s)) → s / n ≤ r) ∧
    (SeparationAtMost E t (2 ^ (-s)) → (1 - 1.45 / n) * t ≤ (r + 1 : ℝ)) ∧
    (StatisticallyClose E t (1 / 2) → (1 - 1.45 / n) * t ≤ (r + 1 + 1 / n : ℝ) ∧ (t ^ 2 ≤ 2 ^ n → t ≤ r + 1))

/-! ## The four-word cipher

The words form a field `F`, and `Fintype.card F ^ 4 = 2 ^ n` says that the block has `n` bits. -/

/-- **Theorem 1.1**, which is Theorem 9.1(b). -/
def FourWordRounds : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n t r : ℕ) (s : ℝ), Fintype.card F ^ 4 = 2 ^ n → 56 ≤ n → InRange n t s →
    4 * ⌈(n * (t - 1) + s) / (n / 8 - logb 2 5.2)⌉₊ ≤ r →
    PointwiseClose (fourWordCipher F r) t (2 ^ (-s)) ∧ ResistsQueries (fourWordCipher F r) t (2 ^ (-s))

/-- On a large block, this is about 32 rounds for each input. -/
def FourWordLargeBlock : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ,
    ∀ (F : Type) [Field F] [Fintype F] (n t r : ℕ) (s : ℝ), Fintype.card F ^ 4 = 2 ^ n → n₀ ≤ n → InRange n t s →
      (32 + δ) * (t + s / n) + 4 ≤ r → PointwiseClose (fourWordCipher F r) t (2 ^ (-s))

/-- On 128 bits it is about 38 rounds for each input, and four inputs reach the error 2⁻⁶⁴ in 132 rounds. -/
def FourWord128Bits : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (r : ℕ), Fintype.card F = 2 ^ 32 →
    (∀ t, InRange 128 t 128 → 37.6 * t + 4 ≤ (r : ℝ) → PointwiseClose (fourWordCipher F r) t (2 ^ (-128 : ℝ))) ∧
    (132 ≤ r → PointwiseClose (fourWordCipher F r) 4 (2 ^ (-64 : ℝ)))

/-- **Theorem 9.1(a).** Four rounds have norm at most `5.2 / √q`, where a word has `q` values. -/
def FourWordNorm : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n t : ℕ), Fintype.card F ^ 4 = 2 ^ n → 56 ≤ n → t + 2 ≤ 2 ^ n →
    ShrinksBias (fourWordCipher F 4) t (5.2 / √(Fintype.card F))

/-- **Section 2.** Four rounds add nearly a word of collision entropy to any distribution `μ` of `t` distinct states:
they multiply the excess of its collision probability over the least possible one, `p₀`, by at most `5.2² / q`. -/
def FourWordEntropy : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n t : ℕ), Fintype.card F ^ 4 = 2 ^ n → 56 ≤ n → t + 2 ≤ 2 ^ n →
    ∀ μ : Law (Fin t → Fin 4 → F), (∀ x ∈ μ.support, Injective x) →
      let p₀ : ℝ := 1 / (2 ^ n).descFactorial t
      (μ.bind fun x => (fourWordCipher F 4).map (· ∘ x)).collision - p₀ ≤
        5.2 ^ 2 / Fintype.card F * (μ.collision - p₀)

/-- **Theorem 9.1(c), (d).** The last two words of every key but the first can be set to zero, so about `2 t` rounds are
necessary. -/
def FourWordWastesHalfTheKey : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n r : ℕ), Fintype.card F ^ 4 = 2 ^ n →
    fourWordCipher F r = (law fun keys : Fin (r + 1) → Fin 4 → F =>
      ⇑(keyAlternating (fun _ => fourWordRound F) r fun j => if j = 0 then keys j else ![keys j 0, keys j 1, 0, 0])) ∧
    ∀ t s, InRange n t s → PointwiseClose (fourWordCipher F r) t (2 ^ (-s)) → (2 - 2.9 / n) * t - 2 ≤ (r : ℝ)

/-- The range of `t` in Theorem 1.1 could not be wider. -/
def FourWordRangeIsWidest : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n r : ℕ) (ε : ℝ), Fintype.card F ^ 4 = 2 ^ n → 56 ≤ n → ε < 1 →
    ¬PointwiseClose (fourWordCipher F r) (2 ^ n - 1) ε

/-! ## The structure of LowMC -/

/-- **Theorem 10.3(a).** Secret matrices. -/
def LowMCSecretMatrices : Prop :=
  ∀ (L : LowMC) (t r : ℕ) (s : ℝ), 24 ≤ L.n → InRange L.n t s →
    ShrinksBias (L.withSecretMatrices r) t (L.τ ^ r) ∧
    (L.τ ^ r ≤ 2 ^ (-(L.n * t + s)) → PointwiseClose (L.withSecretMatrices r) t (2 ^ (-s)))

/-- **Theorem 10.3(b).** Public matrices. -/
def LowMCPublicMatrices : Prop :=
  ∀ (L : LowMC) (t r : ℕ) (s : ℝ), 24 ≤ L.n → InRange L.n t s →
    (ForAllBut (2 ^ (3 * L.n * (t - 1) + 2 * s) * L.τ ^ r) fun M : L.Matrices r =>
      PointwiseClose (L.withMatrices M) t (2 ^ (-s))) ∧
    ForAllBut (2 ^ (2 * L.n * (t - 1) + 2 * s - 2) * L.τ ^ r) fun M : L.Matrices r =>
      StatisticallyClose (L.withMatrices M) t (2 ^ (-s))

/-- **Theorem 10.3(c).** Public matrices, and a public key schedule from a master key of `K` bits. -/
def LowMCKeySchedule : Prop :=
  ∀ (L : LowMC) (t r K : ℕ) (s : ℝ), 24 ≤ L.n → InRange L.n t s →
    let Ξ : ℝ := 2 ^ (L.n * t - K : ℝ) + 2 ^ (L.n * (t - 1) : ℝ) * L.τ ^ r
    (ForAllBut (2 ^ (2 * L.n * t + 2 * s) * Ξ) fun ((M, G) : L.Matrices r × L.Schedule r K) =>
      PointwiseClose (L.withSchedule M G) t (2 ^ (-s))) ∧
    ForAllBut (2 ^ (L.n * t + 2 * s - 2) * Ξ) fun ((M, G) : L.Matrices r × L.Schedule r K) =>
      StatisticallyClose (L.withSchedule M G) t (2 ^ (-s))

/-- **Theorem 10.3(d).** For all public matrices, about `n t / (3 g)` rounds and `n t` bits of master key are
necessary. -/
def LowMCLowerBounds : Prop :=
  ∀ (L : LowMC) (t r : ℕ) (s : ℝ) (M : L.Matrices r), InRange L.n t s →
    (PointwiseClose (L.withMatrices M) t (2 ^ (-s)) → (L.n - 1.45) * t ≤ (L.n + 3 * L.g * r : ℝ)) ∧
    ∀ (K : ℕ) (G : L.Schedule r K), PointwiseClose (L.withSchedule M G) t (2 ^ (-s)) → (L.n - 1.45) * t ≤ (K : ℝ)

/-- **Remark 10.4.** The bound `τ` on the norm of one round is always well below 1, and the true norm is at least about
`β ^ g`. -/
def LowMCSizeOfTau : Prop :=
  ∀ L : LowMC, 24 ≤ L.n →
    L.τ < 0.85 ∧
    ∀ (t : ℕ) (c : ℝ), 4 ≤ t → t ≤ 2 ^ L.n → ShrinksBias (L.withSecretMatrices 1) t c → L.β ^ L.g - 5 / 2 ^ L.n ≤ c

/-- Take a large block, and a full layer of S-boxes with `j` affine components. Then these numbers of rounds for each
input suffice: `secret` with secret matrices, and `statistical` or `pointwise` with nearly all public ones. The terms
in `s` pay for the error and for the exceptional matrices. They are negligible if `s = o(n t)`, as the paper assumes. -/
def RoundsPerInput (j : ℕ) (secret statistical pointwise : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ (L : LowMC) (t r : ℕ) (s : ℝ), L.rest = 0 → affineComponents L.sbox = j → n₀ ≤ L.n → InRange L.n t s →
    (secret * (t + s / L.n) ≤ r → PointwiseClose (L.withSecretMatrices r) t (2 ^ (-s))) ∧
    (statistical * (t + 1.5 * s / L.n) ≤ r → ForAllBut (2 ^ (-s)) fun M : L.Matrices r =>
      StatisticallyClose (L.withMatrices M) t (2 ^ (-s))) ∧
    (pointwise * (t + s / L.n) ≤ r → ForAllBut (2 ^ (-s)) fun M : L.Matrices r =>
      PointwiseClose (L.withMatrices M) t (2 ^ (-s)) ∧ ResistsQueries (L.withMatrices M) t (2 ^ (-s)))

/-- **The table after Remark 10.4.** Its first row is that of LowMC's own S-box, with about 6 rounds for each input. -/
def LowMCLargeBlock : Prop :=
  (∀ δ > 0, RoundsPerInput 0 (2 + δ) (4 + δ) (6 + δ)) ∧
  RoundsPerInput 1 2.52 5.04 7.55 ∧
  RoundsPerInput 3 4.43 8.85 13.3

/-- The S-box of LowMC is a permutation with no affine component. -/
def LowMCSBoxQualifies : Prop := Bijective lowMCSBox ∧ affineComponents lowMCSBox = 0

/-- With a full layer of that S-box on 129 bits, `7.31 t` rounds suffice. -/
def LowMC129Bits : Prop :=
  ∀ (L : LowMC) (t r : ℕ), L.sbox = lowMCSBox → L.g = 43 → L.rest = 0 → InRange 129 t 128 → 7.31 * t ≤ (r : ℝ) →
    ForAllBut (2 ^ (-128 : ℝ)) fun M : L.Matrices r => PointwiseClose (L.withMatrices M) t (2 ^ (-128 : ℝ))

/-- With any number `g` of any non-affine S-box, `O((n t + s) / g)` rounds suffice: with secret matrices, with public
ones, and with a key schedule from `3 n t + 3 s + 1` bits. -/
def LowMCPartialLayers : Prop :=
  ∃ C : ℝ, ∀ (L : LowMC) (t r : ℕ) (s : ℝ), 24 ≤ L.n → InRange L.n t s → C * (L.n * t + s) / L.g ≤ r →
    PointwiseClose (L.withSecretMatrices r) t (2 ^ (-s)) ∧
    (ForAllBut (2 ^ (-s)) fun M : L.Matrices r => PointwiseClose (L.withMatrices M) t (2 ^ (-s))) ∧
    ∀ K : ℕ, 3 * L.n * t + 3 * s + 1 ≤ K → ForAllBut (2 ^ (-s)) fun ((M, G) : L.Matrices r × L.Schedule r K) =>
      PointwiseClose (L.withSchedule M G) t (2 ^ (-s))

/-! ## The sparse cipher

The block has `m` columns of `a` words of `b` bits. So it has `k = m a` words, and `n = k b`. -/

/-- **Theorem 11.2.** For most word permutations `ϖ`, the sparse cipher has an exponentially small norm after `O(log k)`
rounds, and resists `t` queries after `O(t + log k)` rounds. -/
def SparseRounds : Prop :=
  ∀ a b : ℕ, 4 ≤ a → 3 ≤ b → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    let k : ℝ := m * a
    ForAllBut (C / k) fun ϖ : Perm (Fin m × Fin a) =>
      ∀ (S : Perm (Word b)) M, Generation S → (∀ c, IsMDS (M c)) → ∀ t r : ℕ, 2 ≤ t → t ≤ (2 : ℝ) ^ (k / C) →
        let E := sparseCipher S M ϖ r
        (C * logb 2 k ≤ r → ShrinksBias E t (2 ^ (-k))) ∧
        (∀ s, 0 < s → C * (t + s / (k * b)) * logb 2 k ≤ r → PointwiseClose E t (2 ^ (-s))) ∧
        (C * (t + logb 2 k) ≤ r → SeparationAtMost E t (2 ^ (-k / C)) ∧ ResistsQueries E t (2 ^ (-k / C)))

/-- **Remark 11.3.** The term `log k` is necessary in every AES-like cipher. -/
def DiffusionIsNecessary : Prop :=
  ∀ (m a b t r : ℕ) (s : ℝ) (E : Cipher (Word b) m a), InRange (m * a * b) t s →
    SeparationAtMost (E.rounds r) t (2 ^ (-s)) ∨ StatisticallyClose (E.rounds r) t (1 / 2) → m * a ≤ a ^ r

/-- **Section 5.** A round has `O(n)` gates, with its key among the inputs. So one encryption with `O(t)` rounds takes a
constant number of gates for each bit of randomness in the `t` outputs. -/
def SparseGates : Prop :=
  ∀ a b : ℕ, ∃ C : ℕ, ∀ (m r : ℕ) (E : Cipher (Word b) m a),
    Complexity.HasCirc (fun (keys, x) => keyAlternating (fun _ => E.round) r keys x) (C * m * (r + 1))

/-- On at least three bits, inversion in a field followed by an affine map satisfies (Generation). -/
def InversionQualifies : Prop :=
  ∀ (F : Type) [Field F] (b : ℕ) (A B : F ≃+ Word b) (c : Word b) (S : Perm (Word b)),
    3 ≤ b → (∀ x, S (B x) = A x⁻¹ + c) → Generation S

/-- The hypotheses of Theorem 11.2 can be met whenever `2 a ≤ 2 ^ b`, and for `b = 8` with the S-box of AES. -/
def SparseCiphersExist : Prop :=
  (∀ a b : ℕ, 2 * a ≤ 2 ^ b → ∃ M : (Fin a → Word b) ≃+ (Fin a → Word b), IsMDS M) ∧
  (∀ b ≥ 3, ∃ S : Perm (Word b), Generation S) ∧
  let bits (x : AES.Byte) : Word 8 := fun i => if x[i] then 1 else 0
  ∃ S : Perm (Word 8), (∀ x, S (bits x) = bits (AES.sbox x)) ∧ Generation S

end OptimalRounds
