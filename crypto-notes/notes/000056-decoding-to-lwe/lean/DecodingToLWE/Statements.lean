import DecodingToLWE.Definitions.Attackers
import DecodingToLWE.Definitions.Problems

/-! # Hard decoding implies high-noise LWE: the statements

A claim `P n S δ` says that, at the security parameter `n`, attackers of size `S` have advantage at most `δ`.
* `AtSize S P` is the paper's "S(n)-hard for all large n": size `S n` and advantage `1 / S n`.
* `Polynomially P` is its "hard": nʲ-hard for every j and all large n.

Where the paper lets a parameter be any function of `n` in some range, the claim here is about all values in that range at
once. The exponent `c` bounds whatever the paper calls polynomial. -/

namespace DecodingToLWE
open Complexity Cryptography Filter Matrix Real

/-! ## The theorem of the introduction -/

/-- LWE in dimension `n` is hard if the modulus `q` is at most n ^ (1/2 - ε) times the width `s` of the errors. The width
may be as small as n ^ ε, or as small as 1 if `q` is a power of two. -/
def HighNoiseLWE (𝒜 : Attackers) : Prop :=
  ∀ ε > (0 : ℝ), ∀ c : ℕ, Polynomially fun n S δ =>
    ∀ (q m : ℕ) [NeZero q] (s : ℝ), q ≤ 2 ^ n ^ c → m ≤ n ^ c → q / s ≤ (n : ℝ) ^ (1 / 2 - ε) →
      ((n : ℝ) ^ ε ≤ s ∨ (1 ≤ s ∧ q.isPowerOfTwo)) → 𝒜.DecisionHard (gaussianLWE q n m s) S δ

/-- **Theorem 1.1.** If decoding √N errors at length N is 2 ^ (γ √N)-hard, then high-noise LWE is hard. -/
def HardDecodingImpliesLWE : Prop :=
  ∀ γ > (0 : ℝ), AtSize (fun N => ⌊(2 : ℝ) ^ (γ * √N)⌋₊) (fun N => Unpredictable (halfRateDecoding N ⌈√N⌉₊)) →
    HighNoiseLWE .classical

/-- **The variant in Section 5.** It is also enough that decoding t = log³ N errors is 2 ^ (t ^ 0.7)-hard. This holds for
quantum attackers too. -/
def FewErrorsImplyLWE : Prop :=
  let t (N : ℕ) := ⌈logb 2 N ^ 3⌉₊
  ∀ 𝒜 : Attackers,
    AtSize (fun N => ⌊(2 : ℝ) ^ (t N : ℝ) ^ (7 / 10 : ℝ)⌋₊) (fun N => 𝒜.Unpredictable (halfRateDecoding N (t N))) →
    HighNoiseLWE 𝒜

/-! ## The assumptions (Section 6.3) -/

variable (𝒜 : Attackers)

/-- **Exp-Decoding.** Decoding N ^ b errors is 2 ^ (γ N ^ b)-hard. -/
def ExpDecoding : Prop :=
  ∃ b ∈ Set.Ioo (0 : ℝ) 1, ∃ γ > (0 : ℝ),
    AtSize (fun N => ⌊(2 : ℝ) ^ (γ * (N : ℝ) ^ b)⌋₊) fun N => 𝒜.Unpredictable (halfRateDecoding N ⌈(N : ℝ) ^ b⌉₊)

/-- **All-Weights.** Decoding N ^ b errors is hard, however small b is. -/
def AllWeights : Prop :=
  ∀ b ∈ Set.Ioo (0 : ℝ) 1, Polynomially fun N => 𝒜.Unpredictable (halfRateDecoding N ⌈(N : ℝ) ^ b⌉₊)

/-- **Polylog-Decoding.** Decoding t = (log N) ^ κ errors is 2 ^ (t ^ α)-hard. -/
def PolylogDecoding : Prop :=
  ∃ α ∈ Set.Ioo (1 / 2 : ℝ) 1, ∃ κ > 1 / (2 * α - 1),
    let t (N : ℕ) := ⌈logb 2 N ^ κ⌉₊
    AtSize (fun N => ⌊(2 : ℝ) ^ (t N : ℝ) ^ α⌋₊) fun N => 𝒜.Unpredictable (halfRateDecoding N (t N))

/-- **The decoding assumption** (Definition 6.3). -/
def DecodingAssumption : Prop := PolylogDecoding 𝒜 ∨ (ExpDecoding 𝒜 ∧ AllWeights 𝒜)

/-! ## The stages between decoding and LWE (Section 6.5) -/

/-- **All-Rates-LPN.** LPN with `k` unknowns is hard at every noise rate k ^ (-a) with 0 < a < 1. -/
def AllRatesLPN : Prop :=
  ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ c : ℕ, Polynomially fun k => 𝒜.DecisionHard (lpn k (k ^ c) ((k : ℝ) ^ (-a)))

/-- **Binary-Lists.** Sparse subset sum modulo 2 is hard with `u` rows and u ^ ε lists of length `u`. -/
def BinaryLists : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Polynomially fun u => 𝒜.DecisionHard (subsetSum 2 u ⌈(u : ℝ) ^ ε⌉₊ u)

/-- **Long-Lists.** It is hard modulo every polynomial power of two, if the lists have length `u ^ C`. The paper has
`C` = 11. -/
def LongLists (C : ℕ) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ c : ℕ, Polynomially fun u S δ =>
    ∀ J : ℕ, 2 ^ J ≤ u ^ c → 𝒜.DecisionHard (subsetSum (2 ^ J) u ⌈(u : ℝ) ^ ε⌉₊ (u ^ C)) S δ

/-- **Short-Lists**, which is **Theorem 6.4 (a)**. The same with lists of length u ^ (1 + ε). -/
def ShortLists : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ c : ℕ, Polynomially fun u S δ =>
    ∀ J : ℕ, 2 ^ J ≤ u ^ c → 𝒜.DecisionHard (subsetSum (2 ^ J) u ⌈(u : ℝ) ^ ε⌉₊ ⌈(u : ℝ) ^ (1 + ε)⌉₊) S δ

/-! ## The conclusions -/

/-- **Theorem 6.4 (b).** LWE modulo a power of two up to n ^ (1/2 - ε) is hard at every width `s` ≥ 1. It stays hard with a
regular secret and n ^ (1 - ε) samples that have no error. -/
def LWEModuloPowersOfTwo : Prop :=
  ∀ ε > (0 : ℝ), ∀ c : ℕ, Polynomially fun n S δ =>
    ∀ (J m : ℕ) (s : ℝ), 2 ^ J ≤ (n : ℝ) ^ (1 / 2 - ε) → m ≤ n ^ c → 1 ≤ s →
      𝒜.DecisionHard (gaussianLWE (2 ^ J) n m s) S δ ∧
      ∀ w l : ℕ, (n : ℝ) ^ ε ≤ w → 2 * w ≤ n → l ≤ (n : ℝ) ^ (1 - ε) → 𝒜.DecisionHard (regularLWE (2 ^ J) n m s w l) S δ

/-- **Theorem 6.4 (c).** LWE with any modulus is hard at the ratio n ^ (1/2 - ε) if the width is at least n ^ ε. -/
def LWEWithAnyModulus : Prop :=
  ∀ ε > (0 : ℝ), ∀ c : ℕ, Polynomially fun n S δ =>
    ∀ (q m : ℕ) [NeZero q] (s : ℝ), q ≤ 2 ^ n ^ c → m ≤ n ^ c → q / s ≤ (n : ℝ) ^ (1 / 2 - ε) → (n : ℝ) ^ ε ≤ s →
      𝒜.DecisionHard (gaussianLWE q n m s) S δ

/-- **Theorem 6.4 (d).** Learning with rounding from `q` to `p` is hard in two cases. Either `p` is a power of two up to
n ^ (1/2 - ε) and the power of two in q / p tends to infinity, or `q` is such a power of two and q / p tends to infinity. -/
def RoundingIsHard : Prop :=
  ∀ ε > (0 : ℝ), ∀ (c : ℕ) (g : ℕ → ℕ), Tendsto g atTop atTop → Polynomially fun n S δ =>
    ∀ (q p m : ℕ) [NeZero q] [NeZero p], m ≤ n ^ c →
      (p.isPowerOfTwo ∧ p ≤ (n : ℝ) ^ (1 / 2 - ε) ∧ q ≤ 2 ^ n ^ c ∧ 2 ^ g n * p ∣ q) ∨
        (q.isPowerOfTwo ∧ q ≤ (n : ℝ) ^ (1 / 2 - ε) ∧ g n * p ≤ q) →
      𝒜.Indist (lwrReal q p n m) (lwrUniform q p n m) S δ

/-- The number of rows for a lattice of rank `N` in Corollary 12.2. -/
noncomputable abbrev latticeRows (ε : ℝ) (N : ℕ) : ℕ := ⌊((N : ℝ) / 8) ^ (1 / (1 + ε))⌋₊

/-- The weight of its planted solution. -/
noncomputable abbrev latticeWeight (ε : ℝ) (N : ℕ) : ℕ := ⌈(latticeRows ε N : ℝ) ^ (ε / 2)⌉₊

/-- **Corollary 12.2, the hardness.** The matrix (H | H x), for a regular `x`, cannot be told from a uniform matrix, and `x` is
hard to find. -/
def ShortVectorsAreHard : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ c : ℕ, Polynomially fun N S δ => ∀ J : ℕ, N ≤ 2 ^ J → 2 ^ J ≤ N ^ c →
    let P := regularSum (2 ^ J) (latticeRows ε N) (N - 1) (latticeWeight ε N)
    𝒜.DecisionHard P S δ ∧ 𝒜.Unpredictable P.planted S δ

/-- **Corollary 12.2, the gap,** which needs no assumption. Except with probability 2 ^ (-u / 2), the two lattices are very
different. Up to N ^ (1/2 - ε) times the length of the planted vector (x, -1), (a) the lattice of a uniform matrix has no non-zero
vector, and (b) that of (H | H x) has only multiples of the planted one. -/
def LatticeGap : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ᶠ N : ℕ in atTop, ∀ J : ℕ, N ≤ 2 ^ J →
    let u := latticeRows ε N
    let w := latticeWeight ε N
    let r := (N : ℝ) ^ (1 / 2 - ε) * √(w + 1)
    let matrix := unif (Matrix (Fin u) (Fin (N - 1)) (ZMod (2 ^ J)))
    (1 : ℝ) - 2 ^ (-(u : ℝ) / 2) ≤ ((matrix.prod (unif (Fin u → ZMod (2 ^ J)))).pr fun (H, y) =>
      shortVectors (withColumn H y) r = {0} ∧ shortVectors H r = {0}) ∧
    (1 : ℝ) - 2 ^ (-(u : ℝ) / 2) ≤ (matrix.prod (regular ℤ (N - 1) w)).pr fun (H, x) =>
      let v : Fin (N - 1) ⊕ Unit → ℤ := Sum.elim x (-1)
      let short := shortVectors (withColumn H (H *ᵥ fun j => (x j : ZMod (2 ^ J)))) r
      v ∈ short ∧ length v = √(w + 1) ∧ ∀ z ∈ short, ∃ k : ℤ, z = k • v

/-- **The shortest vector in the worst case** (Sections 5 and 12.2). Given a basis of rank `N`, no attacker of polynomial size
can always tell whether λ₁ is at most `r` or more than N ^ (1/2 - ε) times as large. The attacker knows the threshold `r`. This
is the problem GapSVP. -/
def ShortestVectorIsHard : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ c : ℕ, ∀ᶠ N : ℕ in atTop, ∃ r > (0 : ℝ),
    ¬ 𝒜.Separates (basesWithMinimum N (· ≤ r)) (basesWithMinimum N (· > (N : ℝ) ^ (1 / 2 - ε) * r)) (N ^ c)

/-- The parameters of the encryption scheme in Theorem 12.4, as functions of the dimension `n`. The secrets have weight `w`,
and the messages have `l` bits. -/
structure SchemeParameters where
  J : ℕ → ℕ
  w : ℕ → ℕ
  l : ℕ → ℕ
  s : ℕ → ℝ
  admissible : ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, 2 ^ J n ≤ (n : ℝ) ^ (1 / 2 - ε) ∧ (n : ℝ) ^ ε ≤ w n ∧ logb 2 n ≤ s n ∧
    8 * w n * s n * logb 2 n ≤ 2 ^ J n ∧ 4 * l n ≤ w n

/-- The scheme with these parameters has the modulus `2 ^ J` and errors of width s √w. -/
noncomputable def SchemeParameters.scheme (p : SchemeParameters) (n : ℕ) :=
  DecodingToLWE.scheme (2 ^ p.J n) n (p.w n) (p.l n) (p.s n * √(p.w n))

/-- The scheme is secure against chosen plaintexts. -/
def SchemeIsSecure (p : SchemeParameters) : Prop := Polynomially fun n => 𝒜.CPA (p.scheme n)

/-- What follows from the decoding assumption. -/
structure Conclusions : Prop where
  subsetSum : ShortLists 𝒜
  powersOfTwo : LWEModuloPowersOfTwo 𝒜
  anyModulus : LWEWithAnyModulus 𝒜
  rounding : RoundingIsHard 𝒜
  shortVectors : ShortVectorsAreHard 𝒜
  shortestVector : ShortestVectorIsHard 𝒜
  encryption : ∀ p, SchemeIsSecure 𝒜 p

/-! ## The theorems of Part II -/

/-- **Theorem 6.4,** with the hardness of the lattice problems in Section 12.2 and the first security proof in Theorem 12.4. For
quantum attackers this is **Proposition 13.2**. -/
def MainTheorem : Prop := ∀ 𝒜, DecodingAssumption 𝒜 → Conclusions 𝒜

/-- **Corollary 6.5.** For classical attackers, Exp-Decoding is enough. This and Theorem 1.1 use Corollary 7.4 of the
companion note *one-hard-code-suffices*. -/
def ExpDecodingSuffices : Prop := ExpDecoding .classical → DecodingAssumption .classical ∧ Conclusions .classical

/-- **The four implications of Section 6.5.** The last two assume only polynomial hardness, and do not mention decoding. -/
def FourImplications : Prop := ∀ 𝒜,
  (AllWeights 𝒜 ∨ PolylogDecoding 𝒜 → AllRatesLPN 𝒜 ∧ BinaryLists 𝒜) ∧
  (DecodingAssumption 𝒜 → LongLists 𝒜 11) ∧
  (∀ C, AllRatesLPN 𝒜 → BinaryLists 𝒜 → LongLists 𝒜 C → ShortLists 𝒜) ∧
  (AllRatesLPN 𝒜 → ShortLists 𝒜 → Conclusions 𝒜)

/-- **Correctness in Theorem 12.4.** Decryption fails with negligible probability, even if the message `μ` depends on the keys.
This needs no assumption. -/
def SchemeIsCorrect : Prop := ∀ p : SchemeParameters, Polynomially fun n _ δ =>
  ∀ μ : _ → Str (p.l n), ((p.scheme n).gen.ex fun keys => (p.scheme n).error keys (μ keys)) ≤ δ

/-- **The second security proof in Theorem 12.4.** The scheme is also secure if LWE with ⌊w / 2⌋ unknowns, `n` samples and
width `s` is hard. -/
def EncryptionFromLWE : Prop := ∀ (𝒜 : Attackers) (p : SchemeParameters),
  (Polynomially fun n => 𝒜.DecisionHard (gaussianLWE (2 ^ p.J n) (p.w n / 2) n (p.s n))) → SchemeIsSecure 𝒜 p

end DecodingToLWE
