import ShallowCiphers.Definitions.Networks

/-! # Statements

Each result is a proposition here, and `ShallowCiphers.Main` leads to its proof. None has a hypothesis beyond those
shown. The folder `Statements` has the oracle separation and the more general forms from Part II of the paper. -/

namespace ShallowCiphers.Statements
open Complexity Cryptography Filter

/-! ## The main theorem -/

/-- **Theorem 1.2 (any shallow cipher).** Let a cipher have depth O(log n) and n^(1 + o(1)) bits of round keys. If it is
hard to predict at an exponent s > 1/2, then PKE(β) holds for all β < 2s. -/
def AnyShallowCipher : Prop := ∀ (E : CipherFamily) (s : ℝ),
  E.Shallow → E.KeyExponent 1 → 1 / 2 < s → E.HardToPredict s → ∀ β < 2 * s, PKE β

/-- For β > 1, PKE(β) is stronger than security in the usual sense. -/
def StrongerThanPolynomialSecurity : Prop := ∀ β : ℝ, 1 < β → PKE β → PublicKeyEncryptionExists

/-- **The front page.** If even one such family is secure against circuits of size 2^(n^s), for s = 0.51 or any other
exponent above 1/2, then public-key encryption exists. -/
def OneSecureCipherSuffices : Prop := ∀ s : ℝ, 1 / 2 < s →
  (∃ E : CipherFamily, E.Shallow ∧ E.KeyExponent 1 ∧ E.Pseudorandom s) → PublicKeyEncryptionExists

/-- In a world without public-key encryption, *every* such cipher is predicted in size 2^(n^0.51) for infinitely
many n. -/
def EveryCipherIsBrokenInMinicrypt : Prop := ¬PublicKeyEncryptionExists →
  ∀ E : CipherFamily, E.Shallow → E.KeyExponent 1 →
    ∃ᶠ n in atTop, n ∈ E.lengths ∧ PredictedInSize (E.encrypt n) (expSize (51 / 100) n)

/-- The theorem covers every substitution-permutation network with O(log n) rounds and columns of constant length. -/
def NetworksAreShallow : Prop := ∀ (E : CipherFamily) (a w : ℕ), E.IsNetwork a w → E.Shallow ∧ E.KeyExponent 1

/-- The threshold is really the square root of the key length (the end of Section 8). -/
def AnyKeyLength : Prop := ∀ (E : CipherFamily) (α s : ℝ),
  E.Shallow → 1 ≤ α → E.KeyExponent α → α / 2 < s → E.HardToPredict s → ∀ β < 2 * s / α, PKE β

/-- **Lemma 8.2.** A cipher that looks even a little like a random permutation is hard to predict. -/
def PseudorandomCiphersAreHardToPredict : Prop := ∀ (E : CipherFamily) (s : ℝ), s < 1 →
  (∀ᶠ n in atTop, n ∈ E.lengths → ∃ keys : Law (Str (E.keyLength n)),
    keys.map (E.encrypt n) ≈[expSize s n + 2 * n, 9 / 10] randomPermutation n) → E.HardToPredict s

/-- **Theorem 8.7.** The main theorem for keyed functions with one output bit. -/
def AnyFunctionThatIsHardToLearn : Prop := ∀ σ : ℝ, 1 / 2 < σ → LearningIsHard σ → ∀ β < 2 * σ, PKE β

/-- **Proposition 4.3.** The same for a shallow pseudorandom function with n key bits and n input bits. -/
def AnyPseudorandomFunction : Prop := ∀ (F : (n : ℕ) → Str n × Str n → F2) (c : ℕ) (s : ℝ), 1 / 2 < s →
  (∀ᶠ n in atTop, HasDepth (F n) (c * n.log2) ∧
    ∃ keys : Law (Str n), Pseudorandom (keys.map fun k x => F n (k, x)) (expSize s n) (1 / 3)) → ∀ β < 2 * s, PKE β

/-! ## Part 1: low depth is a kind of structure -/

/-- **Theorem 2.2.** Every shallow function has low rank. -/
def ShallowFunctionsHaveLowRank : Prop := ∀ d, ∃ α < (1 : ℝ), ∀ᶠ μ : ℕ in atTop,
  ∀ f : Table μ, HasDepth f (d * μ.log2) → IsSumOfProducts (groups μ) ⌊(μ : ℝ) ^ α⌋₊ f

/-- The same holds for every number of groups from (log μ)^p on. -/
def FewGroupsSuffice : Prop := ∀ d, ∃ p : ℕ, ∃ α < (1 : ℝ), ∀ᶠ μ : ℕ in atTop,
  ∀ f : Table μ, HasDepth f (d * μ.log2) → ∀ T ≥ μ.log2 ^ p, IsSumOfProducts T ⌊(μ : ℝ) ^ α⌋₊ f

/-- **Proposition 12.5.** A random table almost never has low rank. -/
def RandomTablesHaveHighRank : Prop := ∀ α < (1 : ℝ), ∀ᶠ μ : ℕ in atTop,
  (unif (Table μ)).pr (IsSumOfProducts (groups μ) ⌊(μ : ℝ) ^ α⌋₊) ≤ 1 / 2 ^ (2 ^ (μ - 1))

/-- **Figure 1.** Tabulate the j-th bit of the ciphertext of a secure shallow cipher as the first μ = n^δ bits of the
plaintext vary and the others are 0. This table has low rank under every key, and yet it looks random, with an advantage
little above the cipher's 1/3. For δ < s the distinguisher is large enough to read all of it. -/
def CipherTablesHaveHiddenLowRank : Prop := ∀ (E : CipherFamily) (s δ : ℝ),
  E.ShallowForFixedKeys → E.Pseudorandom s → 0 < δ → δ < 1 → ∃ α < (1 : ℝ), ∀ᶠ n : ℕ in atTop, n ∈ E.lengths → ∀ j,
    let μ := ⌊(n : ℝ) ^ δ⌋₊
    let table (k : Str (E.keyLength n)) : Table μ := fun x => E.encrypt n k (fun i => if h : i < μ then x ⟨i, h⟩ else 0) j
    (∀ k, IsSumOfProducts (groups μ) ⌊(μ : ℝ) ^ α⌋₊ (table k)) ∧
      ∃ keys : Law (Str (E.keyLength n)), Pseudorandom (keys.map table) (expSize s n) (2 / 5)

/-- **Lemma 8.6.** A shallow cipher that is secure at *any* positive exponent gives pseudorandom formulas. -/
def SecureCiphersGiveFormulas : Prop := ∀ (E : CipherFamily) (s : ℝ),
  E.ShallowForFixedKeys → 0 < s → E.Pseudorandom s → PseudorandomFormulasExist

/-- So does a shallow pseudorandom function, with any key. -/
def SecureFunctionsGiveFormulas : Prop := ∀ (c : ℕ) (s : ℝ), 0 < s →
  (∀ᶠ n in atTop, CanLookRandom n (HasDepth · (c * n.log2)) (expSize s n) (1 / 3)) → PseudorandomFormulasExist

/-- **Proposition 8.4.** Pseudorandom formulas exist exactly if no natural proof works against NC¹. -/
def FormulasIffNoNaturalProperties : Prop := PseudorandomFormulasExist ↔ ¬NaturalPropertiesExist

/-- In that case one shallow keyed function generates them, for a suitable distribution of its key. -/
def FormulasHaveShortKeys : Prop := PseudorandomFormulasExist → ∀ c : ℕ, ∃ d, ∀ᶠ μ in atTop,
  ∃ l ≤ μ ^ d, ∃ Φ : Str l × Str μ → F2, HasDepth Φ (d * μ.log2) ∧
    ∃ keys : Law (Str l), Pseudorandom (keys.map fun z x => Φ (z, x)) (2 ^ μ ^ c) (1 / 2 ^ μ ^ c)

/-- **Hidden low rank.** Pseudorandom formulas are a source of tables that look random and have low rank. -/
def HiddenLowRank : Prop := PseudorandomFormulasExist → LowRankCanLookRandom

/-! ## Part 2: such tables give public keys -/

/-- Hidden low rank and circular security give encryption. Neither a cipher nor its depth occurs here (Section 3). -/
def EncryptionFromLowRank : Prop := LowRankCanLookRandom → ∀ γ : ℝ, 1 < γ → HintProblemIsHard γ → ∀ β < γ, PKE β

/-! ## Part 3: enough hardness gives circular security -/

/-- **The square** (Section 4). Let pseudorandom formulas exist. If size 2^(v^σ) cannot decide whether a witness of v bits
exists, then size 2^((log L)^γ) cannot solve the hint problem of size L, for any γ < 2σ. -/
def CircularSecurityFromHardness : Prop := PseudorandomFormulasExist →
  ∀ σ : ℝ, 1 / 2 < σ → ShortWitnessesAreHard σ → ∀ γ < 2 * σ, HintProblemIsHard γ

/-! ## The general theorem -/

/-- **Theorem 4.2(a).** The two requirements give PKE(β) for every β. -/
def SchemeFromHintProblem : Prop := PseudorandomFormulasExist → (∀ γ : ℝ, HintProblemIsHard γ) → ∀ β : ℝ, PKE β

/-- **Theorem 4.2(b).** Circular security in its familiar sense can replace the hint problem. -/
def SchemeFromKeyDependentMessages : Prop := PseudorandomFormulasExist → ∀ γ : ℝ, 1 < γ →
  (∀ᶠ m in atTop, ∃ S : SecretKeyScheme m, S.AffineKDM (expSize γ m.log2)) → ∀ β < γ, PKE β

/-- **Theorem 4.2(c).** So can hardness beyond the square root, which is not a circular assumption. -/
def SchemeFromShortWitnesses : Prop := PseudorandomFormulasExist →
  ∀ σ : ℝ, 1 / 2 < σ → ShortWitnessesAreHard σ → ∀ β < 2 * σ, PKE β

/-- The cipher of the main theorem meets both hypotheses of part (c). This holds at every positive exponent. -/
def CipherMeetsBothHypotheses : Prop := ∀ (E : CipherFamily) (s : ℝ), E.Shallow → E.KeyExponent 1 → 0 < s →
  E.HardToPredict s → PseudorandomFormulasExist ∧ ∀ σ : ℝ, 0 < σ → σ < s → ShortWitnessesAreHard σ

/-- A consequence with no cipher in it. If no natural proof works against NC¹, and 3-SAT on v variables needs circuits
of size 2^(v^0.51), then public-key encryption exists. -/
def EncryptionFromComplexityTheory : Prop :=
  ¬NaturalPropertiesExist → ThreeSatIsHard (51 / 100) → PublicKeyEncryptionExists

end ShallowCiphers.Statements
