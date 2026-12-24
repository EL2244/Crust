import NoisyXor.Definitions

/-! # The exact statements (Part II)

Keys have `n = 2 ^ u` bits. Where a statement has attackers `V`, it covers the classical theorem and its quantum form in
Proposition 11.2 at once. Probabilities and noise rates are any real numbers. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter

section
variable {k : ℕ} (V : Attackers) (hardness : Hardness) (model : Positions)

/-- The predicates `P u` are hard with `m u` samples. Either (i) attackers fail to recover the key with probability at least
`η u`, or (ii) their advantage in telling the outputs from independent bits stays that far below 1. -/
def PredicateIsHard (P : ℕ → Predicate k) (m : ℕ → ℕ) (η : ℕ → ℝ) : Prop :=
  (hardness.Holds fun u S => V.KeyHidden model (P u) (2 ^ u) (m u) S (1 - η u)) ∨
    ∃ ν, hardness.Holds fun u S => V.LooksIndependent model (P u) ν (2 ^ u) (m u) S (1 - η u)

/-- The number `⌈n ^ s⌉`. -/
def power (s : ℝ) (u : ℕ) : ℕ := ⌈((2 ^ u : ℕ) : ℝ) ^ s⌉₊

/-- The number `n ^ -i`. -/
def inversePower (i u : ℕ) : ℝ := 1 / (2 ^ u) ^ i

/-- Attackers fail to invert Goldreich's function with `⌈n ^ s⌉` outputs with probability at least `n ^ -i`, for some
`s > 1` and some `i`. -/
def GoldreichIsOneWay (P : Str k → F2) : Prop :=
  ∃ s > (1 : ℝ), ∃ i, hardness.Holds fun u S => V.OneWay model P (2 ^ u) (power s u) S (1 - inversePower i u)

/-- The key has `κ` blocks of `n` bits. Sums of one bit from each block, with noise of rate `μ < 1/2`, look uniform: from
`n ^ (1 + 1 / d)` of them, classical circuits gain an advantage of at most `1 / n`. -/
def ParitiesAreHard (κ : ℕ) (μ : ℝ) (d : ℕ) : Prop :=
  0 < κ ∧ 0 ≤ μ ∧ μ < 1 / 2 ∧ 0 < d ∧
    hardness.Holds fun u S => paritySamples (Fin κ) μ u (stretch d u) ≈[S, 1 / 2 ^ u] unif _

end

/-! ## Which assumptions give public keys -/

/-- **Theorem 5.1.** Any randomized predicate that is not constant gives public keys, if it is hard with even a tiny
probability. -/
def AnyPredicate : Prop := ∀ hardness model k d (P : Predicate k), 0 < d → (∃ z z', P z ≠ P z') →
  PredicateIsHard .classical hardness model (fun _ => P) (stretch d) (tiny k d) →
    Attackers.classical.PublicKeysExist hardness

/-- **Proposition 11.2.** The same holds for quantum attackers, with the probability `n ^ -i`. -/
def AnyPredicateAnyAttackers : Prop := ∀ V hardness model k d i (P : Predicate k), 0 < d → (∃ z z', P z ≠ P z') →
  PredicateIsHard V hardness model (fun _ => P) (stretch d) (inversePower i) → V.PublicKeysExist hardness

/-- **Corollary 5.2(a).** Goldreich's function gives public keys if it is one-way, whatever the predicate. -/
def FromOneWayness : Prop := ∀ V hardness model k (P : Str k → F2),
  GoldreichIsOneWay V hardness model P → V.PublicKeysExist hardness

/-- **Corollary 5.2(b), (c).** So does any hard nonconstant predicate with noise. The rate may vary with the length, as
long as it stays away from 1/2. For the XOR of `k` bits the two assumptions are the search and decision forms of sparse
LPN. The paper's (c) is the case of a uniform `ν`. -/
def FromNoisyOutputs : Prop := ∀ V hardness model k i (P : Str k → F2) (s μ : ℝ) (rate : ℕ → ℝ),
  (∃ z z', P z ≠ P z') → 1 < s → μ < 1 / 2 → (∀ u, 0 ≤ rate u ∧ rate u ≤ μ) →
  PredicateIsHard V hardness model (fun u => withNoise (rate u) P) (power s) (inversePower i) → V.PublicKeysExist hardness

/-- From `⌈n ^ (1 + ε)⌉` equations of noisy 3-XOR, attackers of size `S` find the secret with probability at most 1/2. -/
def Attackers.SecretHidden (V : Attackers) (model : Positions) (ε μ : ℝ) (n S : ℕ) : Prop :=
  ∀ (_ : NeZero n) A, V.Computes A S →
    ((plantedLocal (model.tuples n ⌈(n : ℝ) ^ (1 + ε)⌉₊ 3) (noisyXor μ)).ex fun (seen, x) => (A seen).pr (· = x)) ≤ 1 / 2

/-- **Theorem 1.1 in both models.** The three positions of an equation may repeat, as in `MainTheorem`, or be distinct. -/
def ThreeXorInBothModels : Prop := ∀ (V : Attackers) model (ε μ : ℝ), 0 < ε → 0 ≤ μ → μ < 1 / 2 →
  ((∀ c : ℕ, ∀ᶠ n in atTop, V.SecretHidden model ε μ n (n ^ c)) → V.PublicKeysExist .polynomial) ∧
  ∀ δ : ℝ, 0 < δ → (∀ᶠ n : ℕ in atTop, V.SecretHidden model ε μ n (2 ^ ⌊(n : ℝ) ^ δ⌋₊)) → V.PublicKeysExist .subexponential

/-! ## The three parts of the proof -/

/-- **Proposition 9.3.** Every hard predicate makes some noisy parities look uniform. They are longer and noisier, and
they have one position in each block of the key. -/
def PredicateGivesParities : Prop := ∀ k d (P : Predicate k), 0 < d → (∃ z z', P z ≠ P z') → ∃ κ μ, ∀ hardness model,
  PredicateIsHard .classical hardness model (fun _ => P) (stretch d) (tiny k d) → ParitiesAreHard hardness κ μ (2 * d)

/-- So **noisy sparse parities are the weakest assumption of their kind** (the end of Section 3), in the form with one
position in each block of the key. -/
def ParitiesAreWeakest : Prop := ∀ hardness model k (P : Str k → F2),
  GoldreichIsOneWay .classical hardness model P → ∃ κ μ d, ParitiesAreHard hardness κ μ d

/-- For all large `n` there is a noisy local generator with `n ^ (1 + 1 / d)` outputs and the advantage `1 / log n`. -/
def NoisyGeneratorsExist (V : Attackers) (hardness : Hardness) (k : ℕ) (μ : ℝ) (d : ℕ) : Prop :=
  hardness.Holds fun u S => V.HasNoisyGenerator k μ (2 ^ u) (stretch d u) S (1 / u)

/-- Circular security (Definition 5.6). -/
def HintIsHard (V : Attackers) (hardness : Hardness) : Prop :=
  hardness.Holds fun u S => ¬V.SolveHints (2 ^ u) ((2 ^ u) ^ 3) S

/-- Hard parities meet both assumptions of the next statement. They are a noisy local generator, and by
**Proposition 10.3** they make the hint problem hard. -/
def ParitiesGiveGeneratorAndHint : Prop := ∀ hardness κ μ d, ParitiesAreHard hardness κ μ d →
  NoisyGeneratorsExist .classical hardness κ μ (2 * d) ∧ HintIsHard .classical hardness

/-- **Theorem 5.7.** Any noisy local generator gives public keys, if the hint problem is hard as well.

The assumption is weaker than the paper's in two ways.
* The paper asks for the advantage `1 / (e log n)` with a constant `e`. Here `e = 1`, since the sum of two copies of a
  generator has about the square of its advantage.
* The paper computes the local map by a small circuit from a uniform public index, which the attacker sees. Here its law is
  arbitrary and the attacker sees only the map (compare `noisyGenerator_of_public_index` in `Sanity`). Nobody has to sample
  the map: it occurs only in the proof of security. -/
def FromNoisyGenerators : Prop := ∀ V hardness (k d : ℕ) (μ : ℝ), 0 < d → 0 ≤ μ → μ < 1 / 2 →
  NoisyGeneratorsExist V hardness k μ d → HintIsHard V hardness → V.PublicKeysExist hardness

end NoisyXor
