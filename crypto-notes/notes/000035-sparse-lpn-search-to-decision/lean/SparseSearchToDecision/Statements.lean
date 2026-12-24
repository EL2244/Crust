import SparseSearchToDecision.Definitions

/-!
# One-way means pseudorandom: the theorems of Section 3

The exponents and the noise rates are real numbers. The conditions `1 ≤ σ < k / 2` and `1 ≤ σ < t / 2` imply that `k`
and `t` are at least 3. The reductions behind these theorems, with their costs, are in `QuantitativeStatements`.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset

/-- **The example of the introduction.** Take three bits in each equation, and constant noise. If the key is hard to
find from `n ^ 1.41` samples, then no efficient distinguisher on `n ^ 1.4` samples has advantage above `O(n ^ -0.2)`. -/
def ThreeBitExample : Prop :=
  ∃ C : ℝ, ∀ η : ℝ, 0 ≤ η → η < 1 / 2 → SearchHard (hypergraphs 3 1.41) (fun _ => η) →
    LooksRandom (hypergraphs 3 1.4) (fun _ => noisyXor η) (WithAdvantage fun n => C * n ^ (-0.2 : ℝ))

/-! ## The three theorems -/

/-- The noise rates that the theorems allow: `1 - 2η ≥ n ^ (-γ / 3)` for all large `n`. -/
def NoiseRate (γ : ℝ) (η : ℕ → ℝ) : Prop := ∀ᶠ n : ℕ in atTop, 0 ≤ η n ∧ (n : ℝ) ^ (-γ / 3) ≤ 1 - 2 * η n

/-- **Theorem 3.2 (sparse LPN).** Suppose that circuits of polynomial size cannot find the key from `n ^ (σ + γ)`
samples. Then on `n ^ σ` samples, with the same noise, they have (a) advantage `O(n ^ (2σ - k))`, and (b) negligible
advantage if the hypergraph is conditioned to have large `k`-girth. The constant depends neither on the distinguisher
nor on the noise. -/
def SparseLpnTheorem : Prop :=
  ∀ (k : ℕ) (σ γ : ℝ), 1 ≤ σ → σ < k / 2 → 0 < γ → ∃ C : ℝ,
    ∀ η, NoiseRate γ η → SearchHard (hypergraphs k (σ + γ)) η →
      LooksRandom (hypergraphs k σ) (noisyXor ∘ η) (WithAdvantage fun n => C * n ^ (2 * σ - k)) ∧
      ∀ w, GirthBound k σ w → LooksRandom ((hypergraphs k σ).givenGirth k w) (noisyXor ∘ η) Polynomially

/-- **Theorem 3.2, last sentence.** The same holds for probabilistic polynomial time. Here `σ` is rational, so that an
algorithm can compute `n ^ σ`. The noise rate need not be computable. -/
def SparseLpnUniform : Prop :=
  ∀ (k : ℕ) (σ : ℚ) (γ : ℝ), 1 ≤ (σ : ℝ) → (σ : ℝ) < k / 2 → 0 < γ → ∃ C : ℝ,
    ∀ η, NoiseRate γ η → UniformlySearchHard (hypergraphs k (σ + γ)) η →
      UniformlyLooksRandom (hypergraphs k σ) (noisyXor ∘ η) (fun n => C * n ^ (2 * σ - k : ℝ)) ∧
      ∀ w, GirthBound k σ w → ∀ c : ℕ,
        UniformlyLooksRandom ((hypergraphs k σ).givenGirth k w) (noisyXor ∘ η) fun n => 1 / n ^ c

/-- **Theorem 3.3 (random local functions).** Let `P` be `(t - 1)`-resilient, and let Goldreich's function with
`n ^ (σ + γ)` outputs be one-way. Then on `n ^ σ` outputs, circuits of polynomial size have (a) advantage
`O(n ^ (2σ - t))`, and (b) negligible advantage if the hypergraph is conditioned to have large `t`-girth. -/
def LocalFunctionsTheorem : Prop :=
  ∀ (k t : ℕ) (σ γ : ℝ), 1 ≤ σ → σ < t / 2 → 0 < γ → ∃ C : ℝ,
    ∀ P, Resilient (t - 1) P → IsOneWay (hypergraphs k (σ + γ)) P →
      LooksRandom (hypergraphs k σ) (fun _ => deterministic P) (WithAdvantage fun n => C * n ^ (2 * σ - t)) ∧
      ∀ w, GirthBound t σ w → LooksRandom ((hypergraphs k σ).givenGirth t w) (fun _ => deterministic P) Polynomially

/-- The size `2 ^ n ^ α`, rounded down. -/
def subexponential (α : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ (n : ℝ) ^ α⌋₊

/-- Let `r = ⌈n ^ δ⌉`. Given that the `t`-girth is greater than `r ⌊log n⌋`, circuits of size `2 ^ r` have advantage at
most `2 ^ -r`. -/
def LooksRandomSubexponentially {k : ℕ} {σ : ℝ} (A : Ensemble k σ) (P : ℕ → Predicate k) (t : ℕ) (δ : ℝ) : Prop :=
  let r (n : ℕ) := ⌈(n : ℝ) ^ δ⌉₊
  LooksRandom (A.givenGirth t fun n => r n * Nat.log 2 n) P (AtSize fun n => 2 ^ r n)

/-- **Theorem 3.4 (subexponential hardness)**, for sparse LPN. -/
def SparseLpnSubexponential : Prop :=
  ∀ (model : Positions) (k : ℕ) (σ γ α : ℝ), 1 ≤ σ → σ < k / 2 → 0 < γ → 0 < α → ∃ δ₀ > 0,
    ∀ η, NoiseRate γ η → SearchHardFor (hypergraphs k (σ + γ) model) η (subexponential α) →
      ∀ δ, 0 < δ → δ < δ₀ → LooksRandomSubexponentially (hypergraphs k σ model) (noisyXor ∘ η) k δ

/-- **Theorem 3.4 (subexponential hardness)**, for random local functions. -/
def LocalFunctionsSubexponential : Prop :=
  ∀ (model : Positions) (k t : ℕ) (σ γ α : ℝ), 1 ≤ σ → σ < t / 2 → 0 < γ → 0 < α → ∃ δ₀ > 0,
    ∀ P, Resilient (t - 1) P → OneWayFor (hypergraphs k (σ + γ) model) P (subexponential α) →
      ∀ δ, 0 < δ → δ < δ₀ → LooksRandomSubexponentially (hypergraphs k σ model) (fun _ => deterministic P) t δ

/-- Part (b) of the theorems conditions on an event whose probability tends to 1. So does Theorem 3.4 for small `δ`,
since `r ⌊log n⌋` is then such a bound (`girthBound_subexponential` in `Sanity`). -/
def GirthIsLarge : Prop :=
  ∀ (model : Positions) (k t : ℕ) (σ : ℝ) (w : ℕ → ℕ), 1 ≤ σ → σ < t / 2 → GirthBound t σ w →
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ [NeZero n], 1 - ε ≤ (hypergraphs k σ model n).pr (GirthAbove t (w n))

/-! ## The bounds cannot be improved

This concerns part (a) of the theorems, with the noise rate bounded away from 1/2 and with the largest possible `t`. -/

/-- The chance that some tuple occurs twice among `n ^ σ`. -/
def repeatProb (k : ℕ) (σ : ℝ) (n : ℕ+) : ℝ := (distinctTuples n (power n σ) k).pr fun A => ∃ i j, i ≠ j ∧ A i = A j

/-- The chance that two of `n ^ σ` tuples share `t` positions. -/
def overlapProb (k t : ℕ) (σ : ℝ) (n : ℕ+) : ℝ :=
  (distinctTuples n (power n σ) k).pr fun A => ∃ i j, i ≠ j ∧ t ≤ #(univ.image (A i) ∩ univ.image (A j))

/-- The bound of Theorem 3.2(a) has the order of the chance of a repeat. -/
def ChanceOfRepeat : Prop :=
  ∀ (k : ℕ) (σ : ℝ), 1 ≤ σ → σ < k / 2 → repeatProb k σ =Θ[atTop] fun n => (n : ℝ) ^ (2 * σ - k)

/-- The bound of Theorem 3.3(a) has the order of the chance of an overlap. -/
def ChanceOfOverlap : Prop :=
  ∀ (k t : ℕ) (σ : ℝ), t ≤ k → 1 ≤ σ → σ < t / 2 → overlapProb k t σ =Θ[atTop] fun n => (n : ℝ) ^ (2 * σ - t)

/-- Comparing the labels of twins takes polynomial time, and has circuits of polynomial size. -/
def CompareTwinsIsEfficient : Prop :=
  ∀ (k : ℕ) (I : Finset (Fin k)) (σ : ℝ), 1 ≤ σ →
    let D (n : ℕ) : Samples n (power n σ) k → F2 := compareTwins I
    Efficient D ∧ ∃ c : ℕ, ∀ᶠ n in atTop, HasCirc (D n) (n ^ c)

/-- **Remark 9.5**, for sparse LPN. Comparing the labels of a repeated tuple gives the advantage
`Ω((1 - 2η)² n ^ (2σ - k))`. -/
def SparseLpnTight : Prop :=
  ∀ (k : ℕ) (σ : ℝ), 1 ≤ σ → σ < k / 2 → ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∀ η : ℝ, 0 ≤ η → η ≤ 1 / 2 → c * (1 - 2 * η) ^ 2 * (n : ℝ) ^ (2 * σ - k) ≤
      labelAdvantage (distinctTuples n (power n σ) k) (noisyXor η) (deterministic (compareTwins univ))

/-- **Remark 9.5**, for a predicate that is `(t - 1)`-resilient but not `t`-resilient. Comparing the labels of two
tuples that agree in a suitable set of entries gives the advantage `Ω(n ^ (2σ - t))`. -/
def LocalFunctionsTight : Prop :=
  ∀ (k t : ℕ) (P : Str k → F2) (σ : ℝ), Resilient (t - 1) P → ¬Resilient t P → 1 ≤ σ → σ < t / 2 →
    ∃ I : Finset (Fin k), ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], c * (n : ℝ) ^ (2 * σ - t) ≤
      labelAdvantage (distinctTuples n (power n σ) k) (deterministic P) (deterministic (compareTwins I))

/-! ## The bound in the abstract -/

/-- On `n ^ σ` samples, circuits of polynomial size have advantage `O(p n)`, with one constant for all of them. -/
def AdvantageOfOrder {k : ℕ} (P : ℕ → Predicate k) (σ : ℝ) (p : ℕ+ → ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, (fun n : ℕ+ => ε n) =O[atTop] p ∧ LooksRandom (hypergraphs k σ) P (WithAdvantage ε)

/-- Take sparse LPN. If the key is hard to find from `n ^ (σ + γ)` samples, then on `n ^ σ` samples no efficient
distinguisher has an advantage of larger order than the chance of a repeat. For `σ ≥ k / 2` that chance is at least a
constant, so the bound says something only below this exponent. -/
def OnlyRepeatsHelp : Prop :=
  ∀ (k : ℕ) (σ γ : ℝ) (η : ℕ → ℝ), 3 ≤ k → 1 ≤ σ → 0 < γ → NoiseRate γ η →
    SearchHard (hypergraphs k (σ + γ)) η → AdvantageOfOrder (k := k) (noisyXor ∘ η) σ (repeatProb k σ)

/-- The same holds for Goldreich's function, with the chance of an overlap in `t` positions and the exponent `t / 2`.
Every balanced predicate has a `t` as below, and it takes `t` shared positions for two labels to be correlated. -/
def OnlyOverlapsHelp : Prop :=
  ∀ (k t : ℕ) (P : Str k → F2) (σ γ : ℝ), Resilient (t - 1) P → ¬Resilient t P → 1 ≤ σ → 0 < γ →
    IsOneWay (hypergraphs k (σ + γ)) P → AdvantageOfOrder (fun _ => deterministic P) σ (overlapProb k t σ)

/-! ## Search and decision have the same threshold -/

/-- The noise rate is bounded away from 1/2. -/
def BoundedNoise (η : ℕ → ℝ) : Prop := ∃ η₀ : ℝ, η₀ < 1 / 2 ∧ ∀ᶠ n in atTop, 0 ≤ η n ∧ η n ≤ η₀

/-- With `n ^ σ` outputs, Goldreich's function is one-way. -/
def OneWayAt {k : ℕ} (P : Str k → F2) (σ : ℝ) : Prop := IsOneWay (hypergraphs k σ) P

/-- On `n ^ σ` samples, circuits of polynomial size have advantage `n ^ -Ω(1)`. -/
def PseudorandomAt {k : ℕ} (P : ℕ → Predicate k) (σ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ LooksRandom (hypergraphs k σ) P (WithAdvantage fun n => n ^ (-δ))

/-- **Remark 9.6**, for sparse LPN. The search problem is not hard at any exponent above `k / 2`. Feldman, Perkins and
Vempala need only `O(n ^ (k / 2) log n)` samples. -/
def SparseLpnEasyBeyond : Prop :=
  ∀ (k : ℕ) (η : ℕ → ℝ) (σ : ℝ), 3 ≤ k → BoundedNoise η → k / 2 < σ → ¬SearchHard (hypergraphs k σ) η

/-- **Remark 9.6**, for Goldreich's function. If `P` is balanced but not `t`-resilient, then the function is not
one-way at any exponent above both 1 and `t / 2`. Theorem 3.5 of Applebaum's survey needs only `O(n ^ (t / 2) + n)`
outputs. -/
def LocalFunctionsEasyBeyond : Prop :=
  ∀ (k t : ℕ) (P : Str k → F2) (σ : ℝ), 3 ≤ k → Balanced P → ¬Resilient t P → 1 < σ → t / 2 < σ → ¬OneWayAt P σ

/-- Hardness of search at one exponent gives pseudorandomness at every smaller one, from 1 up. So for every `σ₀`, one
property holds at all exponents between 1 and `σ₀` if and only if the other does. -/
def SameThreshold (search decision : ℝ → Prop) : Prop :=
  (∀ σ γ, 1 ≤ σ → 0 < γ → search (σ + γ) → decision σ) ∧
  ∀ σ₀, (∀ σ, 1 < σ → σ < σ₀ → search σ) ↔ ∀ σ, 1 < σ → σ < σ₀ → decision σ

/-- **One-way means pseudorandom**, for sparse LPN. The samples are pseudorandom exactly as long as the key is hard to
find. -/
def SparseLpnSameThreshold : Prop :=
  ∀ (k : ℕ) (η : ℕ → ℝ), 3 ≤ k → BoundedNoise η →
    SameThreshold (fun σ => SearchHard (hypergraphs k σ) η) (PseudorandomAt (k := k) (noisyXor ∘ η))

/-- **One-way means pseudorandom**, for Goldreich's function with any balanced predicate. -/
def LocalFunctionsSameThreshold : Prop :=
  ∀ (k : ℕ) (P : Str k → F2), 3 ≤ k → Balanced P → SameThreshold (OneWayAt P) (PseudorandomAt fun _ => deterministic P)

end SparseSearchToDecision
