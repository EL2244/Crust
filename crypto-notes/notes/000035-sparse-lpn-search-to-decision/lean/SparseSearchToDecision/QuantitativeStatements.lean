import SparseSearchToDecision.QuantitativeDefinitions
import SparseSearchToDecision.Statements

/-! # The reductions with their costs, and further versions of the theorems -/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter

/-! ## A factor `n ^ γ` in the samples, at a cost of `n ^ O(1 / γ)` in time

These are the last two rows of Table 1. -/

/-- **For sparse LPN** (compare Corollary 9.2). One oracle algorithm, which runs in time polynomial in `n ^ L` and the
numbers of samples, has the following property. Let `0 < γ ≤ 1`, `m ≥ n` and `1 - 2η ≥ n ^ (-γ / 3)`, and let `D` be any
distinguisher for `m` samples of sparse LPN with advantage at least `C m² / n ^ k`. Then with `b ≈ n ^ (γ / 2)`, with
`L ≈ 4 k / γ` and with `D` as its oracle, the algorithm recovers every key from `m n ^ γ` samples, with probability at
least `1 - 2 / n`. -/
def SolverFromDistinguisher : Prop :=
  ∀ k ≥ 3, ∃ R : OracleSolver k, RunsIn (fun p => p.n ^ p.L) R ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∀ (m : ℕ) (η : ℝ) (D : Samples n m k → Law F2) (x : Str n), n ≤ m → 0 ≤ η → (n : ℝ) ^ (-γ / 3) ≤ 1 - 2 * η →
        C * m ^ 2 / n ^ k ≤ labelAdvantage (distinctTuples n m k) (noisyXor η) D →
        let solver := (R { n, m, b := power n (γ / 2) + 1, L := ⌈4 * k / γ⌉₊, m' := m * power n γ }).run D
        (1 - 2 / n : ℝ) ≤ ((withKey (distinctTuples n (m * power n γ) k) (noisyXor η) x).bind solver).pr (IsKey k x)

/-- **For Goldreich's function** the reduction is non-uniform. Let `0 < γ ≤ 1`. A distinguisher of size `s` for `m ≥ n`
outputs, with advantage at least `C m² / n ^ t`, gives an inverter of size `(s + 1) n ^ O(1 / γ)` for `6 n` inputs and
`m n ^ γ` outputs. -/
def InverterFromDistinguisher : Prop :=
  ∀ (k t : ℕ) (P : Str k → F2), 3 ≤ t → Resilient (t - 1) P → ∃ c : ℝ,
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∀ (m s : ℕ) (D : Samples n m k → F2), n ≤ m → HasCirc D s →
        C * m ^ 2 / n ^ t ≤ labelAdvantage (distinctTuples n m k) (deterministic P) (deterministic D) →
        ∃ inverter, HasCirc inverter ((s + 1) * power n (c / γ)) ∧
          (1 - 1 / n : ℝ) ≤ inversionProb (distinctTuples (6 * n) (m * power n γ) k) P inverter

/-! ## The two reductions, with general parameters -/

/-- **Theorem 6.1 (the reduction for sparse LPN).** One oracle algorithm, which runs in time polynomial in `n ^ L` and
the numbers of samples and is not told the noise rate, has the following property. If `D_L` has advantage at least
`m b ^ (-L / 2)` on `m` samples, then with `D` as its oracle the algorithm recovers every key from
`m' = O((b L³ m + L n / (1 - 2η)²) log n)` samples, with probability at least `1 - 2 / n`. The paper's bound on the
time, `m' n ^ O(L)`, is linear in `m'`, while the one here is only polynomial. -/
def LpnReduction : Prop :=
  ∀ k ≥ 3, ∃ (C : ℕ) (R : OracleSolver k), RunsIn (fun p => p.n ^ p.L) R ∧
    ∀ (model : Positions) (n m b L m' : ℕ) [NeZero n] (η : ℝ) (D : Samples n m k → Law F2) (x : Str n),
      InRange C k n m b L → 0 ≤ η → η < 1 / 2 →
      m * (b : ℝ) ^ (-(L : ℝ) / 2) ≤ labelAdvantage (model.hypergraph n m k) (noisyXor η) (rejectCovers k L D) →
      C * (b * L ^ 3 * m + L * n / (1 - 2 * η) ^ 2) * Nat.log 2 n ≤ m' →
      (1 - 2 / n : ℝ) ≤
        ((withKey (model.hypergraph n m' k) (noisyXor η) x).bind ((R ⟨n, m, b, L, m'⟩).run D)).pr (IsKey k x)

/-- **Theorem 7.1 (the reduction for general predicates).** Let `P` be nonconstant and correlation immune of order
`t - 1`. It may be noisy or unbalanced. If `D` has size `s` and `D_L` has advantage at least `m b ^ (-L / 2)` on `m ≥ n`
samples, then a circuit of size `(s + 1) n ^ O(L)` reads `O(b L³ m log n)` samples for a uniform key that is 6 to 8
times longer (or of the same length, if positions may repeat). It lists `n ^ O(L)` strings, which include the key with
probability at least `1 - 1 / n`. -/
def PredicateReduction : Prop :=
  ∀ (k t : ℕ) (P : Predicate k), 3 ≤ t → t ≤ k → (∃ z z', P z ≠ P z') → CorrelationImmune (t - 1) P → ∃ C : ℕ,
    ∀ (model : Positions) (n m b L s N m' : ℕ) [NeZero n] [NeZero N] (D : Samples n m k → F2),
      InRange C t n m b L → n ≤ m → HasCirc D s →
      m * (b : ℝ) ^ (-(L : ℝ) / 2) ≤ nullAdvantage (model.hypergraph n m k) P (rejectCovers t L (deterministic D)) →
      LongerKey model n N → C * (b * L ^ 3 * m) * Nat.log 2 n ≤ m' →
      ∃ list : Samples N m' k → Fin (n ^ (C * L)) → Str N, HasCirc list ((s + 1) * n ^ (C * L)) ∧
        (1 - 1 / n : ℝ) ≤ (plantedLocal (model.hypergraph N m' k) P).pr fun (seen, x) => ∃ j, list seen j = x

/-! ## Section 3.2: a constant girth gives any inverse-polynomial advantage

The paper's reason for this version is that a constant girth can be tested in polynomial time. -/

/-- For sparse LPN. -/
def SparseLpnConstantGirth : Prop :=
  ∀ (model : Positions) (k c : ℕ) (σ γ : ℝ), 1 ≤ σ → σ < k / 2 → 0 < γ → ∃ w : ℕ,
    ∀ η, NoiseRate γ η → SearchHard (hypergraphs k (σ + γ) model) η →
      LooksRandom ((hypergraphs k σ model).givenGirth k fun _ => w) (noisyXor ∘ η) (WithAdvantage fun n => 1 / n ^ c)

/-- For Goldreich's function. -/
def LocalFunctionsConstantGirth : Prop :=
  ∀ (model : Positions) (k t c : ℕ) (σ γ : ℝ), 1 ≤ σ → σ < t / 2 → 0 < γ → ∃ w : ℕ,
    ∀ P, Resilient (t - 1) P → IsOneWay (hypergraphs k (σ + γ) model) P →
      LooksRandom ((hypergraphs k σ model).givenGirth t fun _ => w) (fun _ => deterministic P)
        (WithAdvantage fun n => 1 / n ^ c)

/-! ## Remark 9.3: a factor `O(log⁴ n)` in the samples, at a cost of `n ^ O(log n)` in size -/

/-- For sparse LPN, with the noise rate bounded away from 1/2. -/
def SparseLpnQuasiPolynomial : Prop :=
  ∀ (k : ℕ) (σ η₀ : ℝ), 1 ≤ σ → σ < k / 2 → η₀ < 1 / 2 → ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∀ (s : ℕ) (η : ℝ), 0 ≤ η → η ≤ η₀ →
      KeyHidden (distinctTuples n (C * power n σ * Nat.log 2 n ^ 4) k) η ((s + 1) * n ^ (C * Nat.log 2 n)) (1 / 2) →
      PseudorandomGiven (planted (distinctTuples n (power n σ) k) (noisyXor η)) s (C * (n : ℝ) ^ (2 * σ - k))

/-- For Goldreich's function, which is assumed to be one-way on `6 n` inputs. The constant is positive, because without
outputs every string is a preimage. -/
def LocalFunctionsQuasiPolynomial : Prop :=
  ∀ (k t : ℕ) (P : Str k → F2) (σ : ℝ), Resilient (t - 1) P → 1 ≤ σ → σ < t / 2 →
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ s : ℕ,
      OneWayFamily (distinctTuples (6 * n) (C * power n σ * Nat.log 2 n ^ 4) k) (localFunction P)
        ((s + 1) * n ^ (C * Nat.log 2 n)) (1 / 2) →
      PseudorandomGiven (planted (distinctTuples n (power n σ) k) (deterministic P)) s (C * (n : ℝ) ^ (2 * σ - t))

/-! ## Remark 9.4: positions that may repeat

A single tuple can now be a cover, which adds a term to the bound in each part (a). Theorem 3.4 is already stated for
both models. -/

/-- The bound of Theorem 3.2(a) in the model with repetitions. For odd `k` it is unchanged. -/
def lpnBoundWithRepetitions (k : ℕ) (σ C : ℝ) (n : ℕ) : ℝ :=
  C * ((n : ℝ) ^ (2 * σ - k) + if Even k then (n : ℝ) ^ (σ - k / 2) else 0)

/-- Theorem 3.2, for circuits. -/
def SparseLpnWithRepetitions : Prop :=
  ∀ (k : ℕ) (σ γ : ℝ), 1 ≤ σ → σ < k / 2 → 0 < γ → ∃ C : ℝ,
    ∀ η, NoiseRate γ η → SearchHard (hypergraphs k (σ + γ) .repetitions) η →
      LooksRandom (hypergraphs k σ .repetitions) (noisyXor ∘ η) (WithAdvantage (lpnBoundWithRepetitions k σ C)) ∧
      ∀ w, GirthBound k σ w → LooksRandom ((hypergraphs k σ .repetitions).givenGirth k w) (noisyXor ∘ η) Polynomially

/-- Theorem 3.2, for probabilistic polynomial time. -/
def SparseLpnUniformWithRepetitions : Prop :=
  ∀ (k : ℕ) (σ : ℚ) (γ : ℝ), 1 ≤ (σ : ℝ) → (σ : ℝ) < k / 2 → 0 < γ → ∃ C : ℝ,
    ∀ η, NoiseRate γ η → UniformlySearchHard (hypergraphs k (σ + γ) .repetitions) η →
      UniformlyLooksRandom (hypergraphs k σ .repetitions) (noisyXor ∘ η) (lpnBoundWithRepetitions k σ C) ∧
      ∀ w, GirthBound k σ w → ∀ c : ℕ,
        UniformlyLooksRandom ((hypergraphs k σ .repetitions).givenGirth k w) (noisyXor ∘ η) fun n => 1 / n ^ c

/-- Theorem 3.3. -/
def LocalFunctionsWithRepetitions : Prop :=
  ∀ (k t : ℕ) (σ γ : ℝ), 1 ≤ σ → σ < t / 2 → 0 < γ → ∃ C : ℝ,
    ∀ P, Resilient (t - 1) P → IsOneWay (hypergraphs k (σ + γ) .repetitions) P →
      LooksRandom (hypergraphs k σ .repetitions) (fun _ => deterministic P)
        (WithAdvantage fun n => C * (n ^ (2 * σ - t) + n ^ (σ - ⌈(t : ℝ) / 2⌉₊))) ∧
      ∀ w, GirthBound t σ w →
        LooksRandom ((hypergraphs k σ .repetitions).givenGirth t w) (fun _ => deterministic P) Polynomially

end SparseSearchToDecision
