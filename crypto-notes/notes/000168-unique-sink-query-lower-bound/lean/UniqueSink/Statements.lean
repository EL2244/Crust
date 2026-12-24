import UniqueSink.Definitions

/-!
# Statements

The paper proves the same three bounds for two problems, so each bound is written once, for any family of problems.
In the exponents, `o` is the paper's o(1).
-/

namespace UniqueSink
open Filter Real Topology

variable {n : ℕ} {p : Problem n}

/-- Every algorithm that succeeds on `μ` with probability above `1 / n` makes at least `B` queries. -/
structure NeedsQueries (μ : Law p.Input) (B : ℝ) : Prop where
  randomized : ∀ (A : Randomized p) (Q : ℕ), A.AtMost Q → 1 / n < A.success μ → B ≤ Q
  quantum : ∀ A : Quantum p, 1 / n < A.success μ → B ≤ A.queries

/-- Every algorithm that makes at most `Q` queries, and succeeds on `μ` with probability above `1 / n`, uses at least `B`
rounds. -/
structure NeedsRounds (μ : Law p.Input) (Q : ℕ) (B : ℝ) : Prop where
  randomized : ∀ (A : RandomizedInRounds p) (R : ℕ), A.AtMost Q R → 1 / n < A.success μ → B ≤ R
  quantum : ∀ A : QuantumInRounds p, A.queries ≤ Q → 1 / n < A.success μ → B ≤ A.rounds

/-- The problem takes n^((1/16 − o(1)) log n) queries. -/
def QueryBound (problem : ∀ n, Problem n) : Prop :=
  ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∃ μ : Law (problem n).Input,
    NeedsQueries μ (n ^ ((1 / 16 - o n) * logb 2 n))

/-- With at most 2^(n^γ) queries, the problem takes n^(((1 − γ)²/16 − o(1)) log n) rounds. -/
def RoundBound (problem : ∀ n, Problem n) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∃ μ : Law (problem n).Input,
      NeedsRounds μ ⌊(2 : ℝ) ^ (n : ℝ) ^ γ⌋₊ (n ^ (((1 - γ) ^ 2 / 16 - o n) * logb 2 n))

/-- In dimension n ≥ 4 P h 16^L, an algorithm with Q queries in fewer than P^L rounds succeeds with probability at most
(Q + 1) ε if it is randomized, and (2Q + 1)² ε if it is quantum. -/
def ExplicitBound (problem : ∀ n, Problem n) : Prop :=
  ∀ P h L n : ℕ, 0 < P → 0 < h → 4 * P * h * 16 ^ L ≤ n →
    let ε : ℝ := (L + 1) * n * exp (-h / 4)
    ∃ μ : Law (problem n).Input,
      (∀ (A : RandomizedInRounds (problem n)) (Q R : ℕ), A.AtMost Q R → R < P ^ L → A.success μ ≤ (Q + 1) * ε) ∧
      (∀ A : QuantumInRounds (problem n), A.rounds < P ^ L → A.success μ ≤ (2 * A.queries + 1) ^ 2 * ε)

/-- **Theorem 1.1.** Finding the sink takes superpolynomially many queries, randomized or quantum. -/
def SinkNeedsQueries : Prop := QueryBound findSink

/-- **The same in the worst case.** An algorithm that finds the sink of every acyclic unique sink orientation, always if it is
deterministic and two times in three if it is randomized or quantum, makes at least n^((log n)/17) queries. -/
def SinkNeedsQueriesInWorstCase : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let p := findSink n
    let B : ℝ := n ^ (logb 2 n / 17)
    (∀ tree : Cryptography.QueryAlg (Vertex n) p.Answer (Vertex n),
      (∀ s, p.IsSolution s (tree.run (p.answer s))) → ∃ s, B ≤ (tree.asked (p.answer s)).length) ∧
    (∀ (A : Randomized p) (Q : ℕ), A.AtMost Q → (∀ s, 2 / 3 ≤ A.success (.pure s)) → B ≤ Q) ∧
    (∀ A : Quantum p, (∀ s, 2 / 3 ≤ A.success (.pure s)) → B ≤ A.queries)

/-- **The remark after Theorem 1.1.** The bound holds for the expected number of queries of a randomized algorithm that
always finds the sink. -/
def SinkNeedsExpectedQueries : Prop :=
  ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∃ μ : Law (findSink n).Input,
    ∀ A : Randomized (findSink n), A.success μ = 1 → n ^ ((1 / 16 - o n) * logb 2 n) ≤ A.expectedQueries μ

/-- **The remark on pivot rules.** A randomized algorithm that always finds the sink, and looks at polynomially many outmaps
in each step, takes superpolynomially many steps in expectation on some cube. A step is a round, and need not follow an edge.
If a rule chooses its looks one after another, give each its own round and raise `d` by `c`
(`pivot_rules_with_adaptive_looks`). -/
def PivotRulesAreSlow : Prop :=
  ∀ c d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A : RandomizedInRounds (findSink n),
    (∀ s, A.success (.pure s) = 1) →
    (∀ s, ∀ tree ∈ A.support, ∀ step ∈ tree.asked (List.map ((findSink n).answer s)), step.length ≤ n ^ c) →
      ∃ s, n ^ d ≤ A.ex fun tree => (tree.asked (List.map ((findSink n).answer s))).length

/-- **Theorem 1.2.** It takes superpolynomially many rounds, even with a very large number of queries. -/
def SinkNeedsRounds : Prop := RoundBound findSink

/-- **Theorem 1.3.** The values of an objective function do not help. -/
def ValuesDoNotHelp : Prop := QueryBound findMinimum ∧ RoundBound findMinimum

/-- **Theorem 6.1,** with and without an objective function. -/
def ExplicitBounds : Prop := ExplicitBound findSink ∧ ExplicitBound findMinimum

/-- **Section 7.** There are cubes that prove Theorem 1.1 and are not much harder than it says: from any vertex, repeated
jumping reaches the sink in at most n^((log n)/8 + 1) steps. -/
def HardCubesYieldToJumping : Prop :=
  ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∃ μ : Law (findSink n).Input,
    NeedsQueries μ (n ^ ((1 / 16 - o n) * logb 2 n)) ∧
      ∀ s ∈ μ.support, ∀ v, ∃ k : ℕ, k ≤ (n : ℝ) ^ (logb 2 n / 8 + 1) ∧ s.1 ((jump s.1)^[k] v) = ∅

end UniqueSink
