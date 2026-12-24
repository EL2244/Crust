import OneWayToHiding.Definitions.Walk
import OneWayToHiding.Definitions.FujisakiOkamoto

/-! # One-way to hiding with constant loss: the statements

Where a statement provides an extractor, that extractor depends only on the attacker's circuit and the numerical parameters.
It has to work for every distribution `μ` of her initial state, the oracles and the set S. -/

noncomputable section
namespace OneWayToHiding
open Shared.Quantum Real

/-! ## The walk -/

/-- **Theorem 10.2.** After a geometric number of steps with mean n, the flag is up with probability at least Δ/30.7. -/
def ConstantLoss : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Law (BlockSetting ι)) (n : ℕ), 128 ≤ n →
    LossAtMost 30.7 n (μ.ex (·.gap n)) fun t => μ.ex (·.flagProb n t)

/-- **Theorem 10.4.** The finding walk gives the input of a crucial query, with a logarithmic loss. -/
def LogarithmicLoss : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Law (BlockSetting ι)) (n l : ℕ), 1 ≤ n → n ≤ 2 ^ l →
    LossAtMost (12 * l + 50) n (μ.ex (·.gap n)) fun t => lingerAverage l fun u => μ.ex (·.findProb n u t)

/-! ## The walk as a circuit

`E t` is the extractor that makes `t` steps. These statements do not depend on the definition of the walk. Of Definitions/Walk.lean
they use only `timeAverage` and `LossAtMost`. -/

/-- **Theorem 1.1, with the cost of Proposition 11.1.** -/
def DetectingCircuit : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (k h n l : ℕ), A.Fits k h n → 128 ≤ n → n ≤ 2 ^ l → ∃ E : ℕ → Extractor A,
    (∀ t, (E t).WithinSteps k h n l t ∧ (E t).FalseAlarms (4 * t ^ 2)) ∧
    ∀ μ, LossAtMost 30.7 n (advantage μ) fun t => (E t).detects μ

/-- **Theorem 10.4, with the cost of Proposition 11.1.** -/
def FindingCircuit : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (k h n l : ℕ), A.Fits k h n → n ≤ 2 ^ l → ∃ E : ℕ → Extractor A,
    (∀ t, (E t).WithinSteps k h n l t) ∧
    ∀ μ, LossAtMost (12 * l + 50) n (advantage μ) fun t => (E t).finds μ

/-- **The last two rows of Table 1: both walks cost O(1) runs.** Fix any finite set of gates. Count a query or a test as h gates,
where h is at least lg n and twice the number of qubits of a query. Let T bound the cost of her circuit, and of one query. She may
have one array. Then the extractors need O(T) entries of quantum random-access memory, besides four times the length of her array.
They also cost O(T) on average, since (t + 1)/(n + 1) has the mean 1. -/
def ConstantOverhead : Prop :=
  ∀ gates : List QGate, ∃ c : ℕ, ∀ (a b : ℕ) (A : Attacker a b) (h T : ℕ),
    let n := T / h + 128
    let l := Nat.clog 2 n
    let cost (t : ℕ) : ℝ := c * T * ((t + 1) / (n + 1))
    let memory := c * T + 4 * A.circuit.memory
    (∀ g, .gate g ∈ A.circuit → g.gate ∈ gates) → (∀ m m', .access m ∈ A.circuit → .access m' ∈ A.circuit → m = m') →
    A.circuit.cost ⟨h, h, h⟩ ≤ T → 2 * (a + b) ≤ h → l ≤ h → h ≤ T →
    (∃ E : ℕ → Extractor A, (∀ t, (E t).Uses ⟨h, h, h⟩ (cost t) memory ∧ (E t).FalseAlarms (4 * t ^ 2)) ∧
      ∀ μ, LossAtMost 30.7 n (advantage μ) fun t => (E t).detects μ) ∧
    (∃ E : ℕ → Extractor A, (∀ t, (E t).Uses ⟨h, h, h⟩ (cost t) memory) ∧
      ∀ μ, LossAtMost (12 * l + 50) n (advantage μ) fun t => (E t).finds μ)

/-- **Corollary 11.4.** If she uses the gates of the paper and no quantum random-access memory, then both walks can do without
that memory, at the cost (t + n) h² 2^O(√(lg n)) for t steps. -/
def WithoutMemory : Prop :=
  ∃ c : ℝ, ∀ (a b : ℕ) (A : Attacker a b) (h n l : ℕ), A.Fits 0 h n → A.circuit.memory = 0 → 128 ≤ n → n ≤ 2 ^ l →
    let cost (t : ℕ) : ℝ := (t + n) * h ^ 2 * 2 ^ (c * √(logb 2 n))
    (∃ E : ℕ → Extractor A, (∀ t, (E t).Uses ⟨h, h, h⟩ (cost t) 0 ∧ (E t).FalseAlarms (4 * t ^ 2)) ∧
      ∀ μ, LossAtMost 30.7 n (advantage μ) fun t => (E t).detects μ) ∧
    (∃ E : ℕ → Extractor A, (∀ t, (E t).Uses ⟨h, h, h⟩ (cost t) 0) ∧
      ∀ μ, LossAtMost (12 * l + 50) n (advantage μ) fun t => (E t).finds μ)

/-! ## Extractors that apply her gates in a fixed order

None of these uses more quantum random-access memory than she does, so for an ordinary circuit they are ordinary circuits. -/

/-- **Theorem 12.2(a).** The measured run costs two runs and loses √(d (d + 1)). -/
def MeasuredRun : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (d : ℕ), A.circuit.HasQueryDepth d → ∃ E : Extractor A,
    (∀ p, E.Uses p (2 * A.run p 1) A.circuit.memory) ∧ E.FalseAlarms (8 * A.circuit.queries) ∧
    ∀ μ, advantage μ ≤ √(d * (d + 1)) * E.finds μ

/-- **Corollary 12.5.** Without a test the loss is 8 d q. -/
def WithoutTest : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (d : ℕ), A.circuit.HasQueryDepth d → ∃ E : Extractor A,
    (∀ p, E.Uses p (2 * A.run p 0) A.circuit.memory) ∧ E.NeverTests ∧
    ∀ μ, advantage μ ≤ 8 * d * A.circuit.queries * E.finds μ

/-- **Proposition 12.6.** This is tight up to a factor 2. There is an attacker with q = d k queries in depth d, a parallel form of
Grover's search, against whom every extractor with one oracle and no test loses almost 4 d q, whatever it costs. -/
def TestIsNeeded : Prop :=
  ∀ (d k : ℕ) (ε : ℝ), 1 ≤ d → 1 ≤ k → 0 < ε → ∃ (a : ℕ) (A : Attacker a 1) (μ : Law (Setting A)),
    A.circuit.queries = d * k ∧ A.circuit.HasQueryDepth d ∧ 0 < advantage μ ∧
    ∀ E : Extractor A, E.NeverTests → (1 - ε) * (4 * d * (d * k)) * E.finds μ ≤ advantage μ

/-- **Corollary 12.8.** She hardly notices a change of the oracle on a set that she cannot know. -/
def UnpredictableSet : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (d : ℕ), A.circuit.HasQueryDepth d →
    ∀ (μ : Law (Setting A)) (p : ℝ), Unpredictable μ p → advantage μ ≤ 8 * d * A.circuit.queries * p

/-- **Corollary 13.3 and Remark 13.4.** Amplifying one segment costs three runs and has a loss Λ below 25 d^(2/3).
The segments are balanced by cost, so here the prices are fixed first. Unlike in the paper, finding costs no more than detecting. -/
def AmplifiedSegment : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (d : ℕ) (p : Prices), A.circuit.HasQueryDepth d → 3 ≤ d → ∃ (E : Extractor A) (Λ : ℝ),
    E.Uses p (A.threeRuns p d) A.circuit.memory ∧ 0 < Λ ∧ Λ < 25 * d ^ (2 / 3 : ℝ) ∧
    (2 ^ 14 ≤ d → E.FalseAlarms (13 * d * A.circuit.queries / Λ)) ∧
    ∀ μ, advantage μ ≤ Λ * E.finds μ

/-- **Lemma 14.3.** With both oracles, weak measurements cost two runs and lose 2.4 + (3/8) lg d. -/
def WeakMeasurements : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (d : ℕ), A.circuit.HasQueryDepth d → 1 ≤ d → ∃ E : Extractor A,
    (∀ p, E.Uses p (2 * A.run p 2) A.circuit.memory) ∧
    ∀ μ, advantage μ ≤ (2.4 + 3 / 8 * logb 2 d) * E.findsWithBoth μ

/-- **Corollary 14.5.** With both oracles, an extractor need not run her backwards. Its bound keeps the square, but the depth
enters only by its logarithm. -/
def ForwardsOnly : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (d : ℕ), A.circuit.HasQueryDepth d → 1 ≤ d → ∃ E : Extractor A,
    (∀ p, E.Uses p (A.run p 2) A.circuit.memory) ∧ E.OnlyWatches ∧
    ∀ μ, advantage μ ≤ (2 + log d) * √(E.findsWithBoth μ)

/-! ## The Fujisaki–Okamoto transform

The extractor is chosen before the scheme. The prices `p` are now those of a simulated hash query, a simulated decapsulation
and a test. Each statement covers both `Transform.standard` and `Transform.messageOnly` (Corollary 15.7). -/

/-- **Theorem 15.5, with the cost of Proposition 11.1.** With the walk, the transform loses a factor 31 from IND-CPA security. -/
def TransformByWalk : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (d k h n l : ℕ), A.circuit.HasQueryDepth d → A.Fits k h n → 128 ≤ n → n ≤ 2 ^ l →
    ∃ E : ℕ → Extractor A, (∀ t, (E t).WithinSteps k h n l t) ∧
    ∀ (P : Scheme) (T : Transform P) (X : Attack A T) (m₁ : P.M),
      X.ccaAdvantage ≤ 31 * P.cpaAdvantage (X.cpaReduction m₁ fun e => timeAverage n fun t => (E t).outputs e Set.univ)
        + 250 * n ^ 2 / Nat.card P.M + T.errorTerm d A.circuit.queries

/-- **The same in strict time** (the remark after Theorem 15.5). A reduction that gives up after r (n + 1) steps loses only
31 e^(-r) more. -/
def TransformInStrictTime : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (d k h n l : ℕ), A.circuit.HasQueryDepth d → A.Fits k h n → 128 ≤ n → n ≤ 2 ^ l →
    ∃ E : ℕ → Extractor A, (∀ t, (E t).WithinSteps k h n l t) ∧
    ∀ (P : Scheme) (T : Transform P) (X : Attack A T) (m₁ : P.M) (r : ℕ),
      X.ccaAdvantage ≤ 31 * P.cpaAdvantage (X.cpaReduction m₁ fun e =>
          timeAverage n fun t => if t < r * (n + 1) then (E t).outputs e Set.univ else 0)
        + 250 * n ^ 2 / Nat.card P.M + T.errorTerm d A.circuit.queries + 31 * exp (-r)

/-- **Theorem 15.6(a).** An ordinary circuit of two runs loses about d. -/
def TransformByMeasuredRun : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (d : ℕ), A.circuit.HasQueryDepth d →
    ∃ E : Extractor A, (∀ p, E.Uses p (2 * A.run p 1) A.circuit.memory) ∧
    ∀ (P : Scheme) (T : Transform P) (X : Attack A T) (m₁ : P.M),
      X.ccaAdvantage ≤ √(d * (d + 1)) *
          (P.cpaAdvantage (X.cpaReduction m₁ (E.outputs · Set.univ)) + 8 * A.circuit.queries / Nat.card P.M)
        + T.errorTerm d A.circuit.queries

/-- **Theorem 15.6(b).** An ordinary circuit of three runs loses 25 d^(2/3). -/
def TransformBySegment : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (d : ℕ) (p : Prices), A.circuit.HasQueryDepth d → 2 ^ 14 ≤ d →
    ∃ E : Extractor A, E.Uses p (A.threeRuns p d) A.circuit.memory ∧
    ∀ (P : Scheme) (T : Transform P) (X : Attack A T) (m₁ : P.M),
      X.ccaAdvantage ≤ 25 * d ^ (2 / 3 : ℝ) * P.cpaAdvantage (X.cpaReduction m₁ (E.outputs · Set.univ))
        + 13 * d * A.circuit.queries / Nat.card P.M + T.errorTerm d A.circuit.queries

/-- **Theorem 15.6(c).** From one-wayness. -/
def TransformOneWay : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (d : ℕ), A.circuit.HasQueryDepth d →
    ∃ E : Extractor A, (∀ p, E.Uses p (2 * A.run p 0) A.circuit.memory) ∧
    ∀ (P : Scheme) (T : Transform P) (X : Attack A T),
      X.ccaAdvantage ≤ 8 * d * A.circuit.queries * P.owAdvantage (X.guessReduction E) + T.errorTerm d A.circuit.queries

/-- **Theorem 15.6(d).** For a deterministic scheme, the loss from one-wayness is logarithmic. -/
def TransformDeterministic : Prop :=
  ∀ (a b : ℕ) (A : Attacker a b) (d : ℕ), A.circuit.HasQueryDepth d → 1 ≤ d →
    ∃ E : Extractor A, (∀ p, E.Uses p (2 * A.run p 2) A.circuit.memory) ∧
    ∀ (P : Scheme) (T : Transform P) (X : Attack A T), Nat.card P.R = 1 →
      X.ccaAdvantage ≤ (2.4 + 3 / 8 * logb 2 d) * P.owAdvantage (X.findReduction E)
        + P.error + 16 * d * A.circuit.queries / Nat.card T.Seed

end OneWayToHiding
