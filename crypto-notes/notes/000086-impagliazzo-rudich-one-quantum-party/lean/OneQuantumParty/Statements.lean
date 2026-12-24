import OneQuantumParty.Definitions.BlackBox

/-!
# Impagliazzo–Rudich holds with one quantum party

These are the results of the paper's introduction. `Main.lean` gathers their proofs.
-/

noncomputable section
namespace OneQuantumParty
open Filter Cryptography

/-- The paper's bound n¹³ δ⁻⁹ log(n |Σ| / δ) on Eve's queries, without its constant factor. -/
def queryBound (n range : ℕ) (δ : ℝ) : ℝ := n ^ 13 / δ ^ 9 * Real.log (n * range / δ)

/-- **Theorem 1.1.** A protocol between a quantum Alice and a classical Bob, with `n` queries in total, is broken with
loss `δ` by an eavesdropper who makes at most 10¹³ n¹³ δ⁻⁹ log(n |Σ| / δ) classical queries. -/
def MainTheorem : Prop :=
  ∀ (X Y M K : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype M]
    [Fintype K] (P : Protocol X Y M K) (n : ℕ) (δ : ℝ), 2 ≤ Fintype.card Y → 1 ≤ n → P.steps.AtMost n → 0 < δ → δ ≤ 1 →
    Broken P.prob (10 ^ 13 * queryBound n (Fintype.card Y) δ) δ

/-- The bound n¹⁴ δ⁻⁹ log(2 n / δ) of Theorem 1.2, without its constant factor. -/
def anyRangeBound (n : ℕ) (δ : ℝ) : ℝ := n ^ 14 / δ ^ 9 * Real.log (2 * n / δ)

/-- **Theorem 1.2.** Whatever the range of the oracle is, 2 · 10¹³ n¹⁴ δ⁻⁹ log(2 n / δ) classical queries are enough. -/
def AnyRange : Prop :=
  ∀ (X Y M K : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype M]
    [Fintype K] (P : Protocol X Y M K) (n : ℕ) (δ : ℝ), 1 ≤ n → P.steps.AtMost n → 0 < δ → δ ≤ 1 →
    Broken P.prob (2 * 10 ^ 13 * anyRangeBound n δ) δ

/-- **Remark 7.2.** If Bob has a quantum computer but keeps his queries classical, then a protocol with a classical Bob
has the same transcript and keys for every oracle. Dummy queries pad each computation to its worst case. -/
def HasNormalForm : Prop :=
  ∀ (X Y M K : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype M]
    [Fintype K] (P : QuantumProtocol X Y M K), P.bob.queriesClassically →
    ∃ P' : Protocol X Y M K, P'.steps.AtMost P.queries ∧ P'.prob = P.prob

/-- **Theorem 1.1, for two quantum computers.** It is enough that one party's queries are classical. -/
def ClassicalQueries : Prop :=
  ∀ (X Y M K : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype M]
    [Fintype K] (P : QuantumProtocol X Y M K) (n : ℕ) (δ : ℝ), 2 ≤ Fintype.card Y → 1 ≤ n → P.queries ≤ n →
    P.HasClassicalParty → 0 < δ → δ ≤ 1 →
    Broken P.prob (10 ^ 13 * queryBound n (Fintype.card Y) δ) δ

/-- **Theorem 1.2, for two quantum computers.** -/
def ClassicalQueriesAnyRange : Prop :=
  ∀ (X Y M K : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype M]
    [Fintype K] (P : QuantumProtocol X Y M K) (n : ℕ) (δ : ℝ), 1 ≤ n → P.queries ≤ n → P.HasClassicalParty →
    0 < δ → δ ≤ 1 → Broken P.prob (2 * 10 ^ 13 * anyRangeBound n δ) δ

/-- **Theorem 1.1, without the condition on timing.** If there are `r` messages and no single computation makes more
than `n` queries, then the bound holds with `(r + 2) n` in place of `n`. So polynomially many queries break every
efficient protocol. -/
def AnyTiming : Prop :=
  ∀ (X Y M K : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype M]
    [Fintype K] (P : QuantumProtocol X Y M K) (n : ℕ) (δ : ℝ), 2 ≤ Fintype.card Y → 1 ≤ n → P.AtMost n →
    P.HasClassicalParty → 0 < δ → δ ≤ 1 →
    Broken P.prob (10 ^ 13 * queryBound ((P.messages + 2) * n) (Fintype.card Y) δ) δ

/-- **Corollary 11.2.** If `c - c'` is at least an inverse polynomial, then `(c, c')`-key agreement has no fully
black-box construction from one-way functions in which one party makes only classical queries. -/
def BlackBoxSeparation : Prop :=
  ∀ c c' : ℕ → ℝ, (∃ d : ℕ, ∀ᶠ κ : ℕ in atTop, 1 / (κ : ℝ) ^ d ≤ c κ - c' κ) →
    ∀ (P : ProtocolFamily) (R : P.Reduction), (∀ κ, (P.protocol κ).HasClassicalParty) → ¬IsBlackBox c c' P R

/-- **The exponent is at least 3** (Brassard and Salvail; Section 1). There are protocols as in Theorem 1.1, with O(n)
queries and oracle values of O(log n) bits, whose keys nearly always agree, while every Eve with at most n³ classical
queries nearly always fails. -/
def CubicLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ (points bits : ℕ) (P : Protocol (Fin points) (Str bits) (Str bits) (Fin points)),
      2 ^ bits ≤ n ^ C ∧ P.steps.AtMost (C * n) ∧ 1 - ε ≤ agreement P.prob ∧
      ∀ eve party, (∀ t, (eve t).AtMost (n ^ 3)) → success P.prob eve party ≤ ε

end OneQuantumParty
