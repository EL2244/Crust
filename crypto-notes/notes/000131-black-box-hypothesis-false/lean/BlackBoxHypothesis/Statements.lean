import BlackBoxHypothesis.Definitions

/-!
# The results of "The Black-Box Hypothesis Is False under Standard Assumptions"

Each statement is proved in `BlackBoxHypothesis.Main`.
-/

namespace BlackBoxHypothesis.Statements

open Complexity Cryptography Filter DiscrepancySets

/-! ## The introduction -/

/-- **Theorem 1.1.** If one-way functions exist and `E` requires exponential-size circuits, then some semantic language in `P`
has no efficient black-box algorithm. -/
def MainTheorem : Prop :=
  OneWayFunctionsExist → ERequiresExponentialCircuits →
    ∃ L : Set BoolCircuit, IsSemantic L ∧ language L ∈ P ∧ ¬HasBlackBoxAlgorithm L

/-- **The title.** Under these two assumptions, the black-box hypothesis is false. -/
def HypothesisIsFalse : Prop := OneWayFunctionsExist → ERequiresExponentialCircuits → ¬Hypothesis

/-- **Theorem 1.2.** If some function is one-way against circuits, then some semantic language in `P/poly` has no efficient
black-box algorithm with advice. -/
def NonuniformTheorem : Prop :=
  OneWayFunctionExists Polynomially →
    ∃ L : Set BoolCircuit, IsSemantic L ∧ language L ∈ PPoly ∧ ¬HasBlackBoxAlgorithmWithAdvice L

/-- **The remark after Theorem 1.2.** Under its assumption, `NP` is not contained in `P/poly`. -/
def NPIsThenHard : Prop := OneWayFunctionExists Polynomially → ¬NP ⊆ PPoly

/-- **Corollary 1.3.** One exponentially hard one-way function refutes the hypothesis. -/
def FalseIfExponentiallyHard : Prop := ExponentiallyHardOneWayFunctionExists → ¬Hypothesis

/-- **The remark after Corollary 1.3.** In that case satisfiability is exponentially hard: to decide it for all circuits with `n`
inputs and size at most `n ^ a`, from their descriptions padded with zeros, takes `2 ^ Ω(n)` gates. -/
def SatisfiabilityIsThenHard : Prop :=
  ExponentiallyHardOneWayFunctionExists → ∃ (a : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (m s : ℕ) (D : (Fin m → Bool) → Bool), InSize .binary D s →
      (∀ C : BoolCircuit, C.fn.inputs = n → C.size ≤ n ^ a →
        (D (fun i => (encode C).getD i false) = true ↔ C ∈ CircuitSAT)) →
      (2 : ℝ) ^ (c * n) ≤ s

/-- **The observation of Barak et al.** Satisfiability is semantic and has no efficient black-box algorithm. So the hypothesis
implies that `NP` is not contained in `BPP`, and in particular that `P ≠ NP`. -/
def FalseIfSatisfiabilityIsEasy : Prop :=
  IsSemantic CircuitSAT ∧ ¬HasBlackBoxAlgorithm CircuitSAT ∧ (Hypothesis → ¬NP ⊆ BPP ∧ P ≠ NP)

/-- **Theorem 1.1 with Proposition 6.1.** The gap is in running time only. One property refutes the hypothesis and yet can be
decided in polynomially many queries, and its sensitivity at any function is polynomial in the circuit size of that function. -/
def OnlyTimeIsSaved : Prop :=
  OneWayFunctionsExist → ERequiresExponentialCircuits → ∃ property : Set BoolFun,
    language (circuitsWith property) ∈ P ∧ ¬HasBlackBoxAlgorithm (circuitsWith property) ∧
    DecidableInFewQueries property ∧ ∃ c, ∀ (h : BoolFun) (s : ℕ), h.HasSize s → sensitivity property h ≤ poly c s

/-! ## The tests -/

/-- Sequences of discrepancy sets exist. -/
def DiscrepancySetsExist : Prop := Nonempty DiscrepancySets

/-- **Theorem 3.2** (Impagliazzo and Wigderson). -/
def ExplicitDiscrepancySets : Prop := ERequiresExponentialCircuits → ∃ A : DiscrepancySets, A.IsExplicit

/-- **Lemma 3.4.** The set `Z_θ` contains the zero function and lies close to it, and membership is settled by the tests up to
the size of any circuit for the function. -/
def RisingThresholds : Prop :=
  ∀ (A : DiscrepancySets) (θ : ℝ) (g : BoolFun), 0 < θ →
    ((∀ x, g.eval x = 0) → g ∈ A.nearlyZero θ) ∧
    (g ∈ A.nearlyZero θ → g.acceptance ≤ θ) ∧
    ∀ i, Applies θ g i → g.HasSize (2 ^ i) → (g ∈ A.nearlyZero θ ↔ ∀ j ≤ i, Applies θ g j → A.Passes θ g j)

/-- **The remark after Lemma 3.4.** With explicit sets, membership in `Z_θ` for `θ = 1 / q` is decided in deterministic time
`poly(s, q)`, from an oracle for the function and any bound `s` on its circuit size. The answer does not depend on `s`. -/
def TestsCanBeRun : Prop :=
  ∀ A : DiscrepancySets, A.IsExplicit → ∃ S : OracleAlgorithm (ℕ × ℕ × ℕ) (List F2) F2 Bool, S.IsPolyTime ∧
    ∀ (g : BoolFun) (s q : ℕ), g.HasSize s → 0 < q → (S.run g.onString (g.inputs, s, q) = true ↔ g ∈ A.nearlyZero (1 / q))

end BlackBoxHypothesis.Statements
