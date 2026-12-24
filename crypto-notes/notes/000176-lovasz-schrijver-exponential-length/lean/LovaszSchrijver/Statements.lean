import LovaszSchrijver.Definitions.Formula
import LovaszSchrijver.Definitions.BranchAndCut
import LovaszSchrijver.Definitions.Circuits
import Shared.Complexity.Definitions.PolyTime

/-!
# Lovász–Schrijver proofs need exponential length: the statements

`PolyTime` is polynomial time on a Turing machine, with natural numbers written in unary.
-/

namespace LSLowerBound
open ProofSystems Complexity Filter

/-! ## Proofs -/

/-- Every refutation of `Φ` in LS, in LS₊ or in LS_bc has more than `s` lines. -/
structure NeedsMoreLines {V : Type} [DecidableEq V] (Φ : CNF V) (s : ℕ) : Prop where
  ls : ∀ lines, LovaszSchrijver.Refutation Φ lines → s < lines.length
  plus : ∀ lines, LovaszSchrijver.RefutationPlus Φ lines → s < lines.length
  branchAndCut : ∀ lines, BranchAndCut.Refutation Φ lines → s < lines.length

/-- **Theorem 1.1.** There are explicit unsatisfiable CNFs of constant width, with `O(n)` variables and clauses, whose
refutations in LS, LS₊ and LS_bc have more than `2ⁿ` lines. -/
def ExponentialLength : Prop :=
  ∃ (Φ : ℕ → CNF ℕ) (c : ℕ), PolyTime Φ ∧ ∀ n ≥ 1,
    (Φ n).WidthAtMost c ∧ (Φ n).length ≤ c * n ∧ (∀ C ∈ Φ n, ∀ w ∈ C, w.1 < c * n) ∧
    ¬(Φ n).Satisfiable ∧ NeedsMoreLines (Φ n) (2 ^ n)

/-- **The formulas of Theorem 1.1.** The lifted Tseitin formula of any large expander with `n` edges is unsatisfiable
and needs more than `2ⁿ` lines. -/
def LiftedTseitinIsHard : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E) (d : ℕ) (h : ℝ) (t : ℕ),
    Setting G d h t → ∀ charge : V → ZMod 2, ∑ u, charge u = 1 →
      ¬(liftedTseitin G charge t).Satisfiable ∧ NeedsMoreLines (liftedTseitin G charge t) (2 ^ Fintype.card E)

/-- **The remark on counting only linear lines** (Section 3.2). In this convention the bound is `2ⁿ / O(n)`. -/
def ManyLinearLines : Prop :=
  ∀ t : ℕ, ∃ c : ℕ, ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E) (d : ℕ) (h : ℝ),
    Setting G d h t → ∀ charge : V → ZMod 2, ∑ u, charge u = 1 →
      ∀ lines, BranchAndCut.LinearLines.Refutation (liftedTseitin G charge t) lines →
        2 ^ Fintype.card E < c * Fintype.card E * lines.length

/-- **The bound is optimal** up to the constant in the exponent: LS refutes every unsatisfiable CNF with `n` variables in
`2^O(n)` lines. -/
def ExponentialLengthSuffices : Prop :=
  ∃ c : ℕ, ∀ (V : Type) [DecidableEq V] (Φ : CNF V) (vars : Finset V), (∀ C ∈ Φ, ∀ w ∈ C, w.1 ∈ vars) → ¬Φ.Satisfiable →
    ∃ lines, LovaszSchrijver.Refutation Φ lines ∧ lines.length ≤ 2 ^ (c * (vars.card + 1))

open BranchAndCut in
/-- **Proposition 8.1.** If nonlinear lines may be rounded, or multiplied, or concluded by branching, then the lifted
Tseitin formulas have refutations with `O(n²)` lines. Their degree is at most four times the width `d (t + 2)` of the
formula. No degree hides in the contexts, since each fixes at most one variable. -/
def StrongerRulesGiveShortProofs : Prop :=
  ∀ d t : ℕ, 0 < d → ∃ c : ℕ,
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E), G.IsRegularOfDegree d →
    ∀ charge : V → ZMod 2, ∑ u, charge u = 1 → ∀ rule ∈ [RoundAny, MultiplyAny, BranchAny],
      ∃ lines, RefutationWith rule (liftedTseitin G charge t) lines ∧ lines.length ≤ c * Fintype.card E ^ 2 ∧
        ∀ l ∈ lines, HasCubeDegreeLE l.f (4 * (d * (t + 2))) ∧ {v | l.context v ≠ none}.Subsingleton

/-! ## Circuits -/

/-- **Theorem 1.2.** There is a monotone function in P for which circuits of monotone linear programming gates and
monotone real gates need size `2^Ω(m)`, where `m` is the number of variables. -/
def ExponentialCircuitSize : Prop :=
  ∃ (f : ∀ m, (Fin m → Bool) → Bool) (c : ℝ), 0 < c ∧
    PolyTime (fun x : Σ m, Fin m → Bool => f x.1 x.2) ∧ (∀ m, Monotone (f m)) ∧
    ∀ᶠ m : ℕ in atTop, ∀ (s : ℕ) (C : Circuit (Fin m) (s + 1)), C.Separates (f m) → (2 : ℝ) ^ (c * m) < C.size

/-- **Theorem 7.2.** On any large expander with `n` edges, recognizing the unsolvable sets of vertex equations takes
such a circuit of size more than `2ⁿ`. -/
def UnsolvabilityIsHard : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (d : ℕ) (h : ℝ) (t : ℕ), Setting G d h t →
    ∀ (s : ℕ) (C : Circuit (VertexEquation G t) (s + 1)), C.Separates (unsolvable G t) → 2 ^ Fintype.card E < C.size

end LSLowerBound
