import MinimumBisection.Definitions

/-!
# What is proved

All of these are proved with no hypothesis. The reductions start from `CircuitSAT`, which the shared library proves to be
NP-complete (`completeFor_NP_circuitSAT`).
-/

namespace MinimumBisection

open Complexity

/-- A deterministic polynomial-time algorithm maps a circuit to a graph of the given family and an integer `b`. If the
circuit is satisfiable, some bisection cuts at most `b` edges. If not, every bisection cuts more than `(1 + ε) b`. In
both cases the number of vertices is even, so that there are bisections. -/
def BisectionGap (family : Graph → Prop) (ε : ℝ) : Prop :=
  ∃ (G : BooleanCircuit → Graph) (b : BooleanCircuit → ℕ), PolyTime G ∧ PolyTime b ∧ ∀ C,
    family (G C) ∧ Even (G C).n ∧
    (C ∈ CircuitSAT → ∃ S : (G C).Cut, S.IsBisection ∧ S.edges ≤ b C) ∧
    (C ∉ CircuitSAT → ∀ S : (G C).Cut, S.IsBisection → (1 + ε) * b C < S.edges)

/-- **Theorem 1.1.** Minimum Bisection is NP-hard to approximate within a factor of `1 + 2⁻⁸⁹`. -/
def BisectionIsHard : Prop := BisectionGap (fun _ => True) (1 / 2 ^ 89)

/-- The same holds for 3-regular graphs. (The paper says of these only that they have no scheme, and names no factor.) -/
def CubicBisectionIsHard : Prop := BisectionGap Graph.IsCubic (1 / 2 ^ 89)

/-- **Theorem 1.2.** Uniform Sparsest Cut is NP-hard to approximate within a factor of `1 + 2⁻⁹³`. -/
def SparsestCutIsHard : Prop :=
  ∃ (G : BooleanCircuit → Graph) (b : BooleanCircuit → ℚ), PolyTime G ∧ PolyTime (fun C => Binary.mk (b C)) ∧ ∀ C,
    2 ≤ (G C).n ∧ 0 < b C ∧
    (C ∈ CircuitSAT → ∃ S : (G C).Cut, S.IsProper ∧ S.sparsity ≤ b C) ∧
    (C ∉ CircuitSAT → ∀ S : (G C).Cut, S.IsProper → (1 + 1 / 2 ^ 93) * b C < S.sparsity)

/-- Unless P = NP, no polynomial-time algorithm achieves these factors. -/
def NoCloseApproximation : Prop := P ≠ NP →
  ¬minimumBisection.ApproximableWithin (1 + 1 / 2 ^ 89) ∧
  ¬cubicBisection.ApproximableWithin (1 + 1 / 2 ^ 89) ∧
  ¬sparsestCut.ApproximableWithin (1 + 1 / 2 ^ 93)

/-- **The title.** Unless P = NP, Minimum Bisection has no approximation scheme, even on 3-regular graphs, and neither
has uniform Sparsest Cut. -/
def NoScheme : Prop := P ≠ NP → ¬minimumBisection.HasScheme ∧ ¬cubicBisection.HasScheme ∧ ¬sparsestCut.HasScheme

/-- The hypothesis cannot be weakened, and the definition of a scheme does not ask too much: if P = NP, then all three
problems have one. -/
def SchemesIfPEqualsNP : Prop := P = NP → minimumBisection.HasScheme ∧ cubicBisection.HasScheme ∧ sparsestCut.HasScheme

end MinimumBisection
