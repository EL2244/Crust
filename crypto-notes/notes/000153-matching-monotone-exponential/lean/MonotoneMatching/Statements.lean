import MonotoneMatching.Definitions
import Shared.Complexity.Definitions.Circuit
import Shared.ProofSystems.Resolution

/-!
# The statements

The results of the paper. All are proved without any hypothesis, and `MonotoneMatching.Main` lists the proofs.
-/

namespace MonotoneMatching

open Complexity (Lang LOGSPACE)
open ProofSystems (CNF Clause Resolution.Refutation)

/-! ## Perfect matching -/

/-- **Theorem 1.1, first half.** Every monotone circuit that decides whether a bipartite graph with `n` vertices on each side
has a perfect matching has size `2 ^ Ω(n)`. -/
def MatchingLowerBound : Prop :=
  NeedsExponentialSize fun n (C : MonotoneCircuit (Fin n × Fin n)) => C.Decides HasPerfectMatching

/-- **Theorem 1.1, second half.** The same holds for the subgraphs of an explicit graph of maximum degree three. -/
def DegreeThreeLowerBound : Prop :=
  ∃ Γ, IsExplicitSubcubic Γ ∧ NeedsExponentialSize fun n C => C.DecidesWithin (Γ n) HasPerfectMatching

/-- **Theorem 4.1(a) with Proposition 4.9.** It holds even for circuits that only tell perfect matchings from graphs with a
surplus. -/
def SeparationLowerBound : Prop :=
  ∃ Γ, IsExplicitSubcubic Γ ∧ NeedsExponentialSize fun n C => C.Separates (Γ n)

/-- The exponent is right up to its constant, since `O(n 2ⁿ)` gates are enough. -/
def MatchingUpperBound : Prop :=
  ∃ c : ℕ, ∀ n ≥ 1, ∃ C : MonotoneCircuit (Fin n × Fin n), C.Decides HasPerfectMatching ∧ C.size ≤ c * n * 2 ^ n

open Classical in
/-- If negations are allowed, polynomial size is enough. -/
def MatchingWithNegations : Prop :=
  ∃ c : ℕ, ∀ n : ℕ,
    Complexity.InSize .binary (fun x : Fin n × Fin n → Bool => decide (HasPerfectMatching {e | x e})) (n ^ c + c)

/-! ## An explicit function of `N` bits that needs size `2 ^ Ω(N)` -/

/-- **Corollary 5.2**, in terms of the length of the input. Let `Γ` be as in Theorem 4.1, and let `f N` be `SpansOnes F` on the
subgraphs of `Γ (N / 3)`, with one of the `N` bits for each edge and the other bits unused. This monotone function (a) has a span
program with one vector for each variable, (b) is computable in logarithmic space, and (c) needs monotone circuits of size
`2 ^ Ω(N)`. -/
def ExplicitFunction : Prop :=
  ∃ Γ : ∀ n, BipartiteGraph (Fin n), IsExplicitSubcubic Γ ∧ (NeedsExponentialSize fun n C => C.Separates (Γ n)) ∧
  ∀ (F : Type) [Field F], ∃ f : ∀ N, (Fin N → Bool) → Bool,
    (∀ N ≥ 3, ∃ bit : Γ (N / 3) ↪ Fin N, ∀ x, f N x ↔ SpansOnes F {e | ∃ edge : e ∈ Γ (N / 3), x (bit ⟨e, edge⟩)}) ∧
    (∀ N, Monotone (f N)) ∧
    (∀ N, ∃ S : SpanProgram F (Fin N), S.label.Bijective ∧ ∀ x, S.Accepts {i | x i} ↔ f N x) ∧
    Lang.ofFamily f ∈ LOGSPACE ∧
    NeedsExponentialSize fun N (C : MonotoneCircuit (Fin N)) => ∀ x, C.Accepts {i | x i} ↔ f N x

/-- Up to the constant in the exponent, no monotone function requires more. -/
def EveryMonotoneFunction : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → Bool), Monotone f →
    ∃ C : MonotoneCircuit (Fin N), (∀ x, C.Accepts {i | x i} ↔ f x) ∧ C.size ≤ 2 ^ (N + 1)

/-! ## Clique -/

/-- **Corollary 5.1.** For `2 ≤ k ≤ n / 2`, the monotone complexity of `k`-clique on `n` vertices is `(n / k) ^ Θ(k)`. -/
def CliqueComplexity : Prop :=
  ∃ c c' : ℝ, 0 < c ∧ ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n →
    (∀ C : MonotoneCircuit (Sym2 (Fin n)), C.DecidesClique k → (n / k : ℝ) ^ (c * k) ≤ C.size) ∧
    ∃ C : MonotoneCircuit (Sym2 (Fin n)), C.DecidesClique k ∧ C.size ≤ (n / k : ℝ) ^ (c' * k)

/-! ## Questions that are simpler than matching

The graph `Γ n` has `N ≤ 3 n` edges, so that `2 ^ Ω(n)` is `2 ^ Ω(N)`. -/

/-- The property `P` is decided in logarithmic space, from the adjacency matrix. For the subgraphs of a graph with `N` edges,
it is also decided by a monotone span program over `F` of size `N`, with one vector for each edge. -/
def IsEasy (F : Type) [Field F] (P : ∀ n, BipartiteGraph (Fin n) → Prop) : Prop :=
  graphLanguage P ∈ LOGSPACE ∧ ∀ n ≥ 1, ∀ Γ : BipartiteGraph (Fin n),
    ∃ S : SpanProgram F (Fin n × Fin n), S.size = Γ.ncard ∧ Set.range S.label = Γ ∧ ∀ X ⊆ Γ, (S.Accepts X ↔ P n X)

/-- **Corollary 5.2(a) and (b)**, and the case of `𝔽₂` as the introduction puts it. -/
def SimplerQuestionsAreEasy : Prop :=
  (∀ (F : Type) [Field F], IsEasy F fun _ => SpansOnes F) ∧ IsEasy (ZMod 2) fun _ => AllComponentsEven

/-- **Corollary 5.2(c).** These questions are as hard for monotone circuits as matching is, on the same graph. -/
def SimplerQuestionsLowerBound : Prop :=
  ∃ Γ, IsExplicitSubcubic Γ ∧
    (NeedsExponentialSize fun n C => C.DecidesWithin (Γ n) HasPerfectMatching) ∧
    (NeedsExponentialSize fun n C => C.DecidesWithin (Γ n) AllComponentsEven) ∧
    ∀ (F : Type) [Field F], NeedsExponentialSize fun n C => C.DecidesWithin (Γ n) (SpansOnes F)

/-! ## Lifting with a gadget of constant size -/

/-- The problem of finding a clause of `F` that is falsified when each variable is replaced by a gadget. -/
def FalsifiedClause {v : ℕ} (F : CNF (Fin v)) (J : ℕ) (x y : Fin v → Share J) (C : Clause (Fin v)) : Prop :=
  C ∈ F ∧ ¬C.Holds fun u => gadget (x u) (y u)

/-- **Proposition 5.3.** For every `η` there is a table length `J = 2 ^ O(1 / η)` with the following property. If a CNF with `v`
variables has no resolution refutation of width at most `η v`, then every rectangle-dag that finds a falsified clause behind the
gadgets has more than `2 ^ v` nodes. (The paper also asks that the CNF be unsatisfiable and have short clauses. Neither is
needed, although no rectangle-dag exists for a satisfiable CNF.) -/
def LiftingTheorem : Prop :=
  ∃ c : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ J : ℕ, 0 < J ∧ (J : ℝ) ≤ 2 ^ (c / η) ∧
    ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ F : CNF (Fin v), (¬∃ lines, Resolution.Refutation F lines ∧ lines.WidthAtMost ⌊η * v⌋₊) →
      ∀ D : RectangleDag (FalsifiedClause F J), 2 ^ v < D.size

end MonotoneMatching
