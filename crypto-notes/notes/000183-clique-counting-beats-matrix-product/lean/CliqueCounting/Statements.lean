import CliqueCounting.Definitions

/-! # What is proved -/

namespace CliqueCounting

open Filter Finset Shared

/-! ## Time -/

/-- **Theorem 1.1.** If `ω > 2`, there is an `ε > 0` such that, for every `K ≥ 2`, a deterministic algorithm counts the
`3K`-cliques in time `O(n ^ (K ω - ε))`. -/
def FasterThanOneProduct : Prop := 2 < ω → ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, 2 ≤ K → CountsCliques (3 * K) (K * ω - ε)

/-- **Remark 5.1.** For large `k`, divisible by three or not, the saving grows in proportion to `k`. -/
def SavingGrowsLinearly : Prop := 2 < ω → ∃ c : ℝ, c < ω / 3 ∧ ∀ᶠ k : ℕ in atTop, CountsCliques k (c * k)

/-- **The `k`-clique hypothesis can hold only if `ω = 2`,** for any one of `k = 6, 9, 12, …` and also in its weaker form. -/
def HypothesisNeedsOmegaTwo : Prop := (∀ K : ℕ, 2 ≤ K → CliqueHypothesis (3 * K) → ω = 2) ∧ (WeakCliqueHypothesis → ω = 2)

/-! ## Any field and any multiplication algorithm -/

/-- **Theorem 1.2.** Any method of multiplying matrices with an exponent `τ ≥ 2 + γ` gives the `3K`-clique sum with
`O(n ^ (K τ - ε))` operations, where `ε > 0` depends on `γ` alone. -/
def AnyField : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, 2 ≤ K → ∀ τ : ℝ, 2 + γ ≤ τ → ∀ (F : Type) [Field F],
    MultipliesMatrices F τ → SumsCliques F (3 * K) (K * τ - ε)

/-- In particular, the exponent `K ω_F` is beaten over every field with `ω_F > 2`. -/
def BelowFieldExponent : Prop :=
  ∀ (F : Type) [Field F], 2 < matMulExponent F →
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, 2 ≤ K → SumsCliques F (3 * K) (K * matMulExponent F - ε)

/-- **Multiplication enters as a black box.** There are programs, independent of the field and of the method of multiplying, that
cost `O(n ^ (K τ - ε))` whenever a product of order `N` is charged `N ^ τ` with `τ ≥ 2 + γ`. This holds whatever the value of `ω`.
Its content is at the `γ` for which `2 + γ` does not exceed the exponent of matrix multiplication over `ℤ`, since above that a
program can do without calls. With `τ = 3` the same programs, on top of schoolbook multiplication, beat exhaustive search by a power
of `n`, as in **Remark 5.2**. -/
def BlackBox : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, 2 ≤ K → ∃ (s : ℕ → ℕ) (calls : ℕ → List ℕ),
    (∀ n, ReducesToProducts (3 * K) n (s n) (calls n)) ∧
    ∀ τ : ℝ, 2 + γ ≤ τ → IsBigOPow (fun n => s n + ((calls n).map fun N : ℕ => (N : ℝ) ^ τ).sum) (K * τ - ε)

/-- **No saving for triangles** (Section 2.5). Circuits for the `3`-clique sum over `ℚ` cannot have an exponent below `ω`. -/
def NoSavingForTriangles : Prop := ∀ α : ℝ, SumsCliques ℚ 3 α → ω ≤ α

/-! ## Tests of the definitions

Known facts, which bound the power of the models from both sides. The shared library adds `2 ≤ ω ≤ log₂ 7` and the time hierarchy
theorem for the word RAM. -/

/-- With the adjacency matrix of a graph as weights, the clique sum is `k!` times the number of cliques. -/
def CliqueSumCounts : Prop :=
  ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    cliqueSum (fun p : VertexPair k n => G.adjMatrix ℤ p.1.2 p.2.2) = k.factorial * #(G.cliqueFinset k)

/-- The time to beat: Nešetřil and Poljak count the `3K`-cliques in time `n ^ (K ω + o(1))`. -/
def NesetrilPoljak : Prop := ∀ K : ℕ, 1 ≤ K → ∀ α : ℝ, K * ω < α → CountsCliques (3 * K) α

/-- Even detection has an exponent of at least two, because the input has to be read. -/
def DetectionIsQuadratic : Prop := ∀ k : ℕ, 2 ≤ k → ∀ α : ℝ, DetectsCliques k α → 2 ≤ α

/-- Over any field, `O(N ^ τ)` operations multiply two matrices for every `τ > ω_F`. And `ω` is the infimum of the exponents that
are possible over `ℚ`. -/
def ExponentByCircuits : Prop :=
  (∀ (F : Type) [Field F] (τ : ℝ), matMulExponent F < τ → MultipliesMatrices F τ) ∧ IsGLB {τ | MultipliesMatrices ℚ τ} ω

end CliqueCounting
