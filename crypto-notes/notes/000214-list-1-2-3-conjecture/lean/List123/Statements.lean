import List123.Definitions

/-!
# What is proved

The statements come in the order of the paper. Nothing is assumed.
-/

open Finset MvPolynomial

namespace List123

/-! ## The List 1-2-3 Conjecture -/

/-- **Theorem 1.1 (List 1-2-3).** In a graph without isolated edges, with any initial weights `a` on the vertices, each edge
can be given a weight from its own list of three real numbers so that adjacent vertices get different sums. -/
def ListOneTwoThree : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], NoIsolatedEdge G →
    ∀ (a : V → ℝ) (L : Sym2 V → Finset ℝ), (∀ e ∈ G.edgeSet, #(L e) = 3) →
      ∃ y : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, y e ∈ L e) ∧
        ∀ u v, G.Adj u v → a u + vertexSum G y u ≠ a v + vertexSum G y v

/-- In particular the weights 1, 2 and 3 suffice. This is the 1-2-3 Conjecture, a theorem of Keusch. -/
def OneTwoThree : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], NoIsolatedEdge G →
    ∃ y : Sym2 V → ℕ, (∀ e ∈ G.edgeSet, y e ∈ Icc 1 3) ∧ ∀ u v, G.Adj u v → vertexSum G y u ≠ vertexSum G y v

/-- Isolated edges must be excluded: their two ends always have equal sums. -/
def IsolatedEdgesFail : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (y : Sym2 V → ℝ),
    (∀ u v, G.Adj u v → vertexSum G y u ≠ vertexSum G y v) → NoIsolatedEdge G

/-- Three is the best possible: the triangle needs three different weights. -/
def TriangleNeedsThree : Prop :=
  ∀ (L : Finset ℝ) (y : Sym2 (Fin 3) → ℝ), (∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet, y e ∈ L) →
    (∀ u v, u ≠ v → vertexSum ⊤ y u ≠ vertexSum ⊤ y v) → 3 ≤ #L

/-! ## The counting criterion -/

/-- The counting criterion over the field `K`: if the variables in any `k ≥ 1` of the conditions have at least `2k - 1`
spare values among them, then some choice from the lists meets all the conditions. -/
def CriterionOver (K : Type) [Field K] : Prop :=
  ∀ (ι σ : Type) [Fintype ι] [Fintype σ] (A : Matrix ι σ K) (α : ι → K) (L : σ → Finset K), (∀ i, (L i).Nonempty) →
    (∀ J : Finset ι, J.Nonempty → 2 * #J - 1 ≤ spareValues A L J) → CanBeMet A α L

/-- **Theorem 1.2 (Counting criterion).** -/
def CountingCriterion : Prop := ∀ (K : Type) [Field K] [CharZero K], CriterionOver K

/-- The bound cannot be lowered. For every `m` there are `m` conditions, on variables with lists of two, that cannot all be
met, although they have `2m - 2` spare values and every smaller set of them has enough. -/
def CriterionIsSharp : Prop :=
  ∀ (K : Type) [Field K] (m : ℕ), 1 ≤ m →
    ∃ (σ : Type) (_ : Fintype σ) (A : Matrix (Fin m) σ K) (α : Fin m → K) (L : σ → Finset K), (∀ i, #(L i) = 2) ∧
      spareValues A L univ = 2 * m - 2 ∧ (∀ J ≠ univ, 2 * #J - 1 ≤ spareValues A L J) ∧ ¬ CanBeMet A α L

/-! ## The splitting theorem -/

/-- The splitting theorem over the field `K`: every square matrix with a nonzero generalized diagonal splits. -/
def SplittingOver (K : Type) [Field K] : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : Matrix ι ι K), HasNonzeroDiagonal A → Splits A

/-- **Theorem 1.3 (Splitting theorem).** -/
def SplittingTheorem : Prop := ∀ (K : Type) [Field K] [CharZero K], SplittingOver K

/-- The splitting theorem and the criterion are both false in every field of prime characteristic. -/
def FailsModuloPrimes : Prop :=
  ∀ (K : Type) [Field K] (p : ℕ) [CharP K p], p.Prime → ¬ SplittingOver K ∧ ¬ CriterionOver K

/-! ## Section 4: from splitting to counting -/

/-- **Theorem 4.1 (Refined splitting theorem).** Under Hall's condition there are `k` rows `J` and `k` columns `I` such that
`det A[J, I] ≠ 0` and `y_I ℓ^b / ℓ_J` has a monomial dividing `y^c`. Any one row `j₀`, if one is given, can be kept
out of `J`. -/
def RefinedSplitting : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ] (A : Matrix ι σ K)
    (b : ι → ℕ) (c : σ → ℕ), (∀ j, 1 ≤ b j) → (∀ J : Finset ι, ∑ j ∈ J, b j ≤ ∑ i ∈ occurring A J, c i) →
    ∀ j₀ : Option ι, ∃ (k : ℕ) (J : Fin k ↪ ι) (I : Fin k ↪ σ), (∀ r, j₀ ≠ some (J r)) ∧ (A.submatrix J I).det ≠ 0 ∧
      HasMonomialDividing ((∏ r, X (I r)) * ∏ j, rowForm A j ^ (if j ∈ univ.map J then b j - 1 else b j)) c

/-- **Corollary 4.2 (The general counting criterion).** A form taken `t` times needs `t + 1` spare values. The extra one can
be saved either (a) for one form, or (b) for all the forms that have a single variable. -/
def GeneralCriterion : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι σ : Type) [Fintype ι] [Fintype σ] (A : Matrix ι σ K) (t : ι → ℕ) (c : σ → ℕ),
    (∀ j, 1 ≤ t j) →
    (∀ J : Finset ι, J.Nonempty → ∑ j ∈ J, t j + #J - 1 ≤ ∑ i ∈ occurring A J, c i) ∨
    (∀ J : Finset ι, ∑ j ∈ J, (if #(occurring A {j}) = 1 then t j else t j + 1) ≤ ∑ i ∈ occurring A J, c i) →
      HasMonomialDividing (∏ j, rowForm A j ^ t j) c

/-- **Lemma 4.3.** Given such a monomial, lists with `c i` spare values allow each form `ℓ_j` to avoid any `t j` values. -/
def MonomialSuffices : Prop :=
  ∀ (K : Type) [Field K] (ι σ : Type) [Fintype ι] [Fintype σ] (A : Matrix ι σ K) (t : ι → ℕ) (c : σ → ℕ),
    HasMonomialDividing (∏ j, rowForm A j ^ t j) c →
    ∀ (L : σ → Finset K) (F : ι → Finset K), (∀ i, c i < #(L i)) → (∀ j, #(F j) ≤ t j) →
      ∃ y : σ → K, (∀ i, y i ∈ L i) ∧ ∀ j, A j ⬝ᵥ y ∉ F j

/-- **The algebraic form of the List 1-2-3 Conjecture.** With a variable for the weight of each edge, the product over all
edges of the difference between the sums at its ends has a monomial in which all exponents are at most 2. -/
def AlgebraicOneTwoThree : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], NoIsolatedEdge G →
    HasMonomialDividing (K := ℝ) (∏ u, ∏ v with u < v ∧ G.Adj u v, (vertexSum G X u - vertexSum G X v)) fun _ => 2

/-! ## Section 6: using the criterion -/

/-- **Theorem 6.1.** If any `k ≥ 1` rows have nonzero entries in at least `2k - 1` columns, then some square submatrix with
all the rows has nonzero permanent. -/
def NonzeroPermanent : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m n : ℕ) (A : Matrix (Fin m) (Fin n) K),
    (∀ J : Finset (Fin m), J.Nonempty → 2 * #J - 1 ≤ #(occurring A J)) → HasFullPermanentRank A

/-- **The Saxton–Yu conjecture in Yu's first form.** If `A` has a nonzero generalized diagonal, and `B` has one column fewer and
nonzero entries in distinct rows, one in each column, then some square submatrix of `(A | B)` with all the rows has nonzero
permanent. Saxton's form is Theorem 6.1, and Yu's second form is Corollary 4.2(a) with all `c i = 1`. -/
def SaxtonYu : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (B : Matrix (Fin (n + 1)) (Fin n) K),
    HasNonzeroDiagonal A → (∃ row : Fin n ↪ Fin (n + 1), ∀ i, B (row i) i ≠ 0) → HasFullPermanentRank (A.fromCols B)

/-- **Yu's conjecture in characteristic zero.** If `A` and `B` are invertible, then some `n` columns of `(A | B)` have
nonzero permanent. **Kahn's conjecture** is the case `B = A`. -/
def KahnYu : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K), A.det ≠ 0 → B.det ≠ 0 →
    HasFullPermanentRank (A.fromCols B)

/-- **The conjecture of Tarsi, and the bound conjectured by Shader.** If `A` has a nonzero generalized diagonal, then some `n`
columns of `(A | A)` have nonzero permanent, and so does some submatrix of `A` itself of order at least `n / 2`. -/
def TarsiShader : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K), HasNonzeroDiagonal A →
    HasFullPermanentRank (A.fromCols A) ∧
      ∃ (k : ℕ) (J I : Fin k ↪ Fin n), n ≤ 2 * k ∧ (A.submatrix J I).permanent ≠ 0

/-- **Corollary 6.2 (Forbidden out-degrees).** A loopless multigraph can be oriented so that each vertex `v` avoids a set of
at most `d(v)/2 - 1` out-degrees. -/
def ForbiddenOutDegrees : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E), G.IsLoopless →
    ∀ F : V → Finset ℤ, (∀ v, F v = ∅ ∨ (#(F v) : ℚ) ≤ G.degree v / 2 - 1) →
      ∃ D, IsOrientation D G ∧ ∀ v, (outDegree D v : ℤ) ∉ F v

/-- In particular the conjecture of Akbari et al., which allows fewer than `d(v)/2` values, holds if all degrees are even. -/
def EvenDegrees : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E), G.IsLoopless → (∀ v, Even (G.degree v)) →
    ∀ F : V → Finset ℤ, (∀ v, F v = ∅ ∨ 2 * #(F v) < G.degree v) →
      ∃ D, IsOrientation D G ∧ ∀ v, (outDegree D v : ℤ) ∉ F v

/-- **Corollary 6.3 (Additive colorings).** If every subgraph has average degree at most `μ`, then there is an additive
coloring from any lists of size `⌈μ⌉ + 1`. The degrees of the subgraph induced on `U` add up to `#(G.interedges U U)`. -/
def AdditiveColorings : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ),
    (∀ U : Finset V, #(G.interedges U U) ≤ μ * #U) →
    ∀ L : V → Finset K, (∀ v, #(L v) = ⌈μ⌉₊ + 1) → ∃ y : V → K, (∀ v, y v ∈ L v) ∧ IsAdditiveColoring G y

/-- A graph of maximum degree at most `Δ` has an additive coloring from any lists of size `Δ + 1`. -/
def BoundedDegreeLists : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
    (∀ v, G.degree v ≤ Δ) →
    ∀ L : V → Finset K, (∀ v, #(L v) = Δ + 1) → ∃ y : V → K, (∀ v, y v ∈ L v) ∧ IsAdditiveColoring G y

/-- A planar graph has an additive coloring from any lists of size 7. -/
def PlanarListsOfSeven : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsPlanar →
    ∀ L : V → Finset K, (∀ v, #(L v) = 7) → ∃ y : V → K, (∀ v, y v ∈ L v) ∧ IsAdditiveColoring G y

/-- In particular the labels 1 to 7 suffice for planar graphs. -/
def PlanarOneToSeven : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsPlanar →
    ∃ y : V → ℕ, (∀ v, y v ∈ Icc 1 7) ∧ IsAdditiveColoring G y

/-- **Corollary 6.4 (Alon–Tarsi numbers).** Put a nonzero linear form on each edge of a hypergraph of edge density at most
`ρ`, with the vertices of the edge as its variables. Their product has a monomial with all exponents at most `⌈2ρ⌉`. -/
def AlonTarsiNumbers : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (H : E → Finset V) (ρ : ℝ),
    (∀ e, (H e).Nonempty) → (∀ U : Finset V, U.Nonempty → #{e | H e ⊆ U} ≤ ρ * #U) →
    ∀ A : Matrix E V K, (∀ e v, A e v ≠ 0 ↔ v ∈ H e) → HasMonomialDividing (∏ e, rowForm A e) fun _ => ⌈2 * ρ⌉₊

/-- **Corollary 6.5 (Lists of two, outside a forest).** The forest is chosen before the initial weights and the lists. -/
def OutsideAForest : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∃ G₀ ≤ G, G₀.IsAcyclic ∧ ∀ (a : V → K) (L : Sym2 V → Finset K), (∀ e ∈ G.edgeSet, #(L e) = 2) →
      ∃ y : Sym2 V → K, (∀ e ∈ G.edgeSet, y e ∈ L e) ∧
        ∀ u v, G.Adj u v → ¬ G₀.Adj u v → a u + vertexSum G y u ≠ a v + vertexSum G y v

/-- **Corollary 6.6 (Hypergraphs, weak version).** In a uniform hypergraph without repeated or isolated edges, lists of three
positive numbers allow a weighting in which no edge has the same sum at all its vertices. -/
def WeakHypergraphWeighting : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (H : E → Finset V) (r : ℕ), 2 ≤ r → (∀ e, #(H e) = r) →
    H.Injective → (∀ e, ∃ e' ≠ e, (H e ∩ H e').Nonempty) →
    ∀ L : E → Finset ℝ, (∀ e, #(L e) = 3 ∧ ∀ x ∈ L e, 0 < x) →
      ∃ y : E → ℝ, (∀ e, y e ∈ L e) ∧ ∀ e, ∃ u ∈ H e, ∃ v ∈ H e, hyperSum H y u ≠ hyperSum H y v

/-- In particular the weights 1, 2 and 3 suffice, as Kalkowski, Karoński and Pfender conjectured for `r = 3` and Bennett et al.
for all `r ≥ 3`. -/
def UniformOneTwoThree : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (H : E → Finset V) (r : ℕ), 2 ≤ r → (∀ e, #(H e) = r) →
    H.Injective → (∀ e, ∃ e' ≠ e, (H e ∩ H e').Nonempty) →
      ∃ y : E → ℕ, (∀ e, y e ∈ Icc 1 3) ∧ ∀ e, ∃ u ∈ H e, ∃ v ∈ H e, hyperSum H y u ≠ hyperSum H y v

/-- **Corollary 6.7 (Hypergraphs, strong version).** If the edges have size at most `r` and no two vertices lie in exactly the
same edges, then lists of size `r² - r + 1` allow a weighting in which the vertices of each edge all have different sums. -/
def StrongHypergraphWeighting : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (H : E → Finset V) (r : ℕ),
    2 ≤ r → (∀ e, #(H e) ≤ r) → (∀ u v, (∀ e, u ∈ H e ↔ v ∈ H e) → u = v) →
    ∀ (a : V → K) (L : E → Finset K), (∀ e, #(L e) = r ^ 2 - r + 1) →
      ∃ y : E → K, (∀ e, y e ∈ L e) ∧
        ∀ e, ∀ u ∈ H e, ∀ v ∈ H e, u ≠ v → a u + hyperSum H y u ≠ a v + hyperSum H y v

/-- The size `r² - r + 1` cannot be lowered if there is a projective plane of order `r - 1`. This is the example of Bennett et al. -/
def StrongWeightingIsSharp : Prop :=
  ∀ (P L : Type) [Membership P L] [Finite P] [Finite L] [Configuration.ProjectivePlane P L] (r : ℕ),
    r = Configuration.ProjectivePlane.order P L + 1 →
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (H : E → Finset V),
      (∀ e, #(H e) = r) ∧ (∀ u v, (∀ e, u ∈ H e ↔ v ∈ H e) → u = v) ∧ ∀ (S : Finset ℝ) (y : E → ℝ), (∀ e, y e ∈ S) →
        (∀ e, ∀ u ∈ H e, ∀ v ∈ H e, u ≠ v → hyperSum H y u ≠ hyperSum H y v) → r ^ 2 - r + 1 ≤ #S

end List123
