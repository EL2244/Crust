import List123.GraphCount
import List123.Nullstellensatz

/-!
# The forms of the edges

There is a variable for the weight of each edge, and the form of the edge `uv` is the sum at `u` minus the sum at `v`.
To write such forms as the rows of a matrix, we list some edges of the graph as `D : Multigraph V ι`. The `j`-th is
`D.ends j`, with its ends in the order `D.tail j`, `D.head j`. There is a column for every pair of vertices, which is zero
if the pair is not an edge.
-/

open Finset MvPolynomial

namespace List123

variable {K V ι : Type*} [Field K]

/-- Any set of edges can be listed, with some order of the ends of each. -/
theorem exists_listing (s : Finset (Sym2 V)) : ∃ D : Multigraph V s, D.ends = Subtype.val := by
  choose p hp using Sym2.mk_surjective (α := V)
  exact ⟨⟨fun e => (p e).1, fun e => (p e).2⟩, funext fun e => hp e⟩

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : Multigraph V ι}

variable (K G D) in
/-- The matrix whose rows are the forms of the listed edges. -/
def edgeForms : Matrix ι (Sym2 V) K := .of fun j e => G.incMatrix K (D.tail j) e - G.incMatrix K (D.head j) e

theorem sum_edgeForms_smul {M : Type*} [AddCommGroup M] [Module K M] (j : ι) (y : Sym2 V → M) :
    ∑ e, edgeForms K G D j e • y e = vertexSum G y (D.tail j) - vertexSum G y (D.head j) := by
  have (v : V) : ∑ e, G.incMatrix K v e • y e = vertexSum G y v := by
    rw [vertexSum, ← G.sum_edgeFinset_filter_mem, ← G.incidenceFinset_eq_filter, ← Fintype.sum_ite_mem (G.incidenceFinset v)]
    simp only [SimpleGraph.incMatrix_apply', ite_smul, one_smul, zero_smul, SimpleGraph.mem_incidenceFinset]
  simp only [edgeForms, Matrix.of_apply, sub_smul, sum_sub_distrib, this]

theorem edgeForms_dotProduct (j : ι) (y : Sym2 V → K) :
    edgeForms K G D j ⬝ᵥ y = vertexSum G y (D.tail j) - vertexSum G y (D.head j) := sum_edgeForms_smul (K := K) j y

theorem rowForm_edgeForms (j : ι) :
    rowForm (edgeForms K G D) j = vertexSum G X (D.tail j) - vertexSum G X (D.head j) := by
  rw [rowForm_eq_sum, sum_edgeForms_smul]

/-- The variables in the form of an edge are exactly the edges adjacent to it. -/
theorem occurring_edgeForms (hD : ∀ j, D.ends j ∈ G.edgeSet) (J : Finset ι) :
    occurring (edgeForms K G D) J = (J.image D.ends).biUnion (adjacentEdges G) := by
  have entry (j e) : edgeForms K G D j e ≠ 0 ↔ e ∈ adjacentEdges G (D.ends j) := by
    have hne : D.tail j ≠ D.head j := (G.mem_edgeSet.1 (hD j)).ne
    induction e using Sym2.ind
    simp only [edgeForms, Matrix.of_apply, SimpleGraph.incMatrix_apply', mem_adjacentEdges, Multigraph.ends]
    split_ifs with hu hv hv <;> simp [SimpleGraph.incidenceSet] at hu hv ⊢ <;> grind
  ext e
  simp [entry]

/-- Lemma 2.1, as a statement about the forms. -/
theorem sum_demand_le_occurring (hinj : D.ends.Injective) (hD : ∀ j, D.ends j ∈ G.edgeSet) (J : Finset ι) :
    ∑ j ∈ J, min 2 #(adjacentEdges G (D.ends j)) ≤ 2 * #(occurring (edgeForms K G D) J) := by
  have := sum_demand_le (G := G) (J.image D.ends) (by simp [hD])
  rwa [sum_image hinj.injOn, ← occurring_edgeForms (K := K) hD] at this

/-- If the product of the forms of the edges `S` has a monomial with all exponents at most `c`, then any lists of size
`c + 1` allow a weighting that distinguishes the ends of each of these edges. -/
theorem HasMonomialDividing.exists_weighting [CharZero K] {S : Finset ι} {c : ℕ}
    (h : HasMonomialDividing (∏ j ∈ S, rowForm (edgeForms K G D) j) fun _ => c) (a : V → K) (L : Sym2 V → Finset K)
    (hL : ∀ e ∈ G.edgeSet, #(L e) = c + 1) :
    ∃ y : Sym2 V → K, (∀ e ∈ G.edgeSet, y e ∈ L e) ∧
      ∀ j ∈ S, ∀ u v, D.ends j = s(u, v) → a u + vertexSum G y u ≠ a v + vertexSum G y v := by
  classical
  -- The pairs that are not edges occur in no form, so it does not matter what lists they get.
  obtain ⟨y, hy, hne⟩ := h.exists_ne (fun j => a (D.head j) - a (D.tail j))
    (fun e => if e ∈ G.edgeSet then L e else (range (c + 1)).map Nat.castEmbedding)
    fun e => by split_ifs with he <;> simp [hL, he]
  refine ⟨y, fun e he => by simpa [he] using hy e, fun j hj u v huv heq => hne j hj ?_⟩
  rw [edgeForms_dotProduct]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 huv
  · linear_combination heq
  · linear_combination -heq

end List123
