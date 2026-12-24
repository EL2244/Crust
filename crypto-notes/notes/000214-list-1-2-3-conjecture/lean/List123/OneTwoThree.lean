import List123.Criterion
import List123.EdgeForms

/-!
# The List 1-2-3 Conjecture

The count for a graph (Lemma 2.1) is the hypothesis of the general criterion (Corollary 4.2(b)). That gives a monomial
with all exponents at most 2, and the Nullstellensatz (Lemma 4.3) turns the monomial into weights.
-/

open Finset MvPolynomial

namespace List123

variable {K V ι : Type*} [Field K] [CharZero K] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The product of the forms of distinct edges has a monomial in which all exponents are at most 2. -/
theorem NoIsolatedEdge.hasMonomialDividing [DecidableEq V] [Fintype ι] (hG : NoIsolatedEdge G) (D : Multigraph V ι)
    (hinj : D.ends.Injective) (hD : ∀ j, D.ends j ∈ G.edgeSet) :
    HasMonomialDividing (∏ j, rowForm (edgeForms K G D) j) fun _ => 2 := by
  have demand (j) :
      (if #(occurring (edgeForms K G D) {j}) = 1 then 1 else 1 + 1) = min 2 #(adjacentEdges G (D.ends j)) := by
    have := (hG.adjacentEdges_nonempty (hD j)).card_pos
    rw [occurring_edgeForms hD, image_singleton, singleton_biUnion]
    split_ifs <;> omega
  simpa using hasMonomialDividing_of_count_single (edgeForms K G D) (fun _ => 1) (fun _ => 2) (fun _ => le_rfl)
    fun J => by simpa only [demand, sum_const, smul_eq_mul, mul_comm] using sum_demand_le_occurring (K := K) hinj hD J

/-- **Theorem 1.1 (List 1-2-3),** over any field of characteristic zero. -/
theorem NoIsolatedEdge.exists_weighting (hG : NoIsolatedEdge G) (a : V → K) (L : Sym2 V → Finset K)
    (hL : ∀ e ∈ G.edgeSet, #(L e) = 3) :
    ∃ y : Sym2 V → K, (∀ e ∈ G.edgeSet, y e ∈ L e) ∧ ∀ u v, G.Adj u v → a u + vertexSum G y u ≠ a v + vertexSum G y v := by
  classical
  obtain ⟨D, hD⟩ := exists_listing G.edgeFinset
  have hmon := hG.hasMonomialDividing (K := K) D (hD ▸ Subtype.val_injective) (by simp [hD])
  obtain ⟨y, hy, hne⟩ := hmon.exists_weighting a L hL
  exact ⟨y, hy, fun u v huv => hne ⟨s(u, v), by simpa⟩ (mem_univ _) u v (by rw [hD])⟩

theorem list_one_two_three : ListOneTwoThree := fun _ _ _ _ hG => hG.exists_weighting

theorem one_two_three : OneTwoThree := by
  intro V _ G _ hG
  obtain ⟨y, hy, hne⟩ := hG.exists_weighting (K := ℝ) 0 (fun _ => (Icc 1 3).map Nat.castEmbedding) (by simp)
  choose! n hn hny using fun e he => mem_map.1 (hy e he)
  have hsum (v) : vertexSum G y v = (vertexSum G n v : ℕ) := by
    rw [vertexSum, vertexSum, Nat.cast_sum]
    exact sum_congr rfl fun w hw => (hny _ (by simpa using hw)).symm
  exact ⟨n, hn, fun u v huv heq => hne u v huv (by simp [hsum, heq])⟩

theorem algebraic_one_two_three : AlgebraicOneTwoThree := by
  intro n G _ hG
  -- List each edge with its smaller end first.
  let pairs : Finset (Σ _ : Fin n, Fin n) := univ.sigma fun u => {v | u < v ∧ G.Adj u v}
  have hpairs (p : pairs) : p.1.1 < p.1.2 ∧ G.Adj p.1.1 p.1.2 := (mem_filter.1 (mem_sigma.1 p.2).2).2
  let D : Multigraph (Fin n) pairs := ⟨fun p => p.1.1, fun p => p.1.2⟩
  have hinj : D.ends.Injective := fun p q h => by
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := Sym2.eq_iff.1 h
    · exact Subtype.ext (Sigma.ext h₁ (heq_of_eq h₂))
    · exact ((h₁.symm.trans_lt (hpairs p).1).asymm (h₂.trans_lt (hpairs q).1)).elim
  have hmon := hG.hasMonomialDividing (K := ℝ) D hinj fun p => G.mem_edgeSet.2 (hpairs p).2
  simp only [rowForm_edgeForms] at hmon
  rwa [prod_sigma', ← prod_coe_sort]

end List123
