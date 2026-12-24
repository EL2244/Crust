import FregeModP.Matchings.Board
import FregeModP.Matchings.Expansion
/-!
# The relation behind Lemma 8.3

Take some cells `K` out of a matching `μ`, and try to cover one vertex `v e` of each of them by another cell, avoiding
a set `A`. If this cannot be done, the equations express the monomial of `μ` by others, in which some cells of `K` are
dropped or replaced by cells of `A`. This file is the algebra; `Matchings/Chains.lean` chooses `K` and `A`.
-/
noncomputable section
namespace FregeModP
open Finset
variable {p m n : ℕ} {μ K A : Finset (Cell m n)} {v : Cell m n → Vertex m n}

theorem monomial_of_not_matching (h : ¬IsMatching μ) : monomial p μ = 0 :=
  indicator_eq_zero fun ν sub => h (ν.2.subset sub)

namespace Rewriting

/-- No matching that contains `μ` without `K` covers all the vertices `v e` by new cells outside `A`. -/
def Blocked (μ K A : Finset (Cell m n)) (v : Cell m n → Vertex m n) : Prop :=
  ∀ ν, IsMatching ν → μ \ K ⊆ ν → ¬∀ e ∈ K, ∃ x ∈ cellsAt (v e) \ insert e A, x ∈ ν

/-- The factor of the relation for the cell `e` is x_e plus this function. -/
def rest (p : ℕ) (A : Finset (Cell m n)) (v : Vertex m n) : Matching m n → ZMod p :=
  ∑ x ∈ cellsAt v ∩ A, monomial p {x} - 1

/-- Modulo its equation, each factor is minus the sum of the other variables at its vertex. The product of these
sums is zero, so the product of the factors is a combination of tests. -/
theorem relation (sub : K ⊆ μ) (disjoint : ∀ e ∈ K, e ∉ A) (incident : ∀ e, e ∈ cellsAt (v e))
    (blocked : Blocked μ K A v) :
    monomial p (μ \ K) * ∏ e ∈ K, (monomial p {e} + rest p A (v e)) ∈ (board p m n).I #μ := by
  let others (e : Cell m n) := ∑ x ∈ cellsAt (v e) \ insert e A, monomial p {x}
  have degree (e) (_ : e ∈ K) : -others e ∈ (board p m n).B 1 := neg_mem (sum_mem fun x _ => monomial_mem (by simp))
  have factor (e) (he : e ∈ K) : monomial p {e} + rest p A (v e) - -others e ∈ (board p m n).I 1 := by
    refine mem_of_eq (neg_mem (unmatched_mem (v e))) ?_
    rw [unmatched, ← sum_inter_add_sum_sdiff (cellsAt (v e)) (insert e A), inter_insert_of_mem (incident e),
      sum_insert fun h => disjoint e he (mem_inter.1 h).2, rest]
    ring
  have zero : monomial p (μ \ K) * ∏ e ∈ K, -others e = 0 := by
    funext ν
    by_cases contains : μ \ K ⊆ ν.1
    · obtain ⟨e, he, uncovered⟩ := not_forall₂.1 (blocked ν.1 ν.2 contains)
      have : others e ν = 0 :=
        (congrFun (sum_monomial sdiff_subset) ν).trans (by rw [indicator_apply, ite_eq_right uncovered])
      rw [Pi.mul_apply, Finset.prod_apply, prod_eq_zero he (by simp [this]), mul_zero, Pi.zero_apply]
    · simp [contains]
  refine mem_of_eq ((board p m n).mul_test (monomial_mem (σ := μ \ K) le_rfl)
    ((board p m n).prod_sub_prod_mem degree factor) ?_) (by rw [mul_sub, zero, sub_zero])
  rw [mul_one, card_sdiff_add_card_eq_card sub]

theorem prod_monomial (σ : Finset (Cell m n)) : ∏ e ∈ σ, monomial p {e} = monomial p σ := by
  simp only [monomial, singleton_subset_iff, prod_indicator]
  rfl

theorem rest_affine (A : Finset (Cell m n)) (v : Vertex m n) : rest p A v ∈ affineIn p (fun x ν => x ∈ ν.1) A := by
  refine sub_mem (sum_mem fun x hx => ?_) one_mem_affineIn
  simp only [monomial, singleton_subset_iff]
  exact indicator_mem_affineIn (event := fun x (ν : Matching m n) => x ∈ ν.1) (mem_coe.2 (mem_inter.1 hx).2)

/-- Expand the product. One term is the monomial of `μ`, and each of the others misses a cell of `K`. -/
theorem solve {M : Submodule (ZMod p) (Matching m n → ZMod p)} (sub : K ⊆ μ) (disjoint : ∀ e ∈ K, e ∉ A)
    (relation : monomial p (μ \ K) * ∏ e ∈ K, (monomial p {e} + rest p A (v e)) ∈ M)
    (others : ∀ σ, μ \ K ⊆ σ → σ ⊆ μ ∪ A → ¬K ⊆ σ → #σ ≤ #μ → monomial p σ ∈ M) : monomial p μ ∈ M := by
  have term (kept) (h : kept ∈ K.powerset.erase K) :
      monomial p (μ \ K ∪ kept) * ∏ e ∈ K \ kept, rest p A (v e) ∈ M := by
    have proper : kept ⊂ K := ssubset_of_subset_of_ne (mem_powerset.1 (mem_of_mem_erase h)) (ne_of_mem_erase h)
    refine mul_prod_mem_of_affineIn (fun e _ => rest_affine A (v e)) fun new inA few => ?_
    refine mem_of_eq (others (μ \ K ∪ kept ∪ new) (subset_union_left.trans subset_union_left) ?_ ?_ ?_)
      (monomial_mul _ new)
    · exact union_subset_union (union_subset sdiff_subset (proper.subset.trans sub)) inA
    · obtain ⟨e, he, dropped⟩ := exists_of_ssubset proper
      exact fun all => disjoint e he (inA e (by simpa [he, dropped] using all he))
    · have := card_sdiff_add_card_eq_card sub
      have := card_sdiff_add_card_eq_card proper.subset
      have := card_union_le (μ \ K) kept
      have := card_union_le (μ \ K ∪ kept) new
      omega
  simp only [prod_add, mul_sum, prod_monomial, ← mul_assoc, monomial_mul] at relation
  rw [← add_sum_erase _ _ (mem_powerset_self K), M.add_mem_iff_left (sum_mem term)] at relation
  simpa [union_eq_left.2 sub] using relation

end Rewriting
end FregeModP
