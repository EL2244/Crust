import Shared.Algebra.Groups.WordLength
import Shared.Algebra.Groups.SemidirectProduct
import Shared.Algebra.MvPolynomial.Leading
import Shared.Algebra.Representations.Young.Diagrams

/-! # Word length, wreath products, leading monomials and Young diagrams in Mathlib's terms -/

section
open Subgroup MulAction
variable {G : Type*} [Group G]
namespace Group

/-- Word length gives the distance in Mathlib's Cayley graph. -/
theorem edist_mulCayley (S : Set G) (g h : G) : (SimpleGraph.mulCayley S).edist g h = wordLength S (g⁻¹ * h) := by
  refine le_antisymm (le_iInf₂ fun r mem => ?_) (le_iInf fun p => wordLength_le_iff.2 ?_)
  · obtain ⟨w, hr, hw, e⟩ := mem
    obtain rfl : g * w.prod = h := eq_inv_mul_iff_mul_eq.1 e
    refine le_trans ?_ (Nat.cast_le.2 hr)
    clear hr e
    induction w generalizing g with
    | nil => simp
    | cons x w ih =>
      rw [List.forall_mem_cons] at hw
      rw [List.prod_cons, ← mul_assoc, List.length_cons, Nat.cast_succ, add_comm]
      refine (SimpleGraph.edist_triangle (v := g * x)).trans (add_le_add ?_ (ih _ hw.2))
      rw [SimpleGraph.edist_le_one_iff_adj_or_eq, SimpleGraph.mulCayley_adj, or_iff_not_imp_right]
      exact fun hne => ⟨hne, by simpa using hw.1⟩
  · induction p with
    | nil => simp
    | @cons a b c adj p ih =>
      have step : a⁻¹ * b ∈ wordBall S 1 := ⟨[a⁻¹ * b], by simpa using ((SimpleGraph.mulCayley_adj ..).1 adj).2⟩
      simpa [mul_assoc, add_comm] using mul_mem_wordBall step ih

theorem diameter_eq_ediam (S : Set G) : diameter S = (SimpleGraph.mulCayley S).ediam := by
  simp only [SimpleGraph.ediam_eq_iSup_iSup_edist, edist_mulCayley]
  exact le_antisymm (iSup_le fun g => le_iSup₂_of_le 1 g (by simp)) (iSup₂_le fun _ _ => le_iSup _ _)

end Group
end

section
variable {N G : Type*} [Group N] [Group G]

/-- When `G` acts on itself, this is Mathlib's regular wreath product. -/
def WreathProduct.equivRegular : WreathProduct N G G ≃* N ≀ᵣ G where
  toFun a := ⟨a.left, a.right⟩
  invFun a := ⟨a.left, a.right⟩
  map_mul' _ _ := rfl
end

section
namespace MvPolynomial
variable {σ R : Type*} [CommRing R] {p : MvPolynomial σ R} {s : σ →₀ ℕ}

/-- Each of Mathlib's monomial orders is given by weights, with the same leading monomials. -/
theorem isLeadingMonomial_toSyn_iff (m : MonomialOrder σ) :
    IsLeadingMonomial (fun i => m.toSyn (.single i 1)) p s ↔ p ≠ 0 ∧ m.degree p = s := by
  have e (t : σ →₀ ℕ) : Finsupp.weight (fun i => m.toSyn (.single i 1)) t = m.toSyn t := by
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single i n => rw [Finsupp.weight_single, ← map_nsmul, Finsupp.smul_single_one]
  constructor
  · rintro ⟨h, lt⟩
    have hp : p ≠ 0 := ne_zero_iff.2 ⟨s, h⟩
    exact ⟨hp, by_contra fun ne => (lt _ (m.degree_mem_support hp) ne).not_ge (by rw [e, e]; exact m.le_degree (mem_support_iff.2 h))⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨m.coeff_degree_ne_zero_iff.2 hp, fun t ht ne => by rw [e, e]; exact (m.le_degree ht).lt_of_ne (m.toSyn.injective.ne ne)⟩

end MvPolynomial
end

namespace YoungDiagram
open Finset

theorem sum_rowLens (μ : YoungDiagram) : μ.rowLens.sum = μ.card := by
  rw [YoungDiagram.card, card_eq_sum_card_fiberwise (f := Prod.fst) (t := range (μ.colLen 0))
    fun c hc => mem_range.2 (mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl c.2.zero_le hc))]
  exact sum_congr (s₁ := range (μ.colLen 0)) (f := μ.rowLen) rfl fun i _ => μ.rowLen_eq_card

/-- The diagrams with `n` cells are Mathlib's partitions of `n`, by the lengths of their rows. -/
noncomputable def ofCardEquiv (n : ℕ) : ofCard n ≃ n.Partition :=
  .ofBijective (fun μ => ⟨μ.1.rowLens, μ.1.pos_of_mem_rowLens _, μ.1.sum_rowLens.trans (mem_ofCard.1 μ.2)⟩) <| by
    refine ⟨fun μ ν h => Subtype.ext (equivListRowLens.injective (Subtype.ext ?_)), fun p => ?_⟩
    · exact (Multiset.coe_eq_coe.1 (congrArg Nat.Partition.parts h)).eq_of_sortedGE μ.1.rowLens_sorted ν.1.rowLens_sorted
    · let μ := ofRowLens (p.parts.sort (· ≥ ·)) (p.parts.pairwise_sort _).sortedGE
      have e : (μ.rowLens : Multiset ℕ) = p.parts := by
        rw [rowLens_ofRowLens_eq_self fun x hx => p.parts_pos ((Multiset.mem_sort _).1 hx), Multiset.sort_eq]
      exact ⟨⟨μ, mem_ofCard.2 (by rw [← sum_rowLens, ← Multiset.sum_coe, e, p.parts_sum])⟩, Nat.Partition.ext e⟩

end YoungDiagram
