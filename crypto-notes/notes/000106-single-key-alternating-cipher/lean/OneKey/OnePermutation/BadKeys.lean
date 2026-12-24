import OneKey.OnePermutation.GoodKeys
import OneKey.FewKeys

/-!
# Few keys are bad

If sums of round keys are hard to guess, then each link of a word nearly pins down the key, and the count of chains
applies just as it does for independent permutations.
-/

noncomputable section
namespace OneKey.OnePermutation
open Cryptography Equiv Finset

variable {n r q : ℕ} {K : Type} [Fintype K] {γ : K → Fin (r + 1) → Block n}

/-- Each sum of round keys over a member of `𝒮ᵣ` takes each value for at most `n` keys. -/
def RareSums (γ : K → Fin (r + 1) → Block n) : Prop := ∀ (S : LinkSet r) a, #{j | ∑ i ∈ S.val, γ j i = a} ≤ n

theorem RareSums.multiplicity (rare : RareSums γ) (shape : Shape r) (t : ℕ) : Multiplicity ((wordOf γ shape).link t) n :=
  fun v u => (congrArg card (filter_congr fun _ _ => eq_sub_iff_add_eq.symm)).trans_le (rare _ (u - v))

open Classical in
theorem RareSums.card_not_distinct_le (rare : RareSums γ) : #{j | ¬InnerDistinct (γ j)} ≤ Fintype.card (LinkSet r) * n := by
  refine le_trans (card_le_card fun j hj => mem_biUnion.2 ?_) (card_biUnion_le_card_mul univ _ _ fun S _ => rare S 0)
  simp only [mem_filter, mem_univ, true_and, InnerDistinct, not_forall] at hj ⊢
  obtain ⟨a, b, ha, hb, -, -, same, ne⟩ := hj
  exact ⟨⟨{a, b}, insert_nonempty _ _, fun h => by simpa [Ne.symm ha, Ne.symm hb] using h.2.1⟩,
    (sum_pair ne).trans (same ▸ ZModModule.add_self _)⟩

open Classical in
/-- On average over the ideal world, `O(M)` keys are bad (Lemma 12.4). -/
theorem RareSums.ex_card_bad_le (rare : RareSums γ) (hr : 1 ≤ r) (hn : 1 ≤ n) (hq : 1 ≤ q) (hK : Fintype.card K ≤ 2 ^ n)
    {D : QueryAlg (Query Unit (Block n)) (Block n) Bool} (hD : Within D fun _ => q) {base M : ℝ} (hbase : 0 ≤ base)
    (large : loss r n ^ r * q ≤ M) (thin : ∀ ℓ ≤ r, loss r n ^ (ℓ + 1).choose 2 * q ^ (ℓ + 1) / M ^ ℓ * base ^ (ℓ + 1) ≤ M) :
    ((unif (World (Option Unit) (Block n))).ex fun ω => #{j | ¬Good γ (history D ω) base M j}) ≤
      Fintype.card (LinkSet r) * n + wordCount r * (2 * M) := by
  let crowded (ω : World (Option Unit) (Block n)) (p : ℕ × Shape r) : Finset K :=
    {j | loss r n ^ (p.1 + 1).choose 2 * q ^ (p.1 + 1) / M ^ p.1 < (wordOf γ p.2).chains (history D ω) j 0 (p.1 + 1)}
  have cover (ω) : #{j | ¬Good γ (history D ω) base M j} ≤
      Fintype.card (LinkSet r) * n + ∑ p ∈ range (r + 1) ×ˢ univ, #(crowded ω p) := by
    refine le_trans (card_le_card fun j bad => ?_)
      ((card_union_le _ _).trans (Nat.add_le_add rare.card_not_distinct_le card_biUnion_le))
    by_contra neither
    rw [mem_union, not_or] at neither
    refine (mem_filter.1 bad).2 ⟨by simpa using neither.1, fun shape ℓ le =>
      (mul_le_mul_of_nonneg_right (not_lt.1 fun many => neither.2 ?_) (pow_nonneg hbase _)).trans (thin ℓ le)⟩
    exact mem_biUnion.2 ⟨(ℓ, shape), mem_product.2 ⟨mem_range_succ_iff.2 le, mem_univ _⟩, mem_filter.2 ⟨mem_univ _, many⟩⟩
  have few (p) (hp : p ∈ range (r + 1) ×ˢ univ) : ((unif _).ex fun ω => #(crowded ω p)) ≤ 2 * M := by
    have := few_keys_have_many_chains (i := 0) (j := p.1 + 1) hr hn (by simp) hK hD (fun _ => ⟨hq, le_rfl⟩) (wordOf γ p.2)
      (rare.multiplicity p.2) (by omega) (by have := mem_range.1 (mem_product.1 hp).1; omega)
      (fun _ _ _ _ _ => .inl rfl) large
    simpa only [prod_const, Nat.card_Ico, Nat.sub_zero, Nat.add_sub_cancel] using this
  refine (Law.ex_mono _ fun ω => Nat.cast_le.2 (cover ω)).trans ?_
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Law.ex_add, Law.ex_const, Law.ex_sum]
  refine add_le_add le_rfl ((sum_le_sum few).trans_eq ?_)
  rw [sum_const, card_product, card_range, card_univ, nsmul_eq_mul, wordCount]

end OneKey.OnePermutation
