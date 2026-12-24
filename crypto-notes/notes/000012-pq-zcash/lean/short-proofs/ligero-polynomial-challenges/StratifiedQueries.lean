import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! Stratified queries: one uniform query in each of q pairwise disjoint strata.
The pages seeded-polynomial-pin and keccak-layer-tower choose their positions this way. -/
namespace LayeredSumcheck.StratifiedQueries
open Finset

/-- AM-GM, natural-power form. -/
theorem amgm {ι : Type*} [Fintype ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / Fintype.card ι) ^ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · have := Fintype.card_eq_zero_iff.mp h
    simp
  · have hq : (0:ℝ) < Fintype.card ι := by exact_mod_cast h
    have key := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (Fintype.card ι : ℝ)⁻¹) z
      (fun _ _ => by positivity) (by simp [card_univ, mul_inv_cancel₀ hq.ne']) (fun i _ => hz i)
    have h2 : (∏ i, z i ^ (Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι = ∏ i, z i := by
      rw [← prod_pow]
      exact prod_congr rfl fun i _ => Real.rpow_inv_natCast_pow (hz i) h.ne'
    rw [← h2]
    apply pow_le_pow_left₀ (prod_nonneg fun i _ => Real.rpow_nonneg (hz i) _)
    rw [← mul_sum] at key
    rwa [div_eq_inv_mul]

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- Number of query tuples (one per stratum) lying entirely in A is at most (a/q)^q. -/
theorem count_le (D : ι → Finset α) (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (A : Finset α) (a : ℕ) (hA : A.card ≤ a) :
    (((Fintype.piFinset D).filter fun f => ∀ i, f i ∈ A).card : ℝ)
      ≤ ((a : ℝ) / Fintype.card ι) ^ Fintype.card ι := by
  have h1 : ((Fintype.piFinset D).filter fun f => ∀ i, f i ∈ A)
      = Fintype.piFinset fun i => D i ∩ A := by
    ext f; simp [forall_and]
  have h2 : ∑ i, (D i ∩ A).card ≤ a := by
    rw [← card_biUnion]
    · refine le_trans (card_le_card ?_) hA
      intro x hx
      simp only [mem_biUnion, mem_inter] at hx
      obtain ⟨_, _, _, h⟩ := hx
      exact h
    · intro i _ j _ hij
      exact (hD hij).mono inter_subset_left inter_subset_left
  rw [h1, Fintype.card_piFinset]
  push_cast
  refine (amgm (fun i => ((D i ∩ A).card : ℝ)) fun _ => by positivity).trans ?_
  apply pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h2

/-- Unequal strata: pass probability ≤ (a/q)^q / ∏ |D_i|. -/
theorem unequal (D : ι → Finset α) (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (A : Finset α) (a : ℕ) (hA : A.card ≤ a) :
    (((Fintype.piFinset D).filter fun f => ∀ i, f i ∈ A).card : ℝ) / (Fintype.piFinset D).card
      ≤ ((a : ℝ) / Fintype.card ι) ^ Fintype.card ι / ∏ i, ((D i).card : ℝ) := by
  rw [Fintype.card_piFinset]
  push_cast
  exact div_le_div_of_nonneg_right (count_le D hD A a hA) (by positivity)

/-- Strata that are subtrees of heights d_i in a tree of arity b: ≤ (a/q)^q / b^T, T = ∑ d_i. -/
theorem subtrees (D : ι → Finset α) (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (b : ℕ) (d : ι → ℕ) (hd : ∀ i, (D i).card = b ^ d i)
    (A : Finset α) (a : ℕ) (hA : A.card ≤ a) :
    (((Fintype.piFinset D).filter fun f => ∀ i, f i ∈ A).card : ℝ) / (Fintype.piFinset D).card
      ≤ ((a : ℝ) / Fintype.card ι) ^ Fintype.card ι / (b : ℝ) ^ (∑ i, d i) := by
  have := unequal D hD A a hA
  simp only [hd] at this
  push_cast at this
  rwa [prod_pow_eq_pow_sum] at this

/-- Equal strata of size m, n = q m: pass probability ≤ (a/n)^q. -/
theorem equal (D : ι → Finset α) (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (m n : ℕ) (hm : ∀ i, (D i).card = m) (hn : n = Fintype.card ι * m)
    (A : Finset α) (a : ℕ) (hA : A.card ≤ a) :
    (((Fintype.piFinset D).filter fun f => ∀ i, f i ∈ A).card : ℝ) / (Fintype.piFinset D).card
      ≤ ((a : ℝ) / n) ^ Fintype.card ι := by
  have := unequal D hD A a hA
  simp only [hm, prod_const, card_univ] at this
  rw [← div_pow, div_div] at this
  rw [hn]; push_cast; exact this

end LayeredSumcheck.StratifiedQueries
#print axioms LayeredSumcheck.StratifiedQueries.unequal
#print axioms LayeredSumcheck.StratifiedQueries.subtrees
#print axioms LayeredSumcheck.StratifiedQueries.equal
