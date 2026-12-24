import Shared.LinearAlgebra.Subspaces
import Shared.LinearAlgebra.Estimates

/-!
# Many rectangles are needed to certify `k` inner products

The pairs of `k × k` matrices over F₂ whose corresponding rows all have inner product 1 are about a fraction 2^(-k) of all
pairs. A rectangle within them is at most a fraction 2^(-k²). This is the count behind Theorem 8.1(b).
-/

namespace Nechiporuk.InnerProducts

open Finset

variable {k : ℕ}

/-- If the inner product is constant on `U × V`, then `U` and `V` lie in cosets of two orthogonal subspaces. -/
theorem card_mul_card_le {U V : Finset (Fin k → ZMod 2)} (h : ∀ u ∈ U, ∀ v ∈ V, u ⬝ᵥ v = 1) : #U * #V ≤ 2 ^ k := by
  classical
  obtain rfl | ⟨u₀, hu₀⟩ := U.eq_empty_or_nonempty
  · simp
  obtain rfl | ⟨v₀, hv₀⟩ := V.eq_empty_or_nonempty
  · simp
  have coset (W : Submodule (ZMod 2) (Fin k → ZMod 2)) (A : Finset _) (a₀) (h : ∀ a ∈ A, a - a₀ ∈ W) :
      #A ≤ 2 ^ Module.finrank (ZMod 2) W := by
    have := Fintype.card_le_of_injective (fun a : A => (⟨a - a₀, h a a.2⟩ : W)) fun a b h => by simpa using h
    rwa [Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at this
  let W := Submodule.span (ZMod 2) ((· - u₀) '' U)
  have orthogonal (v) (hv : v ∈ V) : v - v₀ ∈ W.perp := Submodule.mem_perp.2 fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨u, hu, rfl⟩ := hw; simp [h u hu, h u₀ hu₀, hv, hv₀]
    | zero => exact zero_dotProduct _
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
  refine (Nat.mul_le_mul (coset W U u₀ fun u hu => Submodule.subset_span ⟨u, hu, rfl⟩) (coset _ V v₀ orthogonal)).trans ?_
  rw [← pow_add, W.finrank_add_finrank_perp, Fintype.card_fin]

/-- A non-zero vector has inner product 1 with half of all vectors. -/
theorem two_mul_card_dotProduct_eq_one {u : Fin k → ZMod 2} (hu : u ≠ 0) : 2 * #{v | u ⬝ᵥ v = 1} = 2 ^ k := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  have flips : ∀ a b : ZMod 2, b ≠ 0 → (a = 1 ↔ ¬a + b = 1) := by decide
  have balanced : #{v | u ⬝ᵥ v = 1} = #{v | ¬u ⬝ᵥ v = 1} :=
    card_equiv (Equiv.addRight (Pi.single l 1)) fun v => by simpa using flips _ _ hl
  rw [two_mul]
  nth_rw 2 [balanced]
  simp [card_filter_add_card_filter_not]

/-- The `k × k` matrices over F₂, as lists of rows. -/
abbrev Rows (k : ℕ) := Fin k → Fin k → ZMod 2

/-- The set 𝒯 of the paper. -/
def allOdd (k : ℕ) : Finset (Rows k × Rows k) := {p | ∀ i, p.1 i ⬝ᵥ p.2 i = 1}

theorem card_allOdd (k : ℕ) : (#(allOdd k) : ℝ) = ((2 ^ k - 1) / 2 * 2 ^ k) ^ k := by
  have row : (#{p : (Fin k → ZMod 2) × (Fin k → ZMod 2) | p.1 ⬝ᵥ p.2 = 1} : ℝ) = (2 ^ k - 1) / 2 * 2 ^ k := by
    have each (u : Fin k → ZMod 2) : (#{v | u ⬝ᵥ v = 1} : ℝ) = 2 ^ k / 2 - if u = 0 then 2 ^ k / 2 else 0 := by
      split_ifs with hu
      · simp [hu]
      · have : (2 * #{v | u ⬝ᵥ v = 1} : ℝ) = 2 ^ k := by exact_mod_cast two_mul_card_dotProduct_eq_one hu
        linarith
    rw [card_filter, Fintype.sum_prod_type]
    simp only [← card_filter, Nat.cast_sum, each]
    simp [sum_sub_distrib]
    ring
  rw [← row, ← Nat.cast_pow, ← Fintype.card_piFinset_const, Nat.cast_inj]
  exact card_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm (by simp [allOdd, Equiv.arrowProdEquivProdArrow])

theorem card_rectangle_le {U V : Finset (Rows k)} (h : U ×ˢ V ⊆ allOdd k) : #(U ×ˢ V) ≤ (2 ^ k) ^ k := by
  have by_rows (A : Finset (Rows k)) : #A ≤ ∏ i, #(A.image (· i)) :=
    (card_le_card fun B hB => Fintype.mem_piFinset.2 fun i => mem_image_of_mem (· i) hB).trans_eq (Fintype.card_piFinset _)
  refine (card_product U V).trans_le ((Nat.mul_le_mul (by_rows U) (by_rows V)).trans ?_)
  rw [← prod_mul_distrib, ← Fin.prod_const]
  refine prod_le_prod fun i _ => card_mul_card_le ?_
  simp only [forall_mem_image]
  exact fun B hB C hC => (mem_filter.1 (h (mk_mem_product hB hC))).2 i

/-- The cover number of 𝒯 is at least 2^(k² - k - 1). -/
theorem le_of_cover {N : ℕ} (U V : Fin N → Rows k → Prop) (covers : ∀ B C, (∀ i, B i ⬝ᵥ C i = 1) ↔ ∃ R, U R B ∧ V R C) :
    (2 : ℝ) ^ ((k : ℝ) ^ 2 - k - 1) ≤ N := by
  classical
  have union : allOdd k = univ.biUnion fun R => ({B | U R B} : Finset _) ×ˢ ({C | V R C} : Finset _) := by
    ext p
    simp [allOdd, covers]
  have count : #(allOdd k) ≤ #(univ : Finset (Fin N)) * (2 ^ k) ^ k := by
    rw [union]
    exact card_biUnion_le_card_mul _ _ _ fun R hR => card_rectangle_le fun p hp => union ▸ mem_biUnion.2 ⟨R, hR, hp⟩
  rw [card_fin] at count
  replace count : (#(allOdd k) : ℝ) ≤ N * (2 ^ k) ^ k := by exact_mod_cast count
  rw [card_allOdd, mul_pow] at count
  refine le_trans ?_ (le_of_mul_le_mul_right count (by positivity))
  -- It remains to see that (1 - 2^(-k))^k ≥ 1/2.
  have large : (2 * k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.mul_le_pow (a := 2) (by decide) k
  have half : (k : ℝ) * (1 / 2 ^ k) ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have bernoulli := Real.one_sub_mul_le_one_sub_pow (x := 1 / 2 ^ k)
    ((div_le_self zero_le_one (one_le_pow₀ one_le_two)).trans one_le_two) k
  calc (2 : ℝ) ^ ((k : ℝ) ^ 2 - k - 1) = (2 ^ k / 2) ^ k * (1 / 2) := by
        rw [Real.rpow_sub two_pos, Real.rpow_sub two_pos, sq, Real.rpow_mul zero_le_two, div_pow]
        simp [div_eq_mul_inv]
    _ ≤ (2 ^ k / 2) ^ k * (1 - 1 / 2 ^ k) ^ k := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; field_simp

end Nechiporuk.InnerProducts
