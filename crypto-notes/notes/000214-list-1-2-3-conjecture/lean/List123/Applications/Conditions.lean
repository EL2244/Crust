import List123.Criterion
import List123.Statements

/-!
# The criterion, ready for use

In the applications all the lists have the same number `c` of spare values, and often only some rows of the matrix carry a
condition. This file puts Corollary 4.2(b) and Lemma 4.3 together in that form, so that only a count is left to do.
-/

noncomputable section

open Finset

namespace List123

variable {K ι σ : Type*} [Field K] [Fintype σ]

/-- The number of extra copies of a row that are written for the determinant to take. A form in one variable needs none. -/
def extraCopies (A : Matrix ι σ K) (j : ι) : ℕ := if #(occurring A {j}) = 1 then 0 else 1

theorem extraCopies_le_one (A : Matrix ι σ K) (j : ι) : extraCopies A j ≤ 1 := by
  unfold extraCopies
  split <;> omega

variable [CharZero K] [Fintype ι] (A : Matrix ι σ K) {L : σ → Finset K} {c : ℕ}

/-- Each form avoids a set `F j` of values. The forms that have nothing to avoid are left out of the count. -/
theorem exists_notMem_of_count (F : ι → Finset K) (hL : ∀ i, #(L i) = c + 1)
    (h : ∀ J : Finset ι, (∀ j ∈ J, (F j).Nonempty) → ∑ j ∈ J, (#(F j) + extraCopies A j) ≤ c * #(occurring A J)) :
    ∃ y : σ → K, (∀ i, y i ∈ L i) ∧ ∀ j, A j ⬝ᵥ y ∉ F j := by
  classical
  let A' : Matrix {j // (F j).Nonempty} σ K := A.submatrix Subtype.val id
  have hN (J) : occurring A' J = occurring A (J.map (Function.Embedding.subtype _)) := by
    ext i
    simp only [mem_occurring, mem_map, exists_exists_and_eq_and]
    rfl
  have monomial := hasMonomialDividing_of_count_single A' (fun j => #(F j)) (fun _ => c) (fun j => j.2.card_pos)
    fun J => by
      have := h (J.map (Function.Embedding.subtype _)) fun j => property_of_mem_map_subtype J
      rw [sum_map, ← hN, mul_comm] at this
      refine (sum_le_sum fun j _ => ?_).trans (this.trans (by simp))
      simp only [hN, map_singleton, extraCopies, Function.Embedding.coe_subtype]
      by_cases single : #(occurring A {j.1}) = 1 <;> simp [single]
  obtain ⟨y, hy, hF⟩ := monomial.exists_avoiding L (fun j => F j) (by simp [hL]) fun _ => le_rfl
  exact ⟨y, hy, fun j hj => hF ⟨j, _, hj⟩ hj⟩

/-- The conditions `ℓ_j ≠ α j`, for the rows with the property `P`. One in a single variable needs only one spare value. -/
theorem exists_ne_of_count (P : ι → Prop) (α : ι → K) (hL : ∀ i, #(L i) = c + 1)
    (h : ∀ J : Finset ι, (∀ j ∈ J, P j) → ∑ j ∈ J, (1 + extraCopies A j) ≤ c * #(occurring A J)) :
    ∃ y : σ → K, (∀ i, y i ∈ L i) ∧ ∀ j, P j → A j ⬝ᵥ y ≠ α j := by
  classical
  obtain ⟨y, hy, hF⟩ := exists_notMem_of_count A (fun j => {_x ∈ {α j} | P j}) hL fun J hJ =>
    (sum_le_sum fun j _ => Nat.add_le_add_right (card_filter_le {α j} _) _).trans
      (h J fun j hj => (mem_filter.1 (hJ j hj).choose_spec).2)
  exact ⟨y, hy, fun j hj => by simpa [hj] using hF j⟩

/-- Two spare values for each condition are always enough. -/
theorem exists_ne_of_two_mul_le (P : ι → Prop) (α : ι → K) (hL : ∀ i, #(L i) = c + 1)
    (h : ∀ J : Finset ι, (∀ j ∈ J, P j) → 2 * #J ≤ c * #(occurring A J)) :
    ∃ y : σ → K, (∀ i, y i ∈ L i) ∧ ∀ j, P j → A j ⬝ᵥ y ≠ α j :=
  exists_ne_of_count A P α hL fun J hJ =>
    (sum_le_sum fun j _ => Nat.add_le_add_left (extraCopies_le_one A j) 1).trans (by simpa [mul_comm] using h J hJ)

/-- A condition on two vertices is listed once, with the smaller vertex first, so it may be counted in both orders. -/
theorem sum_add_swap_le {V : Type*} [LinearOrder V] [Fintype V] {J : Finset (V × V)} (hJ : ∀ p ∈ J, p.1 < p.2)
    (g : V × V → ℕ) : ∑ p ∈ J, (g p + g p.swap) ≤ ∑ p, g p := by
  have disjoint : Disjoint J (J.image Prod.swap) := by
    refine disjoint_right.2 fun q hq hq' => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact lt_asymm (hJ p hp) (hJ _ hq')
  rw [sum_add_distrib, ← sum_image (f := g) Prod.swap_injective.injOn, ← sum_union disjoint]
  exact sum_le_sum_of_subset (subset_univ _)

end List123
