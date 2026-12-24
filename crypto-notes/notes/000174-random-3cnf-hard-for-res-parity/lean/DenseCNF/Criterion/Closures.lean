import DenseCNF.Spaces
/-!
# A source of closures (Section 8.5)

We are given spaces `V i` with weights `ω i`: the clauses of an expanding formula, or the blocks of a lifted one. To
close a space `X`, we add those `V i` on which it already determines too much.
-/
noncomputable section
namespace DenseCNF
open Finset
variable {E ι : Type} [AddCommGroup E] [Module 𝔽₂ E] (V : ι → Space E) (ω : ι → ℝ)

/-- The paper's `f_X(T)`: by how much the dimension that `T` adds to `X` falls short of its weight. -/
def deficit (X : Space E) (T : Finset ι) : ℝ := ∑ i ∈ T, ω i - dimOver (T.sup V) X

/-- Among the sets of at most `θ` indices, `T` maximizes the deficit. -/
def Maximizes (θ : ℝ) (X : Space E) (T : Finset ι) : Prop :=
  #T ≤ θ ∧ ∀ T' : Finset ι, #T' ≤ θ → deficit V ω X T' ≤ deficit V ω X T

/-- `T` is the paper's `T(X)`: a maximizer with at most `θ / 2` indices, within no larger one. It contains all the
others (`Forced.contains`). The closure of `X` is `X ⊔ T.sup V`. -/
structure Forced (θ : ℝ) (X : Space E) (T : Finset ι) : Prop where
  small : #T ≤ θ / 2
  maximizes : ∀ T' : Finset ι, #T' ≤ θ → deficit V ω X T' ≤ deficit V ω X T
  largest : ∀ T' : Finset ι, #T' ≤ θ → T ⊆ T' → deficit V ω X T ≤ deficit V ω X T' → T' = T

variable {V ω} {θ : ℝ} {X Y : Space E} {T T' : Finset ι}

@[simp] theorem deficit_empty : deficit V ω X ∅ = 0 := by simp [deficit, dimOver]

theorem Maximizes.deficit_nonneg (h : Maximizes V ω θ X T) : 0 ≤ deficit V ω X T := by
  simpa using h.2 ∅ (by simpa using (Nat.cast_nonneg _).trans h.1)

/-- **Lemma 8.8:** the set `T(X)` exists if all maximizers are small. -/
theorem exists_forced [Finite ι] (hθ : 0 ≤ θ) (small : ∀ T, Maximizes V ω θ X T → #T ≤ θ / 2) :
    ∃ T, Forced V ω θ X T := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨T₀, hT₀, best⟩ := exists_max_image {T : Finset ι | #T ≤ θ} (deficit V ω X) ⟨∅, by simpa using hθ⟩
  obtain ⟨T, hT, largest⟩ := exists_max_image {T : Finset ι | #T ≤ θ ∧ deficit V ω X T₀ ≤ deficit V ω X T} card
    ⟨T₀, by simpa using hT₀⟩
  simp only [mem_filter, mem_univ, true_and] at best hT largest
  have maximizes (T' : Finset ι) (h : #T' ≤ θ) := (best T' h).trans hT.2
  exact ⟨T, small T ⟨hT.1, maximizes⟩, maximizes,
    fun T' h sub le => (eq_of_subset_of_card_le sub (largest T' ⟨h, hT.2.trans le⟩)).symm⟩

private theorem card_union_le_of_halves [DecidableEq ι] (h : #T ≤ θ / 2) (h' : #T' ≤ θ / 2) : #(T ∪ T') ≤ θ := by
  have : (#(T ∪ T') : ℝ) ≤ #T + #T' := mod_cast card_union_le T T'
  linarith

theorem Forced.deficit_nonneg (h : Forced V ω θ X T) : 0 ≤ deficit V ω X T :=
  Maximizes.deficit_nonneg ⟨by linarith [h.small, Nat.cast_nonneg (α := ℝ) #T], h.maximizes⟩

variable [Finite E]

private theorem subset_of_maximizes (small : #T ≤ θ / 2)
    (maximizes : ∀ S : Finset ι, #S ≤ θ → deficit V ω X S ≤ deficit V ω X T) (h' : Forced V ω θ Y T')
    (hX : X ≤ Y ⊔ T'.sup V) : T ⊆ T' := by
  classical
  suffices T ∪ T' = T' from union_eq_right.1 this
  refine h'.largest _ (card_union_le_of_halves small h'.small) subset_union_right ?_
  -- Adding `T` to `T'` gains at least as much over `Y` as adding it to `T ∩ T'` gains over `X`.
  have gain := maximizes (T ∩ T') ((Nat.cast_le.2 (card_le_card inter_subset_union)).trans
    (card_union_le_of_halves small h'.small))
  have weights := sum_union_inter (s₁ := T) (s₂ := T') (f := ω)
  have dims : (dimOver (T.sup V) (Y ⊔ T'.sup V) : ℝ) ≤ dimOver (T.sup V) (X ⊔ (T ∩ T').sup V) :=
    Nat.cast_le.2 (dimOver_mono le_rfl (_root_.sup_le hX (le_sup_of_le_right (sup_mono inter_subset_right))))
  simp only [deficit, cast_dimOver, sup_union] at gain dims ⊢
  rw [sup_assoc, sup_assoc, sup_eq_right.2 (sup_mono inter_subset_left), sup_comm (T'.sup V)] at dims
  linarith

/-- **Lemma 8.8:** `T(X)` is the largest maximizer. -/
theorem Forced.contains (h : Forced V ω θ X T) (h' : Maximizes V ω θ X T') (small : #T' ≤ θ / 2) : T' ⊆ T :=
  subset_of_maximizes small h'.2 h le_sup_left

/-- **Lemma 8.8 (a).** -/
theorem Forced.subset (h : Forced V ω θ X T) (h' : Forced V ω θ Y T') (hX : X ≤ Y ⊔ T'.sup V) : T ⊆ T' :=
  subset_of_maximizes h.small h.maximizes h' hX

/-- **Lemma 8.8 (b).** -/
theorem Forced.dim_le (h : Forced V ω θ X T) : dim (X ⊔ T.sup V) ≤ dim X + ∑ i ∈ T, ω i := by
  have := h.deficit_nonneg
  rw [deficit, cast_dimOver] at this
  linarith

/-- **Lemma 8.8 (c):** over the closure, the remaining spaces have dimension to spare. -/
theorem Forced.spare (h : Forced V ω θ X T) (disjoint : Disjoint T' T) (nonempty : T'.Nonempty) (small : #T' ≤ θ / 2) :
    ∑ i ∈ T', ω i < dimOver (T'.sup V) (X ⊔ T.sup V) := by
  classical
  by_contra! le
  have same : T ∪ T' = T := h.largest _ (card_union_le_of_halves h.small small) subset_union_left <| by
    simp only [deficit, cast_dimOver, sup_union, sum_union disjoint.symm, sup_assoc] at le ⊢
    linarith
  obtain ⟨i, hi⟩ := nonempty
  exact disjoint_left.1 disjoint hi (union_eq_left.1 same hi)

end DenseCNF
