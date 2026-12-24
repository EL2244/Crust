import PermutablePRP.Tables.Bijection

/-!
# Moving few dots changes few tables (Lemma 7.7)

Suppose that the dots in the rows `A` are rearranged among their columns `B`. However far apart these are, only the
rectangles that meet both a row of `A` and a column of `B` notice.
-/

noncomputable section
namespace PermutablePRP
open Equiv Finset

variable {N : ℕ} {A B : Finset (Fin N)} {r r' : Rect} {π π' : Perm (Fin N)}

/-- The proper prefixes of the points of `A`. -/
def intervals (A : Finset (Fin N)) : Finset Word := A.biUnion fun x => (prefixes (word x)).toFinset

/-- The paper's `W(A, B)`. -/
def touched (A B : Finset (Fin N)) : Finset Rect := intervals A ×ˢ intervals B

theorem mem_touched : r ∈ touched A B ↔ (∃ x ∈ A, r.1 ∈ prefixes (word x)) ∧ ∃ y ∈ B, r.2 ∈ prefixes (word y) := by
  simp [touched, intervals]

theorem touched_subset : touched A B ⊆ rects N := fun r h => by
  simp only [mem_touched, mem_prefixes, length_word] at h
  exact mem_rects.2 (by grind)

/-- For a swap, this is at most four rectangles of each shape. -/
theorem card_touched_le : #(touched A B) ≤ #A * #B * width N ^ 2 := by
  have le (A : Finset (Fin N)) : #(intervals A) ≤ #A * width N :=
    card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun x _ => (List.toFinset_card_le _).trans (by simp))
  exact (card_product ..).trans_le ((Nat.mul_le_mul (le A) (le B)).trans_eq (by ring))

/-- The set contains the parents of its members, and so all that is needed to draw their tables. -/
theorem mem_touched_of_mem_around {a b : Bool} (h : r ∈ touched A B) (h' : r' ∈ around (a :: r.1) (b :: r.2)) :
    r' ∈ touched A B := by
  obtain ⟨⟨x, hx, hu⟩, y, hy, hv⟩ := mem_touched.1 h
  simp only [mem_around, mem_prefixes_cons] at h'
  exact mem_touched.2 ⟨⟨x, hx, mem_prefixes_of_suffix h'.1 hu⟩, y, hy, mem_prefixes_of_suffix h'.2 hv⟩

/-- The part of a count that comes from the rows `A`. -/
def countIn (A : Finset (Fin N)) (π : Perm (Fin N)) : Counts := fun u v => #{x ∈ A | u <:+ word x ∧ v <:+ word (π x)}

variable (agree : ∀ x ∉ A, π' x = π x)
include agree

/-- The rows `A` have the same columns before and after. -/
theorem image_eq_of_agree : A.image π' = A.image π := by
  refine eq_of_subset_of_card_le (fun y hy => ?_) (by simp [card_image_of_injective _ (Equiv.injective _)])
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  obtain ⟨z, hz⟩ := π.surjective (π' x)
  exact mem_image.2 ⟨z, by_contra fun h => h (π'.injective ((agree z h).trans hz) ▸ hx), hz⟩

/-- Formula (7.3). A count gains the dots that enter its rectangle, and loses those that leave. -/
theorem count_update (u v : Word) : count π' u v + countIn A π u v = count π u v + countIn A π' u v := by
  have split (π : Perm (Fin N)) : count π u v = countIn A π u v + countIn Aᶜ π u v := by
    simp only [count, countIn, card_filter, sum_add_sum_compl]
  have outside : countIn Aᶜ π' u v = countIn Aᶜ π u v :=
    congrArg card (filter_congr fun x hx => by rw [agree x (mem_compl.1 hx)])
  rw [split, split]
  omega

/-- **Lemma 7.7.** The tables outside `W(A, B)` do not change. -/
theorem table_unchanged (outside : r ∉ touched A (A.image π)) :
    tableAt (count π') r = tableAt (count π) r := by
  have none (σ : Perm (Fin N)) (columns : A.image σ = A.image π) (a b : Bool) : countIn A σ (a :: r.1) (b :: r.2) = 0 :=
    card_eq_zero.2 <| filter_eq_empty_iff.2 fun x hx ⟨row, column⟩ => outside <| mem_touched.2
      ⟨⟨x, hx, mem_prefixes_iff_exists.2 ⟨a, row⟩⟩, σ x, columns ▸ mem_image_of_mem σ hx, mem_prefixes_iff_exists.2 ⟨b, column⟩⟩
  have same (a b : Bool) : count π' (a :: r.1) (b :: r.2) = count π (a :: r.1) (b :: r.2) := by
    simpa only [none π rfl, none π' (image_eq_of_agree agree), add_zero] using count_update agree (a :: r.1) (b :: r.2)
  simp only [tableAt, same]

end PermutablePRP
