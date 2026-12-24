import DenseCNF.Matroids.Rank
/-!
# Rado's theorem on independent transversals
-/
namespace DenseCNF
open Finset Function
variable {ι α : Type} [DecidableEq ι] [DecidableEq α] {r : Finset α → ℕ} {A : ι → Finset α}

/-- Rado's condition: any `j` of the sets have rank at least `j` together. -/
def RadoCondition (r : Finset α → ℕ) (A : ι → Finset α) : Prop := ∀ S : Finset ι, #S ≤ r (S.biUnion A)

/-- Of any two members of a set, one can be spared. -/
theorem RadoCondition.erase (h : RadoCondition r A) (hr : IsRank r) (i : ι) {x y : α} (ne : x ≠ y) :
    RadoCondition r (update A i ((A i).erase x)) ∨ RadoCondition r (update A i ((A i).erase y)) := by
  unfold RadoCondition
  by_contra! fails
  obtain ⟨⟨S, hS⟩, T, hT⟩ := fails
  have involved {S : Finset ι} {B : Finset α} (hS : r (S.biUnion (update A i B)) < #S) : i ∈ S := by
    by_contra hi
    rw [biUnion_congr rfl fun j hj => update_of_ne (ne_of_mem_of_not_mem hj hi) B A] at hS
    exact hS.not_ge (h S)
  set P := S.biUnion (update A i ((A i).erase x))
  set Q := T.biUnion (update A i ((A i).erase y))
  have hiS := involved hS
  have hiT := involved hT
  have union : #(S ∪ T) ≤ r (P ∪ Q) := (h _).trans <| hr.mono <| biUnion_subset.2 fun j hj z hz => by
    simp only [P, Q, mem_union, mem_biUnion, ← exists_or]
    exact ⟨j, by by_cases j = i <;> simp_all; grind⟩
  have inter : #((S ∩ T).erase i) ≤ r (P ∩ Q) := (h _).trans <| hr.mono <| biUnion_subset.2 fun j hj z hz => by
    simp only [P, Q, mem_inter, mem_biUnion]
    exact ⟨⟨j, by simp_all⟩, j, by simp_all⟩
  have := hr.submodular P Q
  have := card_union_add_card_inter S T
  have := card_erase_add_one (mem_inter.2 ⟨hiS, hiT⟩)
  omega

/-- **Rado's theorem,** for a polymatroid. -/
theorem RadoCondition.exists_transversal [Finite ι] (h : RadoCondition r A) (hr : IsRank r) :
    ∃ t : ι → α, (∀ i, t i ∈ A i) ∧ ∀ S : Finset ι, #S ≤ r (S.image t) := by
  have := Fintype.ofFinite ι
  induction hn : ∑ i, #(A i) using Nat.strong_induction_on generalizing A with | _ n ih =>
  choose t ht using fun i => show (A i).Nonempty from
    nonempty_iff_ne_empty.2 fun empty => by simpa [empty, hr.empty] using h {i}
  by_cases! single : ∀ i, ∀ x ∈ A i, x = t i
  · exact ⟨t, ht, fun S => (h S).trans <| hr.mono <| biUnion_subset.2 fun i hi x hx =>
      single i x hx ▸ mem_image_of_mem t hi⟩
  obtain ⟨i, x, hx, ne⟩ := single
  obtain ⟨z, hz, smaller⟩ : ∃ z ∈ A i, RadoCondition r (update A i ((A i).erase z)) :=
    (h.erase hr i ne).elim (⟨x, hx, ·⟩) (⟨t i, ht i, ·⟩)
  have sub (j : ι) : update A i ((A i).erase z) j ⊆ A j := by by_cases e : j = i <;> simp [e, erase_subset]
  obtain ⟨t, mem, independent⟩ := ih _ (hn ▸ sum_lt_sum (fun j _ => card_le_card (sub j))
    ⟨i, mem_univ i, by simpa only [update_self] using card_erase_lt_of_mem hz⟩) smaller rfl
  exact ⟨t, fun j => sub j (mem j), independent⟩

end DenseCNF
