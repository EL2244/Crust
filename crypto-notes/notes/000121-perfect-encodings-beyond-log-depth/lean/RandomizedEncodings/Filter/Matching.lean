import Mathlib

/-!
# Isolated edges

Take two copies of the box of digit vectors `e : S → ℕ` with entries below `q`, and join `e` to `e + μ i` whenever the
addition has no carry. If the vectors `μ i` overlap little, half of the edges share neither end with another edge. Such
edges pick out an identity matrix from the multiplication by the sum of the monomials `μ i`.
-/

noncomputable section

namespace RandomizedEncodings.PowerFilter

open Finset

variable {I S : Type} {q : ℕ}

/-- The edge from `e` to `e + μ i` exists, and no other edge has the same source or the same target. -/
structure IsIsolated (q : ℕ) (μ : I → S → ℕ) (i : I) (e : S → ℕ) : Prop where
  fits : ∀ s, e s + μ i s < q
  source : ∀ i', (∀ s, e s + μ i' s < q) → i' = i
  target : ∀ i', (∀ s, μ i' s ≤ e s + μ i s) → i' = i

/-- The target of an isolated edge is reached from the sources of isolated edges in only one way. -/
theorem IsIsolated.add_eq_iff {μ : I → S → ℕ} {i i' : I} {e e' : S → ℕ} (h : IsIsolated q μ i e)
    (h' : IsIsolated q μ i' e') (k : I) : e' + μ k = e + μ i ↔ k = i ∧ i = i' ∧ e = e' := by
  refine ⟨fun eq => ?_, by rintro ⟨rfl, -, rfl⟩; rfl⟩
  obtain rfl := h.target k fun s => (Nat.le_add_left _ _).trans (congrFun eq s).le
  obtain rfl : e' = e := funext fun s => Nat.add_right_cancel (congrFun eq s)
  exact ⟨rfl, h'.source k h.fits, rfl⟩

variable [Fintype I] [DecidableEq I] [Fintype S]

/-- The number of digit vectors to which both `μ` and `ν` can be added without carry. -/
def overlap (q : ℕ) (μ ν : S → ℕ) : ℕ := ∏ s, (q - max (μ s) (ν s))

theorem exists_isolated (μ : I → S → ℕ) (i : I)
    (h : 4 * ∑ i' ∈ univ.erase i, overlap q (μ i) (μ i') ≤ overlap q (μ i) (μ i)) :
    ∃ E : Finset (S → ℕ), overlap q (μ i) (μ i) ≤ 2 * #E ∧ ∀ e ∈ E, IsIsolated q μ i e := by
  classical
  let sameSource (i' : I) : Finset (S → ℕ) := Fintype.piFinset fun s => range (q - max (μ i s) (μ i' s))
  let sameTarget (i' : I) : Finset (S → ℕ) := Fintype.piFinset fun s => Ico (μ i' s - μ i s) (q - μ i s)
  have card_source (i' : I) : #(sameSource i') = overlap q (μ i) (μ i') := by
    simp only [sameSource, Fintype.card_piFinset, card_range, overlap]
  have card_target (i' : I) : #(sameTarget i') = overlap q (μ i) (μ i') := by
    simp only [sameTarget, Fintype.card_piFinset, Nat.card_Ico, overlap]
    exact prod_congr rfl fun s _ => by omega
  let bad := (univ.erase i).biUnion fun i' => sameSource i' ∪ sameTarget i'
  have card_bad : #bad ≤ 2 * ∑ i' ∈ univ.erase i, overlap q (μ i) (μ i') := by
    rw [mul_sum]
    refine card_biUnion_le.trans (sum_le_sum fun i' _ => (card_union_le _ _).trans ?_)
    rw [card_source, card_target, two_mul]
  refine ⟨sameSource i \ bad, ?_, fun e he => ?_⟩
  · have := le_card_sdiff bad (sameSource i)
    rw [card_source] at this
    omega
  obtain ⟨he, good⟩ := mem_sdiff.1 he
  have fits (s : S) : e s + μ i s < q := by
    have := mem_range.1 (Fintype.mem_piFinset.1 he s)
    omega
  have only (i' : I) (hi' : e ∈ sameSource i' ∪ sameTarget i') : i' = i := by
    by_contra hne
    exact good (mem_biUnion.2 ⟨i', by simpa using hne, hi'⟩)
  refine ⟨fits, fun i' hi' => only i' (mem_union_left _ ?_), fun i' hi' => only i' (mem_union_right _ ?_)⟩
  · exact Fintype.mem_piFinset.2 fun s => mem_range.2 (by have := fits s; have := hi' s; omega)
  · exact Fintype.mem_piFinset.2 fun s => mem_Ico.2 (by have := fits s; have := hi' s; omega)

/-- If the weights fall into `n + 1` ranges of `p` integers, a good share of them lie in one range. -/
theorem exists_range {α : Type} (E : Finset α) (weight : α → ℕ) {n p : ℕ} (hp : 0 < p)
    (h : ∀ x ∈ E, weight x ≤ n * p) :
    ∃ E' ⊆ E, #E ≤ (n + 1) * #E' ∧ ∀ x ∈ E', ∀ x' ∈ E', weight x < weight x' + p := by
  classical
  obtain ⟨t, -, ht⟩ := exists_max_image (range (n + 1)) (fun t => #{x ∈ E | weight x / p = t}) ⟨0, by simp⟩
  refine ⟨{x ∈ E | weight x / p = t}, filter_subset _ _, ?_, fun x hx x' hx' => ?_⟩
  · have := card_le_mul_card_image_of_maps_to (f := fun x => weight x / p) (s := E) (t := range (n + 1))
      (fun x hx => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_of_le_mul (mul_comm n p ▸ h x hx)))) _ ht
    rwa [card_range, mul_comm] at this
  · have e := Nat.div_add_mod (weight x) p
    have e' := Nat.div_add_mod (weight x') p
    have := Nat.mod_lt (weight x) hp
    rw [(mem_filter.1 hx).2] at e
    rw [(mem_filter.1 hx').2] at e'
    omega

end RandomizedEncodings.PowerFilter
