import DegreeFalls.Guessing.Event
import DegreeFalls.MinRank.Bidegree

/-!
# A cheap matrix has cheap bidegrees

The inclusion (11.1). Spreading a degree over several kernel vectors only increases the number of columns, so every
multidegree of a Macaulay matrix of cost below `2 ^ θ` has its bidegree in `𝒟(w)`.
-/

namespace DegreeFalls.MinRank
open Finset

variable {K r κ θ : ℕ}

/-- Forgets to which kernel vector an unknown belongs. -/
private def forget : Unknown K r κ → Fin K ⊕ Fin r := Sum.map id Prod.snd

/-- A monomial in one kernel vector can be spread over several, within any multidegree that has room for it. -/
private theorem exists_spread (t : Finset (Fin K ⊕ Fin r)) {d : Multidegree κ} (le : degree bidegree t ≤ toBidegree d) :
    ∃ s : Finset (Unknown K r κ), s.image forget = t ∧ multidegree s ≤ d := by
  induction t using Finset.induction_on generalizing d with
  | empty => exact ⟨∅, rfl, zero_le⟩
  | insert v t hv ih =>
    rw [degree, sum_insert hv, ← degree] at le
    obtain ⟨u, rfl, room⟩ : ∃ u : Unknown K r κ, forget u = v ∧ Unknown.degree u ≤ d := by
      rcases v with x | y
      · exact ⟨.inl x, rfl, (le_self_add.trans le).1, zero_le⟩
      · obtain ⟨j, -, hj⟩ := sum_pos_iff.1 (show 0 < ∑ j, d.2 j from (le_self_add.trans le).2)
        exact ⟨.inr (j, y), rfl, zero_le, update_le_iff.2 ⟨hj, by simp⟩⟩
    obtain ⟨d, rfl⟩ := exists_add_of_le room
    rw [map_add, toBidegree_unknown, show bidegree (forget u) = bidegree u by cases u <;> rfl] at le
    obtain ⟨s, rfl, fits⟩ := ih (le_of_add_le_add_left le)
    refine ⟨insert u s, image_insert _ _ _, ?_⟩
    rw [multidegree, sum_insert fun h => hv (mem_image_of_mem _ h)]
    exact add_le_add le_rfl fits

namespace Subcube
variable (τ : Subcube K r κ)

/-- The coordinates of `x` that are free. -/
def freeX : Finset (Fin K) := {x | .inl x ∉ τ.fixed}

/-- The coordinates that are free in all kernel vectors. -/
def freeY : Finset (Fin r) := {y | ∀ j, .inr (j, y) ∉ τ.fixed}

theorem le_card_free : K + r ≤ #τ.freeX + #τ.freeY + #τ.fixed := by
  have : univ ⊆ τ.freeX.disjSum τ.freeY ∪ τ.fixed.image forget := by
    rintro (x | y) - <;> simp [freeX, freeY, forget] <;> grind
  simpa using (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

variable {τ} {𝒟 : Set (Multidegree κ)}

theorem card_fixed_lt (cost : τ.cost 𝒟 < 2 ^ θ) : #τ.fixed < θ := by
  refine (Nat.pow_lt_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ (Nat.pow_pos ?_)).trans_lt cost)
  split_ifs with linear
  · exact one_pos
  · obtain ⟨s, hs, -⟩ := not_forall₂.1 linear
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨s, hs⟩

/-- **The inclusion (11.1).** -/
theorem toBidegree_mem_cheap (hK : θ < K) (hr : θ < r) (h𝒟 : IsLowerSet 𝒟) (cost : τ.cost 𝒟 < 2 ^ θ) {d : Multidegree κ}
    (hd : d ∈ 𝒟) : toBidegree d ∈ cheap K r θ #τ.fixed := by
  classical
  have few := card_fixed_lt cost
  have free := τ.le_card_free
  have hX : K - #τ.fixed ≤ #τ.freeX := by have := card_finset_fin_le τ.freeY; omega
  have hY : r - #τ.fixed ≤ #τ.freeY := by have := card_finset_fin_le τ.freeX; omega
  -- Every monomial in one kernel vector up to the bidegree of `d` comes from a column.
  have column {t} (sub : t ⊆ τ.freeX.disjSum τ.freeY) (le : degree bidegree t ≤ toBidegree d) :
      ∃ s ∈ τ.columns 𝒟, s.image forget = t := by
    obtain ⟨s, rfl, fits⟩ := exists_spread t le
    refine ⟨s, ⟨disjoint_left.2 fun v hv => ?_, h𝒟 fits hd⟩, rfl⟩
    have := sub (mem_image_of_mem forget hv)
    rcases v with x | ⟨j, y⟩
    · simpa [forget, freeX] using this
    · exact (by simpa [forget, freeY] using this : ∀ j, Sum.inr (j, y) ∉ τ.fixed) j
  rw [Subcube.cost] at cost
  split_ifs at cost with linear
  · obtain ⟨X, subX, cardX⟩ := exists_subset_card_eq (min_le_right (toBidegree d).1 #τ.freeX)
    obtain ⟨Y, subY, cardY⟩ := exists_subset_card_eq (min_le_right (toBidegree d).2 #τ.freeY)
    obtain ⟨s, hs, image⟩ := column (disjSum_mono subX subY) (by simp [Prod.le_def, cardX, cardY])
    have := (card_image_le (f := forget)).trans (linear s hs)
    rw [image, card_disjSum] at this
    exact .inl (by omega)
  · refine .inr (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)) cost)
    refine (Nat.mul_le_mul (monomialsUpTo_mono hX le_rfl) (monomialsUpTo_mono hY le_rfl)).trans ?_
    rw [← card_powerset_filter_bidegree, Set.ncard_eq_toFinset_card']
    refine (card_le_card fun t ht => ?_).trans (card_image_le (f := image forget))
    rw [mem_filter, mem_powerset] at ht
    simpa using column ht.1 (by rw [degree_bidegree]; exact ht.2)

end Subcube
end DegreeFalls.MinRank
