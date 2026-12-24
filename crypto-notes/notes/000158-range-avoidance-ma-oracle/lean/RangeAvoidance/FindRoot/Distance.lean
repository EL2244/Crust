import RangeAvoidance.Strings

/-!
# Sizes and distances (Sections 3.2 and 9.3)

The distance of a label is the number of bits from its first wrong bit to the end. Arthur cannot see distances, but
he can see the size of a change. His score for a change is its size if it is an improvement, and a fine if it is not.
The change to the right label scores the whole distance. No change scores more, and any that scores as much brings the
label closer.

The paper has Arthur reject if his sample holds a change that is not an improvement. With the fine, one estimate does
the work of its two conditions Improvement and Progress.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

open Classical

variable {N B : ℕ} (G : Str N → Str B) (y : Str B)

/-- The bits from the first difference of `x` and `x'` to the end. -/
def fromDifference (x x' : Str N) : Finset (Fin N) := Finset.univ.filter fun i => ∃ j, j ≤ i ∧ x j ≠ x' j

/-- The size of the change from `x` to `x'`, the `ρ` of Definition 9.3. If `x'` is the first preimage of `y`, this is the
distance of `x`. -/
def changeSize (x x' : Str N) : ℕ := if G x = y then (fromDifference x x').card else N + 1

/-- The new label is a preimage of `y`, and the old one was not, or came later. -/
def Improves (x x' : Str N) : Prop := G x' = y ∧ (G x = y → Before x' x)

/-- Arthur's score for a change. -/
def score (x x' : Str N) : ℝ := if Improves G y x x' then changeSize G y x x' else -(N + 2)

variable {G y} {x x' best : Str N}

theorem mem_fromDifference {i : Fin N} : i ∈ fromDifference x x' ↔ ∃ j, j ≤ i ∧ x j ≠ x' j := by simp [fromDifference]

theorem card_fromDifference_le (x x' : Str N) : (fromDifference x x').card ≤ N :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

theorem changeSize_le : changeSize G y x x' ≤ N + 1 := by
  have := card_fromDifference_le x x'
  unfold changeSize
  split <;> omega

theorem changeSize_self (h : G x = y) : changeSize G y x x = 0 := by simp [changeSize, h, fromDifference]

theorem changeSize_pos (h : x ≠ x') : 0 < changeSize G y x x' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  unfold changeSize
  split
  · exact Finset.card_pos.2 ⟨i, mem_fromDifference.2 ⟨i, le_rfl, hi⟩⟩
  · exact N.succ_pos

theorem abs_score_le : |score G y x x'| ≤ N + 2 := by
  have le : (changeSize G y x x' : ℝ) ≤ N + 1 := by exact_mod_cast changeSize_le
  have := (changeSize G y x x').cast_nonneg (α := ℝ)
  unfold score
  split <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Lemma 9.4(b).** The change to the first preimage scores the whole distance. -/
theorem score_best (hbest : IsFirst (G · = y) best) (ne : x ≠ best) : score G y x best = changeSize G y x best :=
  ite_eq_left ⟨hbest.1, fun h => (hbest.le h).lt_of_ne (lex_injective.ne ne.symm)⟩

/-- A string between `best` and `x` agrees with both up to their first difference, and there with one of them. -/
theorem card_fromDifference_between (low : ¬Before x' best) (high : Before x' x) :
    (fromDifference x' best).card + (fromDifference x x').card < 2 * (fromDifference x best).card := by
  obtain ⟨i, zero, one, agree⟩ := before_iff.1 (show Before best x from (not_lt.1 low).trans_lt high)
  obtain ⟨k, zero', one', agree'⟩ := before_iff.1 high
  have le : i ≤ k := not_lt.1 fun lt => low <| before_iff.2
    ⟨k, zero', (agree k lt).trans one', fun j hj => (agree' j hj).trans (agree j (hj.trans lt)).symm⟩
  have differ : x i ≠ best i := by rw [zero, one]; exact one_ne_zero
  have key {u v : Str N} (h : ∀ j, j < i → u j = v j) : (fromDifference u v).card ≤ (fromDifference x best).card ∧
      (u i = v i → (fromDifference u v).card < (fromDifference x best).card) := by
    have sub : fromDifference u v ⊆ fromDifference x best := fun l hl =>
      let ⟨j, le, ne⟩ := mem_fromDifference.1 hl
      mem_fromDifference.2 ⟨i, (not_lt.1 fun lt => ne (h j lt)).trans le, differ⟩
    refine ⟨Finset.card_le_card sub, fun eq => Finset.card_lt_card ⟨sub, fun back => ?_⟩⟩
    obtain ⟨j, le, ne⟩ := mem_fromDifference.1 (back (mem_fromDifference.2 ⟨i, le_rfl, differ⟩))
    exact ne (le.lt_or_eq.elim (h j) fun same => same ▸ eq)
  have left := key (u := x') (v := best) fun j hj => (agree' j (hj.trans_le le)).trans (agree j hj).symm
  have right := key (u := x) (v := x') fun j hj => (agree' j (hj.trans_le le)).symm
  rcases F2.eq_zero_or_one (x' i) with bit | bit
  · have := left.2 (bit.trans zero.symm); have := right.1; omega
  · have := right.2 (one.trans bit.symm); have := left.1; omega

/-- **Lemma 9.4(a), as one inequality.** The new distance and the score together are less than twice the old distance. -/
theorem distance_add_score_le (hbest : IsFirst (G · = y) best) (x x' : Str N) :
    changeSize G y x' best + score G y x x' + 1 ≤ 2 * changeSize G y x best := by
  unfold score
  split
  · next h =>
    suffices changeSize G y x' best + changeSize G y x x' + 1 ≤ 2 * changeSize G y x best by exact_mod_cast this
    simp only [changeSize, ite_eq_left h.1]
    split
    · next old => exact card_fromDifference_between (hbest.not_before h.1) (h.2 old)
    · have := card_fromDifference_le x' best; omega
  · have le : (changeSize G y x' best : ℝ) ≤ N + 1 := by exact_mod_cast changeSize_le
    linarith [(changeSize G y x best).cast_nonneg (α := ℝ)]

end RangeAvoidance
