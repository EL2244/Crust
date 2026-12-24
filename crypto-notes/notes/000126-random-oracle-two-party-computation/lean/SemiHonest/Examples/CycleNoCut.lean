import SemiHonest.Decomposable.Perfect

/-!
# The cycle is not decomposable

This is the first half of Example 8.18. Adjacent cells link each row to the next, and each column to the next, so no first cut is
safe.
-/

namespace SemiHonest.Cycle

variable {N : ℕ}

theorem val_sub (y x : Fin N) : (y - x).val = if x.val ≤ y.val then y.val - x.val else N + y.val - x.val := by
  split_ifs with h
  · exact Fin.coe_sub_iff_le.2 h
  · exact Fin.coe_sub_iff_lt.2 (Nat.lt_of_not_le h)

theorem linked_of_next {Y O : Type} {f : Fin N → Y → O} (h : ∀ x x' : Fin N, x'.val = x.val + 1 → ∃ y, f x y = f x' y) :
    Linked f .univ .univ .univ := by
  refine ⟨subset_rfl, fun S safe x _ x' _ => ?_⟩
  have first (i : ℕ) (lt : i < N) : S ⟨i, lt⟩ ↔ S ⟨0, by omega⟩ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨y, equal⟩ := h ⟨i, by omega⟩ ⟨i + 1, lt⟩ rfl
      exact Iff.trans ⟨safe _ trivial _ trivial y trivial equal.symm, safe _ trivial _ trivial y trivial equal⟩ (ih (by omega))
  exact ((first x x.2).trans (first x' x'.2).symm).1

theorem rows_linked : Linked (@cycle N) .univ .univ .univ := linked_of_next fun x x' next => ⟨x', by
  have one : (x' - x).val = 1 := by rw [val_sub]; grind
  have zero : (x' - x').val = 0 := by rw [val_sub]; grind
  simp only [cycle, one, zero, true_or, or_true, ite_true]⟩

theorem columns_linked (large : 4 ≤ N) : Linked (flip (@cycle N)) .univ .univ .univ := linked_of_next fun y y' next => by
  let x := y - ⟨N / 2, by omega⟩
  have half : (y - x).val = N / 2 := by simp only [x, val_sub]; grind
  have more : (y' - x).val = N / 2 + 1 := by simp only [x, val_sub]; grind
  exact ⟨x, by simp only [flip, cycle, half, more]; grind⟩

theorem not_decomposable (large : 4 ≤ N) : ¬Decomposable (@cycle N) := fun h => by
  obtain ⟨P, perfect, -⟩ := h.exists_perfect
  have := perfect.eq_of_linked (I := fun _ => .univ) (J := fun _ => .univ) (fun _ => rows_linked) (fun _ => columns_linked large)
    ⟨0, by omega⟩ trivial ⟨0, by omega⟩ trivial ⟨1, by omega⟩ trivial
  simp only [cycle, val_sub] at this
  simp at this

end SemiHonest.Cycle
