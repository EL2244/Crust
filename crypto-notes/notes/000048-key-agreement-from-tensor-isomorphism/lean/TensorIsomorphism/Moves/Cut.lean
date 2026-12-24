import TensorIsomorphism.Moves.Slices

/-!
# Cut removes a slice

Each child of a uniform list is uniform. Bob's choice among them is the only source of bias.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix

section
variable {F : GF} {V : Type} [AddCommGroup V] [Module F V] {k : ℕ}

/-! ## The correct child -/

/-- The part of Bob's sum that involves two slices is a multiple of one of the `q + 1` combinations. -/
theorem smul_combine (a b : F) (A B : V) : (if a = 0 then b else a) • combine (ratio a b) A B = a • A + b • B := by
  by_cases zero : a = 0
  · simp [ratio, combine, zero]
  · simp [ratio, combine, zero, smul_smul, mul_div_cancel₀ b zero]

theorem cut_keeps_sum (two : 2 ≤ k) (x : Fin k → V) (w : Fin k → F) :
    ∑ i, (cut.correct x w ()).2 i • cut.child (cut.correct x w ()).1 x () i = ∑ i, w i • x i := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  calc ∑ i : Fin (k + 1), (if i.val < k then orZero w i else if orZero w k = 0 then orZero w (k + 1) else orZero w k) •
        (if i.val < k then orZero x i
          else combine (ratio (orZero w k) (orZero w (k + 1))) (orZero x k) (orZero x (k + 1)))
    _ = ∑ i : Fin (k + 1 + 1), orZero w i • orZero x i := by
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.is_lt, ite_true, lt_irrefl,
        ite_false, smul_combine, add_assoc]
    _ = ∑ i, w i • x i := by simp only [orZero_val]

/-- **Bob's choice keeps his sum.** -/
theorem cut_steers {P : V → Prop} (two : 2 ≤ k) : (cut : ListMove F k V (k - 1) V).Steers (SumHas P) (SumHas P) := by
  rintro x w ⟨⟩ ⟨nonzero, sum⟩
  refine ⟨fun zero => nonzero (funext fun j => ?_), (cut_keeps_sum two x w).symm.subst (motive := P) sum⟩
  -- The new witness does not depend on the slices, so it also gives the coefficient `w j`.
  have coefficient := cut_keeps_sum two (Pi.single j (1 : F)) w
  rw [show (cut.correct (Pi.single j (1 : F)) w ()).2 = 0 from zero] at coefficient
  simpa [Pi.single_apply] using coefficient.symm

/-! ## The preimage sampler -/

/-- What must be added to a list in order to add `z` to its child `p`. -/
def Cut.lift (p : Ratio F) (z : Fin (k - 1) → V) : Fin k → V := fun j =>
  if j.val < k - 2 then orZero z j else if j.val = (if p = none then k - 1 else k - 2) then orZero z (k - 2) else 0

theorem cut_lifts (p : Ratio F) :
    Move.Lifts (fun x => (cut : ListMove F k V (k - 1) V).child p x ()) fun _ => Cut.lift p where
  adds y z := by
    funext ⟨i, lt⟩
    have entry (x : Fin k → V) (j : ℕ) (h : j < k) := orZero_of_lt x h
    by_cases early : i < k - 2
    · simp [cut, Cut.lift, early, entry _ i (by omega), orZero_of_lt z lt]
    · obtain rfl : i = k - 2 := by omega
      cases p <;> simp [cut, Cut.lift, combine, entry _ (k - 2) (by omega), entry _ (k - 1) (by omega),
        orZero_of_lt z lt, lt.ne, lt.ne', lt.not_gt, add_right_comm]
  undo _ z := by
    funext j
    simp only [Cut.lift, orZero, Pi.neg_apply]
    split_ifs <;> simp only [neg_zero]

end

variable {α : Type} [Coded α] {F : α → GF} {k : α → ℕ}
variable {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (F a) (V a)] [∀ a, Finite (V a)]
  [∀ a, Inhabited (V a)] [∀ a, Coded (V a)] [∀ a, Bits (V a)]

theorem cut_feasible (hV : Slices F V) (hk : PTime enc k) :
    Move.Feasible (fun a => (cut : ListMove (F a) (k a) (V a) (k a - 1) (V a))) fun _ => 0 := by
  have ⟨_, _, _, _, _, _⟩ := hV
  refine hV.feasible_of_lift hV hk ?_ (fun a => cut_lifts (F := F a)) (fun _ x w => cut.correct x w ()) ?_ ?_ ?_ ?_
  all_goals (try dsimp +instances only [cut]); polytime

end TensorIsomorphism
