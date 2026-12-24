import BraidConjugacy.Counting.Records
import BraidConjugacy.Loops.Boundary

/-!
# Few lassos are simple

A lasso follows a loop for a while, goes around the next peg and returns. If it is simple, then no earlier thread passes
between it and the peg. So it turns at a record, and there are few simple lassos. Their number bounds the number of
moves that it takes to make the loop round.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

/-- The loop that follows `x` for `t` letters, goes once around the peg of the next letter, and returns the same way. -/
def lassoAt (x : F) (t : ℕ) : F := mk (x.toWord.take (t + 1)) * (mk (x.toWord.take t))⁻¹

attribute [-simp] inv_mk mul_mk

variable {x : F} {H n s t : ℕ}

/-- A simple loop does not go twice around a peg: the first and the last round would cross. -/
theorem IsLoop.not_repeat (hx : IsLoop n x) (l : Letter) (t : ℕ) :
    ¬(dir (behind x t) = side (opposite l) ∧ dir (ahead x t) = side l) := by
  classical
  let Repeat (t : ℕ) := dir (behind x t) = side (opposite l) ∧ dir (ahead x t) = side l
  have inside {t : ℕ} (h : dir (ahead x t) = side l) : t < x.norm := not_le.1 fun le =>
    side_ne_zero l (by rw [← h, FreeGroup.norm_eq_zero.1 ((norm_ahead x t).trans (by omega)), dir_one])
  have follows {t : ℕ} (h : dir (ahead x t) = side l) :
      Follows ([] ++ [l]) (dir (ahead x (t + 1))) (ahead x t) ∧ dir (behind x (t + 1)) = side (opposite l) := by
    obtain ⟨l', -, -, next, forth, back⟩ := exists_letter (inside h)
    obtain rfl := side_inj.1 (h.symm.trans forth)
    exact ⟨follows_cons.2 ⟨h, by simp only [follows_nil, ahead, behind, next, mul_inv_rev, mul_assoc]⟩, back⟩
  intro h
  -- The first repetition is at the position `s + 1`, and the last one at `u`.
  obtain ⟨_ | s, first, least⟩ : ∃ s, Repeat s ∧ ∀ j < s, ¬Repeat j :=
    have ex : ∃ t, Repeat t := ⟨t, h⟩
    ⟨Nat.find ex, Nat.find_spec ex, fun _ => Nat.find_min ex⟩
  · exact side_ne_zero _ first.1.symm
  obtain ⟨u, last, greatest⟩ := ((Finset.range x.norm).filter Repeat).exists_max_image id
    ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 (inside h.2), h⟩⟩
  replace last := (Finset.mem_filter.1 last).2
  have enter : dir (ahead x s) = side l := by
    obtain ⟨l', -, -, -, forth, back⟩ := exists_letter (Nat.lt_of_succ_lt (inside first.2))
    rw [forth, ← opposite_opposite l', side_inj.1 (back.symm.trans first.1), opposite_opposite]
  have a₁ : dir (behind x s) ≠ side (opposite l) := fun e => least s s.lt_succ_self ⟨e, enter⟩
  have a₂ := enter ▸ dir_behind_ne hx.ne_one s
  have b₁ : dir (ahead x (u + 1)) ≠ side l := fun e => u.not_succ_le_self <|
    greatest (u + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (inside e), (follows last.2).2, e⟩)
  have b₂ := (follows last.2).2 ▸ dir_behind_ne hx.ne_one (u + 1)
  -- The two sides of a peg are adjacent, so the threads at `s` and `u` have to change places along the letter.
  obtain adjacent | adjacent : side (opposite l) = side l + 1 ∨ side l = side (opposite l) + 1 := by
    obtain ⟨i, _ | _⟩ := l <;> simp
  · exact Apart.not_cross_lifts hx.simple (isLift_position x u).symm (isLift_position x s).symm <|
      cross_of_dir (last.2.trans enter.symm)
        ((follows last.2).1.lt (follows enter).1 (by rw [first.2]; unfold SideBefore; omega))
        (by rw [last.1, last.2]; simp only [cyc_def]; omega)
  · exact Apart.not_cross_lifts hx.simple (isLift_position x s).symm (isLift_position x u).symm <|
      cross_of_dir (enter.trans last.2.symm)
        ((follows enter).1.lt (follows last.2).1 (by rw [first.2]; unfold SideBefore; omega))
        (by rw [last.1, enter]; simp only [cyc_def]; omega)

/-- A simple lasso turns at a record, since an earlier thread between it and the peg would cross it. -/
theorem isRecord_of_simple_lasso (hx : IsLoop n x) (lt : t < x.norm) (simple : Simple (lassoAt x t)) :
    IsRecord x 0 t := by
  obtain ⟨l, -, -, next, forth, back⟩ := exists_letter lt
  have a₁ : dir (behind x t) ≠ side (opposite l) := fun e => hx.not_repeat l t ⟨e, forth⟩
  have a₂ := forth ▸ dir_behind_ne hx.ne_one t
  have lasso : lassoAt x t = upTo x t * (mk [l] * behind x t) := by rw [← mul_assoc, ← next]; rfl
  have own : IsLift (lassoAt x t) (behind x t) ((mk [l])⁻¹ * behind x t) := .inr (by simp [lasso, behind, mul_assoc])
  have around := (dir_letter_inv_mul l (behind x t)).2 a₂
  have earlier {s : ℕ} (hs : s < t) (turn : SameTurn x s t) : dir (behind x s * lassoAt x t) = side l := by
    obtain ⟨start, finish⟩ := dir_between_positions (x := x) (Nat.lt_succ_of_lt hs) lt
    rw [← forth, ← turn.2, ← start, show lassoAt x t = upTo x (t + 1) * behind x t from rfl, ← mul_assoc, dir,
      toWord_mul_of_dir fun e => (a₁ (by rw [← e, finish, back])).elim, headSide_append, dir]
    rw [Ne, ← headSide_eq_zero, ← dir, start, turn.2, forth]
    exact side_ne_zero l
  have leftOrRight : Cyc (dir (behind x t)) (side l) (side (opposite l)) ∨
      Cyc (dir (behind x t)) (side (opposite l)) (side l) := by have := side_opposite_ne l; simp only [cyc_def]; omega
  refine ⟨lt.le, leftOrRight.imp (fun order s _ hs turn => ?_) fun order s _ hs turn => ?_⟩
  · exact (lt_or_gt_of_ne (behind_ne hs lt.le)).resolve_left fun h => Apart.not_cross_lifts simple (.inl rfl) own
      (cross_of_dir turn.1 h (by rwa [turn.1, earlier hs turn, around]))
  · exact (lt_or_gt_of_ne (behind_ne hs lt.le)).resolve_right fun h => Apart.not_cross_lifts simple own (.inl rfl)
      (cross_of_dir turn.1.symm h (by rwa [earlier hs turn, around]))

/-- **A small simple loop has polynomially many simple lassos.** -/
theorem card_simple_lassos_le {n H : ℕ} {x : F} (hx : IsLoop n x) (small : Small H x) {T : Finset ℕ}
    (h : ∀ t ∈ T, t < x.norm ∧ Simple (lassoAt x t)) : T.card ≤ (n + H + 2) ^ 40 :=
  (card_records_le hx small (Nat.zero_le _) fun t ht => isRecord_of_simple_lasso hx (h t ht).1 (h t ht).2).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

end BraidConjugacy
