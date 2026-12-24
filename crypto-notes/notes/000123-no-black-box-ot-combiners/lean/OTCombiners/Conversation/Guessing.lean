import Shared.Probability.Basic
/-!
# Independent views are not an OT

This is the calculation of Section 6.5. If the two sides are independent, then Bob's output is no better than the
likelier value of the chosen bit. Either the other bit is almost as easy to guess, or the choice is biased.
-/
noncomputable section
namespace OTCombiners

variable {X Y : Type}

/-- A random bit has a likelier value. -/
theorem exists_likelier (μ : Law X) (f : X → Bool) :
    ∃ g, 1 / 2 ≤ μ.pr (g = f ·) ∧ ∀ v, μ.pr (v = f ·) ≤ μ.pr (g = f ·) := by
  have total : μ.pr (false = f ·) = 1 - μ.pr (true = f ·) :=
    (μ.pr_congr fun x => by cases f x <;> simp).trans (μ.pr_not _)
  rcases le_total (μ.pr (false = f ·)) (μ.pr (true = f ·)) with h | h
  · exact ⟨true, by linarith, fun v => v.casesOn h le_rfl⟩
  · exact ⟨false, by linarith, fun v => v.casesOn le_rfl h⟩

/-- **Independent views are not an OT.** For the likelier values of the choice and of the two bits,
Pr[the choice is guessed] + Pr[the other bit is guessed] + Pr[the output is wrong] is at least `3 / 2`. -/
theorem independent_not_ot (α : Law X) (β : Law Y) (bit : X → Bool → Bool) (choice output : Y → Bool) :
    ∃ (c : Bool) (s : Bool → Bool), 3 / 2 ≤ (α.prod β).pr (fun v => c = choice v.2) +
      (α.prod β).pr (fun v => s (!choice v.2) = bit v.1 (!choice v.2)) +
      (α.prod β).pr (fun v => output v.2 ≠ bit v.1 (choice v.2)) := by
  obtain ⟨c, biased, -⟩ := exists_likelier β choice
  choose s half best using fun j => exists_likelier α (bit · j)
  refine ⟨c, s, ?_⟩
  -- `d` says how much easier to guess the bit is that is usually not chosen.
  obtain ⟨d, hd⟩ : ∃ d, d = α.pr (fun x => s (!c) = bit x (!c)) - α.pr (fun x => s c = bit x c) := ⟨_, rfl⟩
  have low : -(1 / 2) ≤ d := by linarith [half (!c), α.pr_le_one fun x => s c = bit x c]
  simp only [Law.pr_prod', ← Law.ex_add]
  calc (3 / 2 : ℝ) ≤ β.ex fun y => if c = choice y then 2 + d else 1 - d := by
        rw [Law.ex_ite]
        nlinarith only [biased, low]
    _ ≤ _ := β.ex_mono fun y => by
      have wrong := best (choice y) (output y)
      rw [α.pr_not fun x => output y = bit x (choice y)]
      split_ifs with h
      · subst h
        rw [α.pr_eq_one fun _ => rfl]
        linarith
      · rw [α.pr_eq_zero fun _ => h]
        obtain rfl : c = !choice y := by revert h; cases c <;> cases choice y <;> simp
        rw [Bool.not_not] at hd
        linarith

end OTCombiners
