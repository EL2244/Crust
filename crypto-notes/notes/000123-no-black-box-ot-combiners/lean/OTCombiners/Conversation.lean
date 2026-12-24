import OTCombiners.Conversation.Success
import OTCombiners.Conversation.Guessing
/-!
# A conversation is not an OT (Sections 6.3 and 6.5)

This part follows Barak and Mahmoody, and knows nothing about the candidates.

1. `Execution`: the conversation, in which heavy items are published and announcements are made.
2. `Pasting`, `Product`: given the history, the good states have a product form (Lemma 6.5).
3. `Regular`: so if no item is heavy, the views are almost independent (Lemma 6.6).
4. `Accidents`, `Success`: so the states stay good, and the conversation soon ends with no heavy item (Lemma 6.7).
5. `Guessing`: independent views are not an OT.
-/
noncomputable section
namespace OTCombiners.Conversation

variable {Item Val Msg Ann A B : Type} {C : Conversation Item Val Msg Ann A B}
  {Typical : (Item → Val) → Set Item → Prop}

/-- At a final history `σ`, the guesses for the independent views of Lemma 6.6 are almost as good for the true views. -/
theorem Admissible.exists_guesses (hC : C.Admissible) (large : 2 ≤ C.t) (T : ℕ) (bit : A → Bool → Bool)
    (choice : B → Bool) (output : Msg → Bool) (σ : History Item Val Msg Ann) : ∃ (c : Bool) (s : Bool → Bool),
    (3 / 2 - 3 * (4 / (C.t : ℝ) ^ 2)) * C.runs.pr (fun w => (C.state T w).history = σ ∧ C.Over T w) ≤
      C.runs.pr (fun w => (C.state T w).history = σ ∧ c = choice w.1.2) +
      C.runs.pr (fun w => (C.state T w).history = σ ∧ s (!choice w.1.2) = bit w.1.1 (!choice w.1.2)) +
      C.runs.pr (fun w => (C.state T w).history = σ ∧
        output ((C.nextMove (C.state T w) w.1).run w.2) ≠ bit w.1.1 (choice w.1.2)) := by
  rcases (C.runs.pr_nonneg fun w => (C.state T w).history = σ ∧ C.Over T w).eq_or_lt with zero | occurs
  · rw [← zero, mul_zero]
    exact ⟨false, id, add_nonneg (add_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)) (Law.pr_nonneg _ _)⟩
  obtain ⟨w₀, history, ⟨-, light⟩, finished⟩ := Law.exists_of_pr_pos _ occurs
  rw [history] at light finished
  have final : C.runs.pr (fun w => (C.state T w).history = σ ∧ C.Over T w) = C.runs.pr (GoodAt σ <| C.state T ·) :=
    Law.pr_congr _ fun w => and_congr_right fun h => by simp [Over, Ready, IsGood, h, light, finished]
  obtain ⟨α, β, close⟩ := hC.regular large (final ▸ occurs) light
  rw [show C.mover σ = .bob by simp [mover, finished], ← final] at close
  obtain ⟨c, s, three⟩ := independent_not_ot α β (Sum.elim bit default) (·.1.elim default choice) (output ·.2)
  refine ⟨c, s, (mul_le_mul_of_nonneg_right (sub_le_sub_right three _) occurs.le).trans ?_⟩
  have spread (a b c η x : ℝ) : (a + b + c - 3 * η) * x = (a - η) * x + (b - η) * x + (c - η) * x := by ring
  rw [spread]
  refine add_le_add (add_le_add ?_ ?_) ?_ <;> exact (close _).trans (Law.pr_mono _ fun w h => ⟨h.1.1, h.2.2⟩)

/-- **A conversation is not an OT.** At some time `T` the run is almost always successful, and the history gives guesses
for the choice and for the two bits such that Pr[the choice is guessed] + Pr[the other bit is guessed] + Pr[the output
is wrong] is almost `3 / 2`. -/
theorem not_ot (admissible : C.Admissible) (stable : Stable C.values (1 / (C.t : ℝ) ^ 9) Typical)
    (bit : A → Bool → Bool) (choice : B → Bool) (output : Msg → Bool) :
    ∃ T ≤ C.t ^ 7,
      ∃ (guessChoice : History Item Val Msg Ann → Bool) (guessBit : History Item Val Msg Ann → Bool → Bool),
      C.runs.pr (fun w => ¬ C.Successful Typical T w) ≤ 100 / C.t ∧
      3 / 2 - 500 / (C.t : ℝ) ≤
        C.runs.pr (fun w => guessChoice (C.state T w).history = choice w.1.2) +
        C.runs.pr (fun w => guessBit (C.state T w).history (!choice w.1.2) = bit w.1.1 (!choice w.1.2)) +
        C.runs.pr (fun w => output ((C.nextMove (C.state T w) w.1).run w.2) ≠ bit w.1.1 (choice w.1.2)) := by
  rcases (Nat.succ_le_of_lt admissible.pos).eq_or_lt with one | large
  · -- For `t = 1` the bounds say nothing.
    rw [← one]
    exact ⟨0, by simp, default, default, (Law.pr_le_one _ _).trans (by norm_num),
      le_trans (by norm_num) (add_nonneg (add_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)) (Law.pr_nonneg _ _))⟩
  obtain ⟨T, early, success⟩ := admissible.success large stable
  choose guessChoice guessBit guesses using admissible.exists_guesses large T bit choice output
  have one : (1 : ℝ) ≤ C.t := by exact_mod_cast admissible.pos
  have pos : (0 : ℝ) < C.t := by linarith
  refine ⟨T, early.le, guessChoice, guessBit,
    (Law.pr_mono _ fun w h both => h both.1).trans (success.trans (by gcongr; norm_num)), ?_⟩
  calc 3 / 2 - 500 / (C.t : ℝ) ≤ (3 / 2 - 3 * (4 / (C.t : ℝ) ^ 2)) * C.runs.pr (C.Over T) := by
        have ended : C.runs.pr (¬ C.Over T ·) ≤ 13 / C.t := le_trans (Law.pr_mono _ fun _ => mt And.right) success
        have loss : 4 / (C.t : ℝ) ^ 2 * C.runs.pr (C.Over T) ≤ 4 / C.t :=
          (mul_le_of_le_one_right (by positivity) (Law.pr_le_one _ _)).trans
            (div_le_div_of_nonneg_left (by norm_num) pos (le_self_pow₀ one (by omega)))
        rw [Law.pr_not] at ended
        simp only [div_eq_mul_inv _ (C.t : ℝ)] at ended loss ⊢
        linarith [inv_pos.2 pos]
    _ ≤ _ := by
      have split := pr_eq_sum_fibers C.runs fun w => (C.state T w).history
      refine le_trans ?_ (add_le_add (add_le_add (split _).ge (split _).ge) (split _).ge)
      rw [split, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun σ _ => (guesses σ).trans (add_le_add (add_le_add ?_ ?_) le_rfl) <;>
        exact Law.pr_mono _ fun w ⟨same, h⟩ => ⟨same, by rwa [same]⟩

end OTCombiners.Conversation
