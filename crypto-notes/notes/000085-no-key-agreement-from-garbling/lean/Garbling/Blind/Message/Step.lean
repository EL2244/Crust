import Garbling.Blind.Message.Learning
import Garbling.Blind.Message.Turn
import Garbling.Blind.Powers

/-!
# The message step

Eve can make either party nearly as light as the other, by examining what it is likely to hold (`Examination`,
`Learning`). So she follows a round in three moves, all of which keep the views exactly independent (`Announcement`).

* She learns about the receiver, until it is unlikely to claim any given query, even a deferred one.
* The sender speaks, and is therefore unlikely to touch anything that the receiver holds (`Turn`).
* She learns about the sender.

Each time that she learns, she loses a polynomial factor in the weights, and it is the decoupling step that wins it
back.

The first move is not in the paper, which instead follows the weights of deferred queries through all the decoupling
steps (rule (D4)(ii) and Lemma A.10(e)).
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {S : State σ} {p : Party} {i k b : ℕ} {loss : ℝ}

/-- Eve can bring the weights of one party down to `n ^ 6` times the bound on those of the other. -/
theorem State.Listening.lighten (t : σ.Tuned) (a : ℕ) (ha : a ≤ 382) (h : S.Listening p i (σ.inv (a + 6)))
    (hloss : 0 ≤ loss) (prog : S.board.prog.card ≤ k) (few : k + σ.n ^ 385 ≤ σ.n ^ 396)
    (done : ∀ S' : State σ, S'.Listening p i (σ.inv (a + 6)) → S'.board.prog.card ≤ k + σ.n ^ 385 →
      S'.Light p (σ.inv a) → (∀ q ∈ S'.board.deferred, (S'.law p).pr (S'.board.Claims · q) ≤ σ.ε₅) →
        Wins S' b (loss + S'.Γ / σ.ε₅)) :
    Wins S (σ.n ^ 812 + b) (loss + 3 * σ.inv 2 + S.Γ / σ.ε₅) := by
  refine (h.learn (N := σ.n ^ (a + 3)) (t.inv_pos _).le (t.inv_pos a) (t.inv_pos 4) (t.pow_pos _) hloss
    (Nat.add_le_add prog (t.pow_le (a + 3) 385)) done).mono (Nat.add_le_add_right ?_ b) ?_
  · have := t.pow_pos 396
    have := t.pow_le 396 415
    have := t.Λ_eq
    calc _ ≤ 2 * σ.n ^ 396 * (3 * σ.n ^ 415) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * σ.n ^ 811 := by ring
      _ ≤ _ := by have := t.pow_small 811 812; omega
  · rw [t.guess_eq, t.n_mul_inv (a + 6) (a + 5), mul_add, mul_add, Setting.ε₅]
    have unfinished : σ.n / (σ.inv a * (σ.n ^ (a + 3) : ℕ)) = σ.inv 2 := by
      have : (σ.n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 t.n_pos.ne'
      simp only [Setting.inv]; push_cast; field_simp; ring
    linarith [t.card_mul_inv (a := a + 3) le_rfl (a + 6) 3, t.card_mul_inv (a := a + 3) le_rfl (a + 5) 2,
      t.card_mul_inv (a := a + 3) le_rfl 1800 (1797 - a), t.inv_small (1797 - a) 2, t.inv_small 3 2, t.inv_pos 2]

/-- **The message step.** Eve follows one round. The weights rise from `ε₂` to `ε₃` (Lemma A.10(a)). -/
theorem message (t : σ.Tuned) (ready : S.Ready i k σ.ε₂) (more : i < σ.n)
    (few : k + σ.n ^ 385 + σ.n ^ 385 ≤ σ.n ^ 396) (hloss : 0 ≤ loss)
    (done : ∀ S' : State σ, S'.Ready (i + 1) (k + σ.n ^ 385 + σ.n ^ 385) σ.ε₃ → Wins S' b (loss + S'.Γ / σ.ε₅)) :
    Wins S (σ.n ^ 812 + (σ.n ^ 812 + b)) (loss + 7 * σ.inv 2 + S.Γ / σ.ε₅) := by
  have small := t.inv_pos 2
  -- Eve learns about the receiver.
  refine (State.Listening.lighten (p := (sender i).other) (loss := loss + 4 * σ.inv 2) t 382 le_rfl
    ⟨ready.proper, ready.settled, ready.round, ready.light _⟩ (by linarith) ready.prog (by omega)
    fun S h prog light claims => ?_).mono le_rfl (by linarith)
  -- The sender speaks.
  have lawful := h.proper.board.lawful_turn h.settled
  have turn := leads_turn (p := sender i) (ε := σ.ε₅) h.proper h.settled (h.round ▸ more) (by rw [h.round]) fun q =>
    (_root_.em (q ∈ S.board.deferred)).elim (claims q) fun free =>
      (Law.pr_mono _ fun _ => And.left).trans ((light q free).trans (t.inv_le 382 4))
  refine (turn _ (fun S' => loss + 3 * σ.inv 2 + S'.Γ / σ.ε₅) fun S' mem => ?_).mono (Nat.zero_add _).le ?_
  · -- Eve learns about the sender.
    obtain ⟨w, -, H, board⟩ := State.board_of_announce mem
    refine State.Listening.lighten (p := sender i) (i := i + 1) t 376 (by omega)
      ⟨lawful.proper h.proper mem, (lawful.extends_board h.proper mem).settled,
        by rw [board, Board.length_turn, h.round], lawful.light h.proper mem light⟩
      hloss (by rw [board, Board.turn]; split_ifs <;> exact prog) few
      fun S h prog light _ => done S ⟨h.proper, h.settled, h.round, prog, fun p => ?_⟩
    rcases (sender i).eq_or_other p with rfl | rfl
    exacts [light, h.light.mono (t.inv_le _ 376)]
  · have common := div_le_div_of_nonneg_right (lawful.ex_Γ_le h.proper (sender i)) (t.inv_pos 4).le
    rw [Law.ex_add, Law.ex_const, Law.ex_div_const, ← mul_one_div (σ.n : ℝ), t.guess_eq, Setting.ε₅,
      t.n_mul_inv 1800 1799, t.n_mul_inv 4 3]
    linarith [t.inv_small 1799 2, t.inv_small 3 2]

end Garbling.Blind
