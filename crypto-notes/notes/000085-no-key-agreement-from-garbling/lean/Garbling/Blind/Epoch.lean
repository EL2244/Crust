import Garbling.Blind.Message.Step
import Garbling.Blind.Decoupling.Step
import Garbling.Blind.Programming.Step
import Garbling.Blind.Rate

/-!
# One epoch

A message raises the weights from `ε₂` to `ε₃`. Decoupling and programming steps then alternate until the parties are
unlikely to hold any evaluation that is still heavy, and a closing step brings the weights back to `ε₂`. So nothing
grows from one message to the next.

Each theorem is read backwards. Its hypothesis `done` says that Eve wins from every state that may come next, and it
concludes that she wins from the present state, with a larger budget and a larger loss.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {S : State σ} {W : Finset GarbledPair} {i k K b : ℕ} {loss : ℝ}

theorem State.Ready.mono {ε ε' : ℝ} (h : S.Ready i k ε) (le : ε ≤ ε') : S.Ready i k ε' :=
  { h with light := fun p => (h.light p).mono le }

/-- **The closing step** aborts the views that hold an evaluation of `W`. -/
theorem close (t : σ.Tuned) (ready : S.Ready i k σ.ρ) (h : S.Decoupled W σ.ε₁ σ.ε₂) (le : k ≤ K)
    (done : ∀ S' : State σ, S'.Ready i K σ.ε₂ → Wins S' b (loss + S'.Γ / σ.ε₅)) :
    Wins S b (loss + S.Γ / σ.ε₅ + S.holding W) := by
  let bad (_ : Party) (w : View σ) := ∃ e ∈ W, S.board.Holds w (.eval e)
  refine ((leads_abortIf S bad).wins (done _ ⟨ready.proper.abortIf _, ready.settled, ready.round, ready.prog.trans le,
    fun p q free => ?_⟩)).mono (Nat.zero_add _).le ?_
  · cases q with
    | eval e =>
      by_cases mem : e ∈ W
      · exact (State.weight_abortIf.trans (Law.pr_eq_zero _ fun w h => h.1 ⟨e, mem, h.2⟩)).le.trans (t.inv_pos _).le
      · exact State.weight_abortIf_le.trans (h.rest p e mem free)
    | _ =>
      exact State.weight_abortIf_le.trans
        ((h.plain p _ free (Board.plain_of_isPlain (by simp))).trans (t.inv_le 794 388))
  · have : (S.abortIf bad).Γ / σ.ε₅ ≤ S.Γ / σ.ε₅ :=
      div_le_div_of_nonneg_right (State.Γ_abortIf_le bad) (t.inv_pos 4).le
    rw [State.holding]; linarith

/-- **Decoupling and programming in turn,** with at most `j` programming steps. Besides a fixed error for each step, the
loss has three terms. The one in `Φ` is the risk of deferring, the one in `Γ` pays for queries that both parties have
reserved, and the last is for the views that the closing step aborts.

Programming `W` uses up as much slack as the parties hold of `W`. Eve closes as soon as that is less than an equal share
of the slack that remains, which must happen within `j + 1` tries. -/
theorem alternate (t : σ.Tuned) (few : K ≤ σ.n ^ 396) (hloss : 0 ≤ loss)
    (done : ∀ S' : State σ, S'.Ready i K σ.ε₂ → Wins S' b (loss + S'.Γ / σ.ε₅)) (j : ℕ) (le : j ≤ σ.n ^ 3)
    (ready : S.Ready i k σ.ε₄) (room : k + j * σ.n ^ 390 ≤ K) :
    Wins S (σ.n ^ 809 + (j * (σ.n ^ 806 + σ.n ^ 809) + b))
      (loss + (j + 1) * (4 * σ.inv 5) + σ.rate j * S.Φ σ.d σ.ε₄ + S.Γ / σ.ε₅ + 1 / (j + 1) * S.slack) := by
  have small := t.inv_pos 5
  induction j generalizing S k with
  | zero =>
    -- At the last try Eve decouples and closes.
    obtain ⟨μ, leads, next, -, -, common, slack⟩ := decouple t ready (by omega)
    refine (leads b (fun S' => loss + S'.Γ / σ.ε₅ + S'.slack) fun S' mem => ?_).mono (by omega) ?_
    · obtain ⟨ready, W, -, h⟩ := next S' mem
      exact (close t ready h (by omega) done).mono le_rfl
        (by linarith [ready.slackAfter_le h.fresh, State.slackAfter_nonneg (S := S') (W := W)])
    · simp only [Law.ex_add, Law.ex_const, Law.ex_div_const, Setting.rate, Nat.cast_zero, zero_add, div_one]
      linarith [t.div_ε₅_le common 5]
  | succ j ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨μ, leads, next, potential, made, common, slack⟩ := decouple t ready (by omega)
    have rate := t.rate_nonneg j
    have steps : 0 ≤ ((j : ℝ) + 1) * (4 * σ.inv 5) := by positivity
    refine (leads _ (fun S' => loss + (j + 1) * (4 * σ.inv 5) + σ.rate j * (S'.Φ σ.d σ.ε₄ + σ.drift) +
      S'.Γ / σ.ε₅ + 1 / (j + 1 + 1) * S'.slack + 5 / σ.d ^ 2 * S'.Ψ σ.d σ.ε₄ + σ.inv 5) fun S' mem => ?_).mono le_rfl ?_
    · obtain ⟨ready, W, card, h⟩ := next S' mem
      by_cases stop : S'.holding W ≤ 1 / (j + 1 + 1) * S'.slack
      · -- The parties hold little of `W`, so Eve closes.
        have : 0 ≤ σ.rate j * (S'.Φ σ.d σ.ε₄ + σ.drift) := mul_nonneg rate (add_nonneg S'.Φ_nonneg t.drift_nonneg)
        have : 0 ≤ 5 / (σ.d : ℝ) ^ 2 * S'.Ψ σ.d σ.ε₄ := mul_nonneg (by positivity) S'.Ψ_nonneg
        exact (close t ready h (by omega) done).mono (Nat.le_add_left _ _) (by linarith)
      · -- Otherwise she programs `W` and goes on. The share of slack for each remaining try does not grow.
        refine (program t ready h card (add_nonneg hloss steps) rate (by positivity)
          fun S'' ready => ih (by omega) ready (by omega)).mono (by rw [Nat.succ_mul]; omega) ?_
        have : 1 / ((j : ℝ) + 1) * (S'.slack - S'.holding W) ≤ 1 / (j + 1 + 1) * S'.slack :=
          (mul_le_mul_of_nonneg_left (sub_le_sub_left (not_le.1 stop).le _) (by positivity)).trans
            (le_of_eq (by field_simp; ring))
        linarith
    · -- On average the decoupling step does little harm to `Φ`, `Γ` and the slack, and it leaves `Ψ` small.
      have risk := mul_le_mul_of_nonneg_left made (show 0 ≤ 5 / (σ.d : ℝ) ^ 2 by positivity)
      rw [t.risk_eq] at risk
      simp only [Law.ex_add, Law.ex_const, Law.ex_div_const, Law.ex_const_mul, Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left potential rate, t.div_ε₅_le common 5, t.rate_mul_drift (j := j) (by omega),
        mul_le_mul_of_nonneg_right (t.rate_succ (j := j) (by omega)) (S.Φ_nonneg (d := σ.d) (ε := σ.ε₄)),
        mul_le_mul_of_nonneg_left slack (show 0 ≤ 1 / ((j : ℝ) + 1 + 1) by positivity),
        t.inv_small 7 5, t.inv_small 10 5]

/-- **An epoch** takes Eve through one round, at price `n ^ 814` and with loss `O(n ^ (-2))`, and ends with the weights
as small as they were at its start. -/
theorem epoch (t : σ.Tuned) (ready : S.Ready i k σ.ε₂) (more : i < σ.n) (few : k + σ.n ^ 394 ≤ σ.n ^ 396)
    (hloss : 0 ≤ loss) (done : ∀ S' : State σ, S'.Ready (i + 1) (k + σ.n ^ 394) σ.ε₂ → Wins S' b (loss + S'.Γ / σ.ε₅)) :
    Wins S (σ.n ^ 814 + b) (loss + 14 * σ.inv 2 + S.Γ / σ.ε₅) := by
  have small := t.inv_pos 2
  have := t.pow_small 385 394
  refine (message (loss := loss + 7 * σ.inv 2) t ready more (by omega) (by linarith) fun S' ready =>
    (alternate t few hloss done (σ.n ^ 3) le_rfl (ready.mono (ε' := σ.ε₄) (t.inv_le 376 363))
      ?_).mono le_rfl ?_).mono ?_ (by linarith)
  · rw [← pow_add]; have := t.pow_small (3 + 390) 394; omega
  · -- After the message the potential is tiny, because the weights are, and the slack is at most `2n`.
    have potential : S'.Φ σ.d σ.ε₄ ≤ σ.drift / 2 :=
      (S'.Φ_le_of_light ready.proper.board (t.inv_pos 376).le ready.light).trans
        (t.le_half_drift (by rw [t.n_mul_inv 376 375]; linarith [t.inv_small 375 374, t.inv_pos 374]))
    have slack : S'.slack ≤ 2 * σ.n := by
      have each p : ((S'.law p).ex fun w => S'.board.slack w) ≤ σ.n :=
        Law.ex_le_const _ fun w => Nat.cast_le.2 (by unfold Board.slack; split_ifs <;> omega)
      rw [State.slack, Party.sum_eq .alice, two_mul]; exact add_le_add (each _) (each _)
    have share : 1 / (((σ.n ^ 3 : ℕ) : ℝ) + 1) ≤ σ.inv 3 :=
      one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.2 t.n_pos) 3) (by push_cast; linarith)
    have closing :=
      (mul_le_mul_of_nonneg_left slack (by positivity)).trans (mul_le_mul_of_nonneg_right share (by positivity))
    linarith [mul_le_mul_of_nonneg_left potential (t.rate_nonneg (σ.n ^ 3)), t.rate_mul_drift le_rfl,
      t.n_mul_inv 3 2, t.card_mul_inv (a := 3) le_rfl 5 2, t.inv_small 5 2, t.inv_small 7 2]
  · rw [mul_add, ← pow_add, ← pow_add]
    have := t.pow_small 812 814
    have := t.pow_small 809 814
    have := t.pow_small (3 + 806) 814
    have := t.pow_small (3 + 809) 814
    omega

end Garbling.Blind
