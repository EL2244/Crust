import Garbling.Rejecting.Eve

/-!
# A bad event has probability `O(1 / n)` (Lemma 6.3)

We add up the bounds of `Guess` and `BadEvents` over the `n⁶` actions. For (Intersection) and (Overflow), what matters
is that at most `5n` of these actions are turns or concern a query that the acting party holds.
-/

noncomputable section
namespace Garbling.Rejecting
open Cryptography Classical Finset

variable {σ : Setting} {c : ℝ}

/-- The process has not ended after `n⁶` actions. -/
def Overflow (ω : σ.Sample) : Prop := ∀ t ∈ range (σ.n ^ 6), Occurs Busy t ω

/-- One of the five bad events occurs. -/
def Bad (ω : σ.Sample) : Prop := ¬CollisionFree σ.n ω.1 ∨ (∃ t ∈ range (σ.n ^ 6), BadAt ω t) ∨ Overflow ω

/-- Lemma 6.1, on average. -/
theorem sum_pr_hit_le (N : ℕ) : ∑ t ∈ range N, σ.samples.pr (Occurs Hit t) ≤ 5 * σ.n := by
  refine (sum_le_sum fun t _ => σ.samples.pr_mono (E' := (HitsAt · t)) fun _ h => h.2).trans ?_
  simp only [Law.pr_eq, ← Law.ex_sum]
  exact Law.ex_le_const _ fun ω => by exact_mod_cast sum_hits_le ω N

theorem sum_actions_le {p : ℕ → ℝ} (each : ∀ t, p t ≤ c / (σ.n : ℝ) ^ 7) : ∑ t ∈ range (σ.n ^ 6), p t ≤ c / σ.n := by
  have : (σ.n : ℝ) ≠ 0 := by linarith [σ.one_le_n]
  refine (sum_le_sum fun t _ => each t).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp

theorem sum_pr_guess_le : ∑ t ∈ range (σ.n ^ 6), σ.samples.pr (GuessAt · t) ≤ 2 / σ.n := by
  have one := σ.one_le_n
  refine sum_actions_le fun t => (pr_guessAt_le t).trans ?_
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [pow_le_pow_right₀ one (by omega : 7 ≤ 18), pow_le_pow_right₀ one (by omega : 8 ≤ 18)]

theorem sum_pr_intersection_le : ∑ t ∈ range (σ.n ^ 6), σ.samples.pr (Occurs Intersection t) ≤ 10 / σ.n := by
  have : (σ.n : ℝ) ≠ 0 := by linarith [σ.one_le_n]
  calc _ ≤ 2 * (σ.n * σ.ε) * ∑ t ∈ range (σ.n ^ 6), σ.samples.pr (Occurs Hit t) := by
        rw [mul_sum]; exact sum_le_sum fun t _ => pr_intersection_le t
    _ ≤ 2 * (σ.n * σ.ε) * (5 * σ.n) := mul_le_mul_of_nonneg_left (sum_pr_hit_le _) (by have := σ.ε_pos; positivity)
    _ = 10 / σ.n := by unfold Setting.ε; field_simp; norm_num

theorem sum_pr_wrongParty_le (collision : (σ.samples.pr fun ω => ¬CollisionFree σ.n ω.1) ≤ c / (σ.n : ℝ) ^ 10) :
    ∑ t ∈ range (σ.n ^ 6), σ.samples.pr (Occurs WrongParty t) ≤ 2 * c / σ.n := by
  have : (σ.n : ℝ) ≠ 0 := by linarith [σ.one_le_n]
  refine sum_actions_le fun t => le_of_mul_le_mul_left ?_ (half_pos σ.ε_pos)
  exact ((pr_wrongParty_le t).trans collision).trans_eq (by unfold Setting.ε; field_simp)

theorem pr_overflow_le : σ.samples.pr Overflow ≤ 20 / σ.n := by
  have pos : (0 : ℝ) < σ.n := by linarith [σ.one_le_n]
  refine le_of_mul_le_mul_left ?_ (mul_pos (pow_pos pos 6) σ.η_pos)
  calc _ = ∑ _t ∈ range (σ.n ^ 6), σ.η * σ.samples.pr Overflow := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ t ∈ range (σ.n ^ 6), σ.samples.pr (Occurs Hit t) := sum_le_sum fun t ht =>
        (mul_le_mul_of_nonneg_left (Law.pr_mono _ fun ω h => h t ht) σ.η_pos.le).trans (pr_busy_le t)
    _ ≤ 5 * σ.n := sum_pr_hit_le _
    _ = _ := by unfold Setting.η Setting.ε; field_simp; norm_num

/-- **Lemma 6.3.** -/
theorem pr_bad_le (collision : σ.table.pr (¬CollisionFree σ.n ·) ≤ c / (σ.n : ℝ) ^ 10) (nonneg : 0 ≤ c) :
    σ.samples.pr Bad ≤ (3 * c + 32) / σ.n := by
  have one := σ.one_le_n
  replace collision : (σ.samples.pr fun ω => ¬CollisionFree σ.n ω.1) ≤ c / (σ.n : ℝ) ^ 10 := by
    rwa [← Law.prod_map_fst σ.table (Law.pi σ.C.start)] at collision
  have rare : c / (σ.n : ℝ) ^ 10 ≤ c / σ.n :=
    div_le_div_of_nonneg_left nonneg (by linarith) (le_self_pow₀ one (by omega))
  have actions : (σ.samples.pr fun ω => ∃ t ∈ range (σ.n ^ 6), BadAt ω t) ≤ 2 / σ.n + (10 / σ.n + 2 * c / σ.n) := by
    refine (Law.pr_exists_mem_le _ _ fun t ω => BadAt ω t).trans (le_trans ?_
      (add_le_add sum_pr_guess_le (add_le_add sum_pr_intersection_le (sum_pr_wrongParty_le collision))))
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun t _ => (Law.pr_or_le _ _ _).trans (add_le_add le_rfl (Law.pr_or_le _ _ _))
  exact (Law.pr_or_le _ _ _).trans ((add_le_add (collision.trans rare)
    ((Law.pr_or_le _ _ _).trans (add_le_add actions pr_overflow_le))).trans_eq (by ring))

end Garbling.Rejecting
