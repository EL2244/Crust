import Garbling.Blind.Programming.HeavyQueries
import Garbling.Blind.Programming.Posting

/-!
# Publishing what the runs are likely to draw (P2)

The inputs of the programming runs are chosen from the public state, so the runs of both parties might be steered to one
entry. That entry would become heavy, and the views dependent. Eve forestalls this by publishing every entry that the
runs are likely to draw.

The paper repeats this for as long as it takes, and bounds the expected number of publications (in the proof of
Lemma A.12). We stop after a fixed number, and let Eve give up if that was not enough.
-/

noncomputable section
namespace Garbling.Blind.State
open Cryptography Classical

variable {σ : Setting} {S : State σ} {W : Finset GarbledPair} {i k b N : ℕ}

section
variable (S W)

/-- The entries that the runs of the two views draw from the table `H`. -/
def bothDraw (v : Party → View σ) (H : Table) : Finset Query :=
  S.board.draws (v .alice) W H ∪ S.board.draws (v .bob) W H

/-- Eve asks up to `N` queries that the runs would draw with probability above `ε₃`. -/
def preparation (N : ℕ) : QueryAlg Query Answer Entries := learnHeavy σ S.views (S.bothDraw W) σ.ε₃ N ∅

/-- Given the entries `P`, there is still such a query. -/
def DrawsHeavily (P : Entries) : Prop := heavyQuery σ S.views (S.bothDraw W) σ.ε₃ P ≠ none

end

theorem run_preparation (H : Table) : (S.preparation W N).run H = .of H ((S.preparation W N).asked H).toFinset :=
  (run_learnHeavy ..).trans Finmap.empty_union

/-- If Eve has finished, then publishing her answers prepares the state. -/
theorem prepared_posted (t : σ.Tuned) {P : Entries} (finished : ¬S.DrawsHeavily W P) : (S.posted P).Prepared W := by
  refine fun p q => drawChance_posted_le.trans ?_
  by_cases new : q ∈ P
  · simpa [new, Setting.ε₃] using (t.inv_pos _).le
  refine le_trans (Law.ex_mono _ fun H => Law.pr_mono _ fun v mem => ?_)
    (not_lt.1 fun heavy => first_eq_none.1 (not_not.1 finished) q ⟨new, heavy⟩)
  cases p; exacts [Finset.mem_union_left _ mem.2, Finset.mem_union_right _ mem.2]

namespace Poised
variable (h : S.Poised W i k) (t : σ.Tuned)
include h t

/-- Eve asks only what a run could draw: short hashes and garblings that have not been published. -/
theorem of_asked_preparation (H : Table) (q : Query) (asked : q ∈ (S.preparation W N).asked H) :
    q.IsPlain ∧ q.length ≤ σ.n ∧ q ∉ S.board.pub := by
  obtain ⟨v, T, mem⟩ := of_asked_learnHeavy (t.inv_pos _).le asked
  rcases Finset.mem_union.1 mem with mem | mem <;>
    exact ⟨Board.isPlain_of_draws mem, h.ready.length_le mem, (Board.mem_draws.1 mem).2.1⟩

/-- The runs draw at most `2 n` entries, so `n⁹ / ε₃` queries are nearly always enough. -/
theorem pr_drawsHeavily_le (hN : N = σ.n ^ 385) :
    (σ.table.pr fun H => S.DrawsHeavily W ((S.preparation W N).run H)) ≤ 2 * σ.inv 8 := by
  have few v (mem : v ∈ S.views.support) H : (S.bothDraw W v H).card ≤ 2 * σ.n := by
    have each p := (h.proper.allows mem p).card_draws_le (h.once p _ (Law.mem_support_pi.1 mem p)) H
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (each _) (each _)).trans (two_mul _).ge)
  have left : N * σ.ε₃ * (σ.table.pr fun H => S.DrawsHeavily W ((S.preparation W N).run H)) ≤ (2 * σ.n : ℕ) :=
    pr_heavy_left few (t.inv_pos _).le N
  have scale : σ.inv 9 * (N * σ.ε₃) = 1 := by
    rw [mul_left_comm, Setting.ε₃, σ.inv_mul_inv 9 376 385, hN, Nat.cast_pow, t.pow_mul_inv 385 385 0]
    simp [Setting.inv]
  have := mul_le_mul_of_nonneg_left left (t.inv_pos 9).le
  rw [← mul_assoc, scale, one_mul] at this
  rw [← t.n_mul_inv 9 8]; push_cast at this; linarith

/-- On average, the preparation adds only half of the drift to the potential, and nothing to `Γ` or to the slack. -/
theorem ex_loss_posted_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (N : ℕ) :
    (σ.table.ex fun H => (S.posted ((S.preparation W N).run H)).loss a c W) ≤ S.loss a c W + a * (σ.drift / 2) := by
  have potential := h.ex_Φ_posted_le t (reads_run (S.preparation W N)) fun H q mem =>
    (h.of_asked_preparation t H q (List.mem_toFinset.1 mem)).1
  have common := σ.table.ex_le_const fun H => Γ_posted_le (S := S) (P := (S.preparation W N).run H)
  have slack := σ.table.ex_le_const fun H => slackAfter_posted_le (S := S) (P := (S.preparation W N).run H) (W := W)
  simp only [← run_preparation] at potential
  simp only [loss, Law.ex_add, Law.ex_const_mul, Law.ex_div_const, Setting.ε₅]
  linarith [mul_le_mul_of_nonneg_left potential ha, div_le_div_of_nonneg_right common (t.inv_pos 4).le,
    mul_le_mul_of_nonneg_left slack hc]

/-- **(P2).** If Eve wins from the poised states that are prepared, then she wins from every poised state. -/
theorem wins_prepare {base a c : ℝ} (hbase : 0 ≤ base) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (done : ∀ S' : State σ, S'.Poised W i k → S'.Prepared W → Wins S' b (base + S'.loss a c W)) :
    Wins S (σ.n ^ 385 + b) (base + (σ.inv 7 + a * (σ.drift / 2)) + S.loss a c W) := by
  obtain ⟨N, hN⟩ : ∃ N, N = σ.n ^ 385 := ⟨_, rfl⟩
  rw [← hN]
  have leads := h.proper.leads_posted (S.preparation W N) run_preparation (length_asked_learnHeavy N ∅)
    (h.of_asked_preparation t) h.plain
  -- Eve gives up if a heavy query is left, or if she may have stumbled on the circuit of an evaluation in `W`.
  let failed H := S.DrawsHeavily W ((S.preparation W N).run H) ∨ σ.GuessIn W H
  have rare : (σ.table.ex fun H => if failed H then 1 else 0) ≤ 2 * σ.inv 8 + σ.inv 1410 :=
    (σ.table.pr_eq failed).ge.trans <| (Law.pr_or_le _ _ _).trans <| add_le_add (h.pr_drawsHeavily_le t hN) <|
      (σ.pr_guessIn_le W).trans (by rw [t.guess_eq]; exact t.card_mul_inv h.card 1800 1410)
  refine (leads.wins_map (ε := fun H => base + (S.posted ((S.preparation W N).run H)).loss a c W +
    if failed H then 1 else 0) fun H _ => ?_).mono le_rfl ?_
  · split_ifs with fails
    · exact (wins_half _ _).mono le_rfl (by linarith [(S.posted ((S.preparation W N).run H)).loss_nonneg t ha hc W])
    rw [add_zero]
    refine done _ ?_ (prepared_posted t (not_or.1 fails).1)
    rw [run_preparation]
    exact h.posted (fun q mem => (h.of_asked_preparation t H q (List.mem_toFinset.1 mem)).1) (not_or.1 fails).2
  · simp only [Law.ex_add, Law.ex_const, Setting.ε₁]
    linarith [h.ex_loss_posted_le t ha hc N, t.card_mul_inv hN.le 794 409, t.inv_small 409 7, t.inv_small 1410 7,
      t.inv_small 8 7, t.inv_pos 7]

end Poised
end Garbling.Blind.State
