import Garbling.Common.Tables
import Shared.Probability.Concentration.Martingale

/-!
# Doob's inequality for a reader of the table

This has no counterpart in the paper, which asks only once which queries are frequent. We ask at every moment at which
the learner may stop, and Doob's inequality lets us do so at no extra cost.
-/

noncomputable section
namespace Garbling.Blind
open Classical

variable {mode : Mode} {s : Finset Query}

/-- What a reader knows about the table `H`: how any choice `H'` of the unread entries would complete it. -/
def completions (read : Table → Finset Query) (H H' : Table) : Table := (read H).piecewise H H'

theorem reads_completions {read : Table → Finset Query} (h : Reads read read) : Reads (completions read) read := by
  refine fun H G agree => ⟨funext fun H' => ?_, (h H G agree).2⟩
  rw [completions, (h H G agree).2]
  exact Finset.piecewise_congr _ agree fun _ _ => rfl

/-- To condition on what has been read is to average over the unread entries. -/
theorem condEx_completions {read : Table → Finset Query} (h : Reads read read) (f : Table → ℝ) {H : Table}
    (possible : H ∈ (tableOn mode s).support) :
    (tableOn mode s).condEx f (completions read) H = (tableOn mode s).ex fun H' => f (completions read H H') := by
  have pos := Law.pr_fiber_pos (completions read) possible
  rw [Law.condEx, Law.ex_cond pos, div_eq_iff pos.ne', Law.pr_eq, ← Law.ex_const_mul,
    ← (reads_completions h).ex_resample fun known G => if known = completions read H then f G else 0]
  refine Law.ex_congr _ fun G => ?_
  split_ifs with same
  · rw [mul_one, ← same]; rfl
  · simp

/-- As more and more of the table is read, the mean of `f` over the unread entries is a martingale. So it is unlikely
ever to rise far above its starting value. -/
theorem pr_ever_large_le {read : ℕ → Table → Finset Query} (reads : ∀ t, Reads (read t) (read t))
    (grows : Monotone read) {f : Table → ℝ} (nonneg : ∀ H, 0 ≤ f H) {τ : ℝ} (pos : 0 < τ) (T : ℕ) :
    ((tableOn mode s).pr fun H => ∃ t ≤ T, τ ≤ (tableOn mode s).ex fun H' => f (completions (read t) H H')) ≤
      (tableOn mode s).ex f / τ := by
  have history : IsHistory fun t => completions (read t) := fun t G H same =>
    (reads_completions (reads t) H G fun q mem => by
      simpa [completions, Finset.piecewise_same, grows t.le_succ H mem] using congrFun₂ same G q).1
  have doob := ((tableOn mode s).martingale_condEx history f T).submartingale.doob
    (fun _ _ _ => Law.ex_nonneg _ _ nonneg) pos
  rw [Law.ex_condEx] at doob
  refine le_trans (Law.pr_mono_support _ fun H possible => ?_) doob
  simp only [condEx_completions (reads _) f possible, imp_self]

end Garbling.Blind
