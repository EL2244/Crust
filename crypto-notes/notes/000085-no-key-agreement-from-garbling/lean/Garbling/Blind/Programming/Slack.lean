import Garbling.Blind.Potentials
import Garbling.Blind.Runs

/-!
# Few programming steps can matter

A list has at most `n` entries. The *slack* of a view is `n` minus the paper's `χ`, the number of programmed queries in
its list. A view that holds an evaluation of `W` loses slack when `W` is programmed. So the parties cannot go on holding
the evaluations that become heavy, and an epoch can be closed. This is the last paragraph of the proof of Lemma A.12.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting} {S : State σ} {B : Board σ} {W : Finset GarbledPair} {w : View σ} {i k : ℕ}

namespace Board

/-- What the view's slack will be once `W` is programmed. -/
def slackAfter (B : Board σ) (W : Finset GarbledPair) (w : View σ) : ℕ :=
  if w.alive then σ.n - ((B.prog ∪ W).filter fun e => .eval e ∈ w.list ∨ e ∈ B.jobs w W).card else 0

theorem slackAfter_empty : B.slackAfter ∅ w = B.slack w := by simp [slackAfter, slack, mem_jobs]

theorem slackAfter_abort : B.slackAfter W w.abort = 0 := ite_eq_right id

theorem slack_runAll_le (H : Table) : (B.program W).slack (B.runAll w W H) ≤ B.slackAfter W w := by
  by_cases alive : w.alive
  · rw [slack, slackAfter, ite_eq_left alive, ite_eq_left (show (B.runAll w W H).alive from alive)]
    refine Nat.sub_le_sub_left (Finset.card_le_card fun e => ?_) _
    simp only [Finset.mem_filter, mem_runAll, program_prog]; grind
  · exact (ite_eq_right alive).le.trans (Nat.zero_le _)

/-- A view that holds an evaluation of `W` uses up some of its slack when `W` is programmed. -/
theorem Allows.slackAfter_le (h : B.Allows w) (settled : B.Settled) (ready : B.Programmable W) :
    B.slackAfter W w + (if ∃ e ∈ W, B.Holds w (.eval e) then 1 else 0) ≤ B.slack w := by
  by_cases alive : w.alive
  case neg => simp [slackAfter, Holds, Owns, alive, h.dead alive]
  rw [slackAfter, slack, ite_eq_left alive, ite_eq_left alive]
  set before := B.prog.filter fun e => .eval e ∈ w.list
  set after := (B.prog ∪ W).filter fun e => .eval e ∈ w.list ∨ e ∈ B.jobs w W
  have more : before ⊆ after := fun e => by simp only [before, after, Finset.mem_filter, Finset.mem_union]; tauto
  split_ifs with held
  case neg => exact Nat.sub_le_sub_left (Finset.card_le_card more) _
  obtain ⟨e, mem, held⟩ := held
  have new : e ∉ before := fun old => (ready e mem).1 (Finset.mem_filter.1 old).1
  -- The evaluation is counted from now on, and the entry by which it is held shows that there was slack to lose.
  obtain ⟨counted, q, listed, other⟩ : e ∈ after ∧ ∃ q ∈ w.list.keys, q ∉ before.image .eval := by
    rcases held.2 with listed | ⟨_, z, ⟨⟩, -, owns⟩ | res
    · exact ⟨by simp [after, mem, listed], _, listed, by simpa using new⟩
    · exact ⟨by simp [after, mem, mem_jobs.2 ⟨mem, z, owns⟩], _, owns.mem, by simp⟩
    · exact absurd (h.reserved_subset res) (settled.not_deferred ready mem)
  have gain : before.card < after.card := Finset.card_lt_card ⟨more, fun all => new (all counted)⟩
  have room := (Finset.card_le_card (Finset.insert_subset (s := before.image .eval) listed
    (Finset.image_subset_iff.2 fun _ mem => (Finset.mem_filter.1 mem).2))).trans h.card_le
  rw [Finset.card_insert_of_notMem other, Finset.card_image_of_injective _ fun _ _ => Query.eval.inj] at room
  omega

end Board

/-- What the expected slack of the two views will be once `W` is programmed. -/
def State.slackAfter (S : State σ) (W : Finset GarbledPair) : ℝ := ∑ p, (S.law p).ex fun w => S.board.slackAfter W w

theorem State.slackAfter_nonneg : 0 ≤ S.slackAfter W :=
  Finset.sum_nonneg fun _ _ => Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _

theorem State.slackAfter_empty : S.slackAfter ∅ = S.slack := by
  simp only [State.slackAfter, Board.slackAfter_empty, State.slack]

/-- Programming `W` lowers the slack by the expected number of parties who hold part of `W`. -/
theorem State.Ready.slackAfter_le {ε : ℝ} (h : S.Ready i k ε) (fresh : S.board.Programmable W) :
    S.slackAfter W + S.holding W ≤ S.slack := by
  simp only [State.slackAfter, State.holding, Law.pr_eq, ← Finset.sum_add_distrib, ← Law.ex_add]
  refine Finset.sum_le_sum fun p _ => Law.ex_mono_support _ fun w mem => ?_
  have := (h.proper.views p w mem).slackAfter_le h.settled fresh
  split_ifs at this ⊢ <;> exact_mod_cast this

end Garbling.Blind
