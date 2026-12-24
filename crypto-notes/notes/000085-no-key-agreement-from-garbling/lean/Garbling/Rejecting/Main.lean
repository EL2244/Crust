import Garbling.Rejecting.Failure
import Garbling.Common.Reduction
import Garbling.Statements

/-!
# The attack on the rejecting oracle (Theorem 5.3)

A garbled circuit is one postponed turn of its garbler. Eve imagines a conversation without `Eval`, in which she asks
the garbler about a garbled pair and is answered in public: with "invalid", or the first time with the output of a run,
or the second time with the circuit. In that conversation the only oracle is a random one and no query is hidden, so the
attack of Barak and Mahmoody applies to it.

* **The conversation.** The parties answer their own evaluations (`Answering`). The garbler's three answers are
  `Board.task`, and each garbling pays in advance for its one turn, so that there is little to do however deeply
  circuits are nested (`Actions`, Lemma 6.1). Eve learns heavy hashes and garblings first, then a shortest heavy
  evaluation, and only then lets a round take place (`State.Allows` in `Process`).
* **The views stay nearly independent** (`Independence`, `Invariants`, `Product`, Lemma 6.2). Hence a party rarely asks
  what the other holds, even in a postponed turn (`Light`), and the bad events are rare (`Guess`, `BadEvents`,
  `Failure`, Lemma 6.3).
* **The conversation is the real one.** Without a bad event the parties answer as the oracle does (`Real`, Lemma 6.4),
  and Eve gets every announcement from `Eval` and `Reveal` (`Eve`).

Here we conclude. In the final state the views are nearly independent, so a fresh view for Alice is as good as hers.
-/

noncomputable section
namespace Garbling.Rejecting
open Cryptography Classical Finset

variable {σ : Setting}

/-- By how much the test `T` prefers Alice's view `a` to a fresh sample from `α`. -/
def State.gap (S : State σ) (T : σ.C.Outcome → Prop) (a b : View σ) : ℝ :=
  (if T (S.board.msgs, σ.C.key a.mem, σ.C.key b.mem) then 1 else 0) -
    (S.law .alice).pr fun a' => T (S.board.msgs, σ.C.key a'.mem, σ.C.key b.mem)

/-- In a final state nothing is heavy, so on average a fresh view for Alice passes any test almost as often as hers. -/
theorem resampling (T : σ.C.Outcome → Prop) (t : ℕ) :
    (σ.samples.ex fun ω => if DisjointAt ω t then
      atTime (fun S a b _ => if S.action = .stop then S.gap T a b - σ.ε else 0) ω t else 0) ≤ 0 := by
  refine transfer (fun _ _ _ _ _ _ => rfl) (fun S sound => ?_) t
  by_cases viable : S.Viable
  swap; · exact (State.mean_eq_zero viable _ _).le
  by_cases stop : S.action = .stop
  swap; · simp [State.mean, stop]
  have allowed := stop ▸ S.allows_action
  rw [State.mean, Law.ex_comm, State.actor, stop]
  refine Law.ex_le_const_support _ fun b hb => ?_
  have apart : 1 - σ.ε / 2 ≤ (S.law .alice).pr (Apart S.HoldsPlain b) :=
    sound.nearly_independent viable allowed.1 .bob b hb
  let passes (a : View σ) := T (S.board.msgs, σ.C.key a.mem, σ.C.key b.mem)
  have gap (a : View σ) : S.gap T a b = (if passes a then 1 else 0) - (S.law .alice).pr passes := rfl
  simp only [ite_true]
  calc _ = (S.law .alice).ex fun a => if Apart S.HoldsPlain a b then S.gap T a b - σ.ε else 0 := rfl
    _ ≤ (S.law .alice).ex fun a => (if passes a then 1 else 0) -
          ((S.law .alice).pr passes + σ.ε) * if Apart S.HoldsPlain b a then 1 else 0 := Law.ex_mono _ fun a => by
      by_cases h : Apart S.HoldsPlain a b
      · rw [ite_eq_left h, ite_eq_left (apart_comm.1 h), gap]; linarith
      · rw [ite_eq_right h, ite_eq_right (mt apart_comm.1 h), mul_zero, sub_zero]; split_ifs <;> norm_num
    _ ≤ 0 := by
      rw [Law.ex_sub, Law.ex_const_mul, ← Law.pr_eq, ← Law.pr_eq]
      have := Law.pr_nonneg (S.law .alice) passes
      have := σ.ε_pos
      nlinarith [Law.pr_le_one (S.law .alice) passes, σ.ε_le_one,
        mul_le_mul_of_nonneg_left apart (by linarith : 0 ≤ (S.law .alice).pr passes + σ.ε)]

/-- Without a bad event, Eve computes a final state with disjoint views, whose messages and keys are the real ones. -/
theorem of_not_bad {ω : σ.Sample} (possible : ω ∈ σ.samples.support) (good : ¬Bad ω) :
    DisjointAt ω (σ.n ^ 6) ∧ (state ω (σ.n ^ 6)).action = .stop ∧
      (follow σ (real ω).1 (σ.n ^ 6)).run (eveOracle σ.F ω.1) = state ω (σ.n ^ 6) ∧
      real ω = ((state ω (σ.n ^ 6)).board.msgs,
        σ.C.key (viewAt ω (σ.n ^ 6) .alice).mem, σ.C.key (viewAt ω (σ.n ^ 6) .bob).mem) := by
  have run {t} (le : t ≤ σ.n ^ 6) := run_follow (t := t) possible (by_contra fun h => good (.inl h))
    fun i hi h => good (.inr (.inl ⟨i, mem_range.2 (by omega), h⟩))
  obtain ⟨inStep, follows⟩ := run le_rfl
  have stop : (state ω (σ.n ^ 6)).action = .stop := by_contra fun busy => good (.inr (.inr fun t ht =>
    ⟨(run (mem_range.1 ht).le).1.disjoint, fun stop => busy (by
      rwa [← Nat.add_sub_cancel' (mem_range.1 ht).le, state_of_stop stop])⟩))
  have ended : (state ω (σ.n ^ 6)).board.Permits .stop := stop ▸ State.permits_action _
  refine ⟨inStep.disjoint, stop, follows, ?_⟩
  rw [← inStep.finish, Board.finish, Nat.sub_eq_zero_of_le ended]
  rfl

/-- The loss is at most `ε` plus twice the probability of a bad event. -/
theorem loss : Close (σ.ε + 2 * σ.samples.pr Bad) (σ.samples.map real)
    (σ.samples.bind fun ω =>
      ((eve σ (real ω).1).run (eveOracle σ.F ω.1)).map fun k => ((real ω).1, k, (real ω).2.2)) := by
  refine close_of_pr_le fun T => sub_le_iff_le_add'.1 (le_trans ?_ (add_le_of_nonpos_left (resampling T (σ.n ^ 6))))
  rw [Law.pr_map, Law.pr_bind, Law.pr_eq, Law.pr_eq _ Bad, ← Law.ex_sub, ← Law.ex_const_mul]
  conv_rhs => arg 2; rw [← Law.ex_const σ.samples σ.ε]
  rw [← Law.ex_add, ← Law.ex_add]
  refine Law.ex_mono_support _ fun ω possible => ?_
  by_cases bad : Bad ω
  · have gap (S : State σ) (a b) : -1 ≤ S.gap T a b := by
      have := Law.pr_le_one (S.law .alice) fun a' => T (S.board.msgs, σ.C.key a'.mem, σ.C.key b.mem)
      unfold State.gap; split_ifs <;> linarith
    refine (sub_le_self _ (Law.pr_nonneg _ _)).trans ?_
    rw [ite_eq_left bad, atTime]
    have := gap (state ω (σ.n ^ 6)) (viewAt ω (σ.n ^ 6) (state ω (σ.n ^ 6)).actor)
      (viewAt ω (σ.n ^ 6) (state ω (σ.n ^ 6)).actor.other)
    split_ifs <;> linarith [σ.ε_pos]
  · obtain ⟨disjoint, stop, follows, outcome⟩ := of_not_bad possible bad
    rw [ite_eq_right bad, ite_eq_left disjoint, atTime, ite_eq_left stop, State.actor, stop, eve, RandAlg.run_after, follows, outcome,
      mul_zero, add_zero, sub_add_cancel]
    exact le_rfl

end Rejecting

open Rejecting in
/-- **Theorem 5.3.** -/
theorem attackOnRejectingOracle : AttackOnRejectingOracle := by
  obtain ⟨c₁, collision⟩ := pr_collision_le
  obtain ⟨c₂, small⟩ := cost_smallQueries
  suffices ∀ F, ∀ n ≥ 1, ∀ C : Conversation n,
      C.Broken .rejecting F ((6 * c₁ + c₂ + 65) * n ^ 7) ((6 * c₁ + c₂ + 65 : ℕ) / n) from
    (allProtocolsBroken_of_conversations (formats := fun _ => True) ⟨_, 1, fun F _ => this F⟩).imp
      fun c h F => h F trivial
  intro F n pos C
  let σ : Setting := ⟨n, C, F, max n ((6 * c₁ + c₂ + 65) * n ^ 7), pos⟩
  refine ⟨σ.L, le_max_left _ _, le_max_right _ _, eve σ, fun tr => ?cost, (loss (σ := σ)).mono ?loss⟩
  case cost =>
    refine RandAlg.CostsAtMost.mono (eve_cost (σ := σ) tr) ?_
    show ∑ q ∈ smallQueries n, q.length + n ^ 6 * (6 * n) ≤ (6 * c₁ + c₂ + 65) * n ^ 7
    nlinarith [small n, Nat.zero_le (c₁ * n ^ 7), Nat.zero_le (n ^ 7)]
  case loss =>
    have one : (1 : ℝ) ≤ n := σ.one_le_n
    have bad : σ.samples.pr Bad ≤ (3 * c₁ + 32) / n := pr_bad_le (σ := σ) (collision _ _ n pos) c₁.cast_nonneg
    have ε : σ.ε ≤ 1 / n := div_le_div_of_nonneg_left zero_le_one (by linarith) (le_self_pow₀ one (by omega))
    have : (0 : ℝ) ≤ c₂ / n := by positivity
    push_cast
    calc _ ≤ 1 / (n : ℝ) + 2 * ((3 * c₁ + 32) / n) + c₂ / n := by linarith
      _ = _ := by ring

end Garbling
