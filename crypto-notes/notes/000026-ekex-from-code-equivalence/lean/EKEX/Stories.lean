import EKEX.Statements.Stories
import EKEX.Run.Numbers

/-! # Who chose the number?

With equal coins, all numbers in the boxes are one fixed function of a uniform sequence, whichever the coin (`Run.Values`, `Run.Stories`).
The moves carry Alice's opening along (`Run.Openings`), and Bob's test seldom errs (`Run.Verdicts`, `Run.Numbers`). -/

namespace EKEX
open Run Schedule

namespace Parameters
variable {P : Parameters}

theorem committed_eq (alice bob : Secrets P.last) {r : ℕ} (le : r ≤ P.last) (filled : ¬(r = 0 ∧ alice.aliceScript.relays 0)) :
    committed alice bob r = valueIn (P.realScripts alice bob) r := by
  have own (r) (h : ¬alice.aliceScript.relays r) : committed alice bob r = alice.aliceScript.value r := by cases r <;> exact ite_eq_right h
  cases r with
  | zero => exact (own 0 fun h => filled ⟨rfl, h⟩).trans (ite_eq_right fun h => filled ⟨rfl, h⟩).symm
  | succ r => exact if_ctx_congr Iff.rfl (fun h => by rw [own r (alternates alice le h)]; rfl) fun _ => rfl

theorem commitments_hold (alice bob : Fin P.V → Secrets P.last) (r : ℕ) (le : r ≤ P.last) :
    ∀ s ∈ (P.schedule.rounds P.degree (fun i => (alice i).aliceScript) (fun i => (bob i).bobScript) r).support,
      ∀ i, ¬(r = 0 ∧ (alice i).aliceScript.relays 0) → ∃ w, opening (committed (alice i) (bob i) r) w ∈ (s i).offer.2.coset := by
  intro s mem i filled
  erw [P.schedule.rounds_eq P.degree (fun i => P.realScripts (alice i) (bob i)) r
    fun i t lt h => Bool.eq_false_of_ne_true (alternates (alice i) (lt.trans_le le) h)] at mem
  obtain ⟨s, hs, rfl⟩ := Law.mem_support_map.1 mem
  obtain ⟨w, opens⟩ := assemble_opens (fun i => P.realScripts (alice i) (bob i)) i r (by
    cases r
    exacts [fun h _ => filled ⟨rfl, h⟩, alternates (alice i) le]) s hs
  rw [committed_eq _ _ le filled]
  exact ⟨w, congrArg (commit _) opens.symm⟩

theorem answers_hold (S : Schedule) {p : ℕ} [Modulus p] (bob : BobScript p S.marked) (r B v w) (opens : opening v w ∈ Commitment.coset B) :
    ∀ m ∈ (S.reply r bob B).support, ∃ z ∈ m.commitment.coset, (∀ k, z (.inr (.inl k)) = ((bob.turn r).mulVec v + bob.shift r) k) ∧
      ∀ j : Fin _, S.joined r ≤ j → ∃ b, z (.inr (.inr j)) = sign b := by
  have holds (frame z v' w' Y) : ∃ y ∈ (S.replyOf (p := p) r frame z (opening v' w') Y).commitment.coset,
      (∀ k, y (.inr (.inl k)) = v' k) ∧ ∀ j : Fin _, S.joined r ≤ j → ∃ b, y (.inr (.inr j)) = sign b := by
    have own {I : Type} [Coordinates I] (C : Code p I) (y) : y ∈ (commit C y).coset := rfl
    exact ⟨_, own _ _, fun _ => by simp [opening], fun j le => ⟨w' j, by simp [opening, le.not_gt]⟩⟩
  intro m mem
  rw [← show commit B.code (opening v w) = B from opens, S.reply_commit r _ (B.code, opening v w)] at mem
  obtain ⟨a, drawn, rfl⟩ := Law.mem_support_map.1 mem
  obtain ⟨frame, -, masked⟩ := Law.mem_support_bind.1 drawn
  obtain ⟨g, -, rfl⟩ := Law.mem_support_map.1 masked
  simp only [carried_opening, mask_opening]
  exact holds ..

theorem cosets_hold {last n : ℕ} (bob : Secrets last) (B : Commitment 37 (Fin 4 ⊕ Fin n)) (v w) (opens : opening v w ∈ B.coset) (c own)
    (mem : (c, own) ∈ (bobCosets bob B).support) :
    (∃ u w', representative c.code (opening (threePairs (inCosets bob v).1 0 u) w') = c.member false) ∧
      ∃ u w', representative c.code (opening (threePairs 0 (inCosets bob v).2 u) w') = c.member true := by
  rw [← show commit B.code (opening v w) = B from opens, bobCosets_commit] at mem
  obtain ⟨signs, -, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨u, -, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨X, -, same⟩ := Law.mem_support_map.1 mem
  obtain rfl : _ = c := congrArg Prod.fst same
  obtain ⟨_ | _, _⟩ := bob <;> exact ⟨⟨u false, signs false, rfl⟩, u true, signs true, rfl⟩

variable (valid : P.Valid)
include valid

/-- With equal coins, the numbers have a distribution that does not mention the coin. -/
theorem Valid.stories_agree (a : Bool) : (law fun drawn : _ × _ => numbersInBoxes (last := P.last) (a, drawn.1) (a, drawn.2)) =
    law fun N => (fun r : Fin _ => (P.idealScripts N).1.value r, fun r : Fin _ => (P.idealScripts N).1.value r + (P.idealScripts N).2.shift r,
      claim (false, N), claim (true, N)) := by
  conv_rhs => rw [law, ← numbers_uniform a]
  rw [law_prod, Law.bind_map]
  refine Law.bind_congr _ fun A => ?_
  rw [law_map]
  refine law_congr fun B => ?_
  have tells := P.real_tells a A B valid.rounds
  have values (r) (le : r ≤ P.last) : committed (a, A) (a, B) r = (P.idealScripts (numbers a A B)).1.value r := by
    induction r with
    | zero =>
      rw [committed]
      split_ifs with h
      exacts [((P.told_eq a A B le_rfl).trans (ite_eq_right ((P.relays_iff _ _).1 h))).symm, tells.fresh 0 le h]
    | succ r ih =>
      rw [committed, ih (by omega)]
      split_ifs with h
      exacts [(congrArg (· + _) (tells.changed r le)).trans (tells.relayed r le h), tells.fresh _ le h]
  have final := congrFun (P.finalNumbers_eq a A B valid.rounds).1
  refine Prod.ext (funext fun r => values r (by omega)) (Prod.ext (funext fun r => ?_) ?_)
  · simp only [numbersInBoxes, values r r.2.le]
    exact (tells.changed r r.2).trans (congrArg (· + _) (Matrix.one_mulVec _))
  · simp only [← final, ← committed_eq (a, A) (a, B) le_rfl fun h => valid.rounds.ne' h.1]
    cases a <;> rfl

theorem Valid.pr_kept (swap : Bool) (i) :
    ((P.protocol swap).batch.pr fun B => B.kept i ∧ B.alice i = B.bob i) = P.verdicts.mass .hidden + P.verdicts.mass .exposed ∧
    ((P.protocol swap).batch.pr fun B => B.kept i ∧ B.alice i ≠ B.bob i) = P.verdicts.mass .disagreeing := by
  have marginal (E : Bool → Bool → Prop) : ((P.protocol swap).batch.pr fun B => E (B.kept i) (B.bobString i != B.aliceString i)) =
      P.verdicts.pr fun v => E (v ≠ .discarded) (v = .disagreeing) := by
    refine (congrArg (Law.pr · fun y => E (y.2.2.1 i) (y.2.2.2 i)) (valid.batch_eq swap)).trans ?_
    rw [Law.pr_bind]
    refine (Law.ex_congr _ fun a => ?_).trans (Law.ex_const ..)
    rw [← P.planLaw_verdict valid.rounds (a i), Law.pr_map, ← Law.pr_pi_apply (fun i => P.planLaw (a i)) i, Law.pr_bind]
    exact Law.ex_congr _ fun x => Eq.trans (by rfl) (Law.ex_const (P.assemble fun i => .inl (x i)) _)
  constructor
  · rw [Law.mass_def, Law.mass_def, ← Law.pr_or_of_disjoint _ (by simp)]
    refine Eq.trans (Law.pr_congr _ fun B => ?_) ((marginal fun k d => k ∧ ¬d).trans (Law.pr_congr _ fun v => by cases v <;> simp))
    unfold Batch.bobString Batch.aliceString
    cases B.kept i <;> cases B.alice i <;> cases B.bob i <;> decide
  · refine Eq.trans (Law.pr_congr _ fun B => ?_) ((marginal fun _ d => d).trans (Law.pr_congr _ fun v => decide_eq_true_iff))
    unfold Batch.bobString Batch.aliceString
    cases B.kept i <;> cases B.alice i <;> cases B.bob i <;> decide

end Parameters

theorem storiesAgree : StoriesAgree := (eKEX_valid.stories_agree false).trans (eKEX_valid.stories_agree true).symm

theorem boxesHoldNumbers : BoxesHoldNumbers :=
  ⟨Parameters.commitments_hold, fun bob => Parameters.answers_hold eKEX.schedule bob.bobScript, Parameters.cosets_hold⟩

theorem keptRunsAgree : KeptRunsAgree := fun swap i => by
  rw [(eKEX_valid.pr_kept swap i).1, (eKEX_valid.pr_kept swap i).2]
  constructor <;> linarith [eKEX_missed, eKEX_falseAlarm, eKEX.hidden_add_exposed, eKEX.disagreeing_le]

end EKEX
