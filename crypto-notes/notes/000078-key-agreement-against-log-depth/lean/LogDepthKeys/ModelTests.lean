import LogDepthKeys.Statements
import Shared.Complexity.Boolean.Basic
import Shared.Complexity.Circuit.Bool
import Shared.Probability.Basic

/-!
# Tests of the model

The rules of a protocol leave no way to communicate outside the transcript. As usual it follows that the coins which
give one transcript form a rectangle, so that an eavesdropper with no bound on her depth does as well as Bob.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

theorem depth_of_joint_circuit : DepthOfJointCircuit := by
  rintro P depth ⟨time, schedule, fast⟩
  refine Circuit.depthAtMost_iff.2 ⟨fun j => time (.gate j) - 1, fun j => ?_, fun j a i reads => ?_⟩
  · exact (Nat.sub_lt (schedule.gate j).1 one_pos).trans_le (Nat.le_floor (fast _))
  · exact Nat.sub_lt_sub_right (schedule.gate i).1 (reads ▸ (schedule.gate j).2 a)

theorem no_side_channel : NoSideChannel := by
  intro P k r r' coins heard
  let Same (w) : Prop := P.circuit.wire (fun c => r c = 1) w = P.circuit.wire (fun c => r' c = 1) w
  have run_iff (k) : run P.circuit r k = run P.circuit r' k ↔ Same (P.circuit.out k) := by
    simp only [run, Circuit.eval_eq]
    exact (by decide : ∀ a b : Bool, (if a then (1 : F2) else 0) = (if b then 1 else 0) ↔ a = b) _ _
  let Known (w) : Prop := P.owner w = P.owner (P.circuit.out k) ∧ P.turn w ≤ P.turn (P.circuit.out k)
  have wires (w) (hw : Known w) (gates : ∀ j, w = .gate j → Known (.gate j) → Same (.gate j)) : Same w := by
    cases w with
    | input c => exact congrArg (fun b => decide (b = 1)) (coins c hw.1)
    | const b => rfl
    | gate j => exact gates j rfl hw
  refine (run_iff k).2 (wires _ ⟨rfl, le_rfl⟩ fun j _ => ?_)
  refine P.circuit.gate_induction (P := fun j => Known (.gate j) → Same (.gate j)) (fun j ih hj => ?_) j
  refine (P.circuit.value_eq _ j).trans ((congrArg _ (funext fun a => ?_)).trans (P.circuit.value_eq _ j).symm)
  by_cases own : P.party (P.turn (P.circuit.arg j a)) = P.party (P.turn (.gate j))
  · exact wires _ ⟨own.trans hj.1, (P.reads_past j a).trans hj.2⟩ (ih a)
  · -- A wire of the other party is in the transcript, and belongs to an earlier turn.
    obtain ⟨i, hi⟩ := (P.reads_known j a).resolve_left own
    have earlier := (P.reads_past j a).lt_of_ne fun h => own (congrArg _ h)
    rw [hi] at earlier ⊢
    exact (run_iff _).1 (heard i (earlier.trans_le hj.2))

namespace Protocol

variable (P : Protocol) {r r' : Str P.coins}

/-- Alice's coins are taken from `r`, and Bob's from `r'`. -/
def mix (r r' : Str P.coins) : Str P.coins := fun c => if P.owner (.input c) = .alice then r c else r' c

theorem mix_mix (r r' : Str P.coins) : P.mix (P.mix r r') (P.mix r' r) = r := by
  funext c
  simp only [mix]
  split_ifs <;> rfl

theorem run_mix (h : P.transcript r = P.transcript r') (k : Fin P.length ⊕ Party) :
    run P.circuit (P.mix r r') k = run P.circuit (if P.owner (P.circuit.out k) = .alice then r else r') k := by
  induction ht : P.turn (P.circuit.out k) using Nat.strong_induction_on generalizing k with
  | _ t ih =>
    subst ht
    have either (c : Prop) [Decidable c] : P.transcript (if c then r else r') = P.transcript r := by
      split_ifs
      exacts [rfl, h.symm]
    refine no_side_channel P k _ _ (fun c hc => ?_) fun i hi => ?_
    · rw [mix, hc]
      split_ifs <;> rfl
    · exact (ih _ hi (.inl i) rfl).trans (congrFun ((either _).trans (either _).symm) i)

/-- The coins that give one transcript form a rectangle. -/
theorem rectangle (h : P.transcript r = P.transcript r') : P.transcript (P.mix r r') = P.transcript r ∧
    P.output .alice (P.mix r r') = P.output .alice r ∧ P.output .bob (P.mix r r') = P.output .bob r' := by
  refine ⟨funext fun i => (P.run_mix h _).trans ?_, ?_⟩
  · split_ifs
    exacts [rfl, congrFun h.symm i]
  · simp [output, owner, P.run_mix h, P.own_output]

/-- The coins that give the transcript `t` and the outputs `a` and `b`. -/
def cell (t : Str P.length) (a b : F2) : Finset (Str P.coins) :=
  {r | P.transcript r = t ∧ P.output .alice r = a ∧ P.output .bob r = b}

/-- Given the transcript, the two outputs are not positively correlated. -/
theorem card_cell_mul_le (t : Str P.length) :
    #(P.cell t 0 0) * #(P.cell t 1 1) ≤ #(P.cell t 0 1) * #(P.cell t 1 0) := by
  rw [← card_product, ← card_product]
  refine card_le_card_of_injOn (fun p => (P.mix p.1 p.2, P.mix p.2 p.1)) (fun p hp => ?_) fun p _ q _ h => ?_
  · simp only [mem_coe, mem_product, cell, mem_filter, mem_univ, true_and] at hp ⊢
    have same := hp.1.1.trans hp.2.1.symm
    simp only [P.rectangle same, P.rectangle same.symm, hp, and_self]
  · simpa only [mix_mix] using congrArg (fun p : _ × _ => (P.mix p.1 p.2, P.mix p.2 p.1)) h

theorem card_eq_sum_cell (Q : Str P.length → F2 → F2 → Prop) [∀ t a b, Decidable (Q t a b)] :
    #{r | Q (P.transcript r) (P.output .alice r) (P.output .bob r)} =
      ∑ t, ∑ a, ∑ b, if Q t a b then #(P.cell t a b) else 0 := by
  rw [card_filter, ← sum_fiberwise' univ (fun r => (P.transcript r, P.output .alice r, P.output .bob r))
    fun p => if Q p.1 p.2.1 p.2.2 then 1 else 0]
  simp [Fintype.sum_prod_type, cell]

end Protocol

theorem unbounded_eavesdropper_wins : UnboundedEavesdropperWins := by
  intro P
  let E (t : Str P.length) : F2 := if #(P.cell t 1 1) ≤ #(P.cell t 0 1) then 0 else 1
  have count : #{r | P.output .alice r = P.output .bob r} ≤ #{r | E (P.transcript r) = P.output .alice r} := by
    rw [P.card_eq_sum_cell fun _ a b => a = b, P.card_eq_sum_cell fun t a _ => E t = a]
    refine sum_le_sum fun t _ => ?_
    by_cases h : #(P.cell t 1 1) ≤ #(P.cell t 0 1)
    · simp [F2.sum_univ, E, h]
    · have : #(P.cell t 0 0) ≤ #(P.cell t 1 0) := not_lt.1 fun h' =>
        (P.card_cell_mul_le t).not_gt (mul_comm #(P.cell t 0 0) _ ▸ Nat.mul_lt_mul'' (not_le.1 h) h')
      simpa [F2.sum_univ, E, h] using this
  have : ((unif (Str P.coins)).pr fun r => P.output .alice r = P.output .bob r) ≤
      (unif (Str P.coins)).pr fun r => E (P.transcript r) = P.output .alice r := by
    rw [pr_unif, pr_unif]
    gcongr
  refine ⟨E, ?_⟩
  rw [Protocol.error, Law.pr_not, advantage, Protocol.session, pr_law]
  linarith

end LogDepthKeys
