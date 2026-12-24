import EkexMemory.Statements.Dialogues
import EkexMemory.Run.Numbers

/-! # The kept runs of a real batch -/

namespace EkexMemory
open EKEX

/-- Whether a run is kept, and whether its bit is wrong, depends only on its own plan. -/
theorem Parameters.Valid.pr_kept {P : Parameters} (valid : P.Valid) (i) :
    P.protocol.batch.pr (·.kept i) = ((uniformOn P.layout.Balanced).ex fun a => (P.planLaw (a i)).pr fun x => x.verdict ≠ .discarded) ∧
    (P.protocol.batch.pr fun B => B.kept i ∧ B.alice i ≠ B.bob i) =
      (uniformOn P.layout.Balanced).ex fun a => (P.planLaw (a i)).pr fun x => x.verdict = .disagreeing := by
  have marginal (E : Bool → Bool → Prop) : (P.protocol.batch.pr fun B => E (B.kept i) (B.bobString i != B.aliceString i)) =
      (uniformOn P.layout.Balanced).ex fun a => (P.planLaw (a i)).pr fun x => E (x.verdict ≠ .discarded) (x.verdict = .disagreeing) := by
    refine (congrArg (Law.pr · fun y => E (y.2.2.1 i) (y.2.2.2 i)) valid.batch_eq).trans ?_
    rw [Law.pr_bind]
    refine Law.ex_congr _ fun a => ?_
    rw [← Law.pr_pi_apply (fun i => P.planLaw (a i)) i, Law.pr_bind]
    refine Law.ex_congr _ fun x => ?_
    rw [Law.pr_map]
    dsimp only
    exact Law.ex_const _ _
  refine ⟨(marginal fun k _ => k).trans (by simp only [decide_eq_true_eq]),
    Eq.trans (Law.pr_congr _ fun B => ?_) ((marginal fun _ d => d).trans (by simp only [decide_eq_true_eq]))⟩
  unfold Batch.bobString Batch.aliceString
  cases B.kept i <;> cases B.alice i <;> cases B.bob i <;> decide

theorem Parameters.HasNumbers.kept_agree {P : Parameters} (N : P.HasNumbers) (valid : P.Valid) (i) :
    0.73 < P.protocol.batch.pr (·.kept i) ∧
      (P.protocol.batch.pr fun B => B.kept i ∧ B.alice i ≠ B.bob i) < P.protocol.batch.pr (·.kept i) / 1000 := by
  have kept := (valid.pr_kept i).1.ge.trans' (Law.const_le_ex _ fun a => N.le_kept (a i))
  have wrong := (valid.pr_kept i).2.trans_le (Law.ex_le_const _ fun a => N.disagreeing_le (a i))
  exact ⟨lt_of_lt_of_le (by norm_num) kept,
    wrong.trans_lt (lt_of_lt_of_le (by norm_num) (div_le_div_of_nonneg_right kept (by norm_num)))⟩

theorem keptRunsAgree : KeptRunsAgree := eKEX402_numbers.kept_agree eKEX402_valid

end EkexMemory
