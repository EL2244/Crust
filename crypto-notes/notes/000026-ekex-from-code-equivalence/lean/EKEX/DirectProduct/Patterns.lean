import EKEX.DirectProduct.Experiments
import EKEX.Sessions.Accepted

/-! # A batch as a mixture of patterns -/

noncomputable section
namespace EKEX.RunModel
open Finset Function
variable {P : Protocol} (R : RunModel P)

/-- The verdicts of a batch that is accepted. -/
def _root_.EKEX.Protocol.AcceptsVerdicts (P : Protocol) (v : Fin P.runs → Verdict) : Prop :=
  P.fewest ≤ #{i | v i ≠ .discarded} ∧ #{i | v i ≠ .discarded} ≤ P.most ∧ #{i | v i = .disagreeing} ≤ 4

instance : DecidablePred P.AcceptsVerdicts := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem ex_accepted (p : P.Messages × P.String → ℝ) :
    (P.batch.ex fun B => if P.Accepts B then p (B.messages, B.bobString) else 0) =
      (uniformOn R.Balanced).ex fun a => (Law.pi fun i => R.plan (a i)).ex fun x =>
        if P.AcceptsVerdicts fun i => R.verdict (x i) then
          (R.assemble fun i => .inl (x i)).ex fun m => p (m, fun i => R.keyBit i (x i)) else 0 := by
  have := congrArg (Law.ex · fun y => if P.fewest ≤ #{i | y.2.2.1 i = true} ∧ #{i | y.2.2.1 i = true} ≤ P.most ∧
    #{i | y.2.2.2 i = true} ≤ 4 then p (y.1, y.2.1) else 0) R.batch_eq
  simp only [Law.ex_map, Law.ex_bind, decide_eq_true_eq, bne_iff_ne] at this
  refine Eq.trans (Law.ex_congr _ fun B => if_congr Iff.rfl rfl rfl) (this.trans ?_)
  refine Law.ex_congr _ fun a => Law.ex_congr _ fun x => ?_
  by_cases h : P.AcceptsVerdicts fun i => R.verdict (x i)
  · rw [ite_eq_left h]; exact Law.ex_congr _ fun m => ite_eq_left h
  · rw [ite_eq_right h]; exact (Law.ex_congr _ fun m => ite_eq_right h).trans (Law.ex_const _ _)

theorem plans_verdicts (impartial : R.Impartial) (a : P.String) :
    ((Law.pi fun i => R.plan (a i)).map fun x i => R.verdict (x i)) = R.verdicts.iid (Fin P.runs) := by
  rw [← Law.pi_map (f := fun _ => R.verdict)]
  simp only [impartial _]

/-- Whether a batch is accepted is decided by independent verdicts. -/
theorem pr_accepts (impartial : R.Impartial) : P.batch.pr P.Accepts = (R.verdicts.iid (Fin P.runs)).pr P.AcceptsVerdicts := by
  rw [Law.pr_eq, R.ex_accepted fun _ => 1]
  refine (Law.ex_congr _ fun a => ?_).trans (Law.ex_const _ _)
  simp only [← R.plans_verdicts impartial a, Law.pr_eq, Law.ex_map, Law.ex_const]

/-- A bound for each pattern, with uniform coins for Alice, gives a bound for a batch. -/
theorem ex_accepted_le {p : P.Messages × P.String → ℝ} {bound : Finset (Fin P.runs) → ℝ}
    (impartial : R.Impartial) (balanced : ∃ a, R.Balanced a)
    (each : ∀ (π : Pattern R) views, (unif P.String).ex (π.value ∅ ∅ views p) ≤ bound π.hidden) :
    (unif P.String).pr R.Balanced * (P.batch.ex fun B => if P.Accepts B then p (B.messages, B.bobString) else 0) ≤
      (R.verdicts.iid (Fin P.runs)).ex fun v => if P.AcceptsVerdicts v then bound {i | v i = .hidden} else 0 := by
  classical
  obtain ⟨view⟩ := (R.ideal.bind R.alone).nonempty
  let given (v : Verdict) (a : Bool) : Law R.Plan := (R.plan a).cond (R.verdict · = v)
  let mean (x : Fin P.runs → R.Plan) : ℝ := (R.assemble fun i => .inl (x i)).ex fun m => p (m, fun i => R.keyBit i (x i))
  have verdict {v} (hv : v ∈ R.verdicts.support) {a x} (hx : x ∈ (given v a).support) : x ∈ (R.plan a).support ∧ R.verdict x = v :=
    (Law.mem_support_cond (Law.pr_pos_iff.mpr (Law.mem_support_map.mp (impartial a ▸ hv)))).mp hx
  have first (a : P.String) :
      ((Law.pi fun i => R.plan (a i)).ex fun x => if P.AcceptsVerdicts fun i => R.verdict (x i) then mean x else 0) =
        (R.verdicts.iid (Fin P.runs)).ex fun v =>
          if P.AcceptsVerdicts v then (Law.pi fun i => given (v i) (a i)).ex mean else 0 := by
    have this (b) : R.plan b = R.verdicts.bind (given · b) := by rw [← impartial b]; exact (Law.map_bind_cond _ _).symm
    rw [funext fun i => this (a i), Law.pi_bind, Law.ex_bind]
    refine Law.ex_congr_support _ fun v hv => ?_
    rw [Law.ex_congr_support _ (ψ := fun x => if P.AcceptsVerdicts v then mean x else 0) fun x hx => by
      rw [funext fun i => (verdict (Law.mem_support_pi.mp hv i) (Law.mem_support_pi.mp hx i)).2]]
    split_ifs <;> simp
  rw [R.ex_accepted, Run.uniformOn_eq_cond balanced, Law.ex_congr _ first, Law.ex_comm, ← Law.ex_const_mul]
  refine Law.ex_mono_support _ fun v hv => ?_
  split_ifs
  swap
  · simp
  -- Draw a plan for both coins of every run. The runs that are not hidden use these.
  have second (a : P.String) : (Law.pi fun i => given (v i) (a i)) = (Law.pi fun i => Law.pi (given (v i))).bind fun y =>
      Law.pi fun i => if v i = .hidden then R.hidden (a i) else .pure (y i (a i)) := by
    rw [← Law.pi_bind (f := fun i (y : Bool → R.Plan) => if v i = .hidden then R.hidden (a i) else .pure (y (a i)))]
    refine congrArg _ (funext fun i => ?_)
    split_ifs with h
    · rw [Law.bind_const, h]; rfl
    · exact (Law.pi_map_apply _ _).symm
  simp only [second, Law.ex_bind]
  rw [Law.ex_comm, ← Law.ex_const_mul]
  refine Law.ex_le_const_support _ fun y hy => ?_
  let π : Pattern R := ⟨{i | v i = .hidden}, y, fun i a =>
    R.plan_fits a _ (Law.support_cond_subset _ _ (Law.mem_support_pi.mp (Law.mem_support_pi.mp hy i) a))⟩
  rw [Law.pr_mul_ex_cond]
  refine le_of_eq_of_le (Law.ex_congr _ fun a => if_congr Iff.rfl ?_ rfl) (each π fun _ => view)
  have entries : π.entry ∅ ∅ (fun _ => view) a =
      fun i => (if v i = .hidden then R.hidden (a i) else .pure (y i (a i))).map .inl :=
    funext fun i => by simp [Pattern.entry, Pattern.draw, π]
  rw [Pattern.messages, entries, Law.pi_map, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr_support _ fun x hx => Law.ex_congr _ fun m => congrArg (fun k => p (m, k)) (funext fun i => ?_)
  have mem := Law.mem_support_pi.mp hx i
  by_cases h : v i = .hidden
  · rw [ite_eq_left h] at mem
    have both := verdict (h ▸ Law.mem_support_pi.mp hv i) mem
    simpa [Pattern.key, π, h] using R.keyBit_hidden i _ _ both.1 both.2
  · rw [ite_eq_right h, Law.support_pure, mem_singleton] at mem
    simp [Pattern.key, π, h, mem]

end EKEX.RunModel
