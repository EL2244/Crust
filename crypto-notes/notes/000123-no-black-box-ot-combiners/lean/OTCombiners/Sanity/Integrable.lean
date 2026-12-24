import OTCombiners.Definitions.RandomOracle
import OTCombiners.Background.LocallyConstant
/-!
# The means over the random oracle exist

Mathlib gives a function that is not integrable the integral 0. That convention plays no part in `IsHashCombiner`: every
run reads finitely many values of `H`, so both integrands are locally constant functions on a compact space.
-/
namespace OTCombiners
open Complexity MeasureTheory

theorem isLocallyConstant_run {X I Q A Y : Type} [TopologicalSpace X] (M : OracleAlgorithm I Q A Y) {O : X → Q → A}
    (hO : ∀ q, IsLocallyConstant (O · q)) (a : I) : IsLocallyConstant fun x => M.run (O x) a := by
  have answers (i : ℕ) : IsLocallyConstant fun x => M.answers (O x) a i := by
    induction i with
    | zero => exact .const []
    | succ i ih =>
      exact ih.bind (fun l x => l ++ [O x (M.query a l)]) fun x => (hO _).comp (M.answers (O x) a i ++ [·])
  exact (answers _).comp (M.output a)

instance isProbabilityMeasure_randomH : IsProbabilityMeasure randomH :=
  inferInstanceAs (IsProbabilityMeasure (.infinitePi _))

variable {m : ℕ} {s : Shape} (candidates : Fin m → OT s) (Z : HashAdversary) (p : Party) (κ : ℕ)

theorem isLocallyConstant_hash (v : Bitstring) : IsLocallyConstant fun H : Bitstring → Bool => H v :=
  (IsLocallyConstant.iff_continuous _).2 (continuous_apply v)

theorem isLocallyConstant_callOrHash : ∀ q, IsLocallyConstant (callOrHash candidates · q)
  | .inl c => .const (call candidates c)
  | .inr v => (isLocallyConstant_hash v).comp ([·])

/-- **The success of an adversary against the combined protocol has a mean.** -/
theorem integrable_attack (C : Construction (Call m ⊕ Bitstring)) :
    Integrable (fun H => (C.run (callOrHash candidates H)).advantage p (Z.run H) κ +
      (C.run (callOrHash candidates H)).error κ) randomH := by
  have next (v) (_ : C.shape.Allows κ v) : IsLocallyConstant fun H => (C.run (callOrHash candidates H)).next v :=
    (isLocallyConstant_run C.next (isLocallyConstant_callOrHash candidates) v).comp fit
  refine IsLocallyConstant.integrable (.add ?_ ?_)
  · exact OT.isLocallyConstant_advantage next p fun v _ => isLocallyConstant_run _ isLocallyConstant_hash v
  · exact OT.isLocallyConstant_error next fun v _ =>
      isLocallyConstant_run C.output (isLocallyConstant_callOrHash candidates) v

/-- **So has the success of a reduction against a candidate.** -/
theorem integrable_reduction (j : Fin m) (R : Reduction ((Call m ⊕ Bitstring) ⊕ View × List Bool)) :
    Integrable (fun H => (candidates j).advantage p (R.run (Sum.elim (callOrHash candidates H) Z.step)) κ +
      (candidates j).error κ) randomH := by
  refine (IsLocallyConstant.integrable ?_).add (integrable_const _)
  refine OT.isLocallyConstant_advantage (fun _ _ => .const _) p fun v _ => isLocallyConstant_run R.algorithm ?_ _
  rintro (q | x)
  exacts [isLocallyConstant_callOrHash candidates q, .const (Z.step x)]

end OTCombiners
