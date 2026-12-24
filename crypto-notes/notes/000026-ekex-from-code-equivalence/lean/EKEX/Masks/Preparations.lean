import EKEX.Masks.Distinguishers
import EKEX.Masks.Shuffles
import EKEX.Masks.GateCounts

/-! # Preparing an observer's input -/

noncomputable section
namespace EKEX.Masks
open Complexity Geometry
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {O : Observers} {T : ℝ} {h : ℕ} {α β : Type} [Bits α] [Bits β]

theorem overhead_nonneg : 0 ≤ overhead := by unfold overhead; positivity

theorem bias_signed {φ : β → ℝ} {K : α → Law (β × Option Bool)} (bias : O.Bias φ T) (samples : Samples K preparation)
    (short : len α + len β ≤ preparation) : O.Bias (fun x => (K x).ex fun y => weight y.2 * φ y.1) (T + overhead) :=
  O.mono (O.signed bias samples short) (by norm_num [preparation, overhead])

theorem bias_after {φ : β → ℝ} {K : α → Law β} (bias : O.Bias φ T) (cheap : Cheap K) :
    O.Bias (fun x => (K x).ex φ) (T + overhead) := by
  have tagged : Samples (fun x => (K x).map fun y => (y, some false)) preparation := by
    obtain ⟨r, few, f, circuit, close⟩ := cheap.samples
    refine ⟨r, few, fun x => (f x, some false), ?_, fun x => (close x).map fun y => (y, some false)⟩
    obtain ⟨n, le, S, gates, outputs⟩ := circuit
    refine ⟨n, le, S, gates, ?_⟩
    rintro (i | i)
    · exact outputs i
    · clear outputs le
      induction gates with
      | start => exact .inr ⟨bit i (some false), rfl⟩
      | gate _ _ _ _ ih => exact .inr ih
  simpa only [Law.ex_map, weight, one_mul] using bias_signed bias tagged cheap.short

theorem ex_randomCode_restrict (π : Equiv.Perm I) (φ : Code p I → ℝ) :
    ((randomCode p I h).ex fun U => φ (U.restrict π)) = (randomCode p I h).ex φ :=
  ex_randomCode_smul (.ofPerm π) φ

theorem ex_randomCode_negateOn (S : Finset I) (φ : Code p I → ℝ) :
    ((randomCode p I h).ex fun U => φ (negateOn S U)) = (randomCode p I h).ex φ :=
  ex_randomCode_smul (.ofSigns fun i => i ∈ S) φ

end EKEX.Masks
