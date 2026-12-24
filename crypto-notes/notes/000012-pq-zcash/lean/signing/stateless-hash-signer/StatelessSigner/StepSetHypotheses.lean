import StatelessSigner.CompressingSets
import StatelessSigner.CompressingParse
/-! The sets with 30 trees and steps of s bytes meet the hypotheses of win_bound. -/
namespace HashSigs.Steps
open ConcreteParams
noncomputable def wide : par.WideC where
  lift x := x
  tr_lift _ := rfl
  dv := par.dig
  dig_tr _ := rfl
  w_pos := by decide
  k_pos := by decide
def widths (s : ℕ) : Par.Widths wide where
  keep p := mask (16 + s * p)
  keep_keep p x := by funext i; unfold mask; split_ifs <;> rfl
  dv_inj x x' h := by
    funext i
    by_cases g : i.1 < 16
    · exact congrFun h ⟨i, g⟩
    · exact (if_neg g).trans (if_neg g).symm
theorem flat (s j x y) : pr (fun r => (widths s).keep j r = (widths s).keep j x) =
    pr fun r => (widths s).keep j r = (widths s).keep j y := by
  rw [← MarkingChances.pr_equiv (Equiv.addRight (x - y))]
  refine MarkingChances.pr_congr fun z => ?_
  simp only [widths, mask, funext_iff, Equiv.coe_addRight, Pi.add_apply, Pi.sub_apply]
  refine forall_congr' fun i => ?_
  split_ifs
  · rw [add_sub, sub_eq_iff_eq_add, add_comm (x i), add_left_inj]
  · rfl
end HashSigs.Steps
