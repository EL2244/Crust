import Vrf.Vole.Rounds.Proof.Line
import Vrf.Vole.Rounds.Proof.Shares
import Vrf.Vole.Rounds.Proof.Slope
/-! # Lucky challenges: the theorems -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Finset Vrf.Math

theorem shares : Shares := fun S R ε n D s m P A l φ a a0 z hP => by
  have h₁ : portion (fun y : R.Mat × R.Ch => R.LuckyLine s m P y.1) ≤ n ^ 3 / 6 / Fintype.card S.K ^ S.ln := by
    rw [portion_eq, frac_fst, ← portion_eq]; exact line_le hP
  have h₂ := ask_le (s := s) (m := m) D A l
  have h₃ := chi_le (s := s) (m := m) A l
  have h₄ := both_le z A φ a a0
  refine ⟨h₁, h₂, h₃, last_le A φ a a0, h₄, max_le (max_le ?_ ?_) (max_le ?_ ?_)⟩
  · exact h₁.trans (le_max_of_le_left (le_max_left _ _))
  · exact h₂.trans (max_le (le_max_of_le_right (le_max_of_le_left (by positivity))) (le_max_of_le_left (le_max_right _ _)))
  · exact h₃.trans (le_max_of_le_right (le_max_left _ _))
  · exact h₄.trans (le_max_of_le_right (le_max_right _ _))
theorem replays : Replays := fun _ _ _ _ _ _ C g s σ f q π => ⟨C.val_replay g s σ f q π, C.val_accepts g s σ f q π⟩
theorem unlucky : Unlucky := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inj gr hP h0 =>
  ⟨Chain.not_lucky inj gr hP h0, fun h => by_contra fun n => (Chain.not_lucky inj gr hP h0 n).2.2.2.2 h,
    fun h => by_contra fun n => (Chain.not_lucky inj gr hP h0 n).2.2.2.2 (h _ _)⟩
theorem slopeIsString : SlopeIsString := fun _ _ _ _ _ _ _ _ _ _ inj line bit => slope_string inj line bit
end Vrf.Vole
