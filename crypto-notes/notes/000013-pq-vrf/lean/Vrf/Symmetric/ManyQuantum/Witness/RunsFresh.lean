import Vrf.Symmetric.ManyQuantum.Witness.Figures
import Vrf.Symmetric.Quantum.Witness.RunsFresh
/-! # A running transcript with fresh coins, for many owners at Ascon's sets of trees -/
noncomputable section
namespace Vrf.Symmetric.ManyQuantum.Witness
open Classical Vole Qrom AsconVrf AsconVrf.Many Quantum.Witness
open Vrf.Core hiding Played
open Common hiding right PK Block

/-- **Runs,** with fresh coins and 256 sent bits. The two types are finite. -/
def RunsFreshAt : Prop := EachSet fun Γ b => Finite (St In) ∧ Finite (SentRecord Γ) ∧ ∀ [Fintype (St In)] [Fintype (SentRecord Γ)],
  let L := AsconVrf.form In Γ 136 (longSent Γ b) .fresh (.direct (.refl _))
  let D := withKey In Γ 136 (longSent Γ b) .fresh (.direct (.refl _)) (running (S := L.S) L.R L.X (.refl _)) id rfl
  Levels Pt.law D (unif _) (unif _) fun m => Many.passed m D.tells
theorem runsFreshAt : RunsFreshAt := eachSet fun Γ b v => ⟨finite_st, finite_sentRecord Γ, by
  intro _ _ L D m μ A q d h n hA w
  have n0 := n.cast_nonneg (α := ℝ)
  refine w.level (by omega) ((Main.runs In Γ 136 (longSent Γ b) .fresh (.direct (.refl _)) v.exact (finite_at ..) trivial rfl (.refl _) m _ μ q d h n).1 A hA) ?_
  exact running_fresh_le v.trees card_bits (stuck_nonneg _) (v.stuck (longSent Γ b) rfl rfl rfl ..) (sq_nonneg _) (w.work (c := h) (by linarith)) n0 w.few⟩
end Vrf.Symmetric.ManyQuantum.Witness
