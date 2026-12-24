import HiddenChildCommitment.CommitValues
import TowerProofs.CubeRootFoldCount
/-! The cube-root count on one row, the form of the service child. -/
open Finset
namespace TowerProofs.AgreeCount
theorem mca_cube {K : Type} [Field K] [Fintype K] {pt : ℕ → K} {n k a B} (i : Function.Injective fun x : Fin n => pt x) (k0 : 0 < k) (h : Cube.Cert n (k - 1) a B) : MCA pt n k a B := fun u v =>
  le_trans (card_le_card fun _ y => by
    simp only [mem_filter, mem_univ, true_and] at y ⊢; obtain ⟨I, l, x, y⟩ := y; exact ⟨I, l, fun _ _ => x, fun z => y (z 0 one_pos)⟩) (HiddenFolds.mca_cube i k0 h 1 (fun x _ => u x) fun x _ => v x)
#print axioms mca_cube
end TowerProofs.AgreeCount
