import Vrf.Hash.ChainTree.Witness.Controls
/-! # Two accepted proofs exist under a hash with collisions -/
noncomputable section
namespace Vrf.Hash.ChainTree.Witness
open Classical Common
theorem climb_zero {par : ℕ → ℕ → Node → Node → Node} (h : ∀ l i a b, par l i a b = 0) (l c p) : climbI par l c 0 p = 0 := by
  induction p generalizing l c with
  | nil => rfl
  | cons s p ih => rw [climbI_cons, h, h, ite_self]; exact ih ..
/-- Under the constant hash each secret is accepted at each position, in chain trees and in tables of each shape. -/
theorem twice (Msg : Type) : (∀ (s : Shape) p (m : Msg) x, verify (M := Id) (fun _ => 0) s 0 p m (x, List.replicate s.h 0) ≠ none) ∧
    (∀ h c (m : Msg) x, Table.verify (M := Id) (fun _ => 0) h 0 c m (x, List.replicate h 0) ≠ none) ∧ (0 : Node) ≠ 1 := by
  refine ⟨fun s p m x => ((verify_eq ..).trans (if_pos ((opens_iff ..).2 ⟨List.length_replicate, ?_⟩))).trans_ne nofun,
    fun h c m x => ((Table.verify_eq ..).trans (if_pos ((Table.opens_iff ..).2 ⟨List.length_replicate, ?_⟩))).trans_ne nofun, ne01⟩
  · refine Eq.trans (congrArg (climbI _ 0 p.1 · _) ?_) (climb_zero (fun _ _ _ _ => rfl) ..)
    exact (down_eq ..).trans (Function.iterate_succ_apply' ..)
  · exact climb_zero (fun _ _ _ _ => rfl) ..
end Vrf.Hash.ChainTree.Witness
