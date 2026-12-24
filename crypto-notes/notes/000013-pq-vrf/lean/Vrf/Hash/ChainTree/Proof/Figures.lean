import Vrf.Hash.ChainTree.Proof.Bytes
import Vrf.Hash.ChainTree.Statement.Figures
import Vrf.Core.Proof.Lifts
/-! The page's figures, and the games under quantum queries. -/
noncomputable section
namespace Vrf.Hash
open Classical Common Quantum Vrf.Core
theorem forked_of {X α : Type} {w w' : (Unit → Prog X (Nodes X) α) → ℝ} {n : ℕ} (h : Rare w All n) (l : ∀ A, w' A ≤ w A) :
    TwoProofs [w, w'] n := by
  have a : TwoProofs [w] n := List.forall_mem_singleton.2 ⟨fun A q u => (h.1 A q u).trans (by
      have : (0 : ℝ) ≤ q + n := by positivity
      rw [birthday, pow_succ 2 256]; nlinarith),
    fun A q d c u t => (h.2 A q d c u).trans (add_assoc (q : ℝ) c n ▸ cubic_le _ d.cast_nonneg (by exact_mod_cast t) (by positivity))⟩
  have := a w (by simp)
  exact List.forall_mem_cons.2 ⟨this, List.forall_mem_singleton.2
    ⟨fun A q u => (l A).trans (this.1 A q u), fun A q d c u t => (l _).trans (this.2 A q d c u t)⟩⟩
theorem figures : TreeFigures := fun X Msg =>
  ⟨fun e s => ⟨Proof.judged _ fun _ _ => rfl, forked_of (ChainTree.unique X Msg e s).2.2 fun A =>
      ((ChainTree.unique X Msg e s).1 _ A (tabled_rom _)).1⟩,
   fun e h => ⟨Proof.judged _ fun _ _ => rfl, forked_of (Table.unique X Msg e h).2.2 fun A =>
      ((Table.unique X Msg e h).1 _ A (tabled_rom _)).1⟩⟩
end Vrf.Hash
