import Vrf.Core.Witness.RealHidden
import Vrf.Core.Witness.GroupNeeds
/-! # Replicated sharing: the control -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Quantum Vrf.Core.Proof
variable {n t N : ℕ} {C Y X : Type} [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] [AddCommGroup Y] [NeZero n] {Λ : Layout n t N X}
theorem sharedNeeds (ht : 0 < t) : SharedNeeds C Y Λ := fun x => eq_one fun h h' => by
  simp only [System.game, Code.run, bind_map_left, Functor.map_map, Common.serve_map]
  refine (Holds.any _).bind fun k _ => (Holds.serve_each (I := (· = _)) (v := fun y => h' ((k.1, y), ())) ?_ rfl).bind ?_
  · rintro i _ rfl; exact .plain (fun _ => trivial) ⟨rfl, rfl⟩
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  refine Holds.anyOf_of (.head _) ?_
  dsimp only
  rw [if_pos ⟨0, id, rfl⟩]
  exact (share_eval (Λ := Λ) ⟨fun i => (k.1, part (Λ.holds i) k.2), k, [], ∅⟩ k.1 x).map fun y hy =>
    ⟨⟨by simp [System.Opened, System.acts, Threshold.atLeast, ht.ne'], by simp⟩, hy⟩
end Vrf.Core.Table
