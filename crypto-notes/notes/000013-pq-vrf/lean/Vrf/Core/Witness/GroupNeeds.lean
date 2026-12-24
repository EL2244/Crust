import Vrf.Core.Witness.Tags
import Vrf.Core.Witness.Subtract
/-! # The tag and the committee: controls, and the whole claim -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Quantum Vrf.Core.Proof
open scoped ENNReal
variable {n N : ℕ} {K C Y : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
theorem eq_one {p : Prog (Point N K C) (Answer N K C Y) Prop} (H : ∀ h h', Holds (join h h') id p) : (rom N K C Y).Pr p = 1 :=
  le_antisymm (Env.pr_le_one _ _) (le_trans (by rw [Env.Pr, Env.law_pure]; simp)
    (le_tables (p := pure True) fun h h' => le_of_holds (W := True) (.pure id) fun _ => H h h'))
theorem groupNeeds [AddCommGroup Y] [NeZero n] : GroupNeeds n N C Y := fun x => by
  refine ⟨eq_one fun h h' => ?_, fun may => eq_one fun h h' => ?_⟩
  · refine ((Holds.any _).map (P' := fun y => y.2.1 = y.1 ∧ y.2.2.2 = []) fun _ _ => ⟨rfl, rfl⟩).bind ?_
    rintro ⟨k, k', s, l⟩ ⟨e, e'⟩
    obtain rfl : k' = k := e
    obtain rfl : l = [] := e'
    exact .plain (fun _ _ => trivial) (.inl ⟨⟨by simp [System.Opened, System.acts], by simp⟩, rfl⟩)
  · simp only [System.game, Code.run, bind_map_left, Functor.map_map, Common.serve_map]
    refine (Holds.any _).bind fun k _ => (Holds.serve_each (I := (· = _)) (v := fun i => h' (((k i).1, x), ())) ?_ rfl).bind ?_
    · rintro i _ rfl; exact .plain (fun _ => trivial) ⟨rfl, rfl⟩
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    refine Holds.anyOf_of (.head _) ?_
    dsimp only
    rw [if_pos ⟨0, id, rfl⟩]
    exact (sum_eval (may := may) ⟨fun i => (fun j => (k j).1, (k i).2), fun j => (k j).1, [], ∅⟩ (fun j => (k j).1) x).map fun y hy => ⟨⟨by simp [System.Opened, System.acts, Threshold.atLeast, NeZero.ne n], by simp⟩, hy⟩
theorem groupClaim : GroupClaim :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ => ⟨many, tags, ⟨fun _ => ⟨sound, hidden⟩, groupNeeds⟩⟩, groupSizes⟩
end Vrf.Core.Table
