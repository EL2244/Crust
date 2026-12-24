import Vrf.Hash.Lottery.Main
import Vrf.Hash.Lottery.Witness.Games
/-! # Witnesses for a late thief -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Terms
/-- Under a constant hash a ticket is accepted that the owner does not claim, so the collision is needed. The owner claims
both slots of one chain there, which meets the premises on exposed slots. -/
def Foreign : Prop := let g : Fn := fun _ _ => 255; let T := small 1 half; let z : Node := fun _ => 255
  ChainTree.key (M := Id) g T.shape z = z ∧ T.verify (M := Id) g z z (fun _ => z) (0 : Fin 2) half (0, []) = some z ∧
  T.claim (M := Id) g z z z (fun _ => z) (0 : Fin 2) half ≠ some (z, 0, []) ∧
  (∀ t : Fin 2, T.claim (M := Id) g z z z (fun _ => z) t half ≠ none) ∧ T.chain 0 = T.chain 1
theorem foreign : Foreign := by
  unfold Foreign
  intro g T z
  have f (c j) : ChainTree.secret (M := Id) g T.shape z c j = z := by
    rw [ChainTree.secret_eq]; exact Function.iterate_fixed rfl _
  refine ⟨f 0 0, constant.1 0, fun h => ?_, fun t => ?_, by simp [T, chain, small]⟩
  · obtain ⟨-, -, n, -, e⟩ := (T.claim_iff g).1 h
    have : (0 : Node) = (ChainTree.prove (M := Id) g T.shape z (T.position _ n)).1 := congrArg Prod.fst e
    have k : (ChainTree.prove (M := Id) g T.shape z (T.position ((0 : Fin 2).val / T.window) n)).1 = z :=
      f (T.position ((0 : Fin 2).val / T.window) n).1 _
    exact absurd (congrFun (this.trans k) 0) (by decide)
  · fin_cases t
    · refine (T.claim_cap g ..).2 (Option.ne_none_iff_exists'.2 ⟨⟨0, 0, z⟩, T.candidate_iff.2 ⟨rfl, rfl, ⟨0, 0⟩, ?_, rfl, ?_⟩⟩)
      · rw [show T.start _ = ⟨0, 0⟩ by simp [start]]; exact .refl
      · rw [skipOf, show ∀ x, T.outputs (M := Id) g z z x = z from fun _ => rfl, show T.gap z = 0 from gap_top]
        exact T.lands_eq.2 ⟨T.lt_ends _, rfl⟩
    · exact Option.ne_none_iff_exists'.2 (constant.2.elim fun π h => ⟨_, h.1⟩)
end Vrf.Hash.Lottery.Witness
