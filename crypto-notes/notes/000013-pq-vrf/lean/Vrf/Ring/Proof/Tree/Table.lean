import Vrf.Ring.Statement.Paths
import Vrf.Ring.Proof.Tree.Lift
/-! # The table -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal
open scoped ENNReal

theorem stray_mean {W : Ideal.World} {V : Type} (T : Members W V) (B) : stray T B = (mean W.μ fun ω => mean (fixed (W.g ω) B)
    fun r => ind (∃ g p v, r = some (g, p, v) ∧ v ∉ T.keys g ∧ (T.opens ((T.root g).val ω) p v).val ω)).toReal := by
  unfold stray
  rw [pr_world]
  exact congrArg _ (congrArg _ (funext fun ω => mean_fixed_map (W.g ω) B _ _))
theorem tableExact : TableExact := fun W V N B => by
  rw [stray_mean]
  have : ∀ ω (r : Option (_ × _ × V)), ind (∃ g p v, r = some (g, p, v) ∧ v ∉ (table W V N).keys g ∧
      ((table W V N).opens (((table W V N).root g).val ω) p v).val ω) = 0 := fun ω r =>
    ind_neg fun ⟨g, p, v, _, h, e⟩ => h (List.mem_ofFn.2 ⟨p, e⟩)
  simp [this]
end Vrf.Ring
