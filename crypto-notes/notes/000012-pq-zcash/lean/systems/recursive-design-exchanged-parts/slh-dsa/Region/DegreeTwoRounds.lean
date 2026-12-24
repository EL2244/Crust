import Region.RegionChildText
import Region.NarrowFrontDefs
import UnpinnedLevels.UnpinnedTextAccepted
/-! The rounds of degree 2 in the region child's text, over any hash layer. -/
set_option maxRecDepth 8000
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField List
open TowerProofs (IP mle trunc eqT)
open TowerProofs.ChildLayoutSteps (Cell)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {H : Hl} {Ω : H.Ok ρ B}
local notation "FW" => Fw Ω
theorem wp_e2 : ∀ a t c, Ω.Inv t → Wp ρ B (er H a t c) fun o => Ω.Inv o.2.2.2 ∧ o.1.length = a.length ∧ FW t (ea dE ch 2 (vs ρ a) (ev ρ c)) (vs ρ o.1, ev ρ o.2.1) o.2.2.2
  | [], _, _, i => .pure ⟨i, rfl, .ret rfl⟩
  | a :: n, t, c, i => by
    rw [er]; wp wp_rd i _ _ with m, hm; wp wp_mad .. with u, hu; wp wp_dot .. with c', hc; wp wp_e2 n _ _ (Ω.inv hm.2).1 with o, ⟨o1, o2, o3⟩
    rw [show ev ρ c' = ev ρ c + ∑ i ∈ Finset.range 2, (ev ρ (H.ch m.2) ^ (i + 1) + ev ρ a) * dE (vk ρ m.1) i by simp [hc, hu, el0, el3, Finset.sum_range_succ, add_comm, _root_.sq]] at o3
    exact .pure ⟨o1, congrArg (· + 1) o2, .msg hm (fun _ => co_ch) (.bind o3 (.ret rfl))⟩
end RecursiveVerifier.NodeText.WideChildren
