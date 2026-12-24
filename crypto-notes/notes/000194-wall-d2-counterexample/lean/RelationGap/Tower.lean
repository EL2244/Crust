import RelationGap.Tower.AlmostAcyclic
import RelationGap.Tower.Presentations
import RelationGap.Background.FundamentalGroup.VanKampen
import RelationGap.Statements

/-!
# Section 5: Howie's tower

The paper triangulates the complex and climbs the tower simplicially. Here the topology is used only to pass to a
presentation, and the tower is climbed in `Tower/Presentations.lean`.
-/

namespace RelationGap

/-- **Proposition 5.1.** -/
theorem howies_tower : HowiesTower := by
  intro Y hY acyclic y g hg
  have square : g ^ 2 = 1 := hg ▸ pow_orderOf_eq_one g
  -- Take the edges as generators and the 2-cells as relators. By van Kampen's theorem π₁Y is a retract of this group.
  obtain ⟨r, ⟨spells⟩⟩ := Y.exists_spells
  have : PathConnectedSpace Y := acyclic.1
  obtain ⟨ι, ρ, retract⟩ := spells.exists_retract hY y
  -- The relators are independent modulo every prime, so the tower applies.
  obtain ⟨P, fg, perfect, mem⟩ := howie_for_presentations (acyclic.independentModPrimes hY spells) (ι g)
    (by rw [← map_pow, square, map_one])
  exact ⟨P.map ρ, fg_map fg ρ, .map ρ, ι g, mem, retract g⟩

end RelationGap
