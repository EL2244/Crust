import SubgroupMembership.Statements
import SubgroupMembership.OneRelator.SquareRoot
import SubgroupMembership.OneRelator.FreeByCyclic
import SubgroupMembership.OneRelator.Growth
import SubgroupMembership.OneRelator.OrbitSubgroup
import SubgroupMembership.OneRelator.Distortion
import SubgroupMembership.Cycles.Undecidable
import SubgroupMembership.Cycles.Square
import SubgroupMembership.Braids.Pentagon
import SubgroupMembership.Braids.Automorphisms
import SubgroupMembership.Decidable.Chordal
import SubgroupMembership.Decidable.FiniteIndex

/-!
# The theorems

The paper's own constructions are in the folders `OneRelator` and `Cycles`, except `Cycles/Square.lean`, which proves Mihailova's theorem for the square. The folders `Braids` and `Decidable` prove the
results that the paper takes from the literature.
-/

namespace SubgroupMembership

/-! ## The one-relator group

A reversible network lists an undecidable set along one orbit. The subgroup `K` that draws the network has an undecidable
double coset `K⟨t⟩`, and a square root of `t` turns that into a subgroup. -/

theorem double_coset_undecidable : DoubleCosetUndecidable := OneRelator.exists_undecidable_doubleCoset

theorem one_relator_undecidable : OneRelatorUndecidable := OneRelator.hasUndecidableSubgroup

theorem halting_as_membership : HaltingAsMembership := by
  simpa [HaltingAsMembership, OneRelator.ladder, OneRelator.toE_a, OneRelator.s] using OneRelator.exists_subgroup_halting

theorem free_by_cyclic : FreeByCyclic := E.freeByCyclic

theorem no_product_of_free_groups : NoProductOfFreeGroups := E.noProductOfFreeGroups

theorem quadratic_growth : QuadraticGrowth := E.quadraticGrowth

theorem orbit_undecidable : OrbitUndecidable := E.orbitUndecidable

theorem distortion_not_computable : DistortionNotComputable := E.distortionNotComputable

/-! ## Cycles

A subgroup iterates a map like that of Collatz, and for some such map the iteration is undecidable. -/

theorem cycles_undecidable : CyclesUndecidable := fun n long => by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' long
  exact Cycle.hasUndecidableSubgroup r

theorem collatz_as_membership : CollatzAsMembership := fun N => by
  rw [← CollatzMap.standard_leads, ← Cycle.test_mem_iff 0, Cycle.subgroup_standard, Cycle.test, zpow_natCast]
  rfl

/-! ## Braids

The cubes of five twists generate the pentagon's group. It meets the centre of `B₄` trivially, and so survives in
`Aut(F₂)`. -/

theorem pentagon_in_braids : PentagonInBraids :=
  fun k high => ⟨Pentagon.toBraids k, Pentagon.toBraids_injective high, Pentagon.toBraids_a k⟩

/-- Every braid group on at least four strands has a fixed subgroup that is undecidable. -/
theorem hasUndecidableSubgroup_braidGroup {n : ℕ} (many : 4 ≤ n) : HasUndecidableSubgroup (BraidGroup n) :=
  (cycles_undecidable 5 le_rfl).of_injective _ (Pentagon.addStrands_toBraids_injective le_rfl many)

theorem braids_undecidable : BraidsUndecidable :=
  ⟨hasUndecidableSubgroup_braidGroup le_rfl,
    (cycles_undecidable 5 le_rfl).of_injective _ (Pentagon.comp_toBraids_injective le_rfl FourStrands.ker_toAut_le_center)⟩

/-! ## The two classifications -/

/-- The group of a graph that is not chordal has a fixed subgroup that is undecidable. -/
theorem hasUndecidableSubgroup_artinGroup {V : Type} [Finite V] {Γ : SimpleGraph V} (h : ¬IsChordal Γ) :
    HasUndecidableSubgroup (ArtinGroup Γ) := by
  obtain ⟨n, long, ⟨f⟩⟩ : ∃ n ≥ 4, (SimpleGraph.cycleGraph n).IsIndContained Γ := by simpa [IsChordal] using h
  obtain ⟨ι, embeds⟩ := ArtinGroup.exists_injective_of_induced f
  obtain rfl | longer := Nat.eq_or_lt_of_le long
  · exact Square.hasUndecidableSubgroup.of_injective ι embeds
  · exact (cycles_undecidable n longer).of_injective ι embeds

theorem artin_classification : ArtinClassification := fun _ _ _ =>
  ⟨fun decidable => by_contra fun h => (hasUndecidableSubgroup_artinGroup h).not_decidable decidable,
    fun chordal => chordal.hasDecidablePaths.subgroupMembership⟩

theorem braid_classification : BraidClassification := fun n => by
  refine ⟨fun decidable => not_lt.1 fun many => (hasUndecidableSubgroup_braidGroup many).not_decidable decidable, ?_⟩
  intro few
  obtain ⟨_, Γ, chordal, f, inj, _⟩ := exists_chordal_of_finiteIndex few
  exact (chordal.hasDecidablePaths.of_finiteIndex f inj).subgroupMembership

/-! ## The definitions -/

open ComputablePred (computable_of_manyOneReducible) in
theorem generators_do_not_matter : GeneratorsDoNotMatter := fun _ _ _ _ x y =>
  ⟨fun S => ⟨computable_of_manyOneReducible (membershipProblem_reduces y.val x S),
      computable_of_manyOneReducible (membershipProblem_reduces x.val y S)⟩,
    computable_of_manyOneReducible (subgroupMembershipProblem_reduces y.val x),
    computable_of_manyOneReducible (subgroupMembershipProblem_reduces x.val y)⟩

theorem decidable_excludes_undecidable : DecidableExcludesUndecidable := fun _ _ decidable h => h.not_decidable decidable

end SubgroupMembership
