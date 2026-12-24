import CollisionNP.Attackers.CollisionSamplers
import CollisionNP.Attackers.Finders
import CollisionNP.Main
import Shared.Complexity.Circuit.CookLevin

/-!
# From the oracle to attackers (Corollaries 1.3 and 11.2)

Sam can imitate each kind of attacker, so no black-box reduction to them starts from a problem outside AM ∩ coAM.
-/

noncomputable section

namespace CollisionNP

open Complexity

theorem collision_finder_barrier : CollisionFinderBarrier := by
  rw [CollisionFinderBarrier, isCollisionFinder_eq]
  exact samSolves_collision.imitable.barrier

theorem multicollision_finder_barrier : MulticollisionFinderBarrier := by
  rw [MulticollisionFinderBarrier, isMulticollisionFinder_eq]
  exact samSolves_multicollision.imitable.barrier

theorem collision_sampler_barrier : CollisionSamplerBarrier := imitable_collisionSampler.barrier

theorem hash_family_barrier : HashFamilyBarrier := fun _ _ H => H.samSolves.imitable.barrier

theorem multicollision_family_barrier : MulticollisionFamilyBarrier :=
  fun _ _ H _ hc compresses => (H.samSolves_multicollision hc compresses).imitable.barrier

theorem distributional_family_barrier : DistributionalFamilyBarrier :=
  fun _ _ H _ _ enough => (H.imitable_sampler enough).barrier

theorem fresh_collisions_barrier : FreshCollisionsBarrier := fun _ _ H _ _ _ R _ bounded decides =>
  have both := decides.inAMAndCoAM bounded (R.provableBelow_of_drawable H.drawable_randomCollision (by ptime))
  ⟨both, fun hard => collapse_of_npHard hard both.2⟩

theorem pwpp_barrier : PWPPBarrier := fun _ h => h.samSolves.imitable.barrier

/-- The Cook-Levin theorem, for satisfiability as a promise problem. -/
theorem npHard_SAT : (PromiseProblem.ofSet SAT).NPHard := PromiseProblem.npHard_ofSet.2 hardFor_NP_SAT

theorem hashing_from_SAT_collapses : HashingFromSATCollapses :=
  fun K _ H reduction => (hash_family_barrier K H _ _ reduction).2 npHard_SAT

/-- Behind a barrier, nothing is NP-hard under randomized Turing reductions unless the hierarchy collapses. -/
theorem Barrier.collapse {Q A : Type} [Coded Q] [Coded A] {IsAttacker : (Q → A) → Prop} (h : Barrier IsAttacker)
    (hard : ∀ L ∈ NP, BlackBoxReduces (.ofSet L) IsAttacker) : Collapse :=
  collapse_of_refutable fun L hL => amProvable_of_inAM (h _ _ (hard L hL)).1.2

theorem collisions_not_NP_hard : CollisionsNotNPHard := Barrier.collapse collision_finder_barrier

end CollisionNP
