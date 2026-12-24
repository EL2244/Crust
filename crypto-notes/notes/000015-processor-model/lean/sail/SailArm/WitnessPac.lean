import SailArm.Witness
/-! # A state that signs -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def Pure (m : SailM α) : Prop := ∃ v, ∀ σ, Total σ → m σ = .ok v σ
theorem purePACSub (x) : Pure (PACSub x) := ⟨_, fun σ t => WP.eq (by sail_run; sail_rfl)⟩
@[irreducible] def valPACSub (x) := (purePACSub x).choose
@[sail_spec] theorem runPACSub (t : Total σ) : PACSub x σ = .ok (valPACSub x) σ := by unfold valPACSub; exact (purePACSub x).choose_spec σ t
theorem purePACInvSub (x) : Pure (PACInvSub x) := ⟨_, fun σ t => WP.eq (by sail_run; sail_rfl)⟩
@[irreducible] def valPACInvSub (x) := (purePACInvSub x).choose
@[sail_spec] theorem runPACInvSub (t : Total σ) : PACInvSub x σ = .ok (valPACInvSub x) σ := by unfold valPACInvSub; exact (purePACInvSub x).choose_spec σ t
theorem purePACMult (x) : Pure (PACMult x) := ⟨_, fun σ t => WP.eq (by sail_run; sail_rfl)⟩
@[irreducible] def valPACMult (x) := (purePACMult x).choose
@[sail_spec] theorem runPACMult (t : Total σ) : PACMult x σ = .ok (valPACMult x) σ := by unfold valPACMult; exact (purePACMult x).choose_spec σ t
theorem purePACCellShuffle (x) : Pure (PACCellShuffle x) := ⟨_, fun σ t => WP.eq (by sail_run; sail_rfl)⟩
@[irreducible] def valPACCellShuffle (x) := (purePACCellShuffle x).choose
@[sail_spec] theorem runPACCellShuffle (t : Total σ) : PACCellShuffle x σ = .ok (valPACCellShuffle x) σ := by unfold valPACCellShuffle; exact (purePACCellShuffle x).choose_spec σ t
theorem purePACCellInvShuffle (x) : Pure (PACCellInvShuffle x) := ⟨_, fun σ t => WP.eq (by sail_run; sail_rfl)⟩
@[irreducible] def valPACCellInvShuffle (x) := (purePACCellInvShuffle x).choose
@[sail_spec] theorem runPACCellInvShuffle (t : Total σ) : PACCellInvShuffle x σ = .ok (valPACCellInvShuffle x) σ := by unfold valPACCellInvShuffle; exact (purePACCellInvShuffle x).choose_spec σ t
theorem pureTweakShuffle (x) : Pure (TweakShuffle x) := ⟨_, fun σ t => WP.eq (by sail_run; sail_rfl)⟩
@[irreducible] def valTweakShuffle (x) := (pureTweakShuffle x).choose
@[sail_spec] theorem runTweakShuffle (t : Total σ) : TweakShuffle x σ = .ok (valTweakShuffle x) σ := by unfold valTweakShuffle; exact (pureTweakShuffle x).choose_spec σ t
theorem pureTweakInvShuffle (x) : Pure (TweakInvShuffle x) := ⟨_, fun σ t => WP.eq (by sail_run; sail_rfl)⟩
@[irreducible] def valTweakInvShuffle (x) := (pureTweakInvShuffle x).choose
@[sail_spec] theorem runTweakInvShuffle (t : Total σ) : TweakInvShuffle x σ = .ok (valTweakInvShuffle x) σ := by unfold valTweakInvShuffle; exact (pureTweakInvShuffle x).choose_spec σ t
theorem pureQarma (d m k k') : ∃ v, ∀ σ, Total σ → get σ RC = rc → ComputePACQARMA d m k k' false σ = .ok v σ := ⟨_, fun σ t h => WP.eq (by
  have e : set σ RC rc = σ := by rw [← h, set_get t]
  sail_run [h, rc]; exact ⟨rfl, by simp only [set_set]; exact e⟩)⟩
@[irreducible] def qarma (d m k k') := (pureQarma d m k k').choose
theorem runQarma (t : Total σ) (h : get σ RC = rc) : ComputePACQARMA d m k k' false σ = .ok (qarma d m k k') σ := by unfold qarma; exact (pureQarma d m k k').choose_spec σ t h
end SailArm
