import VrfRefine.AsconVrf.Proof.Games
/-! # The crate ascon-vrf: top theorems -/
namespace VrfRefine.AsconVrf.Main
theorem parses : Parses ∧ Keys := ⟨AsconVrf.parses, AsconVrf.keys⟩
theorem verifies : Verifies ∧ Refuses := ⟨@AsconVrf.verifies, @AsconVrf.refuses⟩
theorem generates : Generates := @AsconVrf.generates
theorem evaluates : Evaluates := @AsconVrf.evaluates
theorem proves : Proves := @AsconVrf.proves
theorem reparses : Reparses := @AsconVrf.reparses
theorem fits : Fits ∧ Reaches ∧ Inputs := ⟨@AsconVrf.fits, @AsconVrf.reaches, inputs⟩
theorem pins : Pins := AsconVrf.pins
theorem carries : Means ∧ Carries := ⟨avg_means, AsconVrf.carries⟩
theorem unique : Unique := AsconVrf.unique
theorem correct : Accepts ∧ Complete := ⟨@accepts, complete⟩
theorem hides : Hides := AsconVrf.hides
theorem one_function : OneFunction ∧ SameCalls := ⟨oneFunction, sameCalls⟩
theorem pinsAll : PinsAll ∧ FitsAll := ⟨AsconVrf.pinsAll, fitsAll⟩
theorem carriesAll : MeansAll ∧ CarriesAll := ⟨meansAll, AsconVrf.carriesAll⟩
theorem hidesAll : HidesAll := AsconVrf.hidesAll
end VrfRefine.AsconVrf.Main
