-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.UncleanJumps
import SignatureFloors.PotentialPath
import SignatureFloors.Camouflage
import SignatureFloors.TouchCount
import SignatureFloors.RepeatedTryForger
import SignatureFloors.GoodWorldLengthForger
namespace PlainSigFloors
theorem length_floor : LengthFloorSingle := length_floor_of fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sc _ tok h had =>
  ⟨sc.hit_sum_bound h tok, sc.jump_bound h tok, sc.cover_potential_bound h had tok, Scheme.cond_density_bound h, Scheme.smoothing_bound h, sc.lR h⟩
theorem length_floor_repeated : LengthFloorRepeated := length_floor_repeated_of fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sc _ tok h had =>
  ⟨sc.hit_sum_bound h tok, sc.jump_bound h tok, sc.cover_potential_bound h had tok, Scheme.lCodeScaledK h, Scheme.lCodeK h, sc.lRK h⟩
end PlainSigFloors
#print axioms PlainSigFloors.length_floor_repeated
#print axioms PlainSigFloors.length_floor
