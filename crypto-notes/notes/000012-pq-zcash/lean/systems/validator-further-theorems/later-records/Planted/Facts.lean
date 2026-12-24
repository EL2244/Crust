import Planted.ChainFacts
import Planted.GuardFamily
/-! The failures with no fact on H left as a hypothesis. The facts are those of ChainFacts, on the records of this folder. -/
namespace ByteValidator.PlantedCases
variable {W : Warden}
/-- A guard on a value of G stored in the files fails, if the side condition lets one of the four chains pass; so it fails with none. -/
theorem file_loses {A} (h : A c0 oA.1 ∨ A c0 oB.1 ∨ A c0 oD.1 ∨ A c0 (oC .pad).1) : ¬ Bounds (gw W A stored) :=
  file_fails (h.imp (⟨factA, ·⟩) (.imp (⟨factB, ·⟩) (.imp (⟨factD, ·⟩) (⟨factC, ·⟩))))
theorem open_loses : ¬ Bounds (gw W (fun _ _ => True) stored) := file_loses (.inl trivial)
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.factKey
#print axioms ByteValidator.PlantedCases.mute_loses
#print axioms ByteValidator.PlantedCases.open_loses
