import VrfRefine.Walk.Proof.Run
/-! # The secret walk gives the values of ref.py -/
namespace VrfRefine.Walk
theorem vectors : Vectors := ⟨gives (by decide +kernel), gives (by decide +kernel)⟩
end VrfRefine.Walk
