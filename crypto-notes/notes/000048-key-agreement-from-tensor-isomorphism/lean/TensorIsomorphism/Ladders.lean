import TensorIsomorphism.Statements.PartTwo
import TensorIsomorphism.Time.Asymptotics

/-! # Key agreement from any ladder (Section 7) -/

namespace TensorIsomorphism
open Complexity

theorem ladder_theorem : LadderTheorem := fun 𝓛 _ _ _ _ lam valid fast _ =>
  ⟨rfl, 𝓛.total_objects lam, valid.error_le lam, fun _ _ _ => valid.secure fast⟩

theorem walk_is_efficient : WalkIsEfficient := fun _ _ _ efficient =>
  let ⟨_, ⟨c, le⟩, fast⟩ := efficient.exists_answersIn
  ⟨efficient.runsInPolyTime, c, fun a j lt masks => (fast a j lt masks).mono (codeLength_eq a ▸ le a)⟩

theorem keys_from_ladders : KeysFromLadders := fun _ _ ζ δ c efficient valid hζ hδ hide =>
  Ladder.IsPolynomial.keyAgreement ⟨efficient, ζ, δ, (· ^ c), hζ, hδ, by polytime, valid⟩ hide

end TensorIsomorphism
