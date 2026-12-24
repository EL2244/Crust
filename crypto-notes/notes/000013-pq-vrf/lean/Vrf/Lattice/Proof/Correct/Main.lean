import Vrf.Lattice.Proof.Correct.Accept
import Vrf.Lattice.Proof.Correct.Inject
import Vrf.Lattice.Proof.Moves.Main
/-! # Correctness, the body's uniqueness and the body's length: theorems -/
namespace Vrf.Lattice.Correct.Main
theorem decodes : Decodes := Coding.decodes
theorem bodyFits : BodyFits := Coding.bodyFits
theorem correct : Correct := Coding.correct_of Vrf.Lattice.Moves.Main.sameMessage
theorem noFalseProof : NoFalseProof := Coding.noFalseProof_of Vrf.Lattice.Moves.Main.sameMessage
end Vrf.Lattice.Correct.Main
