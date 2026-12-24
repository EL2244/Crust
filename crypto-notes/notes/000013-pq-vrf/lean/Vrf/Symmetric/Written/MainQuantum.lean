import Vrf.Symmetric.Written.Witness.Quantum
import Vrf.Symmetric.Written.Witness.Range
/-! # The quantum bound on the crate, on bytes (designs/d-symmetric/proofs.md, section 8) -/
namespace Vrf.Symmetric.Written
theorem attackers : WrittenAttackers := writtenAttackers
theorem carries : Coded.Carries := Coded.carries
theorem quantum : Coded.Quantum := Coded.quantum
theorem joined : Coded.Joined := Coded.joined
theorem reduces : Coded.Reduces := Coded.reduces
theorem met : Coded.Met := Coded.met
theorem heads : Coded.Heads := Coded.heads
theorem reaches : Coded.Reaches := Coded.reaches
theorem whole : Coded.Whole := Coded.whole
end Vrf.Symmetric.Written
