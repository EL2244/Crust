import NodeStrings.LateClaim.ClaimFromDraw
import NodeStrings.Proofs.NodeAnswers
import NodeStrings.Proofs.StageFinds
import NodeStrings.Proofs.AnnouncedOnly
import NextBlock.Proofs.UniformDraw
namespace ByteValidator
open NodeStrings
theorem loaded : Loaded theN theNode := loaded_of draw fun δ => ⟨replay_of later δ, kept_of (has later) δ, hand (has later) δ⟩
end ByteValidator
#print axioms ByteValidator.loaded
