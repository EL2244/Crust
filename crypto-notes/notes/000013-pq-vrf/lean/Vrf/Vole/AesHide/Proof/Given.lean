import Vrf.Vole.AesHide.Proof.Model
import Vrf.Vole.Proof.ExplainParts
import Vrf.Vole.Proof.ExplainOne
import Vrf.Vole.Proof.ExplainAlg
import Vrf.Vole.Proof.Hide.TreeLean
/-! # The steps that hold for all hashes (Statement/Explain.lean) -/
namespace Vrf.Vole.Cipher
structure Steps : Prop where
  parts : ∀ P : Params, (ops P).Parts
  oneToOne : OneToOne
  explains : Explains
  opens : LeanOpens
theorem steps : Steps := ⟨fun P => (ops P).parts, oneToOne, explains, leanOpens⟩
end Vrf.Vole.Cipher
