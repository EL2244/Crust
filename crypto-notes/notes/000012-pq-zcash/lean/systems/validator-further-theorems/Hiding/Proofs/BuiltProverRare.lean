import Hiding.Proofs.SameTree
import Hiding.Proofs.RareRefusals
/-! RareZ for the built prover. -/
namespace ByteValidator.Mk
theorem rare_is {B} (b : Is B) : RareZ B := rare_of fun c fl J f cs => by
  obtain _ | ⟨y, J⟩ := J
  · obtain ⟨_, e, -⟩ := f; cases e
  · obtain ⟨-, ⟨o, -⟩, k, -⟩ := formed b f (y, 0) (.head _)
    rw [b.plain]; exact Tables.plain_law k o cs
end ByteValidator.Mk
#print axioms ByteValidator.Mk.rare_is
