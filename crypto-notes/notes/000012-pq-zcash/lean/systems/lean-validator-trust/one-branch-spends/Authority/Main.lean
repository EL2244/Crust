import Authority.AuthorityProofs.Join
import Authority.AuthorityProofs.TapeKeyHop
import Authority.AuthorityProofs.StalePointHop
import Authority.AuthorityProofs.DeviceHop
import Authority.AuthorityProofs.Slack
import Authority.AuthorityProofs.ApprovalTop
/-! Who may spend: the theorem. -/
namespace ByteValidator
theorem spends : Spend theW ∧ LevelGaps theW :=
  have b := joinParts ledgerSeat (partsGlue apV) hop01 hop23 hop45
  ⟨⟨supplyW, fun _ _ _ _ _ => apps_le, slack, b⟩, levelGaps b⟩
end ByteValidator
#print axioms ByteValidator.spends
