import NodeStrings.NodeTheorem
import NextBlock.ThawsSweeps
import NextBlock.TheftUnion
import NextBlock.WholeGame
import NextBlock.BoundsThaws
import Hiding.HidingTheorem
import ClearCoins.ClearOwners
import PrivacyJoin.JoinTheorem
import Acceptance.AcceptanceProofs.EncryptionClause
import UnprovedHeights.OtherTheorem
/-! All claims, on one validator. -/
namespace ByteValidator
theorem all : Loaded theN theNode ∧ Both theN ∧ OnAll theN ∧ Thaws theN theH ∧ Sweeps ∧ Frees theN theH ∧ Hidden (W := theN) theB ∧ Joins theB ∧
  Owned theN ∧ RowsEncrypt ∧ Other theN laxO := ⟨loaded, both boundsZ, onAll, thaws, sweeps, frees boundsZ thaws, hidden, joins, owned, rows_encrypt, other⟩
end ByteValidator
#print axioms ByteValidator.all
