import Acceptance.Main
import NextBlock.ThawsSweeps
import NextBlock.TheftUnion
import NextBlock.WholeGame
import NextBlock.BoundsThaws
import Hiding.HidingTheorem
import ClearCoins.ClearOwners
import PrivacyJoin.JoinTheorem
/-! All claims, on one validator. -/
namespace ByteValidator
theorem all : Joined theZ ∧ Both theZ ∧ OnAll theZ ∧ Thaws theZ theH ∧ Frees theZ theH ∧ TakesBy theZ (fun f => (Raws.of f).load.k0.coversBoth) closeZ ∧
  Hidden (W := theZ) theB ∧ Joins theB ∧ Owned theZ :=
  ⟨joined, both joined, onAll, thaws, frees joined thaws, takesBy, hidden, joins, owned⟩
end ByteValidator
#print axioms ByteValidator.all
