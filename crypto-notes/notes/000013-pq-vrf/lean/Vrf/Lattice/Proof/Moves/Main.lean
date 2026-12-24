import Vrf.Lattice.Proof.Moves.Message
/-! # Lemmas 3 and 4 -/
namespace Vrf.Lattice.Moves.Main

theorem digitsMove : DigitsMove := Moves.digitsMove
theorem stretchMoves : StretchMoves := Moves.stretchMoves
theorem fanMoves : FanMoves := Moves.fanMoves
theorem sameMessage : SameMessage := Moves.sameMessage
end Vrf.Lattice.Moves.Main
