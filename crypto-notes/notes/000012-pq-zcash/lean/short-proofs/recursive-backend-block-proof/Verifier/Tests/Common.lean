import Verifier.ShapeClassTest
/-! Helpers of the test drivers. -/
namespace TerminalVerifier
/-- the last layers of tower_step and recursive_step -/
def shapeT : List Nat := [8388608, 23, 5, 15, 6, 348, 8, 6, 140737488355328, 31994531967617, 1297340296030, 1]
def shapeR : List Nat := [16777216, 24, 5, 12, 4, 221, 7, 6, 140737488355328, 140737488355328, 850103371588, 1]
def certified (a : Next × Ch) : Bool := clsB shapeT a || clsB shapeR a
def unhex (s : String) : ByteArray := let d := fun (c : UInt8) => if c < 58 then c - 48 else c - 87; let b := s.toUTF8
  (b.size / 2).fold (fun i _ o => o.push ((16 : UInt8) * d b[2 * i]! + d b[2 * i + 1]!)) (.emptyWithCapacity (b.size / 2))
def flip (b : ByteArray) (i : Nat) : ByteArray := b.set! i (b[i]! ^^^ 16)
/-- n copies of a proof, each with one bit flipped, at evenly spaced bytes -/
def flips (n : Nat) (pf : ByteArray) (accepts : ByteArray → Bool) : IO Unit := do
  let mut bad := 0
  for k in [0:n] do if accepts (flip pf ((2 * k + 1) * pf.size / (2 * n))) then bad := bad + 1
  IO.println s!"altered proofs accepted: {bad} of {n}"
end TerminalVerifier
