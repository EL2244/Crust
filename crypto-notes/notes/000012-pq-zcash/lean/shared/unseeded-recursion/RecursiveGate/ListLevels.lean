import RecursiveGate.VerifierSizes
import WideChildText.WideVerifierText
/-! The list levels, read off the hashed shape words. -/
namespace RecursiveGate
def lqOf (e : Array Nat) : List RecursiveVerifier.NodeText.WideChildren.Lq := (List.range (min e[7]! 13 - 1)).map fun l => ⟨e[8 + 4 * l]!, e[9 + 4 * l]!, e[10 + 4 * l]!, e[11 + 4 * l]!, e[0]! + 8 - ((List.range (l + 1)).map fun j => e[8 + 4 * j]!).sum⟩
/-- no seeded level: all levels, ground bits of fold coins, sizes -/
def lqU (e : Array Nat) : List RecursiveVerifier.NodeText.WideChildren.Lq := lqOf (e.modify 7 (· + 1))
def gfOf (e : Array Nat) : Nat := e[5]! / 256
def spU (e : Array Nat) : RecursiveVerifier.NodeText.Sp := ⟨e[3]! % 2 = 1, e[6]! / 2 ^ 32, e[0]!, e[1]!, e[4]!, 0, e[8]!, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
end RecursiveGate
