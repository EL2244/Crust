import RecursiveVerifier.CappedNodeText
/-! What the text of a child's verifier hands to the fold. -/
namespace RecursiveGate
open CompiledCircuits RecursiveVerifier.NodeText
/-- last state; claims; gp = [z] (narrow), nb + 4 coins (wide); s6 unused if wide; region: gp as ptR, vr = [v3] -/
structure Vo where
  st : Leaf.D Tm
  (v1 v2 al a2 s6 : E)
  (gp xz rl rw s cf vr : List E)
end RecursiveGate
