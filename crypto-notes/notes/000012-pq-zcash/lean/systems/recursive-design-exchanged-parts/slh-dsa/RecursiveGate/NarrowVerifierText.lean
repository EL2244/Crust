import RecursiveGate.WholeMessages
import RecursiveGate.VerifierHandOff
/-! The text of a narrow child's verifier over whole messages. -/
namespace RecursiveGate
open CompiledCircuits Leaf List RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren
def stp (sg : List (Nat × Bool)) : List (Bool × Bool) := sg.flatMap fun s => R ((s.1 + 123) / 124) fun j => (j == (s.1 - 1) / 124, s.2)
/-- the format is word 5 of the statement -/
def layer (P : Hp) (L : List (Bool × Bool)) (xs : List Tm) : Hl := whole P (fun j => (L.getD j default).1) (fun j => (L.getD j default).2) fun m => [FrameRows.xr (gk m 5) (gk xs 5)]
def verL (P : Hp) (s : Sp) (L : List (Bool × Bool)) (ky : D Tm) (xs : List Tm) : M Vo := do
  let y ← WideChildren.ver (layer P L xs) s ky xs; need (Tw.n y.2.2.2 = L.length); pure ⟨Tw.st y.2.2.2, y.1.v1, y.2.2.1, y.1.al, g y.1.sel 1, y.1.s6, [y.1.z], y.1.xz, y.1.rl, y.2.1, y.1.s, y.1.cf, []⟩
/-- P xs = the primitives, with the keys of the statement's rank -/
def verN (P : List Tm → Hp) (s : Sp) (ky : D Tm) (xs : List Tm) : M Vo := verL (P xs) s (stp s.sg) ky xs
end RecursiveGate
