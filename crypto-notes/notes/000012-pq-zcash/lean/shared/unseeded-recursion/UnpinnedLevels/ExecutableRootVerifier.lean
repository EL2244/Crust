import RecursiveGate.WideRootExec
import RecursiveGate.ListLevels
import Unseeded.UnpinnedChildVerifier
/-! ROOT, executable: the verifier of the shape words e, any kind; kk = class keys. -/
namespace RecursiveGate.RootCheck
open CompiledCircuits TowerField Leaf RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren
def textU (kk : Nat → Nat → Dg) (q gf : Nat) (s : RecursiveVerifier.NodeText.Sp) (L : Lq) (l : List Lq) : Pr := (verUL q gf s L l (nat kk) (stp (sgU q gf s L l)) (FrameRows.v4 2) xs).run {}
def textK (kk : Nat → Nat → Dg) (e : Array Nat) : Pr := if e[3]! / 2 % 2 = 1 then if e[8]! = 7 then textW kk (spOf e) ((lqOf e).headD ⟨0, 0, 0, 0, 0⟩) (lqOf e).tail else text kk (spOf e)
  else textU kk (e[6]! % 2 ^ 32) (gfOf e) (spU e) ((lqU e).headD ⟨0, 0, 0, 0, 0⟩) (lqU e).tail
def vrK (k : ByteArray) (kk : Nat → Nat → Dg) (e : Array Nat) : Vr := (if e[8]! = 7 then wide else narrow) k (textK kk e) e[0]!
end RecursiveGate.RootCheck
