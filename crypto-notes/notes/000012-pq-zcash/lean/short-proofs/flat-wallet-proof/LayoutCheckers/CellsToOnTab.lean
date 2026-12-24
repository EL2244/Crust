import LayoutCheckers.CellWitnessSoundness
import LayoutCheckers.GateTableBlake3Soundness
/-! Cells that meet the rows of the proof system (read from the dump b) give OnTab for the circuit bytes c. -/
namespace LayoutChecks
open TowerField CompiledCircuits Leaf
theorem fl_onTab {D H} {c b : ByteArray} {Cn id n : Nat} {sel : Bool} {X : Xp} (l : loads c X n = true) (h : leOk Cn D H c b sel id = true)
    (g : gateOk b (parse b) sel = true) {cell x : Nat → K} (R : Rel b (parse b) sel Cn cell x) :
    OnTab (table X n) X.NB id (d4 x 0) (wit D H (ext b (parse b) sel Cn cell)) :=
  le_onTab h (fun W => gate_sound b _ sel W g) R l
end LayoutChecks
#print axioms LayoutChecks.fl_onTab
