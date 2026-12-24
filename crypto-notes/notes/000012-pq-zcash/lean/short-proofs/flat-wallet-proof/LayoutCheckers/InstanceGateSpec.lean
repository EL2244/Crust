import LayoutCheckers.ExpandedCircuitRelation
import CellCircuit.RealBlake3World
/-! What the gates of one instance must give for the tables. -/
namespace LayoutChecks
open TowerField
/-- the block in its word numbering: OUT := o_0..3 -/
def zOf (W o : Nat → K) (j : Nat) : K := if 184 ≤ j ∧ j < 188 then o (j - 184) else W (vwd (j - 122))
/-- the same with CUR := o_4..7 (+ CUR if sel) -/
def zHi (sel : Bool) (W o : Nat → K) (j : Nat) : K := if 180 ≤ j ∧ j < 184 then o (j - 176) ^^^ (if sel then W (j - 116) else 0#64) else zOf W o j
def GateSpec (sel : Bool) (W o : Nat → K) : Prop :=
  Block.HashRel (zOf W o) ∧ Block.AluRel (zOf W o) ∧ (sel → Block.SelRel (zOf W o)) ∧ Cell.HiRel (zHi sel W o)
end LayoutChecks
