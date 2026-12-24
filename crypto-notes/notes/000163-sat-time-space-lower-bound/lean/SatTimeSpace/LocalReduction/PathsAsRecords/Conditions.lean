import SatTimeSpace.LocalReduction.PathsAsRecords.System
import SatTimeSpace.LocalReduction.PathsAsRecords.ProgramTable
/-!
# The conditions on the records of a path

A path of a program is a derivation by the rules of `Eval`. It is written down by 4 M units, each of
which writes one record, at its own address.

* The first 2 M records are the cells of trees. The address 0 stands for `nil`. Record `u < M` also
  says in which cell node `u` of the input is stored.
* The next M records are the parts of the program.
* Unit 3 M starts the run.
* The others are the nodes of the derivation, in preorder.
-/
namespace SatTimeSpace.Records
open scoped BinaryTree

namespace Record

/-! A cell holds the addresses of its two halves, and a mark that the cell 0 lacks. -/
abbrev hd (r : Record) := r.a
abbrev tl (r : Record) := r.b
abbrev isPair (r : Record) := r.c
abbrev inputCell (r : Record) := r.d

/-! A part of the program holds the addresses of its two parts, and its kind. -/
abbrev left (r : Record) := r.a
abbrev right (r : Record) := r.b
abbrev kind (r : Record) := r.c

/-! A node says that a program leads from an input to an output, and where its derivation ends. -/
abbrev program (r : Record) := r.a
abbrev input (r : Record) := r.b
abbrev output (r : Record) := r.c
abbrev after (r : Record) := r.d

structure Is (r : Record) (program input output after : ℕ) : Prop where
  program : r.program = program
  input : r.input = input
  output : r.output = output
  after : r.after = after

end Record

/-- The rules for the `node` at the address `u`, whose program is `part`. Its `first` premise is the
next record, and its `second` comes where the derivation of the first ends. In the last rule,
`second` is used to read a second cell. -/
inductive NodeRule (u : ℕ) (node part first second cell : Record) : Prop where
  | nil : part.kind = 0 ∨ part.kind = 4 → node.after = u + 1 → node.output = 0 →
      NodeRule u node part first second cell
  | id : part.kind = 1 → node.after = u + 1 → node.output = node.input →
      NodeRule u node part first second cell
  | hd : part.kind = 2 → node.after = u + 1 → cell.addr = node.input → node.output = cell.hd →
      NodeRule u node part first second cell
  | tl : part.kind = 3 → node.after = u + 1 → cell.addr = node.input → node.output = cell.tl →
      NodeRule u node part first second cell
  | cons : part.kind = 5 ∨ part.kind = 4 → first.Is part.left node.input cell.hd second.addr →
      second.Is part.right node.input cell.tl node.after → cell.addr = node.output →
      cell.isPair = 1 → NodeRule u node part first second cell
  | comp : part.kind = 6 → first.Is part.right node.input second.input second.addr →
      second.Is part.left second.input node.output node.after →
      NodeRule u node part first second cell
  | caseNil : part.kind = 7 → cell.addr = node.input → cell.hd = 0 →
      first.Is part.left node.input node.output node.after → NodeRule u node part first second cell
  | casePair : part.kind = 7 → cell.addr = node.input → second.addr = cell.hd → second.isPair = 1 →
      first.Is part.right node.input node.output node.after → NodeRule u node part first second cell

/-- Whether a node of the input is a pair, and the numbers of its two children. -/
abbrev Children := Bool × ℕ × ℕ

/-- The condition of unit `u`, which writes `self` and reads `x`, `y` and `z`. The last unit has no
next one, so it may only use the first rule. -/
def Condition (M u : ℕ) (children : Children) (row : Row) (self x y z next : Record) : Prop :=
  if u = 0 then self.hd = 0 ∧ self.tl = 0 ∧ self.isPair = 0 ∧ self.inputCell = 0
  else if u < M ∧ children.1 = true then x.addr = children.2.1 ∧ y.addr = children.2.2 ∧
    z.addr = self.inputCell ∧ z.hd = x.inputCell ∧ z.tl = y.inputCell ∧ z.isPair = 1
  else if u < 2 * M then self.inputCell = 0
  else if u < 3 * M then
    self.left = 2 * M + row.2.1 ∧ self.right = 2 * M + row.2.2 ∧ self.kind = row.1
  else if u = 3 * M then next.program = 2 * M ∧ x.addr = 3 ∧ next.input = x.inputCell
  else if u + 1 = 4 * M then
    self.after = u + 1 ∧ x.addr = self.program ∧ x.kind = 0 ∧ self.output = 0
  else x.addr = self.program ∧ NodeRule u self x next y z

/-- The fixed data: the parts of the program, and the nodes of the input. Node 3 is the whole
input. -/
structure Tables (M : ℕ) (e : Code) where
  row : ℕ → Row
  program : ProgramTable M e row
  node : ℕ → Tree
  children : ℕ → Children
  large : 8 ≤ M
  node_zero : node 0 = .nil
  node_pair : ∀ u < M, (children u).1 = true → (children u).2.1 < M ∧ (children u).2.2 < M ∧
    node u = node (children u).2.1 △ node (children u).2.2
  node_nil : ∀ u < M, ¬ (children u).1 = true → node u = .nil

def Tables.Condition {M : ℕ} {e : Code} (T : Tables M e) (u : ℕ) (self x y z next : Record) : Prop :=
  self.addr = u ∧ Records.Condition M u (T.children u) (T.row (u - 2 * M)) self x y z next

/-! ## The condition on each range of units -/

namespace Condition
variable {M u : ℕ} {children : Children} {row : Row} {self x y z next : Record}

theorem zero : Condition M 0 children row self x y z next ↔
    self.hd = 0 ∧ self.tl = 0 ∧ self.isPair = 0 ∧ self.inputCell = 0 := by
  rw [Condition, ite_eq_left rfl]

theorem pair (h₀ : u ≠ 0) (h : u < M ∧ children.1 = true) :
    Condition M u children row self x y z next ↔ x.addr = children.2.1 ∧ y.addr = children.2.2 ∧
      z.addr = self.inputCell ∧ z.hd = x.inputCell ∧ z.tl = y.inputCell ∧ z.isPair = 1 := by
  rw [Condition, ite_eq_right h₀, ite_eq_left h]

theorem nil (h₀ : u ≠ 0) (h : ¬ (u < M ∧ children.1 = true)) (low : u < 2 * M) :
    Condition M u children row self x y z next ↔ self.inputCell = 0 := by
  rw [Condition, ite_eq_right h₀, ite_eq_right h, ite_eq_left low]

theorem part (high : 2 * M ≤ u) (low : u < 3 * M) : Condition M u children row self x y z next ↔
    self.left = 2 * M + row.2.1 ∧ self.right = 2 * M + row.2.2 ∧ self.kind = row.1 := by
  rw [Condition, ite_eq_right (by omega), ite_eq_right (by grind), ite_eq_right (by omega), ite_eq_left low]

theorem start (positive : 0 < M) : Condition M (3 * M) children row self x y z next ↔
    next.program = 2 * M ∧ x.addr = 3 ∧ next.input = x.inputCell := by
  rw [Condition, ite_eq_right (by omega), ite_eq_right (by grind), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

theorem node (high : 3 * M < u) : Condition M u children row self x y z next ↔
    if u + 1 = 4 * M then self.after = u + 1 ∧ x.addr = self.program ∧ x.kind = 0 ∧ self.output = 0
    else x.addr = self.program ∧ NodeRule u self x next y z := by
  rw [Condition, ite_eq_right (by omega), ite_eq_right (by grind), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

end Condition
end SatTimeSpace.Records
