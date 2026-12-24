import ConcreteGap.Parameters.Range
import ConcreteGap.Parameters.Ranges.Fields

/-! # Parameters as a table, with one line for each stage -/

namespace ConcreteGap
open Complexity

/-- One stage. Its class is written with the last letter first. The numbers `w`, `m` and `v` are the degrees of its three
fields. The last three are used only in the analysis. -/
structure Line where
  (word label : List F2)
  (w θ μ κ f m v η logC : ℕ)
  (ν χ E : ℚ)
deriving Inhabited

/-- All stages. -/
abbrev Table : Type := List Line

/-- The line of stage `j`. -/
def Table.line (t : Table) (j : ℕ) : Line := t.getD j default

/-- The parameters in a table, still without columns. -/
def Table.parameters (t : Table) (code : BaseCode) (lam W : ℕ) : Parameters :=
  { a := code.r, columns := 0, K := t.length, word j := (t.line j).word, label j := (t.line j).label, code, lam, W,
    stage j :=
      let s := t.line j
      { s with maskField := sparseModulus s.w, hash := { s with F := sparseModulus s.m, V := sparseModulus s.v } } }

end ConcreteGap
