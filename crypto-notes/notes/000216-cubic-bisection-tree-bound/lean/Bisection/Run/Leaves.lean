import Bisection.Clusters.Program
import Bisection.Run.Final

/-! # The tables of the smallest patterns

Each `tabulate` computes the tables of one pattern of `Bisection.Clusters.Patterns`, for the edge colors and messages
that contribute the most, and has the kernel check them. `RedClusters` and `BlueClusters` go on from here. -/

namespace Bisection.Certificate

-- One computation at a time, to save memory.
set_option Elab.async false

open Lean in
/-- `tabulate F := s keeping keep` stores the tables `F` of the sums `s`, and proves `F.tabulates : F.Tabulates s`. -/
scoped macro "tabulate " F:ident " := " s:term " keeping " keep:term : command =>
  let rows := mkIdent (F.getId ++ `rows)
  `(store $rows := Sums.save $s $keep
    noncomputable def $F : Family := .load $keep $rows
    theorem $(mkIdent (F.getId ++ `tabulates)) : Family.Tabulates $F $s :=
      ⟨by decide, $keep, congrArg (Family.load $keep) (by decide +kernel : $rows = Sums.save $s $keep)⟩)

/-- These messages, below a blue edge. -/
def blueEdge (messages : List Int) : List (Bool × Int) := messages.map (false, ·)

/-- These messages, below a red edge. -/
def redEdge (messages : List Int) : List (Bool × Int) := messages.map (true, ·)

/-- The tails of the messages one round after `earlierState c`, on more rows than the rounds keep. -/
noncomputable def computeTails (c : Bool) : Stored := (nextTails c (earlierState c) (earlierState c)).map (·.toList 128)

store redTails := computeTails true
store blueTails := computeTails false

noncomputable def tails (c : Bool) : Stored := bif c then redTails else blueTails

theorem tails_eq (c : Bool) : tails c = computeTails c := by cases c <;> decide +kernel

/-- The tables of the stable branches. -/
noncomputable def stableTables : Family := .stable fun c m => .ofList 128 (nth (tails c) (5 - m).toNat [])

tabulate redOpposed := .opposed true stableTables keeping blueEdge [4, 5]
tabulate blueOpposed := .opposed false stableTables keeping blueEdge [4, 5]

noncomputable def redLeaf : Family := stableTables.accepting true ++ redOpposed
noncomputable def blueLeaf : Family := stableTables.accepting false ++ blueOpposed

tabulate blueBoundary := .mixed false blueLeaf redLeaf keeping blueEdge [-5, -1, 0, 1, 2, 3, 4, 5]

end Bisection.Certificate
