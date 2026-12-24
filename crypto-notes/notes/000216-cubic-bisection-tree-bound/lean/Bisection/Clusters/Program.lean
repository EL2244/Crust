import Bisection.Certificate.Tables
import Bisection.Clusters.Edges

/-! # The program for the patterns

It works up through a pattern, one vertex at a time, with the same three sums as the program for the rounds. That its
results are lower bounds is proved in `Bisection.Clusters.Soundness`. -/

namespace Bisection.Certificate

/-- A table `P` for the branches that show some pattern below an edge of this color, and send this message. -/
structure Entry where
  edge : Bool
  message : Int
  table : Table

/-- The tables of a pattern. Those that hardly matter are left out. -/
abbrev Family : Type := List Entry

/-- A family has at most one table for each of the 22 pairs of a color and a message. -/
abbrev Family.IsTidy (F : Family) : Prop := (F.map fun a => (a.edge, a.message)).Nodup ∧ F.length ≤ 22

/-- For each color of the edge and each message, the terms whose sum is the table `D` of a pattern. -/
def Sums : Type := Bool → Int → List Term

/-! ## Stable branches -/

/-- The Gaussian density, rounded up. -/
def densityCeiling : Table := .const fun x => densityAbove x / 2 ^ 20 + 1

/-- The inequality (A.1), for `P` in place of `D`: the tables of the stable branches, from the tables `tail c m` of the
branches that favor the color `c` by at least `m`. -/
def Family.stable (tail : Bool → Int → Table) : Family :=
  [false, true].flatMap fun e => (between (-5) 5).map fun m =>
    ⟨e, m, (tail true m).monus (densityCeiling.monus (tail false (-m)))⟩

/-- The stable branches whose top vertex accepts the color `c` from its edge. -/
def Family.accepting (stable : Family) (c : Bool) : Family := stable.filter fun a => a.edge = c ∧ Accepts a.message c

/-! ## One vertex -/

/-- The entries `b` that, together with the label `l` and the entry `a`, give a term of (A.2) for the color `c`, the
edge `e` and the message `m`. -/
def partners (c e : Bool) (m : Int) (l : Label) (a : Entry) (B : Family) : Family :=
  B.filter fun b => Ψ l a.message b.message = m ∧ edgeBehind l e a.message b.message = a.edge ∧
    edgeBehind l e b.message a.message = b.edge ∧ colorOf l a.message b.message (pull e) = c

namespace Sums

/-- The sum (A.2), for a vertex of the color `c` with the tables `A` and `B` behind it. -/
def node (c : Bool) (A B : Family) : Sums := fun e m =>
  labels.flatMap fun l => A.flatMap fun a =>
    bif (partners c e m l a B).isEmpty then [] else [⟨l, a.table, .sum ((partners c e m l a B).map (·.table))⟩]

/-- This and the next two follow the patterns of the same names. -/
def or (s t : Sums) : Sums := fun e m => s e m ++ t e m

def mixed (c : Bool) (A B : Family) : Sums := or (node c A B) (node c B A)

def deep (c : Bool) (interior boundary : Family) : Sums := or (node c interior interior) (mixed c interior boundary)

/-- A leaf of the color `c` whose message is strongly opposed to the color of its edge. -/
def opposed (c : Bool) (stable : Family) : Sums := fun e m => if Accepts m e then [] else node c stable stable e m

/-- The rows of the tables `P` for the listed edge colors and messages. -/
def save (s : Sums) (keep : List (Bool × Int)) : Stored :=
  (tablesOf 128 120 (keep.map fun key => s key.1 key.2)).map (·.toList 128)

end Sums

/-- Reads the rows back. -/
def Family.load (keep : List (Bool × Int)) (rows : Stored) : Family :=
  keep.map fun key => ⟨key.1, key.2, .ofList 128 (nth rows (keep.idxOf key) [])⟩

/-- The tables `F` are those that the program finds for the sums `s`. -/
def Family.Tabulates (F : Family) (s : Sums) : Prop := F.IsTidy ∧ ∃ keep, F = load keep (s.save keep)

/-! ## The edge -/

/-- Up to the factor `κ²`, a lower bound for the probability, in millionths, that an edge has the color `e`, and that
its two branches show two patterns and send messages from two lists. -/
def edgeBound (e : Bool) (s : Sums) (ms : List Int) (s' : Sums) (ms' : List Int) : Nat :=
  let keys := ms.map (true, ·) ++ ms'.map (false, ·)
  let pairs := ms.flatMap fun m =>
    (ms'.filter fun m' => decide (0 < m + m') = e).map fun m' => (keys.idxOf (true, m), keys.idxOf (false, m'))
  10 ^ 6 * edgeTotal 128 120 (keys.map fun key => (bif key.1 then s else s') e key.2) pairs / 2 ^ 80

end Bisection.Certificate
