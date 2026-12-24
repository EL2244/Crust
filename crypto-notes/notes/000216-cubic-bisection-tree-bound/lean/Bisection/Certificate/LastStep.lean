import Bisection.Certificate.Loops
import Bisection.Certificate.Program

/-! # The program for the last step (7.8)

From the distribution of the messages it bounds the probabilities that one end and that both ends of an edge have the
color `c`. Messages are written as `c` sees them. -/

namespace Bisection.Certificate

/-- What the colors on an edge need to know about one of its ends. -/
structure Kind where
  /-- The message that it sends along the edge. -/
  sends : Int
  /-- The least reply that gives it the color `c`, or 6 if none does. -/
  needs : Int
  deriving DecidableEq

/-- The kind of a vertex with the label `l` that hears `a` and `b` from its other two neighbors. -/
def kindOf (c : Bool) (l : Label) (a b : Int) : Kind where
  sends := Ψ (l.seenBy c) a b
  needs := (messageList.reverse.find? fun m => colorOf l (seenBy c a) (seenBy c b) (seenBy c m) = c).getD 6

/-- All the terms `J (x, y; l, a, b)`, each with its kind. -/
def kindsAndTerms (c : Bool) (P : State) : List (Kind × Term) :=
  [Label.pinnedBlue, .pinnedRed].map (fun l => (kindOf c l (-5) (-5), pinnedTerm l)) ++
    [Label.blue, .red].flatMap fun l => messageList.flatMap fun a => messageList.map fun b =>
      (kindOf c l a b, ⟨l, P.mass a, P.mass b⟩)

/-- The kinds that occur. -/
def kindList (c : Bool) (P : State) : List Kind := ((kindsAndTerms c P).map (·.1)).eraseDups

/-- The terms of each kind. -/
def termsByKind (c : Bool) (P : State) : List (List Term) :=
  (kindList c P).map fun kind => ((kindsAndTerms c P).filter (·.1 = kind)).map (·.2)

/-- The positions of the pairs of kinds for which the event `F` holds. The arguments of `F` say whether the two ends
have the color `c`. -/
def pairsOfKinds (c : Bool) (P : State) (F : Bool → Bool → Bool) : List (Nat × Nat) :=
  (kindList c P).zipIdx.flatMap fun (a, i) => (kindList c P).zipIdx.filterMap fun (b, j) =>
    if F (a.needs ≤ b.sends) (b.needs ≤ a.sends) then some (i, j) else none

/-- A lower bound for the right-hand side of (7.8), at the scale `2 ^ 80` and without the factor `κ²`. -/
def lastStep (c : Bool) (P : State) (F : Bool → Bool → Bool) : Nat :=
  edgeTotal 352 176 (termsByKind c P) (pairsOfKinds c P F)

/-! ## The same in two halves, to save memory -/

/-- The first half computes the tables `D`. -/
def lastTables (c : Bool) (P : State) : Stored :=
  let D := vertexStep 352 176 (termsByKind c P)
  [(List.range (2 * 176)).map (force · D.row)]

/-- `edgeTotal`, given the rows of the tables `D`. -/
def edgeTotalFrom (X blocks : Nat) (rows : List Nat) (pairs : List (Nat × Nat)) : Nat :=
  let D := Rows.of (nth rows · 0)
  sumOver pairs fun (b, b') =>
    sumOver (List.range (2 * X)) fun r => force r fun r => force (2 * X - r) fun r' =>
      digit (((D.block (2 * X) b).row r).mul (((D.transpose (2 * X) blocks).block (2 * X) b').row r')) (2 * X)

theorem edgeTotal_eq (S X : Nat) (sums : List (List Term)) (pairs : List (Nat × Nat)) : edgeTotal S X sums pairs =
    edgeTotalFrom X sums.length ((List.range (2 * X)).map (force · (vertexStep S X sums).row)) pairs := by
  simp only [edgeTotal, edgeTotalFrom, sumOver_eq, force_eq]
  generalize vertexStep S X sums = D
  refine congrArg _ (List.map_congr_left fun _ _ => congrArg _ (List.map_congr_left fun r hr => ?_))
  rw [List.mem_range] at hr
  have inside (i : Nat) : i % (2 * X) < 2 * X := Nat.mod_lt _ (by omega)
  simp [Rows.block, Rows.transpose, hr, inside]

/-- The second half. -/
def lastStepFrom (c : Bool) (P : State) (tables : Stored) (F : Bool → Bool → Bool) : Nat :=
  edgeTotalFrom 176 (termsByKind c P).length (tables.headD []) (pairsOfKinds c P F)

theorem lastStep_eq (c : Bool) (P : State) (F : Bool → Bool → Bool) :
    lastStep c P F = lastStepFrom c P (lastTables c P) F := by
  rw [lastStep, lastStepFrom, lastTables, edgeTotal_eq, List.headD_cons]

end Bisection.Certificate
