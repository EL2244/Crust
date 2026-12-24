import Bisection.Certificate.Packed
import Bisection.Certificate.WeightTables

/-! # Computing the sums over the grid

This program bounds the three sums of Lemma 7.5 from below: the one at a vertex, which leads from two tables `P` to a
table `D`, the one along an arc, which leads from `D` to `P`, and the one at an edge, which leads from two tables `D`
to a probability.

At a vertex, the sum `s = x' + x'' + y` of the three entering arcs is the same for both factors `P (x', x'' + y)` and
`P (x'', x' + y)`. So a table has a row for each `s`, and the inner sum is a product of two rows. What remains is to
add up rows with weights, once the entries have been moved so that the weight is constant along each row. -/

namespace Bisection.Certificate

/-- A function `P (x, z)` on the grid. Its value is the digit `176 - x` of the row `448 + x + z`. -/
structure Table where
  rows : Rows
  /-- A row has 352 digits of 34 bits. -/
  trimmed : ∀ i, ∃ n : Nat, rows.row i = n.land (entryMask 352 1)

namespace Table

def mask : Nat := entryMask 352 1

def guards : Nat := pattern 352 1 fun _ => 2 ^ 83

def of (f : Nat → Nat) : Table := ⟨.of fun i => (f i).land mask, fun i => ⟨f i, rfl⟩⟩

def zero : Table := of fun _ => 0

def sum (tables : List Table) : Table := of fun i => sumOver tables (·.rows.row i)

/-- The positive part of the difference. -/
def monus (A B : Table) : Table := of fun i => Certificate.monus guards (A.rows.row i) (B.rows.row i)

/-- The table with the value `f x / 2 ^ 40` at `(x, z)`. -/
def const (f : Int → Nat) : Table :=
  let row := pattern 352 1 fun j => f (176 - j) % 2 ^ 84
  of fun _ => row

/-- The rows with `-S ≤ x + z < S`. -/
def toList (S : Nat) (A : Table) : List Nat := (List.range (2 * S)).map fun k => force (448 - S + k) A.rows.row

/-- The table with the given rows, from `x + z = -S` on. -/
def ofList (S : Nat) (rows : List Nat) : Table :=
  of fun i => bif (448 - S).ble i && i.blt (448 + S) then force (i - (448 - S)) (nth rows · 0) else 0

end Table

/-- The Gaussian density, rounded down. It belongs to the event that always holds. -/
def densityTable : Table := .const fun x => densityBelow x / 2 ^ 20

/-- The sum (7.6) for a vertex with this label and these tables for the two branches behind it. -/
structure Term where
  label : Label
  left : Table
  right : Table

/-! In what follows only the points with `|s| ≤ S` and `|x|, |y| ≤ X` are kept, where `X ≤ 176`. -/

variable (S X : Nat)

/-- The sum of the terms over `x'`, at fixed `s` and `y` and without the noise. It is in the row `448 + s` and the
column `X + y`. At most 128 terms of a label are kept, so that no digit overflows. A product of two rows has
`x' + x'' = z` in the digit `352 - z`, and `800 = 352 + 448`. -/
def convolve (terms : List Term) : Rows :=
  let mask := entryMask (2 * X) 1
  let groups := labels.map fun l => (l, (terms.filter (Term.label · = l)).take 128)
  .of fun i => roundDown mask <| sumOver groups fun group =>
    bif (labelWeight group.1 i).beq 0 then 0 else
      let products := sumOver group.2 fun t => (t.left.rows.row i).mul (t.right.rows.row i)
      (labelWeight group.1 i).mul <| roundDown mask <|
        (products.shiftLeft (84 * (X + i - 800))).shiftRight (84 * (800 - (X + i)))

/-- The tables `D (x, y)`, one block for each list of terms, in the row `X - x` and the column `X + y`. -/
def vertexStep (sums : List (List Term)) : Rows :=
  let mask := entryMask (2 * X) sums.length
  let blocks := sums.map (convolve X)
  let bySum := Rows.skew (2 * X) sums.length <| .of fun i =>
    bif (448 - S).ble i && i.blt (448 + S) then join (2 * X) blocks (·.row i) else 0
  .of fun r => roundDown mask (bySum.weighted (nth sumWeights (176 + X - r) []) (lastSum (X - r) + 449 - X).toNat)

/-- From the tables `D (x, y)` to the tables `P (x, z)`, in the row `448 + x + z` and the column `X - x`. -/
def arcStep (blocks : Nat) (D : Rows) : Rows :=
  let mask := entryMask (2 * X) blocks
  let byValue := D.transpose (2 * X) blocks
  Rows.skew (2 * X) blocks <| .of fun i => bif i.blt (184 + X) then 0 else
    roundDown mask (byValue.weighted (nth valueWeights (i - (184 + X)) []) (lastValue (i - 448 - X) + 1 + X).toNat)

/-- A lower bound for the table `P` of each list of terms. -/
def tablesOf (sums : List (List Term)) : List Table :=
  let P := arcStep X sums.length (vertexStep S X sums)
  (List.range sums.length).map fun b =>
    let block := P.block (2 * X) b
    .of fun i => block.row i <<< (84 * (176 - X))

/-- A lower bound for the sum over the grid of `D (x, y) D' (y, x)`, at the scale `2 ^ 80`, added up over the given
pairs of lists of terms. -/
def edgeTotal (sums : List (List Term)) (pairs : List (Nat × Nat)) : Nat :=
  let D := vertexStep S X sums
  let transposed := D.transpose (2 * X) sums.length
  sumOver pairs fun (b, b') =>
    let left := D.block (2 * X) b
    let right := transposed.block (2 * X) b'
    sumOver (List.range (2 * X)) fun r => force r fun r => force (2 * X - r) fun r' =>
      digit ((left.row r).mul (right.row r')) (2 * X)

end Bisection.Certificate
