import Mathlib
import Shared.ProofSystems.Derivation
import Shared.Complexity.Definitions.Encoding
/-!
# The game and its hard instances (Section 3)

The two main theorems can be read without these definitions.
-/
noncomputable section
namespace LargeCoefficients
open ProofSystems

/-- The dimensions of a game. The root is followed by `w + 1` layers of `n` vertices, every vertex has `L` copies, and a
weight has `k + 2` bits. -/
structure Game where
  (w k n L : ℕ)

namespace Game
variable (G : Game)

/-! ## The game (Definition 3.1) -/

abbrev M : ℕ := 2 ^ G.k

/-- The number of vertices. -/
def N : ℕ := 1 + (G.w + 1) * G.n

/-- The root is `none`, and `some (i, s)` is the vertex with number `s` in layer `i + 1`. -/
abbrev Vertex := Option (Fin (G.w + 1) × Fin G.n)

def root : G.Vertex := none

def layer : G.Vertex → ℕ
  | none => 0
  | some (i, _) => i + 1

/-- The vertices outside the last layer. -/
abbrev Inner := {u : G.Vertex // G.layer u < G.w + 1}

/-- The vertex with number `s` in the layer after that of `u`. -/
def next (u : G.Inner) (s : Fin G.n) : G.Vertex := some (⟨G.layer u, u.2⟩, s)

/-- The vertex with number `s` in the last layer. -/
def last (s : Fin G.n) : G.Vertex := some (Fin.last G.w, s)

/-- The places that carry a weight. -/
inductive Weight
  /-- The play starts at copy `j` of the root. -/
  | start (j : Fin G.L)
  /-- The token moves from copy `j` of `u` to copy `j'` of `next u s`. -/
  | move (u : G.Inner) (j : Fin G.L) (s : Fin G.n) (j' : Fin G.L)
  /-- The play ends at copy `j` of `last s`. -/
  | finish (s : Fin G.n) (j : Fin G.L)
deriving DecidableEq

/-- A weight is named by the vertices and copies that it involves. This is how a machine reads it. -/
def Weight.fields {G : Game} : G.Weight → Option (G.Inner × Fin G.L × Fin G.n) × Fin G.L ⊕ Fin G.n × Fin G.L
  | .start j => .inl (none, j)
  | .move u j s j' => .inl (some (u, j, s), j')
  | .finish s j => .inr (s, j)

theorem Weight.fields_injective : Function.Injective (Weight.fields (G := G)) := by
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [fields]

instance : Finite G.Weight := .of_injective _ (Weight.fields_injective G)
instance : Complexity.Coded G.Weight := .comap Weight.fields (Weight.fields_injective G)

/-- `WinsFrom c u j gain`: with the weights `c`, Max has a winning strategy once the token is on copy `j` of `u` and he has
collected `gain`. He wins with a nonnegative total. Min chooses the next vertex, and Max replies with one of its copies. -/
inductive WinsFrom (c : G.Weight → ℤ) : G.Vertex → Fin G.L → ℤ → Prop
  | finish {s j gain} : 0 ≤ gain + c (.finish s j) → WinsFrom c (G.last s) j gain
  | move {u : G.Inner} {j gain} (reply : Fin G.n → Fin G.L) :
      (∀ s, WinsFrom c (G.next u s) (reply s) (gain + c (.move u j s (reply s)))) → WinsFrom c u j gain

abbrev InputBit := G.Weight × Fin (G.k + 2)

/-- The number of input bits. -/
def m : ℕ := Nat.card G.InputBit

/-- A weight `c` is given by the bits of `c + 2M`, the least significant first. -/
def weights (x : G.InputBit → Bool) (e : G.Weight) : ℤ := (Nat.ofBits fun i => x (e, i) : ℤ) - 2 * G.M

/-- The input bits of weights that lie in `[-2M, 2M)`. -/
def bits (c : G.Weight → ℤ) (bit : G.InputBit) : Bool := (c bit.1 + 2 * G.M).toNat.testBit bit.2

open Classical in
/-- The function WIN: Max, who begins by choosing a copy of the root, has a winning strategy. -/
def win (x : G.InputBit → Bool) : Bool := ∃ j, G.WinsFrom (G.weights x) G.root j (G.weights x (.start j))

/-! ## Rows and columns -/

/-- A row gives every vertex a true copy and a potential `p`. -/
abbrev Row := G.Vertex → Fin G.L × Fin G.M

/-- A column gives every copy a number `s`, which names its successor, and a potential `q`. In the last layer `s` is a bit
position. -/
abbrev Column := G.Vertex × Fin G.L → Fin G.n × Fin (2 * G.M)

/-- Along the true copies the weights of a row telescope to 0. The others are as low as possible. -/
def rowWeights (x : G.Row) : G.Weight → ℤ :=
  let copy u := (x u).1
  let p u : ℤ := (x u).2.val
  fun
  | .start j => if j = copy G.root then -p G.root else -(2 * G.M)
  | .move u j s j' => if j = copy u ∧ j' = copy (G.next u s) then p u - p (G.next u s) else -(2 * G.M)
  | .finish s j => if j = copy (G.last s) then p (G.last s) else -(2 * G.M)

/-- Along the successors the weights of a column telescope to less than 0. The others are as high as possible. -/
def columnWeights (y : G.Column) : G.Weight → ℤ :=
  let q u j : ℤ := (y (u, j)).2.val
  fun
  | .start j => -q G.root j
  | .move u j s j' => if s = (y (u, j)).1 then q u j - q (G.next u s) j' else 2 * G.M - 1
  | .finish s j => let position := (y (G.last s, j)).1.val; 2 ^ position * (q (G.last s) j / 2 ^ position) - 1

/-! ## Triangle-dags (Definition 3.3) -/

/-- A node is a row function `a` and a column function `b`. -/
structure Node where
  a : G.Row → ℝ
  b : G.Column → ℝ

/-- The pair `(x, y)` lies in the triangle of the node. -/
def Node.Contains {G : Game} (g : G.Node) (x : G.Row) (y : G.Column) : Prop := g.b y < g.a x

/-- A node is a leaf, on whose triangle some input bit is 1 in the row and 0 in the column, or a union node, whose triangle
is covered by those of its two premises. -/
inductive DagStep : List G.Node → G.Node → Prop
  | leaf {g : G.Node} (bit : G.InputBit) :
      (∀ x y, g.Contains x y → G.bits (G.rowWeights x) bit = true ∧ G.bits (G.columnWeights y) bit = false) → DagStep [] g
  | union {g g' g'' : G.Node} : (∀ x y, g.Contains x y → g'.Contains x y ∨ g''.Contains x y) → DagStep [g', g''] g

/-- A sequence of leaves and union nodes that arrives at the triangle of all pairs. -/
def TriangleDag (nodes : List G.Node) : Prop := Derivation G.DagStep nodes ∧ ∃ g ∈ nodes, ∀ x y, g.Contains x y

/-! ## Parameters -/

/-- The standing assumptions of Section 3.1. -/
structure Admissible : Prop where
  four_le_w : 4 ≤ G.w
  six_mul_w_le : 6 * G.w ≤ G.n
  k_lt_n : G.k < G.n
  dvd_L : 8 * G.n * G.w ∣ G.L
  le_L : 22 * G.n * G.w ^ 2 * Real.log (4 * G.N * G.L + 4) ≤ G.L

/-- The number of values in Theorem 3.4. -/
def R : ℝ := G.M / (G.w * (4 * G.N + 2) ^ G.w)

/-- The game with the parameters of Section 5.1. -/
def standard (w : ℕ) : Game :=
  let lg := Nat.clog 2 w
  let k := 8 * w * lg
  { w, k, n := k + 1, L := 320 * (k + 1) * w ^ 2 * lg }

end Game
end LargeCoefficients
