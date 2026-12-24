import Superquadratic.Definitions.Cylinder
import Superquadratic.Definitions.Tseitin
/-!
# The constraints and the tautologies (Section 7.3)

This is Definition 7.1, with its quantifiers expanded into formulas.
-/
namespace Superquadratic
open ProofSystems.Frege

/-- All strings of n bits. -/
def strings (n : ℕ) : List (Fin n → Bit) := (List.range (2 ^ n)).map fun i k => (i / 2 ^ k.val : ℕ)

section
variable [Parameters]

/-- The variables for the tile at a position of a bucket. -/
def tileAt (B : Bucket) (p : Position) : TileOf (Formula Variable) := fun c part k => .var (.tile B p c part k)

/-- Every tile that lies in the bucket satisfies φ. -/
def everyIn (B : Bucket) (φ : TileOf (Formula Variable) → Formula Variable) : Formula Variable :=
  all (List.finRange _) fun p => .var (.occupied B p) ⇒ φ (tileAt B p)

/-- Some tile that lies in the bucket satisfies φ. -/
def someIn (B : Bucket) (φ : TileOf (Formula Variable) → Formula Variable) : Formula Variable :=
  any (List.finRange _) fun p => .var (.occupied B p) ⋏ φ (tileAt B p)

def sameLabel (A B : Part → Fin (21 * μ) → Formula Variable) : Formula Variable :=
  all [.id, .f, .g] fun part => equal (A part) (B part)

def liesIn (θ : TileOf (Formula Variable)) (B : Bucket) : Formula Variable :=
  someIn B fun ϑ => all [.here, .right, .up, .diagonal] fun c => sameLabel (ϑ c) (θ c)

/-- The word T_z[j], which is zero if z is odd. -/
def entryAt (z : Zone) (j : Index) (k : Fin (21 * μ)) : Formula Variable :=
  if z.val % 2 = 0 then .var (.table ⟨z / 2, by omega⟩ j k) else .const false

namespace Condition
variable (x : Site) (a : Address)

/-- Every tile is at its own address, and is passed on to the next hash table. -/
def routing : Formula Variable :=
  (all (List.range (14 * μ + 1)) fun ℓ => everyIn ⟨x, ℓ, a⟩ fun θ => equal (address ℓ θ) (constants a)) ⋏
  all (List.range (14 * μ)) fun ℓ => everyIn ⟨x, ℓ, a⟩ fun θ =>
    liesIn θ ⟨x, ℓ + 1, a⟩ ⋎ liesIn θ ⟨x, ℓ + 1, toggle ℓ a⟩

/-- The upper half of every tile is the lower half of a tile at the site above. -/
def up : Formula Variable :=
  everyIn ⟨x, 7 * μ, a⟩ fun θ => someIn ⟨x.up, 0, a⟩ fun ϑ =>
    sameLabel (ϑ .here) (θ .up) ⋏ sameLabel (ϑ .right) (θ .diagonal)

/-- Tiles side by side that agree on their lower common label agree on the upper one. -/
def side : Formula Variable :=
  everyIn ⟨x, 14 * μ, a⟩ fun θ => everyIn ⟨x.right, 0, a⟩ fun ϑ =>
    sameLabel (ϑ .here) (θ .right) ⇒ sameLabel (ϑ .up) (θ .diagonal)

/-- The word f above a site is the sum of the words f and g at the site and the word g on its right. -/
def sum : Formula Variable :=
  everyIn ⟨x, 0, a⟩ fun θ => equal (θ .up .f) fun k => plus (plus (θ .here .f k) (θ .here .g k)) (θ .right .g k)

/-- The top row is zero, except that each site o_z holds the entry that its address selects. -/
def top : Formula Variable :=
  everyIn ⟨x, 0, a⟩ fun θ =>
    equal (θ .here .f) (if x = topMiddle x.zone then entryAt x.zone (firstBits a) else constants 0)

/-- At address zero there is a tile whose lower half is zero. -/
def bottom : Formula Variable :=
  someIn ⟨x, 0, 0⟩ fun θ => sameLabel (θ .here) (fun _ => constants 0) ⋏ sameLabel (θ .right) fun _ => constants 0

end Condition

open Condition in
/-- The constraint for a site and an address. -/
def siteConstraint (x : Site) (a : Address) : Formula Variable :=
  routing x a ⋏ up x a ⋏ side x a ⋏ sum x a ⋏
    (if x.height.val = H then top x a else .const true) ⋏ (if x.height.val = 0 then bottom x else .const true)

/-- (Tables): these seven entries, one from each table, do not sum to zero. -/
def tablesConstraint (j : Fin 7 → Index) : Formula Variable :=
  ∼(equal (fun k => ((List.finRange 7).map fun t => .var (.table t (j t) k)).foldr plus (.const false)) (constants 0))

/-- All the sites. -/
def sites : List Site := (List.range width).flatMap fun c : ℕ => (List.finRange (H + 1)).map fun h => ⟨c, h⟩

/-- All the tuples of seven indices. -/
def indexTuples : List (Fin 7 → Index) := (strings (7 * μ)).map fun a t k => a ⟨7 * k + t, by omega⟩

def constraints : List (Formula Variable) :=
  (sites.flatMap fun x => (strings (7 * μ)).map (siteConstraint x)) ++ indexTuples.map tablesConstraint

/-- The 3-DNF that says that the constraints do not all hold. -/
def τ : Formula ℕ := tseitin constraints

end

/-- The formula τₙ is τ for the largest b ≥ 1 with N r ≤ n, or for b = 1 if there is none. Here N r = 2^((14κ + 1) b). -/
def family (κ n : ℕ) : Formula ℕ := @τ ⟨κ, max 1 (Nat.log 2 n / (14 * κ + 1))⟩

end Superquadratic
