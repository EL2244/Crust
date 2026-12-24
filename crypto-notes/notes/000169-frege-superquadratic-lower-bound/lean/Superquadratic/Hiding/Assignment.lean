import Superquadratic.Hiding.Labelings
/-!
# The random assignment (Section 9.3)
-/
noncomputable section
namespace Superquadratic
variable [Parameters]

instance : DecidableEq Tile := Classical.decEq _
instance : DecidableEq Labeling := Classical.decEq _

/-- The tiles that a bucket receives from a set of labelings. -/
def received (D : Finset Labeling) (B : Bucket) : Finset Tile :=
  (D.image (tile · B.site)).filter (address B.stage · = B.address)

/-- A bucket lists the tiles that it receives, in an order that depends only on their set. If there are too many, it is
left empty. -/
def listing (S : Finset Tile) : List Tile := if S.card ≤ 21 * μ + 1 then S.toList else []

/-- The assignment determined by the tables and a set of labelings. -/
def assignment (T : Tables) (D : Finset Labeling) : Variable → Bool
  | .table t j k => T t j k = 1
  | .occupied B p => p.val < (listing (received D B)).length
  | .tile B p c part k => (listing (received D B))[p.val]?.getD 0 c part k = 1

/-- The background 𝒟 consists of the decoys with these seeds. -/
def background (T : Tables) {n : ℕ} (seeds : Fin n → Seed) : Finset Labeling := Finset.univ.image fun i => decoy T (seeds i)

/-- The seeds of N − 1 decoys, and the planted seed. -/
abbrev Seeds := (Fin (N - 1) → Seed) × Seed

/-- The tables and the seeds. -/
abbrev World := Tables × Seeds

-- These shortcuts keep the search for instances small.
instance : Finite Seed := inferInstance
instance : Finite Seeds := inferInstance
instance : Finite World := inferInstance

namespace World
variable (W : World)

abbrev tables : Tables := W.1
abbrev decoySeeds : Fin (N - 1) → Seed := W.2.1
abbrev plantedSeed : Seed := W.2.2
protected abbrev background : Finset Labeling := background W.tables W.decoySeeds
protected abbrev renumbered : Tables := renumbered W.tables W.plantedSeed
protected abbrev version (ζ : State) : Labeling := version W.tables W.plantedSeed ζ

/-- The tables are legal, every bucket has room for one more tile, and no two labelings share an identifier. -/
structure Regular : Prop where
  legal : Legal W.tables
  room : ∀ B, (received W.background B).card ≤ 21 * μ
  decoys_distinct : ∀ x i i', (W.decoySeeds i).1 x = (W.decoySeeds i').1 x → i = i'
  versions_distinct : ∀ x i ζ, (W.decoySeeds i).1 x ≠ W.version ζ x .id

end World
end Superquadratic
