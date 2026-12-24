import Mathlib
/-!
# The parameters, the cylinder and its tiles (Sections 7.1 and 7.2)

The names are the paper's. Bits are numbered from 0.
-/
namespace Superquadratic

/-- The constant κ, and the integer b that tends to infinity. Everything else is a function of these two. -/
class Parameters where
  κ : ℕ
  b : ℕ
export Parameters (κ b)

/-- The three words of a label. -/
inductive Part | id | f | g deriving DecidableEq
/-- The four labels of a tile: at a site, and at its right, upper and upper right neighbors. -/
inductive Corner | here | right | up | diagonal deriving DecidableEq

abbrev Bit := ZMod 2
abbrev Zone := Fin 14

variable [Parameters] {α : Type}

def r : ℕ := 2 ^ b
def u : ℕ := r ^ 2
/-- The number of bits of an index. -/
def μ : ℕ := 2 * b * κ
/-- The number of entries of a table. It equals u^κ. -/
def m : ℕ := 2 ^ μ
/-- The number of addresses. -/
def N : ℕ := m ^ 7
def s : ℕ := 30 * κ
/-- Each of the 14 zones has 2w + 1 columns. -/
def w : ℕ := 7 ^ (s + 4)
/-- The height of the top row. -/
def H : ℕ := (42 * κ + 1) * w
/-- The number of columns. -/
def width : ℕ := 14 * (2 * w + 1)
instance : NeZero width := ⟨by unfold width; omega⟩

/-- A point of the cylinder. -/
@[ext] structure Site where
  column : ZMod width
  height : Fin (H + 1)
deriving DecidableEq, Fintype

def Site.right (x : Site) : Site := ⟨x.column + 1, x.height⟩
/-- A site in the top row is its own upper neighbor. -/
def Site.up (x : Site) : Site := ⟨x.column, Fin.clamp (x.height + 1) H⟩
def Site.zone (x : Site) : Zone := ⟨x.column.val / (2 * w + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 x.column.val_lt⟩
/-- The site o_z, at the top of the middle column of zone z. -/
def topMiddle (z : Zone) : Site := ⟨(z * (2 * w + 1) + w : ℕ), Fin.last H⟩

abbrev Word := Fin (21 * μ) → Bit
abbrev Address := Fin (7 * μ) → Bit
abbrev Index := Fin μ → Bit
/-- Four labels of three words each. The "bits" have type α, so that they can also be formulas. -/
abbrev TileOf (α : Type) := Corner → Part → Fin (21 * μ) → α

/-- The address of a tile in hash table number ℓ. As ℓ goes from 0 to 14μ it changes bit by bit, from a prefix of the
tile's own identifier to a prefix of the identifier above, and then to a prefix of the identifier on the right. -/
def address (ℓ : ℕ) (θ : TileOf α) (k : Fin (7 * μ)) : α :=
  θ (if ℓ ≤ k then .here else if ℓ ≤ k + 7 * μ then .up else .right) .id ⟨k, by omega⟩

/-- Negates the one bit of an address that can change between the hash tables ℓ and ℓ + 1. -/
def toggle (ℓ : ℕ) (a : Address) : Address := fun k => if k = ℓ % (7 * μ) then a k + 1 else a k

/-- The first μ bits of an address. -/
def firstBits (a : Address) : Index := Fin.take μ (by omega) a

/-- The bucket (x, ℓ, a) is at address a in hash table number ℓ of the site x. -/
@[ext] structure Bucket where
  site : Site
  stage : ℕ
  address : Address
deriving DecidableEq

/-- The positions of a bucket. -/
abbrev Position := Fin (21 * μ + 1)

inductive Variable
  /-- Bit k of entry j of table t, which is the table of zone 2t. -/
  | table (t : Fin 7) (j : Index) (k : Fin (21 * μ))
  /-- Whether a position of a bucket is occupied. -/
  | occupied (B : Bucket) (p : Position)
  /-- One bit of the tile at a position of a bucket. -/
  | tile (B : Bucket) (p : Position) (c : Corner) (part : Part) (k : Fin (21 * μ))
deriving DecidableEq

end Superquadratic
