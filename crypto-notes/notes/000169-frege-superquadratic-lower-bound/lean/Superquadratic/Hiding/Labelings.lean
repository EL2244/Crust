import Superquadratic.Geometry
import Superquadratic.Tautologies.Conditions
/-!
# Decoys, the planted labeling and its versions (Section 9.1)

A decoy is correct except that its bottom row is not zero. The planted labeling starts from zero, so it must be wrong
somewhere. It has one version for each state of each zone, which is correct in that zone.
-/
namespace Superquadratic
variable [Parameters]

abbrev Labeling := Site → Label

def Site.corner (x : Site) : Corner → Site
  | .here => x
  | .right => x.right
  | .up => x.up
  | .diagonal => x.up.right

/-- The tile λ[x]. -/
def tile (l : Labeling) (x : Site) : Tile := fun c => l (x.corner c)

/-- The labeling Λ(p, Ψ, σ), with identifiers p and potential Ψ. All its tiles satisfy (Sum). -/
def Λ (p Ψ : Site → Word) (σ : ZMod width → Word) (x : Site) : Label
  | .id => p x
  | .f => Ψ x + Ψ x.right + σ x.column
  | .g => Ψ x + Ψ x.up

/-- Identifiers p and a potential ψ. -/
abbrev Seed := (Site → Word) × (Site → Word)

/-- The index that the identifier at o_z selects. -/
def selected (p : Site → Word) (z : Zone) : Index := firstBits (pointer (p (topMiddle z)))

/-- **Definition 9.1.** The potential vanishes on the top row, and σ is the top row that (Top) demands. -/
def decoy (T : Tables) (d : Seed) : Labeling :=
  Λ d.1 (fun x => if x.height.val < H then d.2 x else 0) fun c =>
    let x : Site := ⟨c, Fin.last H⟩
    if x = topMiddle x.zone then entry T x.zone (selected d.1 x.zone) else 0

/-- The identifiers p̃ of the planted labeling vanish in rows 0 and 1. -/
def plantedIds (seed : Seed) (x : Site) : Word := if 1 < x.height.val then seed.1 x else 0

/-- Its potential ψ̃ vanishes in rows 0, 1 and H. -/
def plantedPotential (seed : Seed) (x : Site) : Word := if 1 < x.height.val ∧ x.height.val < H then seed.2 x else 0

/-- The labeling λ₀. -/
def planted (seed : Seed) : Labeling := Λ (plantedIds seed) (plantedPotential seed) 0

/-- The tables V. They let a zone read a prescribed entry while its identifier at o_z stays uniform. -/
def renumbered (T : Tables) (seed : Seed) : Tables := fun t j => T t (selected seed.1 ⟨2 * t, by omega⟩ + j)

/-- A state (z, j, P): zone z reads the entry V_z[j], and the entries read to its left sum to P. -/
@[ext] structure State where
  zone : Zone
  index : Index
  sum : Word

/-- χ_z: the site is in zone z to the right of the middle column, or in zone z + 1. -/
def PastMiddle (z : Zone) (x : Site) : Prop := (x.zone = z ∧ w < x.column.val % (2 * w + 1)) ∨ x.zone = z + 1

instance (z : Zone) (x : Site) : Decidable (PastMiddle z x) := by unfold PastMiddle; infer_instance

/-- The word X with all digits after the first n replaced by zero. A digit has b bits. -/
def firstDigits (n : ℕ) (X : Word) : Word := fun k => if k / b < n then X k else 0

/-- The word that starts with the index j and continues with zeros. -/
def padded (j : Index) : Word := fun k => if h : k < μ then j ⟨k, h⟩ else 0

/-- **Definition 9.2.** The labeling λ_ζ of a state. Its potential is raised by P to the left of o_z and by P + V_z[j] to
the right, one digit at each of the heights w, 2w, 3w, …. -/
def version (T : Tables) (seed : Seed) (ζ : State) : Labeling :=
  Λ (fun x => plantedIds seed x + if x = topMiddle ζ.zone then padded ζ.index else 0)
    (fun x => plantedPotential seed x + firstDigits (x.height / w)
      (ζ.sum + if PastMiddle ζ.zone x then entry (renumbered T seed) ζ.zone ζ.index else 0)) 0

/-- The state ζ' of the next zone takes over the sum from ζ, where V are the renumbered tables. -/
structure Compatible (V : Tables) (ζ ζ' : State) : Prop where
  zone_eq : ζ'.zone = ζ.zone + 1
  sum_eq : ζ'.sum = ζ.sum + entry V ζ.zone ζ.index

/-- The word P with all its digits erased but the one that can be seen near the site x. -/
def digitNear (x : Site) (P : Word) : Word := fun k => if k / b + 1 = (x.height + R + 2) / w then P k else 0

end Superquadratic
