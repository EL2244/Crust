import Shared.Probability.Definitions
import Superquadratic.Definitions.Tautologies
import Superquadratic.Balancing.Refutations
import Superquadratic.Noticing.Flips
/-!
# Local lines and their values (Definitions 11.1 and 11.2)

A line is local if none of its nodes notices two distant sites away from the bottom. It is evaluated by applying the
flips at the bottom and those in two adjacent zones, each shown in a version that is correct there.
-/
noncomputable section
namespace Superquadratic
variable [Parameters]

namespace World
variable (W : World) (I : Finset Index)

def FlipsAtBottom (α : Atom Variable) : Prop := ∃ x : Site, x.height.val ≤ R ∧ W.scene.Flips α W.scene.planted x

def FlipsIn (α : Atom Variable) (ζ : State) : Prop :=
  ∃ x : Site, x.zone = ζ.zone ∧ R < x.height.val ∧ W.scene.Flips α (W.version ζ) x

/-- (ζ, ζ') is an I-pair at the zone of ζ. -/
structure IsPair (ζ ζ' : State) : Prop where
  compatible : Compatible W.renumbered ζ ζ'
  left_mem : ζ.index ∈ I
  right_mem : ζ'.index ∈ I

/-- The assignment that a pair defines. -/
def pairValue (ζ ζ' : State) : Atom Variable → Bool :=
  negateOn {α | W.FlipsAtBottom α ∨ W.FlipsIn α ζ ∨ W.FlipsIn α ζ'} W.scene.base

/-- Z_I(E), the zones in which an atom of E flips in some I-state. -/
def zones (E : Expression Variable) : Set Zone := {z | ∃ α ∈ E.atoms, ∃ j ∈ I, ∃ P, W.FlipsIn α ⟨z, j, P⟩}

def Covers (z : Zone) (E : Expression Variable) : Prop := ∀ z' ∈ W.zones I E, z' = z ∨ z' = z + 1

/-- E notices the site x, far from the bottom, in the version of some I-state of the zone of x. -/
def NoticesHigh (E : Expression Variable) (x : Site) : Prop :=
  3 * ρ E.level < x.height.val ∧ ∃ j ∈ I, ∃ P, W.scene.Notices E (W.version ⟨x.zone, j, P⟩) x

/-- E notices two sites that are far from the bottom and from each other. -/
def Split (E : Expression Variable) : Prop :=
  ∃ x y, 3 * ρ E.level < x.dist y ∧ W.NoticesHigh I E x ∧ W.NoticesHigh I E y

def Local (E : Expression Variable) : Prop := ∀ F ∈ insert E E.enclosed, ¬W.Split I F

/-- E is local, and a pair at a zone that covers it falsifies it. -/
def IsFalse (E : Expression Variable) : Prop :=
  W.Local I E ∧ ∃ ζ ζ', W.IsPair I ζ ζ' ∧ W.Covers I ζ.zone E ∧ E.eval (W.pairValue ζ ζ') = false

end World

/-- A balanced refutation of the constraints. -/
abbrev Refutation := BalancedRefutation constraints u s

open Classical in
/-- The numbers of the lines that are not I-local. -/
def nonlocalLines (π : Refutation) (W : World) (I : Finset Index) : Finset (Fin π.length) :=
  Finset.univ.filter fun i => ¬W.Local I (π.line i)

/-- The 2u reference indices, and one new index for each table. -/
abbrev Indices := (Fin (2 * u) → Index) × (Fin 7 → Index)

instance : Finite Indices := inferInstance

def Indices.toFinset (ι : Indices) : Finset Index := Finset.univ.image ι.1 ∪ Finset.univ.image ι.2

/-- The expected number of nonlocal lines, for random tables, seeds and indices. The two halves of the proof bound it
from above and from below. -/
def meanNonlocal (π : Refutation) : ℝ :=
  (unif (World × Indices)).ex fun ω => (nonlocalLines π ω.1 ω.2.toFinset).card

/-- q = m^(1/8) u⁻⁴. -/
def q : ℕ := u ^ (κ / 8 - 4)

end Superquadratic
