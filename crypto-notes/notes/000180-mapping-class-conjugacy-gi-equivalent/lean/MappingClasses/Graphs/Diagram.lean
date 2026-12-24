import Shared.Complexity.PolyTime

/-!
# The diagram of two classes

Section 7.3 ends with a finite description of two classes `f` and `f'`: their ends, and the sets `Iso(Y, Z)` of the
bijections between the ends of two pieces that conjugators induce. We call it a *diagram*. The algorithms of Sections
7.4 and 7.5 compare the two halves of a diagram, and need no topology.

A piece is named by any of its ends. A bijection between the ends of two pieces is written as a function on all ends,
whose other values do not matter.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- The Nielsen invariants of a periodic piece, and the rotation type of one of its ends. -/
abbrev EndType : Type := (ℕ × List (Binary ℕ)) × ℕ × Binary ℚ

/-- The ends of two classes, numbered together, and all that is known about them. -/
structure Diagram where
  size : ℕ
  /-- The end belongs to the first class. -/
  first : Fin size → Bool
  /-- The number of its piece. -/
  piece : Fin size → ℕ
  /-- The number of steps after which that piece first returns. -/
  period : Fin size → ℕ
  /-- The permutation of the ends by the two classes. -/
  act : Perm (Fin size)
  /-- The other side of the curve. A puncture of the surface is its own opposite. -/
  opp : Fin size → Fin size
  /-- The screw number of the curve, or `0` at a puncture of the surface. -/
  screw : Fin size → Binary ℚ
  /-- The type of an end of a periodic piece. It is `none` on a pseudo-Anosov piece. -/
  type : Fin size → Option EndType
  /-- For a pseudo-Anosov piece `Y`, representatives of the cosets that make up the sets `Iso(Y, Z)`, for all `Z`. -/
  cosets : Fin size → List (Fin size → Fin size)

instance : Coded Diagram :=
  .comap (fun Δ => (⟨Δ.size, Δ.first, Δ.piece, Δ.period, Δ.act, Δ.opp, Δ.screw, Δ.type, Δ.cosets⟩ :
    Σ n, (Fin n → Bool) × (Fin n → ℕ) × (Fin n → ℕ) × Perm (Fin n) × (Fin n → Fin n) × (Fin n → Binary ℚ) ×
      (Fin n → Option EndType) × (Fin n → List (Fin n → Fin n))))
    fun ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ h => by cases h; rfl

namespace Diagram

variable (Δ : Diagram)

/-- The ends of the piece of `y`. -/
def ends (y : Fin Δ.size) : Set (Fin Δ.size) := {x | Δ.piece x = Δ.piece y}

/-- The first-return maps permute the ends of their pieces. On the piece `Y` this is the paper's `π_Y`. -/
def ret (x : Fin Δ.size) : Fin Δ.size := (Δ.act ^ Δ.period x) x

/-- `ω` lies in `Iso(Y, Z)`, where `Y` is the piece of `y` and `Z` is the piece of `ω y`. A periodic piece allows every
bijection that keeps the types and commutes with the first-return maps. A pseudo-Anosov piece allows only the listed
cosets. -/
structure Iso (y : Fin Δ.size) (ω : Fin Δ.size → Fin Δ.size) : Prop where
  bijOn : Set.BijOn ω (Δ.ends y) (Δ.ends (ω y))
  type : ∀ x ∈ Δ.ends y, Δ.type (ω x) = Δ.type x
  ret : ∀ x ∈ Δ.ends y, ω (Δ.ret x) = Δ.ret (ω x)
  coset : Δ.type y = none → ∃ σ ∈ Δ.cosets y, ∃ t, ∀ x ∈ Δ.ends y, ω x = σ (Δ.ret^[t] x)

/-- What holds in the diagram of two classes. The last four conditions say that the sets `Iso(Y, Z)` form a groupoid
that contains the action. -/
structure Valid : Prop where
  first_eq : ∀ {x y}, Δ.piece x = Δ.piece y → Δ.first x = Δ.first y
  first_act : ∀ x, Δ.first (Δ.act x) = Δ.first x
  first_opp : ∀ x, Δ.first (Δ.opp x) = Δ.first x
  piece_act : ∀ x y, Δ.piece (Δ.act x) = Δ.piece (Δ.act y) ↔ Δ.piece x = Δ.piece y
  isLeast_period : ∀ x, IsLeast {n | 0 < n ∧ Δ.piece ((Δ.act ^ n) x) = Δ.piece x} (Δ.period x)
  opp_opp : ∀ x, Δ.opp (Δ.opp x) = x
  opp_act : ∀ x, Δ.opp (Δ.act x) = Δ.act (Δ.opp x)
  screw_opp : ∀ x, Δ.screw (Δ.opp x) = Δ.screw x
  screw_act : ∀ x, Δ.screw (Δ.act x) = Δ.screw x
  connected : ∀ x y, Δ.first x = Δ.first y → Relation.ReflTransGen (fun x y => Δ.piece x = Δ.piece y ∨ Δ.opp x = y) x y
  iso_of_mem : ∀ {y σ}, Δ.type y = none → σ ∈ Δ.cosets y → Δ.Iso y σ
  iso_of_piece_eq : ∀ {x y ω}, Δ.piece x = Δ.piece y → Δ.Iso y ω → Δ.Iso x ω
  iso_act : ∀ y, Δ.Iso y Δ.act
  iso_comp : ∀ {y ω ω'}, Δ.Iso y ω → Δ.Iso (ω y) ω' → Δ.Iso y (ω' ∘ ω)
  iso_inv : ∀ {y ω}, Δ.Iso y ω → ∃ ω', Δ.Iso (ω y) ω' ∧ ∀ x ∈ Δ.ends y, ω' (ω x) = x

/-- The dual graph of the first class has first Betti number at most `b`. We count each curve twice, by its sides. -/
def BettiLE (b : ℕ) : Prop :=
  (Finset.univ.filter fun x => Δ.first x ∧ Δ.opp x ≠ x).card + 2 ≤
    2 * (((Finset.univ.filter fun x => Δ.first x).image Δ.piece).card + b)

/-- Conditions (i) to (iii) of Lemma 7.7 hold at the end `x`. -/
structure Fits (η : Fin Δ.size → Fin Δ.size) (x : Fin Δ.size) : Prop where
  act : η (Δ.act x) = Δ.act (η x)
  opp : η (Δ.opp x) = Δ.opp (η x)
  screw : Δ.screw (η x) = Δ.screw x
  iso : Δ.Iso x η

/-- The ends of the first class can be matched with those of the second, as in Lemma 7.7. -/
def Matches : Prop :=
  ∃ η, Set.BijOn η {x | Δ.first x = true} {x | Δ.first x = false} ∧ ∀ x, Δ.first x = true → Δ.Fits η x

end Diagram

end MappingClasses
