import Shared.Cryptography.Definitions.Attackers
import ThreeXors.Pads.Splitting.MovingWindows

/-! # Three kinds of summands (the hypothesis of Proposition 8.6)

We use three notions of Three XORs. A `Table` is a function on the points of a cube. `IsRule R G D` says that at each point
`x` the sets `D l x` are disjoint parts of `G`, which depend only on the coordinates of `x` in `R`. And `Free D φ` says that
`φ` is blind to `D`: its value at `x` stays the same when the coordinates in `D x` change. -/

namespace NoisyXor.Pads
open Complexity Cryptography Finset
open Pke.Keys (Table)
open Pke.BiasedNoise.Node (Free IsRule)

variable {X : Type}

/-- The table has at most `J` ones on every `G`-subcube, that is, among any points that agree outside `G`. -/
def FewOnes [Fintype X] [DecidableEq X] (G : Finset X) (J : ℕ) (f : Table X) : Prop :=
  ∀ o : X → F2, #{x | (∀ c ∉ G, x c = o c) ∧ f x = 1} ≤ J

/-- A sum of at most `2 ^ Λ` products, in which the factor `l` is blind to the part `D l`. -/
def IsForm {L : Type} [Fintype L] (D : L → (X → F2) → Finset X) (Λ : ℕ) (f : Table X) : Prop :=
  ∃ φ : Fin (2 ^ Λ) → L → Table X, (∀ ι l, Free (D l) (φ ι l)) ∧ f = ∑ ι, ∏ l, φ ι l

/-- Three disjoint sets of coordinates. The middle set is divided into `T` parts, and the large set in two. The divisions vary
with the point, but depend on no coordinate of these two sets. -/
structure Layout (n T : ℕ) where
  (small middle large : Finset (Fin n))
  part : Fin T → Str n → Finset (Fin n)
  half : Fin 2 → Str n → Finset (Fin n)
  small_outside : ∀ i ∈ small, i ∉ middle ∧ i ∉ large
  disjoint : Disjoint middle large
  part_rule : IsRule (middle ∪ large)ᶜ middle part
  half_rule : IsRule (middle ∪ large)ᶜ large half

/-- The table `F` is the sum of three: one with few ones on the small set, and a short sum of products on each of the others.
What counts as short on a set is measured by the size of the set before it. -/
def Layout.ThreeParts {n T : ℕ} (X : Layout n T) (τ u : ℕ) (F : Table (Fin n)) : Prop :=
  ∃ e f g, FewOnes X.small (2 ^ u) e ∧ IsForm X.part (τ * (#X.small + u)) f ∧ IsForm X.half (τ * (#X.middle + u)) g ∧
    F = e + f + g

end NoisyXor.Pads
