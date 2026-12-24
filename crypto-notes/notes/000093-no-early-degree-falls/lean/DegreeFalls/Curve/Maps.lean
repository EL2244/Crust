import DegreeFalls.Definitions

/-!
# The curve and its three maps (Section 6.1)

The curve is a line with the coordinate `u`, over a field of characteristic `2`. Each of the three colours has a map
from this line to another line. The points `0`, `1` and `∞`, among which these maps have their poles, are never used.
-/

namespace DegreeFalls.Curve

/-- The three groups of variables. -/
inductive Colour | x | y | z
  deriving DecidableEq

instance : Fintype Colour := ⟨{.x, .y, .z}, fun χ => by cases χ <;> simp⟩

variable {K : Type} [Field K]

/-- The map `ψⱼ`, of degree `j`. -/
def psi (j : ℕ) (u : K) : K := u ^ (j - 1) + u⁻¹

/-- The map `ι`, which permutes `0`, `1` and `∞` cyclically. -/
def iota (u : K) : K := (1 + u)⁻¹

/-- The coordinate on the curve in which the map of a colour is `ψ`. -/
def coord : Colour → K → K
  | .x, u => u
  | .y, u => iota u
  | .z, u => iota (iota u)

/-- The map of the colour `χ`, of degree `k χ`. -/
def phi (k : Colour → ℕ) (χ : Colour) (u : K) : K := psi (k χ) (coord χ u)

/-- An endless walk `u 0, u 1, …` for the maps `φ`. The step `j` goes to another point with the same value under the map
of the colour `χ j`, and consecutive colours differ. -/
structure IsWalk (φ : Colour → K → K) (χ : ℕ → Colour) (u : ℕ → K) : Prop where
  turns (j : ℕ) : χ (j + 1) ≠ χ j
  moves (j : ℕ) : u (j + 1) ≠ u j
  same_value (j : ℕ) : φ (χ j) (u (j + 1)) = φ (χ j) (u j)

/-- The loci of Section 6.2: the values of the variables at which two variables of different colours are at the same
point of `P`. -/
def loci {V : Type} (k : Colour → ℕ) (colour : V → Colour) (P : Finset K) : Set (V → K) :=
  {η | ∃ v v', colour v ≠ colour v' ∧ ∃ p ∈ P, η v = phi k (colour v) p ∧ η v' = phi k (colour v') p}

theorem map_coord {L : Type} [Field L] (f : K →+* L) (χ : Colour) (u : K) : f (coord χ u) = coord χ (f u) := by
  cases χ <;> simp [coord, iota]

theorem map_phi {L : Type} [Field L] (f : K →+* L) (k : Colour → ℕ) (χ : Colour) (u : K) :
    f (phi k χ u) = phi k χ (f u) := by
  simp [phi, psi, map_coord]

end DegreeFalls.Curve
