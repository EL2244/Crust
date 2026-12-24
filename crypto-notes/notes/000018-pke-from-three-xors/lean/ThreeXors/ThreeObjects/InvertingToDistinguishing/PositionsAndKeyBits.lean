import ThreeXors.Background.Library
import ThreeXors.Definitions
import Foundations.Circuit.OnBits
import Foundations.Prob.Pairwise

/-! # Positions written in binary

In the working definitions a hyperedge is one string, which lists its positions in binary, and a key is a string of n
bits. This file reads a position from the first and looks it up in the second. -/

open scoped Classical

namespace CellTable
open Pke

/-- Position number j in the string w, which lists positions of μ bits each. Bits beyond the end of w count as 0. -/
def positionAt {p : ℕ} (μ : ℕ) (w : V p) (j : ℕ) : V μ := fun t => ThreeXors.nth w (j * μ + t.1)

/-- The bit of the key K at the position whose binary digits are b, or 0 if the key is too short. -/
def bitAtBinary {n μ : ℕ} (K : V n) (b : V μ) : F2 := ThreeXors.nth K (ThreeXors.binaryValue b)

end CellTable
