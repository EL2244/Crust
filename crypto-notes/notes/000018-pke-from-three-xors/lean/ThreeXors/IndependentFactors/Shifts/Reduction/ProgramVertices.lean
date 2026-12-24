import ThreeXors.Background.Arithmetic.SizeOfSubcubes
import Foundations.Math.FixedOrder

/-! # Vertices of a branching program

The vertices of a program that first tests bits and then multiplies factors. Other papers use this type; the main
theorem does not need it. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Shift

open Finset

export Pke.Obf (cube restrictTo mem_cube card_cube restrictTo_mem_cube)
export Pke (listing mem_listing length_listing toFinset_listing)

/-- Vertices of the program: at `lit τ` the first `τ` bits are tested, and at `fac f` the factors up to `f` are
multiplied. -/
inductive Vertex : Type
  | lit (τ : ℕ)
  | fac (f : ℕ)
  deriving DecidableEq

end Pke.BiasedNoise.Shift
