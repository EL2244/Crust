import AaronsonAmbainis.Basics.Degree
import Shared.Probability.Expectation

/-!
# Subcubes

A node of a decision tree is a subcube `C`. The restriction of `f` to it is treated as the function `x ↦ f (C.fill x)` on the
whole space, which ignores the fixed coordinates. For a random `x`, the point `C.fill x` is a random point of `C`.
-/

noncomputable section
namespace AaronsonAmbainis
open Function

/-- The points that agree with `base` outside the free coordinates. -/
structure Subcube (Ω : ProductSpace) where
  free : Finset Ω.Coord
  base : Ω

variable {Ω : ProductSpace}

instance (i : Ω.Coord) : Nonempty (Ω.Value i) := (Ω.marginal i).nonempty

namespace Subcube

/-- The point of `C` that agrees with `x` in the free coordinates. -/
def fill (C : Subcube Ω) (x : Ω) : Ω := C.free.piecewise x C.base

/-- The whole space. -/
def whole (Ω : ProductSpace) : Subcube Ω := ⟨Finset.univ, Classical.ofNonempty⟩

@[simp] theorem whole_fill (x : Ω) : (whole Ω).fill x = x := Finset.piecewise_univ _ _

/-- The part of `C` in which coordinate `i` has the value `v`. -/
def fix (C : Subcube Ω) (i : Ω.Coord) (v : Ω.Value i) : Subcube Ω := ⟨C.free.erase i, update C.base i v⟩

theorem fix_fill {C : Subcube Ω} {i : Ω.Coord} (hi : i ∈ C.free) (v : Ω.Value i) (x : Ω) :
    (C.fix i v).fill x = C.fill (update x i v) := by
  funext j
  obtain rfl | h := eq_or_ne j i <;> simp [fix, fill, Finset.piecewise, *]

@[simp] theorem fix_fill_self (C : Subcube Ω) (i : Ω.Coord) (v : Ω.Value i) (x : Ω) : (C.fix i v).fill x i = v := by
  simp [fix, fill, Finset.piecewise]

end Subcube

/-- Restriction does not increase degrees. -/
theorem DegreeAtMost.restrict {V : Type} [AddCommMonoid V] {d : ℕ} {f : Ω → V} (hf : DegreeAtMost d f) (C : Subcube Ω) :
    DegreeAtMost d fun x => f (C.fill x) :=
  hf.substitute C.fill id fun i x z (h : x i = z i) => by simp only [Subcube.fill, Finset.piecewise, h]

end AaronsonAmbainis
