import PlainMinRank.Equivalences

/-!
# The theorem of note 000068 on MinRank
-/

noncomputable section
namespace BeyondAlekhnovich.MinRank
open Cryptography PlainMinRank

/-- **Theorem 17.1,** which is part of Theorem 7.1 of *Encryption from plain MinRank*. The three objects make uniform
instances hard: MinRank on families in every shape with enough public matrices, and plain MinRank in the whole region
`x + 2y > 2`. -/
theorem imported (h : PrimitivesExist .classical .polynomial) :
    (∀ C e, 0 < e → Polynomially (Circuits.classical.AllShapesAreHard C e)) ∧ RegionIsHard .classical .polynomial :=
  ⟨h.all_shapes, h.region⟩

end BeyondAlekhnovich.MinRank
