import EKEM.Background.Frames
import EKEM.FourCodes.Square
import EKEM.Scheme.Coordinates
import EKEM.Scheme.Laws

/-! # Making a public key from four codes (Section 13, Step 5, items 1 to 3) -/

noncomputable section
namespace EKEM

/-- The word with the second block `y` that has `x = 0`, and the given `z`, outside that block. -/
def cornerFrame : Block × (Fin (half + w) → F) →ₗ[F] Word := parts.symm.toLinearMap ∘ₗ
  { toFun := fun (y, z) => (Fin.append 0 y.1, Fin.append z y.2)
    map_add' _ _ := by ext i <;> induction i using Fin.addCases <;> simp
    map_smul' _ _ := by ext i <;> induction i using Fin.addCases <;> simp }

/-- The code `Λ` of the second blocks of the codewords that have `x = 0` outside that block. -/
def corner (C : Padded) : Submodule F Block := red cornerFrame (C.map (.fst F Word F))

/-- Coordinates on a self-dual code `Λ` in a block: `xⱼ` where that is a pivot, and `zⱼ` elsewhere. -/
def freeCoordinates (Λ : Submodule F Block) (y : Block) (j : Fin w) : F :=
  if j ∈ pivots (Λ.map (.fst F _ _)) then y.1 j else y.2 j

/-- An isometry of the block that maps the self-dual code `Λ` to `{z = 0}`. -/
def straighten (Λ : Submodule F Block) (y : Block) : Block :=
  (freeCoordinates Λ y, fun i => blockDot y (Classical.epsilon fun b => b ∈ Λ ∧ freeCoordinates Λ b = Pi.single i 1))

/-- The matrix and the pad of a first code, a public key, and two codes from which to compute ciphertexts. -/
structure Embedded where
  first : Matrix (Fin R) (Fin R) F × (Fin R → F)
  pk : PublicKey
  (C₀ C₁ : Padded)

/-- Each column of the square is moved by the isometry of the second block that puts its upper code in the form that a
public key requires. -/
def embed (seed : List Bool) (X : Square) : Option Embedded :=
  let b := straighten (corner (X false false))
  (solution fun M : _ × _ => Admissible M.1 ∧ graph M.1 M.2 = move 1 id b (X false false)).bind fun M =>
    (makeKey seed (X false true) 1).map fun sk => ⟨M, sk.pk, move 1 id b (X true false), move 1 id sk.a (X true true)⟩

end EKEM
