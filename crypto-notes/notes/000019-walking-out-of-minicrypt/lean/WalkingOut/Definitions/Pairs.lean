import WalkingOut.Definitions.Staircases
import Shared.Cryptography.Definitions.Encodings

/-!
# Walks on pairs of points (Sections 4 and 9.3)

The parties walk on pairs `(xg, xg')`. A mask applies one group element to both points, and moves and corrections act on
the second. Bob knows the *offset* `o = g'⁻¹ g`, and the bottom is a pair of equal points.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography
open scoped RightActions

/-- Bob's way of shrinking the offset: a list of `D` moves, and a move and a correction for each offset. -/
structure Descent (G : Type) (D : ℕ) where
  move : Fin D → G
  index : G → Fin D
  correction : G → G

variable {G X : Type} [Group G] [MulAction Gᵐᵒᵖ X] {D : ℕ}

variable (G) in
/-- **The decisional Diffie–Hellman assumption** at `x`: `(xg, xh, xgh) ≈ (xg, xh, xr)`, for uniform `g, h, r ∈ G`. -/
def DDH [Finite G] [Bits X] (x : X) (S : ℕ) (ε : ℝ) : Prop :=
  (law fun ((g, h) : G × G) => (x <• g, x <• h, x <• (g * h))) ≈[S, ε]
    law fun ((g, h, r) : G × G × G) => (x <• g, x <• h, x <• r)

/-- Pairs of group elements act on pairs of points. -/
scoped instance pairAction : MulAction (G × G)ᵐᵒᵖ (X × X) where
  smul g y := (y.1 <• g.unop.1, y.2 <• g.unop.2)
  one_smul _ := Prod.ext (one_smul Gᵐᵒᵖ _) (one_smul Gᵐᵒᵖ _)
  mul_smul g h y := Prod.ext (op_smul_mul y.1 h.unop.1 g.unop.1) (op_smul_mul y.2 h.unop.2 g.unop.2)

/-- Equation (9.2): the move `m`, the mask `h` and the correction `w` change the offset `o` to `w⁻¹ h⁻¹ (m⁻¹ o) h`. -/
def Descent.next (R : Descent G D) (o h : G) : G := (R.correction o)⁻¹ * h⁻¹ * ((R.move (R.index o))⁻¹ * o) * h

/-- The staircase on pairs, with the public pair `(x, x)` and the masks `(h, h)`. Points are used only by acting on them
and comparing them. -/
def Descent.onPairs [DecidableEq X] (R : Descent G D) (L : ℕ) (x : X) : Staircase (G × G) (X × X) D L :=
  let offset (g : G × G) (masks : List (G × G)) : G := masks.foldl (fun o h => R.next o h.1) (g.2⁻¹ * g.1)
  { x := (x, x)
    H := (MonoidHom.fst G G).eqLocus (MonoidHom.snd G G)
    move := fun u => (1, R.move u)
    Z := fun y => y.1 = y.2
    index := fun g masks => R.index (offset g masks)
    correction := fun g masks => (1, R.correction (offset g masks)) }

variable (G X) in
/-- Group elements and points have unique names of at most `C` bits, and products, inverses and the action have circuits
of size `C`. -/
structure EfficientAction [Bits G] [Bits X] (C : ℕ) : Prop where
  named : Faithful G ∧ Faithful X
  short : len G ≤ C ∧ len X ≤ C
  mul : HasCirc (fun p : G × G => p.1 * p.2) C
  inv : HasCirc (fun g : G => g⁻¹) C
  act : HasCirc (fun p : X × G => p.1 <• p.2) C

variable (G) in
/-- ElGamal encryption of a uniform bit `a`. Bob's public key is a random pair, and his secret key is its offset. Alice
masks the pair if `a = 1`, and returns a new random pair if `a = 0`. Bob checks whether the offset is intact. -/
def elGamal [Finite G] [DecidableEq X] (x : X) : Law (Outcome ((X × X) × X × X)) :=
  law fun ((a, (g, g'), h, (r, r')) : Bool × (G × G) × G × (G × G)) =>
    let key := (x <• g, x <• g')
    let ciphertext := if a then (key.1 <• h, key.2 <• h) else (x <• r, x <• r')
    { view := (key, ciphertext), alice := a, bob := ciphertext.1 = ciphertext.2 <• (g'⁻¹ * g) }

end WalkingOut
