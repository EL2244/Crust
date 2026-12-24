import EKEX.Definitions.Codes

/-! # Commitments, masks and frames

A commitment is the "box" of the paper's first part: a code together with the syndrome of a vector `z`, its opening.
The marked coordinates of `z` hold the value, and the others hold signs. -/

noncomputable section
namespace EKEX
open Complexity Matrix
variable {p : ℕ} [Modulus p] {I J : Type} [Coordinates I] [Coordinates J] {n : ℕ}

@[ext] structure Commitment (p : ℕ) [Modulus p] (I : Type) : Type where
  code : Code p I
  /-- The dot products of the opening with the echelon basis. -/
  syndrome : I → ZMod p

instance : Bits (Commitment p I) := writtenAs fun B => (B.code, B.syndrome)

/-- The commitment on the code `C` with the opening `z`. -/
def commit (C : Code p I) (z : I → ZMod p) : Commitment p I := ⟨C, echelon C *ᵥ z⟩

namespace Commitment

/-! The vectors that have a given syndrome form a coset of the dual code, and this coset determines the commitment. So a
move is defined by its effect on the opening, and a party carries it out by linear algebra, without knowing the opening. -/

/-- All vectors that have the syndrome of `B`. -/
def coset (B : Commitment p I) : Set (I → ZMod p) := {z | commit B.code z = B}

/-- The commitment whose coset is `A`. -/
def ofCoset (A : Set (I → ZMod p)) : Commitment p I :=
  commit (LinearCode.dual (vectorSpan (ZMod p) A)) (Classical.epsilon (· ∈ A))

/-- The move that turns every opening `z` into `f z`, for an affine map `f`. -/
def map (f : (I → ZMod p) → J → ZMod p) (B : Commitment p I) : Commitment p J := ofCoset (f '' B.coset)

/-- The move that deletes the coordinates `J`, for a party who knows that the opening equals `t` there. -/
def delete (t : J → ZMod p) (B : Commitment p (J ⊕ I)) : Commitment p I := ofCoset {z | Sum.elim t z ∈ B.coset}

end Commitment

/-- A signed permutation of `n` coordinates. -/
abbrev Mask (n : ℕ) : Type := Equiv.Perm (Fin n) × (Fin n → Bool)

/-- A mask acts on the `n` unmarked coordinates, and leaves the marked coordinates `K` alone. -/
def Mask.apply {K : Type} (g : Mask n) (z : K ⊕ Fin n → ZMod p) : K ⊕ Fin n → ZMod p :=
  Sum.elim (fun k => z (.inl k)) fun i => sign (g.2 i) * z (.inr (g.1 i))

/-- The vector with the value `v` and the signs `w`. -/
def opening {K : Type} (v : K → ZMod p) (w : Fin n → Bool) : K ⊕ Fin n → ZMod p := Sum.elim v fun i => sign (w i)

/-- An orthogonal frame for the self-orthogonal code `C`. If each `b i` is extended by a 1 in a new coordinate of its own
and added to `C`, the longer code is again self-orthogonal. -/
structure IsFrame (C : Code p I) {e : ℕ} (b : Fin e → I → ZMod p) : Prop where
  selfOrthogonal : C ≤ C.dual
  mem_dual : ∀ i, b i ∈ C.dual
  gram : ∀ i j, b i ⬝ᵥ b j = if i = j then -1 else 0
  reduced : ∀ i, representative C (b i) = b i

/-- A uniform orthogonal frame of `e` vectors. Once the rate is above one half, only the empty frame is asked for. -/
def randomFrame (C : Code p I) (e : ℕ) : Law (Fin e → I → ZMod p) := uniformOn (IsFrame C)

end EKEX
