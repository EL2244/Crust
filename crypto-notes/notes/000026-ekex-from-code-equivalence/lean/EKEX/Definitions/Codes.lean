import Shared.Algebra.Codes.Defs
import Shared.Cryptography.Definitions.Attackers

/-! # Codes, and how they are written down -/

noncomputable section
namespace EKEX
open Complexity

open Classical in
/-- A uniform element with the property `P`, or the default element (zero) if there is none. -/
def uniformOn {α : Type} [Finite α] [Inhabited α] (P : α → Prop) : Law α :=
  if ∃ a, P a then (unif α).cond P else .pure default

/-- An element of `α` is written as its image under `f`. -/
@[reducible] def writtenAs {α β : Type} [Bits β] (f : α → β) : Bits α := ⟨Idx β, fun i x => bit i (f x)⟩

/-- The string of bits that a circuit reads for `x`. -/
def wiresOf {α : Type} [Bits α] (x : α) : Idx α → Bool := fun i => bit i x = 1

/-! ## The field -/

/-- The fields `ZMod p` for which the proof is written. They contain a square root `ι` of -1, and none of 2.
eKEX has p = 37 and ι = 6. -/
class Modulus (p : ℕ) where
  ι : ZMod p
  ι_mul_ι : ι * ι = -1
  two_not_square : ¬IsSquare (2 : ZMod p)
  prime : p.Prime
  large : 37 ≤ p
  small : p < 64

export Modulus (ι)

instance : Modulus 37 := ⟨6, by decide, by decide, by decide, by decide, by decide⟩

variable {p : ℕ} [Modulus p]

instance : Fact p.Prime := ⟨Modulus.prime⟩

/-- The sign -1 for `true`, and 1 for `false`. -/
def sign (b : Bool) : ZMod p := if b then -1 else 1

/-- The Lee weight: the least absolute value of an integer in the residue class. -/
def lee (x : ZMod p) : ℕ := x.valMinAbs.natAbs

/-! ## Coordinates -/

/-- A finite set of coordinates, in a fixed order. `Fin n` has its usual order, and in `I ⊕ J` those of `I` come first
(`position_fin`, `position_sum`). -/
class Coordinates (I : Type) extends Fintype I, FinEnum I

instance (n : ℕ) : Coordinates (Fin n) := {}

instance (I J : Type) [Coordinates I] [Coordinates J] : Coordinates (I ⊕ J) := {}

/-- The number of a coordinate, counted from 0. -/
def position {I : Type} [Coordinates I] (i : I) : ℕ := FinEnum.equiv i

/-! ## Codes -/

/-- A code is a subspace of the vectors `I → ZMod p`. -/
abbrev Code (p : ℕ) [Modulus p] (I : Type) : Type := LinearCode (ZMod p) I

variable {I : Type}

/-- `X` has dimension `k`, and any two of its codewords have dot product zero. -/
def SelfOrthogonal [Fintype I] (k : ℕ) (X : Code p I) : Prop := X ≤ X.dual ∧ X.dim = k

/-- A uniform self-orthogonal code of dimension `k`. There is one whenever `2 * k` is at most the length. -/
def randomCode (p : ℕ) [Modulus p] (I : Type) [Fintype I] (k : ℕ) : Law (Code p I) := uniformOn (SelfOrthogonal k)

variable [Coordinates I]

/-- `E` is in reduced row echelon form, except that the rows of zeros are not at the bottom: they are inserted so that the pivots lie on the
diagonal. `isEchelon_iff` says this with Mathlib's `IsReducedRowEchelon`. -/
def IsEchelon (E : Matrix I I (ZMod p)) : Prop :=
  ∀ i, E i = 0 ∨ E i i = 1 ∧ (∀ j, position j < position i → E i j = 0) ∧ ∀ k, k ≠ i → E k i = 0

/-- The echelon basis of a code. Every code has exactly one, so it says nothing about how the code was made. -/
def echelon (C : Code p I) : Matrix I I (ZMod p) := Classical.epsilon fun E => IsEchelon E ∧ .ofGenerator E = C

/-- A code is written as its echelon basis, with six bits for each entry. -/
instance : Bits (Code p I) := writtenAs echelon

/-- The member of the coset `z + C` that vanishes on the pivots of `C`. -/
def representative (C : Code p I) (z : I → ZMod p) : I → ZMod p := z - Matrix.vecMul z (echelon C)

end EKEX
