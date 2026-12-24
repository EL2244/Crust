import Mathlib

/-! # Unitary representations of groups

A `UnitaryRep` is a complex representation of finite dimension, written in an orthonormal basis, so that its entries,
adjoints and norms can be spoken of. `ToRepresentation` proves that the notions below agree with those of Mathlib's
`Representation`, and that every representation of a finite group can be written in this way. -/

noncomputable section

open Matrix

/-- A unitary representation of `G`, by matrices whose rows and columns are indexed by `n`. Continuity is not included. -/
structure UnitaryRep (G : Type*) [Group G] (n : Type*) [Fintype n] [DecidableEq n] where
  /-- The matrix of a group element, written `ρ g`. -/
  toFun : G → Matrix n n ℂ
  map_one' : toFun 1 = 1
  map_mul' : ∀ g h, toFun (g * h) = toFun g * toFun h
  map_inv' : ∀ g, toFun g⁻¹ = (toFun g)ᴴ

namespace UnitaryRep

variable {G H m n : Type*} [Group G] [Group H] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

instance : FunLike (UnitaryRep G n) G (Matrix n n ℂ) :=
  ⟨toFun, by rintro ⟨⟩ ⟨⟩ rfl; rfl⟩

instance : MonoidHomClass (UnitaryRep G n) G (Matrix n n ℂ) where
  map_mul := map_mul'
  map_one := map_one'

/-- The same representation, as linear maps on column vectors. -/
def toRepresentation (ρ : UnitaryRep G n) : Representation ℂ G (n → ℂ) where
  toFun g := toLin' (ρ g)
  map_one' := by rw [map_one ρ, toLin'_one]; rfl
  map_mul' g h := by rw [map_mul ρ, toLin'_mul]; rfl

/-- The character of a representation. -/
def character (ρ : UnitaryRep G n) (g : G) : ℂ := (ρ g).trace

/-- The Fourier transform of the function `f` at the representation `ρ`. -/
def fourier [Fintype G] (ρ : UnitaryRep G n) (f : G → ℂ) : Matrix n n ℂ := ∑ g, f g • ρ g

/-- The mean of the matrices of a representation. It is the orthogonal projection onto the fixed vectors. -/
def average [Fintype G] (ρ : UnitaryRep G n) : Matrix n n ℂ := (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g

/-- The group maps the subspace `W` into itself. -/
def IsInvariant (ρ : UnitaryRep G n) (W : Submodule ℂ (n → ℂ)) : Prop := ∀ g, ∀ v ∈ W, ρ g *ᵥ v ∈ W

/-- A representation is irreducible if it is not zero and has no invariant subspace but zero and the whole space. -/
structure IsIrreducible (ρ : UnitaryRep G n) : Prop where
  nonempty : Nonempty n
  eq_bot_or_eq_top : ∀ W, ρ.IsInvariant W → W = ⊥ ∨ W = ⊤

/-- The linear maps from `σ` to `ρ` that commute with the group. -/
def intertwiners (σ : UnitaryRep G m) (ρ : UnitaryRep G n) : Submodule ℂ (Matrix n m ℂ) where
  carrier := {T | ∀ g, ρ g * T = T * σ g}
  zero_mem' g := by rw [Matrix.mul_zero, Matrix.zero_mul]
  add_mem' hS hT g := by rw [Matrix.mul_add, Matrix.add_mul, hS g, hT g]
  smul_mem' c _ hT g := by rw [Matrix.mul_smul, Matrix.smul_mul, hT g]

/-- Two representations are equivalent if they differ by a unitary change of basis. -/
def Equivalent (σ : UnitaryRep G m) (ρ : UnitaryRep G n) : Prop :=
  ∃ U ∈ intertwiners σ ρ, Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- The dimension of the space of intertwiners. For irreducible `σ`, it is the number of copies of `σ` in `ρ`. -/
def multiplicity (σ : UnitaryRep G m) (ρ : UnitaryRep G n) : ℕ := Module.finrank ℂ (intertwiners σ ρ)

/-- For irreducible `σ`, the orthogonal projection onto the sum of the copies of `σ` in `ρ`. -/
def isotypicProjection [Fintype G] (σ : UnitaryRep G m) (ρ : UnitaryRep G n) : Matrix n n ℂ :=
  (Fintype.card m / Fintype.card G : ℂ) • ρ.fourier fun g => star (σ.character g)

section Families

variable {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

/-- The family `φ` lists every irreducible representation exactly once, up to equivalence. -/
structure IsCompleteFamily (φ : ∀ i, UnitaryRep G (d i)) : Prop where
  isIrreducible : ∀ i, (φ i).IsIrreducible
  eq_of_equivalent : ∀ i j, (φ i).Equivalent (φ j) → i = j
  complete : ∀ (k : ℕ) (σ : UnitaryRep G (Fin k)), σ.IsIrreducible → ∃ i, (φ i).Equivalent σ

/-- `ρ` is the orthogonal direct sum of the representations `σ i`, which sit in it by the isometries `V i`. -/
structure IsDecomposition [Fintype ι] (ρ : UnitaryRep G n) (σ : ∀ i, UnitaryRep G (d i))
    (V : ∀ i, Matrix n (d i) ℂ) : Prop where
  intertwines : ∀ i g, ρ g * V i = V i * σ i g
  isometry : ∀ i, (V i)ᴴ * V i = 1
  orthogonal : ∀ i j, i ≠ j → (V i)ᴴ * V j = 0
  complete : ∑ i, V i * (V i)ᴴ = 1

end Families

/-! ## Examples and constructions -/

variable (G) in
/-- The trivial representation, of dimension one. -/
def trivial : UnitaryRep G Unit := ⟨fun _ => 1, rfl, by simp, by simp⟩

variable (G n) in
/-- The permutation representation of an action: `g` sends the basis vector of `x` to that of `g • x`.
The regular representation is `ofMulAction G G`. -/
def ofMulAction [MulAction G n] : UnitaryRep G n where
  toFun g := of fun y x => if y = g • x then 1 else 0
  map_one' := by ext; simp [one_apply]
  map_mul' g h := by ext; simp [mul_apply, mul_smul]
  map_inv' g := by
    ext y x
    by_cases h : x = g • y <;> simp [eq_inv_smul_iff, eq_comm (a := g • y), h]

variable (n) in
/-- The sign representation of the symmetric group. -/
def sign : UnitaryRep (Equiv.Perm n) Unit where
  toFun g := of fun _ _ => ((Equiv.Perm.sign g : ℤ) : ℂ)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_apply]
  map_inv' g := by ext; simp

/-- The restriction of a representation along a homomorphism, such as the inclusion `K.subtype` of a subgroup. -/
def comp (ρ : UnitaryRep G n) (f : H →* G) : UnitaryRep H n :=
  ⟨fun h => ρ (f h), by simp, by simp, fun h => by rw [map_inv]; exact ρ.map_inv' _⟩

open Kronecker in
/-- The tensor product of two representations. -/
def tensor (σ : UnitaryRep G m) (ρ : UnitaryRep G n) : UnitaryRep G (m × n) where
  toFun g := σ g ⊗ₖ ρ g
  map_one' := by rw [map_one, map_one, one_kronecker_one]
  map_mul' g h := by rw [map_mul σ, map_mul ρ, mul_kronecker_mul]
  map_inv' g := by rw [conjTranspose_kronecker]; exact congrArg₂ _ (σ.map_inv' g) (ρ.map_inv' g)

/-- The dual representation, whose matrices are the complex conjugates. -/
def dual (ρ : UnitaryRep G n) : UnitaryRep G n where
  toFun g := (ρ g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by rw [_root_.mul_inv_rev, map_mul ρ, transpose_mul]
  map_inv' g := congrArg transpose (ρ.map_inv' g⁻¹)

end UnitaryRep
