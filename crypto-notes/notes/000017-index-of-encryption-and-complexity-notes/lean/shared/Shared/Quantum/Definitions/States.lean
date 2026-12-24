import Shared.LinearAlgebra.Definitions.Spectral

/-! # Pure states and operators

A register is a finite type `ι`, whose elements label its computational basis. Two registers together are `ι × κ`.
A vector is its list of complex amplitudes, and an operator is a complex matrix, which acts by `U *ᵥ ψ`.

The Euclidean length of a vector is written `‖ψ‖₂`. (Lean's `‖ψ‖` would be the largest absolute value of an amplitude.) -/

-- When the size of a factor is left to inference, `A * B` is to be the product of `Matrix`, not that of `CStarMatrix`.
attribute [default_instance 100] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

noncomputable section
namespace Shared.Quantum
open Matrix
variable {ι κ α : Type}

/-! ## Vectors -/

/-- A vector of amplitudes, not necessarily of length one. -/
abbrev Ket (ι : Type) : Type := ι → ℂ

/-- The basis vector |i⟩. -/
def ket [DecidableEq ι] (i : ι) : Ket ι := Pi.single i 1

/-- The uniform superposition of all basis vectors. -/
def uniformKet (ι : Type) [Fintype ι] : Ket ι := fun _ => ((Real.sqrt (Fintype.card ι))⁻¹ : ℝ)

/-- The tensor product of two vectors. -/
def tensor (φ : Ket ι) (ψ : Ket κ) : Ket (ι × κ) := fun p => φ p.1 * ψ p.2

/-- The inner product ⟨φ|ψ⟩. -/
def braket [Fintype ι] (φ ψ : Ket ι) : ℂ := star φ ⬝ᵥ ψ

/-- The squared length. -/
def normSq [Fintype ι] (ψ : Ket ι) : ℝ := ∑ i, ‖ψ i‖ ^ 2

/-- The Euclidean length, which is the square root of `normSq ψ`. -/
scoped notation:max "‖" ψ "‖₂" => Matrix.l2Norm ψ

/-- A pure state is a vector of length one. -/
def IsState [Fintype ι] (ψ : Ket ι) : Prop := normSq ψ = 1

open Classical in
/-- Born's rule: the probability that measuring `ψ` in the computational basis gives an outcome in `E`. -/
def outcomeProb [Fintype ι] (ψ : Ket ι) (E : ι → Prop) : ℝ := ∑ i, if E i then ‖ψ i‖ ^ 2 else 0

/-! ## Operators -/

/-- An operator on one register. The tensor product of two operators is the Kronecker product `A ⊗ₖ B`. -/
abbrev Op (ι : Type) : Type := Matrix ι ι ℂ

/-- `V` maps the register `ι` into the register `κ` and preserves lengths. -/
def IsIsometry [Fintype κ] [DecidableEq ι] (V : Matrix κ ι ℂ) : Prop := Vᴴ * V = 1

/-- In finite dimension, a unitary is an isometry from a register to itself. This is `U ∈ unitaryGroup ι ℂ`
(`isUnitary_iff_mem`). -/
abbrev IsUnitary [Fintype ι] [DecidableEq ι] (U : Op ι) : Prop := IsIsometry U

open Classical in
/-- The projector on the span of the basis vectors in `E`. -/
def proj [DecidableEq ι] (E : ι → Prop) : Op ι := diagonal fun i => if E i then 1 else 0

/-- The operator |φ⟩⟨ψ|. -/
def ketbra (φ : Ket κ) (ψ : Ket ι) : Matrix κ ι ℂ := vecMulVec φ (star ψ)

/-- The linear map |i⟩ ↦ |f i⟩. It is an isometry when `f` is injective. -/
def basisMap [DecidableEq κ] (f : ι → κ) : Matrix κ ι ℂ := of fun k i => if k = f i then 1 else 0

/-- Applies `U a` to the second register when the first holds `a`. -/
def controlled [DecidableEq α] (U : α → Matrix κ ι ℂ) : Matrix (α × κ) (α × ι) ℂ :=
  of fun p q => if p.1 = q.1 then U p.1 p.2 q.2 else 0

/-- The tensor product of a family of operators: `U a` acts on register number `a`. -/
def tensorPi [Fintype α] {ι κ : α → Type} (U : ∀ a, Matrix (κ a) (ι a) ℂ) : Matrix (∀ a, κ a) (∀ a, ι a) ℂ :=
  of fun y x => ∏ a, U a (y a) (x a)

/-- The operators `U 0, …, U (t - 1)`, applied in this order. -/
def evolve [Fintype ι] [DecidableEq ι] (U : ℕ → Op ι) : ℕ → Op ι
  | 0 => 1
  | t + 1 => U t * evolve U t

end Shared.Quantum
