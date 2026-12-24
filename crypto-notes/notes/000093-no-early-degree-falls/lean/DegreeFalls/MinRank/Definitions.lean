import DegreeFalls.Definitions

/-!
# The Kipnis–Shamir system, guessing, and multigraded degree falls (Section 9)
-/

namespace DegreeFalls
noncomputable section
open Finset Matrix

/-- The monomials of a Boolean polynomial. The coefficient of `s` is the sum of the values at the points that vanish
outside `s`. -/
def BoolPoly.monomials {V : Type} [Fintype V] [DecidableEq V] (P : BoolPoly V) : Finset (Finset V) :=
  {s | ∑ t ∈ s.powerset, P (fun v => if v ∈ t then 1 else 0) = 1}

namespace MinRank
variable {M K r κ : ℕ}

/-! ## The equations -/

/-- The unknowns: the `K` coordinates of `x`, and the `r` coordinates of `yʲ` for each of `κ` kernel vectors. -/
abbrev Unknown (K r κ : ℕ) := Fin K ⊕ Fin κ × Fin r

/-- The `j`-th kernel vector `(yʲ, eⱼ)`, when the unknowns have the values `z`. -/
def kernelVector (z : Unknown K r κ → 𝔽₂) (j : Fin κ) : Fin M → 𝔽₂ :=
  fun c => if h : c.val < r then z (.inr (j, ⟨c.val, h⟩)) else if c.val = r + j.val then 1 else 0

/-- The Kipnis–Shamir equations (9.1): the entry `i` of `(T₀ + ∑ xₗ Tₗ) (yʲ, eⱼ)`. -/
def kipnisShamir (r κ : ℕ) (T₀ : Matrix (Fin M) (Fin M) 𝔽₂) (T : Fin K → Matrix (Fin M) (Fin M) 𝔽₂)
    (j : Fin κ) (i : Fin M) : BoolPoly (Unknown K r κ) :=
  fun z => ((T₀ + ∑ l, z (.inl l) • T l) *ᵥ kernelVector z j) i

/-! ## Multidegrees -/

/-- A degree in `x` and a degree in each `yʲ`. These are added and compared componentwise. -/
abbrev Multidegree (κ : ℕ) := ℕ × (Fin κ → ℕ)

/-- The multidegree of one unknown. -/
def Unknown.degree : Unknown K r κ → Multidegree κ
  | .inl _ => (1, 0)
  | .inr (j, _) => (0, Pi.single j 1)

/-- The multidegree of a monomial. -/
def multidegree (s : Finset (Unknown K r κ)) : Multidegree κ := ∑ v ∈ s, Unknown.degree v

/-! ## Guessing (Definition 9.1) -/

/-- A subcube, or guess: the unknowns in `fixed` have the given values, and the others are free. -/
structure Subcube (K r κ : ℕ) where
  fixed : Finset (Unknown K r κ)
  value : Unknown K r κ → 𝔽₂

namespace Subcube
variable (τ : Subcube K r κ) (g : Fin κ → Fin M → BoolPoly (Unknown K r κ)) (𝒟 : Set (Multidegree κ))
  (P : BoolPoly (Unknown K r κ))

/-- The assignments that make up the subcube. -/
def points : Set (Unknown K r κ → 𝔽₂) := {z | ∀ v ∈ τ.fixed, z v = τ.value v}

/-- The polynomial `P` with the values of the fixed unknowns substituted. -/
def restrict : BoolPoly (Unknown K r κ) := fun z => P fun v => if v ∈ τ.fixed then τ.value v else z v

/-- The row space of the Macaulay matrix on `τ` for the multidegrees `𝒟`. A row is a monomial in the free unknowns
times a restricted equation `g j i`, which adds `1` to the degrees in `x` and in `yʲ`. -/
def Mac : Submodule 𝔽₂ (BoolPoly (Unknown K r κ)) :=
  Submodule.span 𝔽₂ {P | ∃ s j i, Disjoint s τ.fixed ∧ multidegree s + (1, Pi.single j 1) ∈ 𝒟 ∧
    P = BoolPoly.monomial s * τ.restrict (g j i)}

/-- The columns of that matrix: the monomials in the free unknowns with multidegree in `𝒟`. -/
def columns : Set (Finset (Unknown K r κ)) := {s | Disjoint s τ.fixed ∧ multidegree s ∈ 𝒟}

open Classical in
/-- The number of guesses times the square of the number of columns. Linear equations count as one column. -/
def cost : ℕ := 2 ^ #τ.fixed * (if ∀ s ∈ τ.columns 𝒟, #s ≤ 1 then 1 else (τ.columns 𝒟).ncard) ^ 2

/-- The least down-set that contains the multidegree of every monomial of `P`, where the fixed unknowns count as having
degree `0` and are not substituted. -/
def Deg : Set (Multidegree κ) := lowerClosure {multidegree (s \ τ.fixed) | s ∈ P.monomials}

/-- `P` is a **degree fall** on `τ`: it is not in the row space of the Macaulay matrix of its own degrees. As in
the paper, this includes polynomials that do not follow from the equations at all. -/
def IsDegreeFall : Prop := P ∉ τ.Mac g (τ.Deg P)

end Subcube
end MinRank

end
end DegreeFalls
