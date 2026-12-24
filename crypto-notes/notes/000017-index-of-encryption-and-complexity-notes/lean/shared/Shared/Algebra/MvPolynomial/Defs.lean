import Mathlib

/-! # Multilinear polynomials, and the degree of a function -/

noncomputable section

/-- No variable has an exponent above `1` in `p`. -/
def MvPolynomial.IsMultilinear {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) : Prop := ∀ i, degreeOf i p ≤ 1

open MvPolynomial

variable {σ Ω R : Type*} [CommRing R]

/-- `f x` is a polynomial of degree at most `d` in the quantities `v x i`: some such polynomial has the value `f x` at every
`x`. This is the degree of the function, which can be below that of a given formula for it. -/
def HasDegreeLEIn (v : Ω → σ → R) (f : Ω → R) (d : ℕ) : Prop :=
  ∃ p : MvPolynomial σ R, p.totalDegree ≤ d ∧ ∀ x, f x = eval (v x) p

/-- The function `f` on `R ^ σ` is given by a polynomial of degree at most `d`. -/
abbrev HasDegreeLE (f : (σ → R) → R) (d : ℕ) : Prop := HasDegreeLEIn (fun x => x) f d

/-- A string of bits, as a point with coordinates `0` and `1`. -/
def cubePoint (x : σ → Bool) : σ → R := fun i => if x i then 1 else 0

/-- The function `f` on the cube `{0, 1} ^ σ` is given by a polynomial of degree at most `d` over `R`. -/
abbrev HasCubeDegreeLE (f : (σ → Bool) → R) (d : ℕ) : Prop := HasDegreeLEIn cubePoint f d

/-- The space of all polynomials of degree at most `d` in the quantities `v x i`, as functions of `x`. -/
def lowDegreeIn (v : Ω → σ → R) (d : ℕ) : Submodule R (Ω → R) where
  carrier := {f | HasDegreeLEIn v f d}
  zero_mem' := ⟨0, Nat.zero_le d, fun _ => (map_zero _).symm⟩
  add_mem' := fun ⟨p, hp, ep⟩ ⟨q, hq, eq⟩ =>
    ⟨p + q, (totalDegree_add p q).trans (max_le hp hq), fun x => by rw [map_add, ← ep, ← eq]; rfl⟩
  smul_mem' := fun a _ ⟨p, hp, ep⟩ =>
    ⟨a • p, (totalDegree_smul_le a p).trans hp, fun x => by rw [smul_eval, ← ep]; rfl⟩

variable (σ R) in
/-- The space of all functions of degree at most `d` on `R ^ σ`. -/
abbrev lowDegree (d : ℕ) : Submodule R ((σ → R) → R) := lowDegreeIn (fun x : σ → R => x) d
