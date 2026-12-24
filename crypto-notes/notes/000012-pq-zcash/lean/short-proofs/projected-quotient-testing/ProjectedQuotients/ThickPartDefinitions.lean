import ProjectedQuotients.SampleLawDefinitions
/-!
# Definitions for thick parts and cuts
`T` has size `d + j`, and `N` is a `B[X]`-submodule.
-/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
variable {B K W ι : Type} [Field B] [Field K] [Algebra B K] [Fintype W] [Fintype ι]
  (d : ℕ) (x : ι → B) (U : ι → W → B)

/-- `W = 𝒱_T ∩ N`. -/
noncomputable def Part (T : Finset ι) (N : Submodule B[X] (Vec B W)) : Submodule B (Vec B W) :=
  VS d x U T ⊓ N.restrictScalars B

/-- The height: `j` minus the least norm of a nonzero element. -/
noncomputable def ht (j : ℕ) (𝒦 : Submodule B (Vec B W)) : ℕ := j - sInf (nrm d '' {φ | φ ∈ 𝒦 ∧ φ ≠ 0})

/-- `W` is thick: it holds a space `𝒦` of the same kind with `dim 𝒦 - ht 𝒦 > κ`. -/
def Thick (κ : ℕ) (T : Finset ι) (N : Submodule B[X] (Vec B W)) : Prop :=
  ∃ N', Part d x U T N' ≤ Part d x U T N ∧ ht d (#T - d) (Part d x U T N') + κ < finrank B (Part d x U T N')

/-- `Υ(D,P) = (D(ξ), ∑_a α^a P̂_a(ξ))` with `P̂_a = ∑_(a_i = a) λ_i P_i`. -/
noncomputable def Ups (a : W → ℕ) (lam : W → K) (ξ α : K) : Vec B W →ₗ[B] K × K where
  toFun φ := (aeval ξ φ.1, ∑ i, α ^ a i * lam i * aeval ξ (φ.2 i))
  map_add' p q := by simp [mul_add, sum_add_distrib]
  map_smul' c p := by simp [smul_sum]

/-- `ν° = dim Υ(W) ∩ (0 × K)`. -/
noncomputable def nuo (a : W → ℕ) (lam : W → K) (ξ α : K) (𝒲 : Submodule B (Vec B W)) : ℕ :=
  finrank B (𝒲.map (Ups a lam ξ α) ⊓ LinearMap.ker (LinearMap.fst B K K) : Submodule B (K × K))

/-- The module cut out by `K`-linear conditions `L p` on the `Υ` of the earlier samples `p = (ξ, α) ∈ E`. -/
def cut (a : W → ℕ) (lam : W → K) (E : Finset (K × K)) (L : K × K → Submodule K (K × K)) :
    Submodule B[X] (Vec B W) where
  carrier := {φ | ∀ p ∈ E, Ups a lam p.1 p.2 φ ∈ L p}
  zero_mem' := fun p _ => by simp
  add_mem' := fun h h' p hp => by rw [map_add]; exact add_mem (h p hp) (h' p hp)
  smul_mem' := fun f φ h p hp => by
    convert (L p).smul_mem (aeval p.1 f) (h p hp) using 1
    simp [Ups, mul_sum, mul_left_comm]

/-- More generally, `N` is cut out by maps to modules at the earlier samples `E`: the product of their minimal
polynomials kills the quotient by `N`. -/
def CutAt (E : Finset K) (N : Submodule B[X] (Vec B W)) : Prop := ∀ φ, (∏ ζ ∈ E, minpoly B ζ) • φ ∈ N
end ProjQuotientTest
