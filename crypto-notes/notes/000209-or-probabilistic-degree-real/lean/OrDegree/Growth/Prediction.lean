import OrDegree.Facts
import OrDegree.Background.Projection
import Shared.Probability.Fourier.Cube

/-!
# The prediction problem (Sections 2.3 and 4)

Each point `x` of the cube gets a unit vector `vₓ`, and points at distance `Δ` have correlation `ρ^Δ`. The function `g`
measures how well the vectors of the points of `B` predict `vₓ`. The parameter here is the paper's `t`, and
`ρ = (1 - t) / (1 + t)`.
-/

noncomputable section

namespace OrDegree

open Finset RealInnerProductSpace
open EuclideanSpace (basisFun)

variable {ι : Type} [Fintype ι] {t : ℝ}

/-- The correlation `ρ` between neighbors. -/
def correlation (t : ℝ) : ℝ := (1 - t) / (1 + t)

/-- The weight `w(S)` of a Fourier coefficient. -/
def weight (t : ℝ) (S : Finset ι) : ℝ := t ^ #S / (1 + t) ^ Fintype.card ι

/-- The vector `vₓ`. -/
def pointVec (t : ℝ) (x : ι → Bool) : EuclideanSpace ℝ (Finset ι) := .toLp 2 fun S => √(weight t S) * Cube.chi S x

/-- The space `V_B`, spanned by the vectors of the points of `B`. -/
def revealed (t : ℝ) (B : Set (ι → Bool)) : Submodule ℝ (EuclideanSpace ℝ (Finset ι)) := .span ℝ (pointVec t '' B)

/-- The paper's `g(x)`: the fraction of the variance at `x` that is explained by the values on `B`. -/
def explained (t : ℝ) (B : Set (ι → Bool)) (x : ι → Bool) : ℝ := ‖(revealed t B).starProjection (pointVec t x)‖ ^ 2

theorem weight_pos (ht : 0 < t) (S : Finset ι) : 0 < weight t S := div_pos (pow_pos ht _) (by positivity)

theorem sum_weight_mul_chi (t : ℝ) (x : ι → Bool) :
    ∑ S, weight t S * Cube.chi S x = ∏ i, (1 + t * bitSign (x i)) / (1 + t) := by
  rw [prod_div_distrib, ← Cube.sum_prod_mul_chi, sum_div]
  simp [weight, div_mul_eq_mul_div]

theorem sum_weight (ht : 0 < t) : ∑ S : Finset ι, weight t S = 1 := by
  simpa [Cube.chi, origin, (by positivity : 1 + t ≠ 0)] using sum_weight_mul_chi t (origin : ι → Bool)

/-- **Equation (4.1), first half:** `⟨vₓ, v_y⟩ = ρ^Δ(x, y)`. -/
theorem inner_pointVec (ht : 0 < t) (x y : ι → Bool) : ⟪pointVec t x, pointVec t y⟫ = correlation t ^ hammingDist x y :=
  calc ⟪pointVec t x, pointVec t y⟫ = ∑ S, weight t S * Cube.chi S fun i => xor (x i) (y i) := by
        refine sum_congr rfl fun S _ => ?_
        simp only [pointVec, Real.inner_apply]
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (weight_pos ht S).le]
        simp only [Cube.chi, bitSign_xor, prod_mul_distrib]
    _ = ∏ i, if x i ≠ y i then correlation t else 1 := by
        rw [sum_weight_mul_chi]
        refine prod_congr rfl fun i _ => ?_
        cases x i <;> cases y i <;> simp [correlation, sub_eq_add_neg, (by positivity : 1 + t ≠ 0)]
    _ = _ := by rw [← prod_filter, prod_const, hammingDist]

/-- **Equation (4.1), second half:** the mean of `vₓ vₓᵀ` is `diag(w)`. This gives the mean squared length of any linear
image of `vₓ`. -/
theorem ex_norm_sq_pointVec (ht : 0 < t) (T : EuclideanSpace ℝ (Finset ι) →L[ℝ] EuclideanSpace ℝ (Finset ι)) :
    ((unif (ι → Bool)).ex fun x => ‖T (pointVec t x)‖ ^ 2) = ∑ S, weight t S * ‖T (basisFun _ ℝ S)‖ ^ 2 := by
  classical
  have expand (x : ι → Bool) : ‖T (pointVec t x)‖ ^ 2 = ∑ S, ∑ S',
      √(weight t S) * √(weight t S') * ⟪T (basisFun _ ℝ S), T (basisFun _ ℝ S')⟫ * (Cube.chi S x * Cube.chi S' x) := by
    rw [← real_inner_self_eq_norm_sq, ← (basisFun _ ℝ).sum_repr (pointVec t x), map_sum, sum_inner]
    simp only [inner_sum, map_smul, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.basisFun_repr, pointVec]
    exact sum_congr rfl fun S _ => sum_congr rfl fun S' _ => by ring
  simp [expand, Law.ex_sum, Law.ex_const_mul, Cube.ex_chi_mul_chi, Real.mul_self_sqrt (weight_pos ht _).le]

end OrDegree
