import Shared.Algebra.Counting.RandomMatrix
import Shared.Probability.Triangular

/-!
# A vector modulo the span of some masks

To reduce `u` modulo the vectors `R i`, we subtract the combination of them that clears some fixed coordinates `e k`.
This works if the square matrix that the `R i` have in these coordinates is invertible, as it is for random vectors with
probability above 1/4 (Fact 8.7).
-/

noncomputable section
namespace MerklePuzzles
open Matrix

variable {F : Type} [Field F] {D d : ℕ} (e : Fin D → Fin d) (R : Fin D → Fin d → F)

/-- The square matrix `R'`. -/
def pivots : Matrix (Fin D) (Fin D) F := .of fun i k => R i (e k)

/-- The vector `u - u' R'⁻¹ R`. -/
def reduce (u : Fin d → F) : Fin d → F := u - ∑ i, ((fun k => u (e k)) ᵥ* (pivots e R)⁻¹) i • R i

theorem combination_pivot (z : Fin D → F) (k : Fin D) : (∑ i, z i • R i) (e k) = (z ᵥ* pivots e R) k := by
  simp [pivots, vecMul, dotProduct, Finset.sum_apply]

/-- Reduction is linear. -/
theorem reduce_mulVec {d₀ : ℕ} (Λ : Matrix (Fin d) (Fin d₀) F) (v : Fin d₀ → F) (c : Fin d) :
    reduce e R (Λ *ᵥ v) c = ∑ l, reduce e R (fun c => Λ c l) c * v l := by
  simp only [reduce, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecMul, mulVec, dotProduct, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d₀)))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

variable {e R}

theorem mem_span_of_reduce {u : Fin d → F} (h : reduce e R u = 0) : u ∈ Submodule.span F (Set.range R) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨_, (sub_eq_zero.1 h).symm⟩

section
variable (h : IsUnit (pivots e R))
include h

/-- The reduction does clear the coordinates `e k`. -/
theorem reduce_pivot (u : Fin d → F) (k : Fin D) : reduce e R u (e k) = 0 := by
  rw [reduce, Pi.sub_apply, combination_pivot, vecMul_vecMul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 h),
    vecMul_one, sub_self]

/-- These coordinates of a combination determine its coefficients. -/
theorem coefficients_combination (z : Fin D → F) : (fun k => (∑ i, z i • R i) (e k)) ᵥ* (pivots e R)⁻¹ = z := by
  rw [funext (combination_pivot e R z)]
  exact (vecMul_vecMul ..).trans (by rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h), vecMul_one])

/-- The reduction removes any combination of the masks. -/
theorem reduce_combination_add (z : Fin D → F) {v : Fin d → F} (hv : ∀ k, v (e k) = 0) :
    reduce e R (∑ i, z i • R i + v) = v := by
  simp only [reduce, Pi.add_apply, hv, add_zero, coefficients_combination h, add_sub_cancel_left]

theorem linearIndependent_of_pivots : LinearIndependent F R :=
  .of_comp (LinearMap.funLeft F F e) (linearIndependent_rows_iff_isUnit.2 h)

end

/-- **Fact 8.7.** For uniform masks, the reduction works with probability at least 1/4. -/
theorem quarter_le_pr_pivots [Fintype F] (he : Function.Injective e) :
    1 / 4 ≤ (unif (Fin D → Fin d → F)).pr fun R => IsUnit (pivots e R) :=
  (quarter_lt_pr_isUnit (K := F) (n := Fin D)).le.trans_eq
    (pr_unif_comp (law_restrict₂ (Ω := F) (Function.injective_id (α := Fin D)) he) fun A => IsUnit (Matrix.of A)).symm

end MerklePuzzles
