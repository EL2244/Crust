import Shared.Algebra.MvPolynomial.Homogeneous
import Shared.Algebra.MvPolynomial.Functions

/-! The determinant of a matrix of polynomials: its value and its degree. -/

noncomputable section

open Finset

variable {σ ι Ω R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem HasDegreeLEIn.det {v : Ω → σ → R} {A : Ω → Matrix ι ι R} {d : ι → ℕ}
    (h : ∀ i j, HasDegreeLEIn v (fun x => A x i j) (d j)) : HasDegreeLEIn v (fun x => (A x).det) (∑ j, d j) := by
  simp only [Matrix.det_apply']
  exact .sum fun π _ => .const_mul _ (.prod fun j _ => h _ j)

namespace MvPolynomial

variable {A : Matrix ι ι (MvPolynomial σ R)}

theorem eval_det (x : σ → R) (A : Matrix ι ι (MvPolynomial σ R)) : eval x A.det = (A.map (eval x)).det :=
  RingHom.map_det _ _

theorem totalDegree_det_le_sum {d : ι → ℕ} (h : ∀ i j, totalDegree (A i j) ≤ d j) : totalDegree A.det ≤ ∑ j, d j := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun π _ => ?_
  rw [← map_intCast (C : R →+* MvPolynomial σ R)]
  exact (totalDegree_C_mul_le ..).trans ((totalDegree_finsetProd ..).trans (sum_le_sum fun j _ => h _ j))

theorem totalDegree_det_le {d : ℕ} (h : ∀ i j, totalDegree (A i j) ≤ d) : totalDegree A.det ≤ Fintype.card ι * d := by
  simpa using totalDegree_det_le_sum (d := fun _ => d) h

theorem degreeOf_det_le {k : σ} {d : ι → ℕ} (h : ∀ i j, degreeOf k (A i j) ≤ d j) : degreeOf k A.det ≤ ∑ j, d j := by
  rw [Matrix.det_apply']
  refine degreeOf_finsetSum_le fun π _ => ?_
  rw [← map_intCast (C : R →+* MvPolynomial σ R)]
  exact (degreeOf_C_mul_le ..).trans ((degreeOf_prod_le ..).trans (sum_le_sum fun j _ => h _ j))

theorem isHomogeneous_det {d : ι → ℕ} (h : ∀ i j, IsHomogeneous (A i j) (d j)) : IsHomogeneous A.det (∑ j, d j) := by
  rw [Matrix.det_apply']
  refine .sum _ _ _ fun π _ => ?_
  rw [← map_intCast (C : R →+* MvPolynomial σ R)]
  exact (IsHomogeneous.prod _ _ _ fun j _ => h _ j).C_mul _

end MvPolynomial

theorem Matrix.mvPolynomialX_map_eval {m n : Type*} (A : Matrix m n R) :
    (mvPolynomialX m n R).map (MvPolynomial.eval fun k => A k.1 k.2) = A := by ext; simp

