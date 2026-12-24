import LatticeGap.Gaussian.Forms
import Shared.LinearAlgebra.Determinant
/-!
# Triangular systems

Babai's nearest-plane algorithm solves a triangular system in integers, one unknown after the other, so that each
equation holds up to rounding. Both size reduction and the Gaussian sampler use it.
-/
noncomputable section
namespace LatticeGap.LLL
open Matrix Finset

variable {n : ℕ}

/-- Square rational matrices. -/
abbrev RatMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

/-- The coordinates `x` describe basis vector number `k` plus a combination of the earlier ones. -/
def EndsAt (x : Fin n → ℚ) (k : Fin n) : Prop := ∀ l, k ≤ l → x l = if k = l then 1 else 0

/-- Lower triangular, with ones on the diagonal. -/
def IsUnitriangular (A : RatMatrix n) : Prop := ∀ i, EndsAt (A i) i

variable {A B : RatMatrix n} {x : Fin n → ℚ} {k l : Fin n}

theorem EndsAt.self (h : EndsAt x k) : x k = 1 := by simpa using h k le_rfl

theorem EndsAt.after (h : EndsAt x k) (l : Fin n) (lt : k < l) : x l = 0 := by simpa [lt.ne] using h l lt.le

namespace IsUnitriangular

theorem det (hA : IsUnitriangular A) : A.det = 1 :=
  (det_of_isLowerTriangular A fun i j => (hA i).after j).trans (prod_eq_one fun i _ => (hA i).self)

/-- A unitriangular matrix keeps the last coordinate of a vector. -/
theorem vecMul_last (hA : IsUnitriangular A) (h : ∀ l, k < l → x l = 0) : (x ᵥ* A) k = x k := by
  refine (sum_eq_single_of_mem k (mem_univ k) fun l _ ne => ?_).trans (by simp [(hA k).self])
  rcases lt_or_gt_of_ne ne with lt | lt
  · simp [(hA l).after k lt]
  · simp [h l lt]

theorem endsAt_vecMul (hA : IsUnitriangular A) (h : EndsAt x k) : EndsAt (x ᵥ* A) k := fun l le =>
  (hA.vecMul_last fun m lt => h.after m (lt_of_le_of_lt le lt)).trans (h l le)

theorem mul (hA : IsUnitriangular A) (hB : IsUnitriangular B) : IsUnitriangular (A * B) := fun i =>
  hB.endsAt_vecMul (hA i)

/-- To see where a vector ends, go through its coordinates from the last one down. -/
theorem endsAt_of (hA : IsUnitriangular A) (h : ∀ l, k ≤ l → (x ᵥ* A) l = x l → x l = if k = l then 1 else 0) :
    EndsAt x k := by
  suffices ∀ (t : ℕ) (l : Fin n), n ≤ l + t → k ≤ l → x l = if k = l then 1 else 0 from fun l => this n l (by omega)
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    exact fun l far le => h l le (hA.vecMul_last fun m lt => (ih m (by omega) (by omega)).trans (ite_eq_right (by omega)))

theorem inv_mul (hA : IsUnitriangular A) : A⁻¹ * A = 1 := nonsing_inv_mul A (by simp [hA.det])

theorem inv_vecMul (hA : IsUnitriangular A) (k l : Fin n) : (A⁻¹ k ᵥ* A) l = if k = l then 1 else 0 :=
  (congrFun₂ hA.inv_mul k l).trans Matrix.one_apply

theorem inv (hA : IsUnitriangular A) : IsUnitriangular A⁻¹ := fun k =>
  hA.endsAt_of fun l _ eq => eq.symm.trans (hA.inv_vecMul k l)

end IsUnitriangular

/-- Corrects every unknown as if all the others were already right. -/
def correct (A : RatMatrix n) (c : Fin n → ℚ) (z : Fin n → ℤ) : Fin n → ℤ := fun i => z i - ⌊∑ j, A i j * z j + c i⌋

/-- For a triangular `A`, the integer vector `z` that puts `A z + c` in the unit cube. -/
def nearestPlane (A : RatMatrix n) (c : Fin n → ℚ) : Fin n → ℤ := (correct A c)^[n] fun _ => 0

/-- Each round settles one more unknown, in whatever order makes the matrix triangular. -/
theorem floor_nearestPlane (order : Fin n → Fin n) (diag : ∀ i, A i i = 1)
    (zero : ∀ i j, j ≠ i → order i ≤ order j → A i j = 0) (c : Fin n → ℚ) (i : Fin n) :
    ⌊(A *ᵥ ofInt (nearestPlane A c)) i + c i⌋ = 0 := by
  suffices ∀ (t : ℕ) (z : Fin n → ℤ) (i : Fin n), order i < t → ⌊∑ j, A i j * (correct A c)^[t] z j + c i⌋ = 0 from
    this n _ i (order i).2
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro z i lt
    have ih := ih z
    rw [Function.iterate_succ_apply']
    generalize (correct A c)^[t] z = z at ih
    have change : ∑ j, A i j * (⌊∑ l, A j l * z l + c j⌋ : ℚ) = ⌊∑ l, A i l * z l + c i⌋ := by
      refine (sum_eq_single_of_mem i (mem_univ i) fun j _ ne => ?_).trans (by rw [diag, one_mul])
      rcases le_or_gt (order i) (order j) with h | h
      · rw [zero i j ne h, zero_mul]
      · rw [ih j (by omega), Int.cast_zero, mul_zero]
    simp only [correct, Int.cast_sub, mul_sub, sum_sub_distrib, change]
    rw [sub_add_eq_add_sub, Int.floor_sub_intCast, sub_self]

end LatticeGap.LLL
