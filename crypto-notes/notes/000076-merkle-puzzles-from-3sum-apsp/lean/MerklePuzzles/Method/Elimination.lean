import MerklePuzzles.Cost.Sums

/-!
# Gaussian elimination

Each evaluation of Φ inverts a small matrix `A`. We keep a matrix `G`, and clear the columns of the defect `A - A G A`
one at a time, each with its first nonzero entry as the pivot. At the end `A G A = A`, so `G` is the inverse if there is
one. In this form every round is one formula in `A` and `G`, and no rows have to be swapped.
-/

noncomputable section
namespace MerklePuzzles
open Matrix

namespace Elimination
variable {F : Type} [Field F] [DecidableEq F] {D : ℕ} (A G : Matrix (Fin D) (Fin D) F)

/-- The inverse of the first nonzero entry of `v`, in its place. -/
def pivot (v : Fin D → F) (p : Fin D) : F := if ∀ k, k < p → v k = 0 then (v p)⁻¹ else 0

theorem sum_pivot {v : Fin D → F} {i : Fin D} (nonzero : v i ≠ 0) : ∑ p, pivot v p * v p = 1 := by
  obtain ⟨p, hp, least⟩ := (Finset.univ.filter (v · ≠ 0)).exists_min_image id ⟨i, by simpa using nonzero⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hp least
  have before (k : Fin D) (lt : k < p) : v k = 0 := by_contra fun h => (least k h).not_gt lt
  have others (k : Fin D) (ne : k ≠ p) : pivot v k * v k = 0 := by
    by_cases zero : v k = 0
    · rw [zero, mul_zero]
    · rw [pivot, ite_eq_right fun h => hp (h p ((least k zero).lt_of_ne ne.symm)), zero_mul]
  rw [Fintype.sum_eq_single p others, pivot, ite_eq_left before, inv_mul_cancel₀ hp]

/-- How far `G` is from being an inverse of `A`. -/
def defect : Matrix (Fin D) (Fin D) F := A - A * G * A

/-- Clear the column `t` of the defect. -/
def clear (t : Fin D) : Matrix (Fin D) (Fin D) F :=
  G + (1 - G * A) * (Matrix.of fun k p => if k = t then pivot (fun i => defect A G i t) p else 0) * (1 - A * G)

/-- On the defect, `clear` is the usual step: a multiple of the pivot's row is subtracted from every row. -/
theorem defect_clear (t i k : Fin D) : defect A (clear A G t) i k =
    defect A G i k - defect A G i t * ∑ p, pivot (fun i => defect A G i t) p * defect A G p k := by
  have update (E : Matrix (Fin D) (Fin D) F) :
      defect A (G + (1 - G * A) * E * (1 - A * G)) = defect A G - defect A G * E * defect A G := by
    simp only [defect]
    noncomm_ring
  rw [clear, update, Matrix.sub_apply, Matrix.mul_apply, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [← mul_assoc]; simp [Matrix.mul_apply]

/-- The matrix `G` after `t` rounds. -/
def stage : ℕ → Matrix (Fin D) (Fin D) F
  | 0 => 1
  | t + 1 => if h : t < D then clear A (stage t) ⟨t, h⟩ else 1

/-- After `t` rounds, the first `t` columns of the defect are zero. -/
theorem defect_stage (t : ℕ) (le : t ≤ D) (i k : Fin D) (cleared : k < t) : defect A (stage A t) i k = 0 := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    rw [stage, dite_eq_left (show t < D from le), defect_clear]
    rcases Nat.lt_succ_iff_lt_or_eq.1 cleared with earlier | rfl
    · simp [ih (by omega) _ earlier]
    · by_cases zero : defect A (stage A k) i k = 0
      · simp [zero]
      · simp [sum_pivot (v := fun i => defect A (stage A k) i k) zero]

/-- **The elimination finds the inverse** whenever there is one. -/
theorem isUnit_iff : IsUnit A ↔ stage A D * A = 1 := by
  refine ⟨fun unit => unit.mul_left_cancel ?_, .of_mul_eq_one_right _⟩
  rw [mul_one, ← mul_assoc]
  exact (sub_eq_zero.1 (Matrix.ext fun i k => defect_stage A D le_rfl i k k.2)).symm

end Elimination

/-! ## The cost is `n ^ o(1)` -/

namespace Local
variable [Scale] [Model] {X : ℕ → Type} [∀ N, Stored (X N)] {q D : ℕ → ℕ} [Param q] [∀ N, Fact (q N).Prime]

/-- In a field of `n ^ o(1)` elements, an inverse is found by trying them all. -/
@[locality] theorem zmod_inv [Small q] {z : ∀ N, X N → ZMod (q N)} (h : Local z) : Local fun N x => (z N x)⁻¹ :=
  Local.formula (fun N x => ∑ y : ZMod (q N), if z N x * y = 1 then y else 0) fun N x => by
    by_cases zero : z N x = 0
    · simp [zero]
    · rw [Fintype.sum_eq_single (z N x)⁻¹ fun y ne => ite_eq_right fun h => ne (eq_inv_of_mul_eq_one_right h),
        ite_eq_left (mul_inv_cancel₀ zero)]

variable [Param D] {A G : ∀ N, X N → Matrix (Fin (D N)) (Fin (D N)) (ZMod (q N))}

@[locality] theorem matrix_one : Local fun N (_ : X N) => (1 : Matrix (Fin (D N)) (Fin (D N)) (ZMod (q N))) :=
  Local.formula (fun N _ => Matrix.of fun i k : Fin (D N) => if i = k then (1 : ZMod (q N)) else 0) fun _ _ => rfl

@[locality] theorem matrix_add (hA : Local A) (hG : Local G) : Local fun N x => A N x + G N x :=
  Local.formula (fun N x => Matrix.of fun i k => A N x i k + G N x i k) fun _ _ => rfl

@[locality] theorem matrix_sub (hA : Local A) (hG : Local G) : Local fun N x => A N x - G N x :=
  Local.formula (fun N x => Matrix.of fun i k => A N x i k - G N x i k) fun _ _ => rfl

variable [Small D]

@[locality] theorem matrix_mul (hA : Local A) (hG : Local G) : Local fun N x => A N x * G N x :=
  Local.formula (fun N x => Matrix.of fun i k => ∑ l, A N x i l * G N x l k) fun _ _ => rfl

variable [Small q]

/-- The elimination is a loop of `D` local rounds. -/
@[locality] theorem elimination (hA : Local A) : Local fun N x => Elimination.stage (A N x) (D N) :=
  have : Local fun N (p : Matrix (Fin (D N)) (Fin (D N)) (ZMod (q N)) × Matrix (Fin (D N)) (Fin (D N)) (ZMod (q N))) =>
    Elimination.defect p.1 p.2 := by locality
  (Fast.loop (a := 0) D (fun N (A : Matrix (Fin (D N)) (Fin (D N)) (ZMod (q N))) => Elimination.stage A)
    (next := fun N p => if h : p.2.1 < D N then Elimination.clear p.1 p.2.2 ⟨p.2.1, h⟩ else 1)
    (Fast.of_local matrix_one) Fast.of_local fun _ _ _ _ => rfl).toLocal.comp hA

@[locality] theorem matrix_isUnit (hA : Local A) : Local fun N x => IsUnit (A N x) :=
  have := hA.elimination.matrix_mul hA
  Local.formula (fun N x => ∀ i k, (Elimination.stage (A N x) (D N) * A N x) i k = if i = k then 1 else 0)
    fun _ _ => propext (Matrix.ext_iff.trans (Elimination.isUnit_iff _).symm)

open Classical in
@[locality] theorem matrix_inv (hA : Local A) : Local fun N x => (A N x)⁻¹ :=
  Local.formula (fun N x => if IsUnit (A N x) then Elimination.stage (A N x) (D N) else Matrix.of fun _ _ => 0)
    fun N x => by
      split_ifs with unit
      · exact (inv_eq_left_inv ((Elimination.isUnit_iff _).1 unit)).symm
      · exact (nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).2 unit)).symm

end Local
end MerklePuzzles
