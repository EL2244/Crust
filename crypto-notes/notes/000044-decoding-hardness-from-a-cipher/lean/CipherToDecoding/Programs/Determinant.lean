import CipherToDecoding.Programs.Rules
import Shared.Cryptography.Noise.Circuits

/-!
# A program for the determinant

This is the program of Mahajan and Vinay, described by what its nodes compute. Let `B_h = 1 + z A_h`, where `A_h` keeps
the first `h` rows of `A`. The nodes are the coefficients of column `h` of the adjugate of `B_(h+1)`. Cramer's rule
gives each of them, and each coefficient of `det B_(h+1) - det B_h`, from the nodes for the previous power of `z`. The
leading coefficient of `det B_n` is `det A`.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Matrix Polynomial

namespace Determinant
variable {n : ℕ}

/-- The matrix `A_h`. -/
def top (h : ℕ) (A : Matrix (Fin n) (Fin n) F2) : Matrix (Fin n) (Fin n) F2 :=
  .of fun i j => (if i.val < h then 1 else 0) * A i j

/-- The matrix `B_h`. -/
def pencil (h : ℕ) (A : Matrix (Fin n) (Fin n) F2) : Matrix (Fin n) (Fin n) F2[X] := 1 + (X : F2[X]) • (top h A).map C

/-- Column `h` of the adjugate of `B_(h+1)`. -/
def column (h : Fin n) (A : Matrix (Fin n) (Fin n) F2) (j : Fin n) : F2[X] := adjugate (pencil (h + 1) A) j h

/-- That column, multiplied by `z A_(h+1)`. -/
def advanced (h : Fin n) (A : Matrix (Fin n) (Fin n) F2) (j : Fin n) : F2[X] :=
  X * ∑ l, C (top (h + 1) A j l) * column h A l

/-- Cramer's rule: `B_(h+1)` takes the column to a multiple of the unit vector `h`. -/
theorem cramer (h : Fin n) (A : Matrix (Fin n) (Fin n) F2) (j : Fin n) :
    column h A j + advanced h A j = if j = h then (pencil (h + 1) A).det else 0 := by
  have := congrFun₂ (mul_adjugate (pencil (h + 1) A)) j h
  nth_rw 1 [pencil] at this
  rw [add_mul, one_mul, smul_mul_assoc] at this
  simpa [column, advanced, Matrix.mul_apply, Matrix.one_apply] using this

/-- The diagonal entry of the column is the previous determinant. -/
theorem column_self (h : Fin n) (A : Matrix (Fin n) (Fin n) F2) : column h A h = (pencil h A).det := by
  rw [column, adjugate_apply]
  refine congrArg det (Matrix.ext fun i j => ?_)
  by_cases e : i = h
  · simp [pencil, top, e, one_eq_pi_single]
  · have : i.val < h.val + 1 ↔ i.val < h.val := by omega
    simp only [updateRow_ne e, pencil, top, Matrix.add_apply, Matrix.smul_apply, map_apply, of_apply, this]

theorem coeff_det_pencil (A : Matrix (Fin n) (Fin n) F2) : (pencil n A).det.coeff n = A.det := by
  have whole : top n A = A := Matrix.ext fun i j => by simp [top]
  simpa [pencil, whole, add_comm] using coeff_det_X_add_C_card A 1

/-- The nodes: the determinant, and the coefficient of `z ^ k` in each entry of each column. -/
def value (A : Matrix (Fin n) (Fin n) F2) : Option (Fin n × Fin n × Fin n) → F2
  | none => A.det
  | some (k, h, j) => (column h A j).coeff k

/-- The depth of a node is its power of `z`. -/
def depth : Option (Fin n × Fin n × Fin n) → ℕ
  | none => n
  | some (k, _) => k

theorem next_advanced {k : ℕ} (hk : k ≤ n) (h j : Fin n) :
    Next value (depth · < k) fun A => (advanced h A j).coeff k := by
  cases k with
  | zero => exact (Next.source (.const 0)).congr fun A => coeff_X_mul_zero _
  | succ k =>
    have affine (l) : IsAffine fun A : Matrix (Fin n) (Fin n) F2 => top (h + 1) A j l := by
      simp only [top, of_apply]
      exact (Cryptography.Noise.isProj_entry (IsProj.id (α := Matrix (Fin n) (Fin n) F2)) j l).isAffine.const_mul _
    refine (Next.sum Finset.univ fun l => Next.edge (some (⟨k, hk⟩, h, l)) (affine l) k.lt_succ_self).congr fun A => ?_
    rw [advanced, coeff_X_mul, finsetSum_coeff]
    exact Finset.sum_congr rfl fun l _ => coeff_C_mul _

theorem next_det {k : ℕ} (hk : k ≤ n) {h : ℕ} (hh : h ≤ n) :
    Next (value (n := n)) (depth · < k) fun A => (pencil h A).det.coeff k := by
  induction h with
  | zero =>
    exact (Next.source (.const ((pencil (n := n) 0 0).det.coeff k))).congr fun A => by
      simp only [pencil, top, Nat.not_lt_zero, ite_false, zero_mul]
  | succ h ih =>
    refine ((ih (by omega)).add (next_advanced hk ⟨h, hh⟩ ⟨h, hh⟩)).congr fun A => ?_
    have := cramer ⟨h, hh⟩ A ⟨h, hh⟩
    rw [ite_eq_left rfl, column_self] at this
    rw [← coeff_add, this]

theorem next_value (v : Option (Fin n × Fin n × Fin n)) : Next value (depth · < depth v) (value · v) := by
  rcases v with _ | ⟨k, h, j⟩
  · exact (next_det le_rfl le_rfl).congr fun A => (coeff_det_pencil A).symm
  · by_cases e : j = h
    · exact (next_det k.2.le h.2.le).congr fun A => by rw [value, e, column_self]
    · refine (next_advanced k.2.le h j).congr fun A => LinearBits.add_eq_zero.1 ?_
      rw [value, ← coeff_add, cramer, ite_eq_right e, coeff_zero]

end Determinant

open Determinant in
/-- The determinant has a program of cubic size. -/
theorem programSize_det (n : ℕ) : ProgramSize (fun A : Matrix (Fin n) (Fin n) F2 => A.det) (n ^ 3 + 1) := by
  have card : Fintype.card (Option (Fin n × Fin n × Fin n)) ≤ n ^ 3 + 1 := le_of_eq (by simp; ring)
  refine (HasProgram.of_values value depth next_value (fun v => ?_) (fun _ => hammingNorm_le_card_fintype.trans card)
    card).reindex fun _ => none
  have : n ≤ n ^ 3 := Nat.le_self_pow (by omega) n
  rcases v with _ | ⟨k, _⟩ <;> simp only [depth] <;> omega

end CipherToDecoding
