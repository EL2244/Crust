import PlainMinRank.Statements
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.Rank
import Shared.Complexity.Math.F2
import Shared.Probability.Basic

/-! # Decryption works (Section 2) -/

namespace PlainMinRank
open Complexity Cryptography Matrix

variable {n r K v : ℕ}

/-- The receiver can cancel the codewords. -/
theorem table_codeword_add (A : Fin K → Mat n n) (S : Mat v K) (E F : Fin v → Mat n n) :
    table (fun i => codeword A (S i) + E i) F = S * table A F + table E F := by
  ext i j
  simp only [table, innerProduct, codeword, of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, add_left_inj]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- **Equation (2.1).** Matrices with one column space and matrices with one row space overlap only in an `r × r` corner. -/
theorem rank_table_le (L : Mat n r) (R : Fin v → Mat r n) (L' : Fin v → Mat n r) (R' : Mat r n) :
    (table (fun i => L * R i) fun j => L' j * R').rank ≤ r ^ 2 := by
  have trace {m b : ℕ} (A B : Mat m b) : innerProduct A B = (A * Bᵀ).trace := rfl
  have corner (i j) : innerProduct (L * R i) (L' j * R') = innerProduct (R i * R'ᵀ) (Lᵀ * L' j) := by
    simp only [trace, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have : (table (fun i => L * R i) fun j => L' j * R') =
      (of fun i (c : Fin r × Fin r) => (R i * R'ᵀ) c.1 c.2) * of fun c j => (Lᵀ * L' j) c.1 c.2 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    exact corner i j
  rw [this]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (by simp [pow_two]))

/-- An encryption of 0 always leaves a table of rank at most `r²`. An encryption of 1 leaves a uniform table, which rarely has so
low a rank. -/
theorem schemeWith_correct (n r K v : ℕ) : (schemeWith n r K v).Correct (4 / 2 ^ ((v - r ^ 2) * (v - r ^ 2))) := by
  intro message
  simp only [Encryption.error, schemeWith, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_pure, Law.bind_pure_comp, Law.pr_bind,
    Law.pr_map, Law.ex_map]
  refine Law.ex_le_const _ fun A => Law.ex_le_const _ fun S => Law.ex_le_const _ fun L => Law.ex_le_const _ fun R =>
    Law.ex_le_const _ fun L' => Law.ex_le_const _ fun R' => ?_
  rcases F2.eq_zero_or_one message with rfl | rfl
  · rw [Law.pr_eq_zero _ fun U => by simp [table_codeword_add, add_add_cancel_middle, rank_table_le]]
    positivity
  · have uniform := pr_rank_le (m := Fin v) (n := Fin v) (K := F2) (r ^ 2)
    rw [← pr_unif_comp (law_add_right (S * table A fun j => L' j * R'))] at uniform
    simpa using uniform

/-- **Theorem 2.2, correctness.** -/
theorem scheme_is_correct : SchemeIsCorrect := fun n r => by
  have := schemeWith_correct n r ((n ^ 2 - 8 * r ^ 2) / 2) (8 * r ^ 2)
  rwa [show 8 * r ^ 2 - r ^ 2 = 7 * r ^ 2 by omega, show 7 * r ^ 2 * (7 * r ^ 2) = 49 * r ^ 4 by ring] at this

end PlainMinRank
