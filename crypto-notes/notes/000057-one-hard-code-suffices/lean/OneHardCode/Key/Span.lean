import OneHardCode.Key.Formulas
import OneHardCode.Rules.Draws
import Shared.LinearAlgebra.Rank
import Shared.LinearAlgebra.Determinant
import Shared.Algebra.Counting.RandomMatrix

/-!
# Formulas that test whether a vector lies in a span

If a matrix `A` has rank at least `j`, then a random `j × j` matrix `U A V` is invertible with constant probability. So one
short list of pairs `(U, V)` tests the rank of every matrix. A vector lies outside a span if adding it changes the parity of
the rank.
-/

noncomputable section
namespace OneHardCode.Key
open Complexity Fintype Matrix

variable {X m n : Type} [AddCommGroup X] [Fintype m] [Fintype n] {d j k : ℕ}

/-- Each of the two random factors keeps the rank `j` with probability above `1 / 4`. -/
theorem pr_singular_le {A : Matrix m n F2} (h : j ≤ A.rank) :
    ((unif (Matrix (Fin j) m F2 × Matrix n (Fin j) F2)).pr fun t => ¬IsUnit (t.1 * A * t.2)) ≤ 15 / 16 := by
  classical
  obtain ⟨c, independent⟩ := exists_cols_rank_eq h
  obtain ⟨L, left⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (independent.trans (card_fin j).symm)
  obtain ⟨S, columns⟩ : ∃ S : Matrix n (Fin j) F2, A.submatrix id c = A * S :=
    ⟨(1 : Matrix n n F2).submatrix id c, congrArg (·.submatrix id c) (Matrix.mul_one A).symm⟩
  rw [columns] at left
  have first := quarter_lt_pr_isUnit (n := Fin j) (K := F2)
  have second (U : Matrix (Fin j) m F2) (unit : IsUnit (U * (A * S))) :
      1 / 4 < (unif (Matrix n (Fin j) F2)).pr fun V => IsUnit (U * A * V) := by
    obtain ⟨W, right⟩ := unit.exists_right_inv
    rwa [← law_onto (f := fun V : Matrix n (Fin j) F2 => U * A * V) fun Z =>
      ⟨S * W * Z, by simpa only [Matrix.mul_assoc, Matrix.one_mul] using congrArg (· * Z) right⟩] at first
  rw [← law_onto (f := fun U : Matrix (Fin j) m F2 => U * (A * S)) fun Z =>
    ⟨Z * L, by simp only [Matrix.mul_assoc, left, Matrix.mul_one]⟩, pr_law] at first
  have both := Law.pr_le_ex (unif (Matrix (Fin j) m F2)) (E := fun U => IsUnit (U * (A * S)))
    (φ := fun U => 4 * (unif (Matrix n (Fin j) F2)).pr fun V => IsUnit (U * A * V))
    (fun U => mul_nonneg (by norm_num) (Law.pr_nonneg _ _)) fun U unit => by linarith [second U unit]
  rw [Law.ex_const_mul] at both
  rw [Law.pr_not, pr_unif_prod]
  linarith

/-- By a union bound over all matrices, one list of tests decides whether the rank is at least `j`. -/
theorem exists_rank_tests (j : ℕ) (size : card m * card n < k) :
    ∃ tests : Fin (16 * k) → Matrix (Fin j) m F2 × Matrix n (Fin j) F2,
      ∀ A : Matrix m n F2, j ≤ A.rank ↔ ∃ t, IsUnit ((tests t).1 * A * (tests t).2) := by
  classical
  obtain ⟨tests, good⟩ := Law.exists_forall_not (unif (Fin (16 * k) → Matrix (Fin j) m F2 × Matrix n (Fin j) F2))
    (E := fun (A : m → n → F2) tests => j ≤ (of A).rank ∧ ∀ t, ¬IsUnit ((tests t).1 * of A * (tests t).2)) <| by
      refine (Finset.sum_le_sum (g := fun _ => (1 / 2 : ℝ) ^ k) fun A _ => ?_).trans_lt ?_
      · by_cases high : j ≤ (of A).rank
        · refine (Law.pr_mono _ fun _ h => h.2).trans ?_
          rw [pr_unif_forall fun t : Matrix (Fin j) m F2 × Matrix n (Fin j) F2 => ¬IsUnit (t.1 * of A * t.2), card_fin, pow_mul]
          exact pow_le_pow_left₀ (pow_nonneg (Law.pr_nonneg _ _) _)
            ((pow_le_pow_left₀ (Law.pr_nonneg _ _) (pr_singular_le high) _).trans (by norm_num)) _
        · exact (Law.pr_eq_zero _ fun _ h => high h.1).trans_le (by positivity)
      simp only [Finset.sum_const, Finset.card_univ, card_fun, ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      rw [_root_.one_div_pow, mul_one_div, div_lt_one (by positivity), mul_comm]
      exact pow_lt_pow_right₀ one_lt_two size
  refine ⟨tests, fun A => ⟨fun high => ?_, fun ⟨t, unit⟩ => ?_⟩⟩
  · by_contra none
    exact good A ⟨high, fun t unit => none ⟨t, unit⟩⟩
  · exact ((rank_of_isUnit _ unit).trans (card_fin j)).ge.trans (rank_mul_mul_le _ _ _)

/-- The parity of the rank has a quasi-polynomial formula. -/
theorem Shallow.rank {A : X → Matrix m n F2} (h : ∀ i j, Shallow (fun x => A x i j) d) (rows : card m < 2 ^ k)
    (columns : card n < 2 ^ k) : Shallow (fun x => ((A x).rank : F2)) (d + 12 * (k + 1) ^ 2) := by
  have atLeast (j) (le : j ≤ card n) :
      Shallow (fun x => if j ≤ (A x).rank then 1 else 0) (d + 1 + k + 1 + k + 4 * (k + 1) ^ 2 + 1 + (4 + (k + k)) + 1) := by
    obtain ⟨tests, decides⟩ := exists_rank_tests j (Nat.mul_lt_mul'' rows columns)
    have minor (t) := Shallow.det (A := fun x => (tests t).1 * A x * (tests t).2) (fun a b =>
      sum (s := Finset.univ) (fun q _ => (sum (s := Finset.univ) (fun p _ => (const ((tests t).1 a p)).mul (h p q)) rows.le).mul
        (const ((tests t).2 q b))) columns.le) ((card_fin j).trans_lt (le.trans_lt columns))
    refine ((const 1).add (prod (fun t => (const 1).add (minor t)) (by simp [pow_add]))).congr fun x => ?_
    rw [← F2.prod_eq_ite (c := ¬j ≤ (A x).rank) _ _ (by simp only [decides, isUnit_iff_det_ne_zero]; simp)]
    split_ifs <;> rfl
  refine ((sum (k := k) (s := Finset.range (card n)) (fun j mem => atLeast (j + 1) (Finset.mem_range.1 mem))
    (by simpa using columns.le)).congr fun x => ?_).mono (by nlinarith)
  have := rank_le_card_width (A x)
  rw [← Finset.sum_filter, show (Finset.range (card n)).filter (· + 1 ≤ (A x).rank) = Finset.range (A x).rank by
    ext; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  simp

open Classical in
/-- So has the test whether a vector lies outside the span of a list. -/
theorem Shallow.outside {A : X → n → m → F2} {a : X → m → F2} (hA : ∀ j i, Shallow (fun x => A x j i) d)
    (ha : ∀ i, Shallow (fun x => a x i) d) (rows : card m < 2 ^ k) (columns : card n + 1 < 2 ^ k) :
    Shallow (fun x => if a x ∈ code (A x) then 0 else 1) (d + 12 * (k + 1) ^ 2 + 1) := by
  refine ((rank (A := fun x => of (A x)) hA (by omega) rows).add
    (rank (A := fun x => of fun o : Option n => o.elim (a x) (A x))
      (fun o => by cases o; exacts [ha, hA _]) (by simpa using columns) rows)).congr fun x => ?_
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row,
    show Set.range (of fun o : Option n => o.elim (a x) (A x)).row = insert (a x) (Set.range (A x)) from Option.range_eq _,
    Submodule.span_insert, show (of (A x)).row = A x from rfl]
  split_ifs with mem
  · rw [sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2 mem), F2.module_add_self]
  · rw [sup_comm, Submodule.finrank_sup_span_singleton mem, Nat.cast_succ, add_add_cancel_left]

end OneHardCode.Key
