import RefutingSat.Spectral.NormTest
import RefutingSat.Definitions
import Shared.Probability.Birthday
import Shared.Probability.Fourier.Cube
import Shared.Probability.Triangular

/-!
# Literals are balanced

The spectral test certifies that, under every assignment, the literal in a given position is true in about half of the
clauses, and that two given positions agree in about half of them.
-/

noncomputable section
namespace RefutingSat.Spectral
open Finset Matrix Complexity Cryptography

variable {n m t N : ℕ}

theorem len_fin_le (n : ℕ) : len (Fin n) ≤ n := by
  rw [len_fin]
  exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem card_clause : Fintype.card (Clause 3 n) = 8 * n ^ 3 := by simp; ring

/-- The sign of literal `l` if `β = 0`, and its product with the sign of the next literal if `β = 1`. -/
def signs (l : Fin 3) (β : F2) (C : Clause 3 n) : ℝ := bitSign ((C l).2 + β * (C (l + 1)).2)

variable [NeZero n]

theorem len_clause_le : len (Clause 3 n) ≤ 8 * n ^ 3 := by
  have := len_fin_le n
  have := Nat.le_self_pow three_ne_zero n
  have := NeZero.pos n
  rw [len_fun, len_prod, len_F2, Fintype.card_fin]
  omega

theorem easy_clause (room : 8 * n ^ 3 ≤ N) (i : Fin m) : Easy N 0 fun Φ : Formula 3 n m => Φ i :=
  .proj (.apply i) (by rw [card_clause]; omega) (len_clause_le.trans (by omega))

theorem law_variables : (law fun (C : Clause 3 n) l => (C l).1) = unif _ := law_pi_unif fun _ => law_fst id

theorem pr_variable_eq (l : Fin 3) (a : Fin n) : ((unif (Clause 3 n)).pr fun C => (C l).1 = a) = 1 / n := by
  rw [pr_unif_comp law_variables (· l = a), pr_unif_comp (law_apply (K := fun _ => Fin n) l) (· = a), pr_unif_eq,
    Fintype.card_fin]

/-- Few clauses repeat a variable. -/
theorem pr_not_distinct_le : ((unif (Clause 3 n)).pr fun C => ¬Distinct C) ≤ 3 / n :=
  (pr_unif_comp law_variables (¬Function.Injective ·)).trans_le (pr_not_injective_le_choose.trans_eq (by simp))

/-- Each clause gives a matrix with a single entry `±1`. The trace method applies to these matrices. -/
theorem scattered_signs (l u w : Fin 3) (β : F2) :
    Scattered (fun (_ : Fin m) (C : Clause 3 n) => single (C u).1 (C w).1 (signs l β C)) 1 (m / n) := by
  have column (C : Clause 3 n) (j) :
      ∑ i, |single (C u).1 (C w).1 (signs l β C) i j| = if (C w).1 = j then 1 else 0 := by
    simp [single_apply, ite_and, apply_ite abs, signs, abs_bitSign]
  refine ⟨fun _ i j => ?_, fun _ C j => ?_, fun j => ?_⟩
  · -- The sign of literal `l` is uniform and occurs nowhere else.
    have ne : l + 1 ≠ l := by omega
    have same (C : Clause 3 n) (p k) : (Function.update C l (p, 1) k).1 = (Function.update C l (p, 0) k).1 := by
      by_cases e : k = l <;> simp [e]
    rw [ex_unif_update l]
    refine (Law.ex_congr _ fun C => ?_).trans (Law.ex_const _ 0)
    rw [ex_unif_pair]
    refine (Law.ex_congr _ fun p => ?_).trans (Law.ex_const _ 0)
    simp only [ex_unif_F2, single_apply, same, signs, Function.update_self, Function.update_of_ne ne, bitSign_add,
      bitSign_one, bitSign_zero]
    split_ifs <;> ring
  · rw [column]
    split_ifs <;> norm_num
  · simp only [column, ← Law.pr_eq, pr_variable_eq]
    simp [div_eq_mul_inv]

/-- Most formulas pass a test that bounds the correlation of these signs with any two assignments. -/
theorem exists_balance_test {θ : ℝ} (many : n ≤ m) (few : m ≤ n ^ 3) (pos : 0 < t) (θ_pos : 0 < θ)
    (root : 2000 * n ≤ θ ^ t) (room : (8 * n ^ 3) ^ (2 * t + 1) ≤ N) (l : Fin 3) (β : F2) :
    ∃ Test : Formula 3 n m → Prop, Easy N 3 Test ∧ (unif _).pr (¬Test ·) ≤ 1 / 1000 ∧ ∀ Φ, Test Φ → ∀ x y : Fin n → F2,
      |∑ i, bitSign (x (Φ i l).1) * (signs l β (Φ i) * bitSign (y (Φ i (l + 1)).1))| ≤ 2 * t * √(θ * m * n) := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have cube := Nat.le_self_pow three_ne_zero n
  have some := NeZero.pos n
  have tab : Tabulated (fun (_ : Fin m) (C : Clause 3 n) => single (C l).1 (C (l + 1)).1 (signs l β C)) 1
      (8 * n ^ 3) := by
    refine ⟨fun _ C i j => ?_, by simp; omega, card_clause.le, len_clause_le, by exact_mod_cast by omega⟩
    simp only [single_apply, signs, bitSign_zmod]
    split_ifs
    exacts [⟨-1, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩]
  obtain ⟨Test, easy, likely, sound⟩ := exists_norm_test (δ := 1 / 1000) (scattered_signs l l (l + 1) β)
    (by simpa only [transpose_single] using scattered_signs l (l + 1) l β) tab one_pos
    ((one_le_div n_pos).2 (Nat.cast_le.2 many)) θ_pos pos (by rw [Fintype.card_fin]; linarith) (by simp; omega) room
  refine ⟨Test, easy, likely, fun Φ passes x y => ?_⟩
  have length (x : Fin n → F2) : l2Norm (fun i => bitSign (x i)) ^ 2 = n := by simp [l2Norm_sq_real, bitSign_sq]
  refine le_trans (le_of_eq ?_) ((abs_dotProduct_mulVec_le (fun i => bitSign (x i))
    (∑ i, single (Φ i l).1 (Φ i (l + 1)).1 (signs l β (Φ i))) fun j => bitSign (y j)).trans
      (le_of_sq_le_sq ?_ (by positivity)))
  · simp [sum_mulVec, dotProduct_sum, single_mulVec_eq, mul_comm]
  · grw [mul_pow, mul_pow, length, length, sound Φ passes, mul_pow _ (√_), Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)

end RefutingSat.Spectral
