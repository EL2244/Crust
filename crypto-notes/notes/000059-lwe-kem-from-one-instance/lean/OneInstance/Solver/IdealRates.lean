import OneInstance.Solver.Trials
import OneInstance.Solver.UniformMatrices

/-!
# Trials on a uniform matrix (Step 1)

This file computes what shuffling, guessing and eliminating do to the rates of a test, if every trial has a new matrix.
-/

noncomputable section
namespace OneInstance
open Matrix

variable {F rows columns n l : Type} [Field F]

/-! ## Shuffling the columns shuffles the solution -/

theorem shuffle_columns_injective (σ : Shuffle columns) :
    Function.Injective fun M : Matrix rows columns F => of fun i => shuffle σ (M i) := by
  intro M M' same
  ext i j
  have entry := congrFun₂ same i (σ.1.symm j)
  simp only [of_apply, shuffle, Equiv.apply_symm_apply] at entry
  split_ifs at entry
  exacts [neg_injective entry, entry]

theorem shuffle_columns_mulVec [Fintype columns] (σ : Shuffle columns) (M : Matrix rows columns F) (e : columns → F) :
    (of fun i => shuffle σ (M i)) *ᵥ shuffle σ e = M *ᵥ e := by
  funext i
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (Equiv.sum_comp σ.1 fun j => M i j * e j)
  simp only [of_apply, shuffle]
  split_ifs <;> ring

/-! ## The row operations -/

section
variable [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l] {M : Matrix (n ⊕ l) n F}

theorem rowOperations_mul_self (invertible : IsUnit M.toRows₁) : rowOperations M * M = fromRows 1 0 := by
  have cancel := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 invertible)
  refine (congrArg (rowOperations M * ·) (fromRows_toRows M)).symm.trans ?_
  simp only [rowOperations, fromBlocks_mul_fromRows, Matrix.neg_mul, Matrix.mul_assoc, cancel, Matrix.zero_mul, add_zero,
    Matrix.mul_one, Matrix.one_mul, neg_add_cancel]

theorem rowOperations_invertible (invertible : IsUnit M.toRows₁) : IsUnit (rowOperations M) :=
  isUnit_fromBlocks_zero₁₂.2 ⟨isUnit_nonsing_inv_iff.2 invertible, isUnit_one⟩

end

/-! ## The rates -/

variable [Fintype F] [Fintype rows] [Fintype columns] (T : SystemTest F rows columns)

/-- After **shuffling**, the test sees a uniform signed permutation of the solution. -/
theorem idealRate_shuffled (e : columns → F) : idealRate (shuffled T) e = (law fun σ => shuffle σ e).ex (idealRate T) := by
  simp only [idealRate, shuffled, Law.mass_bind, ex_law]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun σ => ?_
  rw [← ex_unif_injective (shuffle_columns_injective σ) fun M => (T (M, M *ᵥ shuffle σ e)).mass true]
  simp only [shuffle_columns_mulVec]

theorem uniformRate_shuffled : uniformRate (shuffled T) = uniformRate T := calc
  _ = (unif (Shuffle columns)).ex fun σ => (unif (Matrix rows columns F)).ex fun M =>
        (unif (rows → F)).ex fun y => (T (of fun i => shuffle σ (M i), y)).mass true := by
    rw [Law.ex_comm]
    exact Law.ex_congr _ fun M => Law.ex_comm _ _ fun y σ => (T (of fun i => shuffle σ (M i), y)).mass true
  _ = (unif (Shuffle columns)).ex fun _ => uniformRate T := Law.ex_congr _ fun σ =>
    ex_unif_injective (shuffle_columns_injective σ) fun M => (unif _).ex fun y => (T (M, y)).mass true
  _ = _ := Law.ex_const _ _

/-- A right **guess** preserves the solution, and a wrong one makes the right-hand side uniform. -/
theorem idealRate_guessed [DecidableEq F] [DecidableEq columns] (j : columns) (g : F) (e : columns → F) :
    idealRate (guessed j g T) e = if g = e j then idealRate T e else uniformRate T := by
  -- The changed matrix is uniform, and at the old solution the two sides differ by `(g - e j) v`.
  have differ : idealRate (guessed j g T) e = (unif (Matrix rows columns F)).ex fun M =>
      (unif (rows → F)).ex fun v => (T (M, M *ᵥ e + (g - e j) • v)).mass true := by
    simp only [idealRate, guessed, Law.mass_bind]
    rw [Law.ex_comm, Law.ex_comm (unif (Matrix rows columns F))]
    refine Law.ex_congr _ fun v => ?_
    let change : Matrix rows columns F := updateCol 0 j v
    have effect : change *ᵥ e = e j • v := by funext i; simp [change, updateCol_apply, mulVec, dotProduct, mul_comm]
    rw [← ex_unif_injective (add_left_injective change) fun M => (T (M, M *ᵥ e + (g - e j) • v)).mass true]
    refine Law.ex_congr _ fun M => congrArg (fun x => (T x).mass true) (Prod.ext ?_ ?_)
    · ext i k
      by_cases h : k = j <;> simp [change, h]
    · simp only [add_mulVec, effect, add_assoc, ← add_smul, add_sub_cancel]
  rw [differ]
  split_ifs with right
  · simp [right, idealRate]
  · refine Law.ex_congr _ fun M => ex_unif_injective (f := fun v => M *ᵥ e + (g - e j) • v) ?_ fun y => (T (M, y)).mass true
    exact (add_right_injective _).comp (smul_right_injective _ (sub_ne_zero.2 right))

variable [Fintype n] [DecidableEq n] [Fintype l]

variable (F n) in
/-- The probability `ι` that a uniform square matrix is invertible. -/
def invertibleProb : ℝ := (unif (Matrix n n F)).pr IsUnit

/-- A mean that is `a` if the top left square is invertible, and zero otherwise. -/
theorem ex_top_left {φ : Matrix (n ⊕ l) (n ⊕ n) F → ℝ} {a : ℝ}
    (invertible : ∀ M₁, IsUnit M₁.toRows₁ → ((unif _).ex fun M₂ => φ (fromCols M₁ M₂)) = a)
    (singular : ∀ M : Matrix (n ⊕ l) (n ⊕ n) F, ¬IsUnit M.toBlocks₁₁ → φ M = 0) :
    (unif _).ex φ = invertibleProb F n * a := by
  classical
  rw [ex_unif_fromCols, ex_unif_fromRows, invertibleProb, Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_congr _ fun square => ?_
  split_ifs with h
  · rw [Law.ex_congr _ fun rest => invertible (fromRows square rest) h, Law.ex_const, one_mul]
  · have rejects (rest M₂) := singular (fromCols (fromRows square rest) M₂) h
    simp [rejects]

variable [DecidableEq l] (D : SystemTest F (n ⊕ l) n)

theorem eliminated_of_invertible {M₁ : Matrix (n ⊕ l) n F} (invertible : IsUnit M₁.toRows₁) (M₂ y) :
    eliminated D (fromCols M₁ M₂, y) = D (rowOperations M₁ * M₂, rowOperations M₁ *ᵥ y) := ite_eq_left invertible

theorem eliminated_of_singular {M : Matrix (n ⊕ l) (n ⊕ n) F} (singular : ¬IsUnit M.toBlocks₁₁) (y) :
    eliminated D (M, y) = .pure false := ite_eq_right singular

/-- After **eliminating**, the test sees a uniform matrix with the syndrome of the solution. -/
theorem idealRate_eliminated (e : n ⊕ n → F) : idealRate (eliminated D) e
    = invertibleProb F n * (unif (Matrix (n ⊕ l) n F)).ex fun C => (D (C, syndrome C e)).mass true := by
  refine ex_top_left (fun M₁ invertible => ?_) fun M singular => by simp [eliminated_of_singular D singular, Law.mass_pure]
  rw [← ex_unif_mul (rowOperations_invertible invertible) fun C => (D (C, syndrome C e)).mass true]
  simp only [eliminated_of_invertible D invertible, fromCols_mulVec, mulVec_add, mulVec_mulVec,
    rowOperations_mul_self invertible, fromRows_mulVec, one_mulVec, zero_mulVec, syndrome]

theorem uniformRate_eliminated : uniformRate (eliminated D) = invertibleProb F n * uniformRate D := by
  refine ex_top_left (fun M₁ invertible => ?_) fun M singular => by simp [eliminated_of_singular D singular, Law.mass_pure]
  have operations := rowOperations_invertible invertible
  rw [uniformRate, ← ex_unif_mul operations fun C => (unif _).ex fun y => (D (C, y)).mass true]
  simp only [eliminated_of_invertible D invertible]
  exact Law.ex_congr _ fun M₂ => ex_unif_mulVec operations fun y => (D (rowOperations M₁ * M₂, y)).mass true

end OneInstance
