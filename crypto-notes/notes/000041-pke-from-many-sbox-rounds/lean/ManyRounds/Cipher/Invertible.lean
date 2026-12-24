import ManyRounds.Cipher.Rounds

/-! # What we use of the property (MDS) -/

noncomputable section
namespace ManyRounds
open Finset Function

variable {D u R : ℕ} {K : Type} [Field K] {M : Matrix (Fin D) (Fin D) K}

theorem IsSuitable.det_ne_zero (h : IsSuitable M) {n : ℕ} {rows columns : Fin n → Fin D} (hr : Injective rows)
    (hc : Injective columns) : (M.submatrix rows columns).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (h.mds n rows columns hr hc)).ne_zero

/-- A combination of n columns that vanishes in n rows is trivial. -/
theorem IsSuitable.columns_independent (h : IsSuitable M) {n : ℕ} {rows columns : Fin n → Fin D} (hr : Injective rows)
    (hc : Injective columns) {v : Fin n → K} (zero : ∀ i, ∑ k, M (rows i) (columns k) * v k = 0) : v = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero (h.det_ne_zero hr hc) (funext zero)

/-- A combination of n rows that vanishes in n columns is trivial. -/
theorem IsSuitable.rows_independent (h : IsSuitable M) {n : ℕ} {rows columns : Fin n → Fin D} (hr : Injective rows)
    (hc : Injective columns) {v : Fin n → K} (zero : ∀ k, ∑ i, v i * M (rows i) (columns k) = 0) : v = 0 :=
  Matrix.eq_zero_of_vecMul_eq_zero (h.det_ne_zero hr hc) (funext zero)

theorem IsSuitable.entry_ne_zero (h : IsSuitable M) (i k : Fin D) : M i k ≠ 0 := by
  simpa using h.det_ne_zero (injective_of_subsingleton fun _ : Fin 1 => i) (injective_of_subsingleton fun _ => k)

/-- The halves that a column sends out determine it. -/
theorem Design.mix_column_injective (C : Design D u) {j : ℕ} {y y' : State D C.K} (γ : Cell D) (s : Fin 2)
    (h : ∀ k, C.mix j y (Cell.fedBy s (C.column j γ) k) s = C.mix j y' (Cell.fedBy s (C.column j γ) k) s) :
    y γ s = y' γ s := by
  have := (C.suitable j (C.column j γ) s).columns_independent injective_id injective_id
    (v := fun k => y (C.cell j (C.column j γ) 0 k) s - y' (C.cell j (C.column j γ) 0 k) s) fun i => by
      have := h i
      simp only [Design.mix_apply, Cell.fedBy_self, Cell.fedBy_other] at this
      simp only [id, mul_sub, sum_sub_distrib, this, sub_self]
  simpa [sub_eq_zero] using congrFun this (γ 0)

theorem Design.mix_injective (C : Design D u) (j : ℕ) : Injective (C.mix j) :=
  fun _ _ h => funext fun γ => funext fun s => C.mix_column_injective γ s fun _ => by rw [h]

theorem Design.round_injective (C : Design D u) (j : ℕ) (S : Layer D C.K) : Injective (C.round j S) :=
  (C.mix_injective j).comp (substitute_injective S)

theorem Design.Key.state_injective {C : Design D u} (key : C.Key R) (j : ℕ) : Injective (key.state j) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih => exact fun _ _ h => ih (C.round_injective j _ h)

end ManyRounds
