import Shared.LinearAlgebra.Determinant

/-! # The permanent -/

open Finset Equiv Function

namespace Matrix

variable {m n κ R S : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

section Semiring

variable [CommSemiring R] [CommSemiring S] (A : Matrix n n R)

theorem permanent_apply : A.permanent = ∑ σ : Perm n, ∏ i, A (σ i) i := rfl

theorem permanent_apply' : A.permanent = ∑ σ : Perm n, ∏ i, A i (σ i) :=
  Fintype.sum_bijective (·⁻¹) inv_involutive.bijective _ _ fun σ =>
    Fintype.prod_equiv σ _ _ fun i => congrArg _ (σ.symm_apply_apply i).symm

/-- The permanent does not depend on how the rows and the columns are numbered. -/
@[simp] theorem permanent_submatrix_equiv (e f : m ≃ n) : (A.submatrix e f).permanent = A.permanent :=
  Fintype.sum_equiv (equivCongr f e) _ _ fun σ => Fintype.prod_equiv f _ _ fun i => by simp

theorem _root_.RingHom.map_permanent (f : R →+* S) (A : Matrix n n R) : f A.permanent = (A.map f).permanent := by
  simp only [permanent, map_sum, map_prod, map_apply]

/-- The permanent of a matrix that is triangular for some ranking `b` of the indices. -/
theorem permanent_eq_prod_diag {α : Type*} [LinearOrder α] {A : Matrix n n R} (b : n → α)
    (h : ∀ i j, i ≠ j → b j ≤ b i → A i j = 0) : A.permanent = ∏ i, A i i :=
  sum_eq_single_of_mem (1 : Perm n) (mem_univ _) fun _ _ hσ =>
    (Perm.exists_ne_and_le hσ b).elim fun i hi => prod_eq_zero (mem_univ i) (h _ _ hi.1 hi.2)

theorem permanent_eq_prod_of_subsingleton [Subsingleton n] : A.permanent = ∏ i, A i i :=
  permanent_eq_prod_diag (fun _ => (0 : ℕ)) fun _ _ h => (h (Subsingleton.elim _ _)).elim

theorem permanent_const (c : R) :
    (of fun _ _ : n => c).permanent = (Fintype.card n).factorial * c ^ Fintype.card n := by
  simp [permanent, Fintype.card_perm]

/-- The permanent of a matrix of zeros and ones counts the perfect matchings. -/
theorem permanent_indicator (E : n → n → Prop) [DecidableRel E] :
    (of fun i j => if E i j then (1 : R) else 0).permanent = #{σ : Perm n | ∀ i, E i (σ i)} := by
  rw [permanent_apply', card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem exists_perm_ne_zero_of_permanent_ne_zero {A : Matrix n n R} (h : A.permanent ≠ 0) :
    ∃ σ : Perm n, ∀ i, A (σ i) i ≠ 0 := by
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ, fun i hi => hσ (prod_eq_zero (mem_univ i) hi)⟩

theorem permanent_eq_zero_of_column_eq_zero {A : Matrix n n R} (j : n) (h : ∀ i, A i j = 0) : A.permanent = 0 :=
  sum_eq_zero fun _ _ => prod_eq_zero (mem_univ j) (h _)

theorem permanent_eq_zero_of_row_eq_zero {A : Matrix n n R} (i : n) (h : ∀ j, A i j = 0) : A.permanent = 0 :=
  A.permanent_transpose.symm.trans (permanent_eq_zero_of_column_eq_zero i h)

/-! ## Multilinearity -/

private theorem permanent_updateCol_eq (j : n) (u : n → R) :
    (A.updateCol j u).permanent = ∑ σ : Perm n, u (σ j) * ∏ i ∈ {j}ᶜ, A (σ i) i :=
  sum_congr rfl fun σ _ => by
    rw [Fintype.prod_eq_mul_prod_compl j, updateCol_self]
    exact congrArg _ (prod_congr rfl fun k hk => updateCol_ne (by simpa using hk))

theorem permanent_updateCol_add (j : n) (u v : n → R) :
    (A.updateCol j (u + v)).permanent = (A.updateCol j u).permanent + (A.updateCol j v).permanent := by
  simp only [permanent_updateCol_eq, Pi.add_apply, add_mul, sum_add_distrib]

theorem permanent_updateCol_sum (j : n) (s : Finset κ) (u : κ → n → R) :
    (A.updateCol j (∑ k ∈ s, u k)).permanent = ∑ k ∈ s, (A.updateCol j (u k)).permanent := by
  simp only [permanent_updateCol_eq, Finset.sum_apply, Finset.sum_mul]
  exact sum_comm

theorem permanent_updateRow (i : n) (u : n → R) : (A.updateRow i u).permanent = (Aᵀ.updateCol i u).permanent := by
  rw [updateCol_transpose, permanent_transpose]

theorem permanent_updateRow_add (i : n) (u v : n → R) :
    (A.updateRow i (u + v)).permanent = (A.updateRow i u).permanent + (A.updateRow i v).permanent := by
  simp only [permanent_updateRow, permanent_updateCol_add]

theorem permanent_updateRow_sum (i : n) (s : Finset κ) (u : κ → n → R) :
    (A.updateRow i (∑ k ∈ s, u k)).permanent = ∑ k ∈ s, (A.updateRow i (u k)).permanent := by
  simp only [permanent_updateRow, permanent_updateCol_sum]

/-- The permanent of a sum of matrices: choose, for each column, the summand that it comes from. -/
theorem permanent_sum [Fintype κ] (A : κ → Matrix n n R) :
    (∑ k, A k).permanent = ∑ g : n → κ, (of fun i j => A (g j) i j).permanent := by
  simp only [permanent, sum_apply, of_apply, Fintype.prod_sum]
  exact sum_comm

/-- Scaling the rows by `u` and the columns by `v`. -/
theorem permanent_scale (u v : n → R) :
    (of fun i j => u i * A i j * v j).permanent = (∏ i, u i) * A.permanent * ∏ j, v j := by
  simp only [permanent, of_apply, prod_mul_distrib, Finset.mul_sum, Finset.sum_mul, Equiv.prod_comp]

/-- The permanent of a product is a combination of permanents of columns of the first factor, with repetition. -/
theorem permanent_mul_eq_sum [Fintype κ] (P : Matrix n κ R) (Q : Matrix κ n R) :
    (P * Q).permanent = ∑ g : n → κ, (P.submatrix id g).permanent * ∏ j, Q (g j) j := by
  simp only [permanent, mul_apply, Fintype.prod_sum, prod_mul_distrib, Finset.sum_mul]
  exact sum_comm

/-! ## Expansion along a row or a column -/

theorem permanent_succ_column {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (j : Fin (k + 1)) :
    A.permanent = ∑ i, A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  -- A permutation is its value `i` at `j`, together with a bijection between the other indices.
  obtain ⟨F, atj, off⟩ : ∃ F : Fin (k + 1) × Perm (Fin k) → Perm (Fin (k + 1)),
      (∀ p, F p j = p.1) ∧ ∀ p l, F p (j.succAbove l) = p.1.succAbove (p.2 l) :=
    ⟨fun p => (finSuccEquiv' j).trans (p.2.optionCongr.trans (finSuccEquiv' p.1).symm), by simp, by simp⟩
  have inj : Injective F := fun p q e => by
    have first : p.1 = q.1 := by rw [← atj, ← atj, e]
    refine Prod.ext first (Equiv.ext fun l => Fin.succAbove_right_injective (p := p.1) ?_)
    rw [← off, e, off, first]
  have bij : Bijective F :=
    (Fintype.bijective_iff_injective_and_card F).2 ⟨inj, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  rw [permanent, ← bij.sum_comp, Fintype.sum_prod_type]
  simp only [permanent, Finset.mul_sum, Fin.prod_univ_succAbove _ j, atj, off, submatrix_apply]

theorem permanent_succ_row {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (i : Fin (k + 1)) :
    A.permanent = ∑ j, A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  rw [← permanent_transpose, permanent_succ_column _ i]
  exact sum_congr rfl fun j _ => congrArg _ (permanent_transpose (A.submatrix i.succAbove j.succAbove))

theorem permanent_nonneg [PartialOrder R] [IsOrderedRing R] {A : Matrix n n R} (h : ∀ i j, 0 ≤ A i j) :
    0 ≤ A.permanent :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => h _ _

theorem permanent_mono [PartialOrder R] [IsOrderedRing R] {A B : Matrix n n R} (h₀ : ∀ i j, 0 ≤ A i j)
    (h : ∀ i j, A i j ≤ B i j) : A.permanent ≤ B.permanent :=
  sum_le_sum fun _ _ => prod_le_prod₀ (fun _ _ => h₀ _ _) fun _ _ => h _ _

end Semiring

/-- In characteristic two, the permanent is the determinant. -/
theorem permanent_eq_det [CommRing R] (two : (2 : R) = 0) (A : Matrix n n R) : A.permanent = A.det := by
  have neg : (-1 : R) = 1 := by linear_combination -two
  rw [det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Perm.sign σ) with e | e
  · simp [e]
  · rw [e, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg, one_mul]

end Matrix
