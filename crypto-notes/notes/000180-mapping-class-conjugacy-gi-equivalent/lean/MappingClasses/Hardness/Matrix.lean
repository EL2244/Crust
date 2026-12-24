import MappingClasses.Hardness.Homology

/-!
# A sphere for each row and each column

The paper joins every two vertices by a tube, and lets the numbers of twists show which pairs are edges. We give each
vertex two spheres, one for its row of the adjacency matrix and one for its column, with a tube for each entry. We twist
once about the neck of each row, twice about the neck of each column, and six to eight times about each tube.

The form of the multitwist lives on a lattice with a basis vector for each tube. These vectors have norms from `9` to
`11`, and apart from their negatives all other non-zero vectors have norm at least `12`. Two of them have inner product
`1` if they share a row, `2` if they share a column, and `0` otherwise. So the form determines the matrix, up to
permuting its rows and its columns.
-/

noncomputable section

namespace MappingClasses.Hardness

open Finset Sum
open Pi (single)

variable {ι : Type}

/-- The tube `(i, j)` leads from the sphere of the row `i` to the sphere of the column `j`. -/
def rowOrColumn : (ι × ι) ⊕ (ι × ι) → ι ⊕ ι := Sum.map Prod.fst Prod.snd

/-- The numbers of twists about the necks and the holes. The tube `e` is twisted `D e` times, at its first end. -/
def twists (D : ι × ι → ℕ) : (ι ⊕ ι) ⊕ (ι × ι) ⊕ (ι × ι) → ℕ :=
  Sum.elim (Sum.elim (fun _ => 1) fun _ => 2) (Sum.elim D fun _ => 0)

variable [Fintype ι] [DecidableEq ι] {D D' : ι × ι → ℕ}

/-- The form of the multitwist that belongs to the matrix `D`. -/
abbrev matrixForm (D : ι × ι → ℕ) : (ι × ι → ℤ) → (ι × ι → ℤ) → ℤ := form rowOrColumn (twists D)

/-- The inner product of two tubes. -/
private def gram (D : ι × ι → ℕ) (e e' : ι × ι) : ℕ :=
  (if e.1 = e'.1 then 1 else 0) + (if e.2 = e'.2 then 2 else 0) + if e = e' then D e else 0

private theorem matrixForm_single (e e' : ι × ι) (s s' : ℤ) :
    matrixForm D (single e s) (single e' s') = s * s' * gram D e e' := by
  have row (e : ι × ι) (s : ℤ) (i : ι) : onNeck rowOrColumn (single e s) (inl i) = if e.1 = i then s else 0 := by
    rw [onNeck, sum_eq_single (inl e) (by rintro (x | x) <;> simp +contextual [rowOrColumn, onHole]) (by simp)]
    simp [rowOrColumn, onHole]
  have column (e : ι × ι) (s : ℤ) (j : ι) : onNeck rowOrColumn (single e s) (inr j) = if e.2 = j then -s else 0 := by
    rw [onNeck, sum_eq_single (inr e) (by rintro (x | x) <;> simp +contextual [rowOrColumn, onHole]) (by simp)]
    simp [rowOrColumn, onHole]
  simp only [matrixForm, form, Fintype.sum_sum_type, row, column, twists, onHole, Pi.single_apply, elim_inl, elim_inr,
    Nat.cast_zero, zero_mul, mul_ite, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true, sum_const_zero, gram,
    eq_comm (a := e')]
  push_cast
  split_ifs <;> subst_vars <;> ring

/-- The tubes and their negatives are the only non-zero vectors of norm less than twelve. -/
private theorem eq_single_of_short (large : ∀ e, 6 ≤ D e) {a : ι × ι → ℤ} (pos : 0 < matrixForm D a a)
    (short : matrixForm D a a < 12) : ∃ e s, (s = 1 ∨ s = -1) ∧ a = single e s := by
  have bound : 6 * ∑ e, a e * a e ≤ matrixForm D a a := by
    refine le_add_of_nonneg_of_le (sum_nonneg fun v _ => mul_nonneg (by omega) (mul_self_nonneg _)) ?_
    simp only [Fintype.sum_sum_type, twists, onHole, elim_inl, elim_inr, Nat.cast_zero, zero_mul, sum_const_zero,
      add_zero, mul_sum]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (by exact_mod_cast large e) (mul_self_nonneg _)
  obtain ⟨e, ne⟩ : ∃ e, a e ≠ 0 := by
    by_contra! zero
    simp [form, onNeck, onHole, zero] at pos
  have one := mul_self_pos.2 ne
  have rest : 0 ≤ ∑ x ∈ univ.erase e, a x * a x := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← add_sum_erase _ _ (mem_univ e)] at bound
  refine ⟨e, a e, mul_self_eq_one_iff.1 (by omega), funext fun x => ?_⟩
  rw [Pi.single_apply]
  split_ifs with eq
  · rw [eq]
  · exact mul_self_eq_zero.1 <| (sum_eq_zero_iff_of_nonneg (s := univ.erase e) fun x _ => mul_self_nonneg (a x)).1
      (by omega) x (mem_erase.2 ⟨eq, mem_univ x⟩)

/-- **The form determines the matrix,** up to permuting the rows and the columns. -/
theorem exists_perm_of_isometry (large : ∀ e, 6 ≤ D e) (small : ∀ e, D' e ≤ 8) {p : (ι × ι → ℤ) → ι × ι → ℤ}
    (isometry : ∀ a b, matrixForm D (p a) (p b) = matrixForm D' a b) :
    ∃ σ τ : Equiv.Perm ι, ∀ i j, D (σ i, τ j) = D' (i, j) := by
  -- The isometry takes each tube `e` to a tube `π e`, up to sign.
  have norm (e : ι × ι) : matrixForm D (p (single e 1)) (p (single e 1)) = 3 + D' e := by
    simp [isometry, matrixForm_single, gram]
  choose π s sign eq using fun e =>
    eq_single_of_short large (a := p (single e 1)) (by rw [norm]; omega) (by have := small e; rw [norm]; omega)
  have same (e e' : ι × ι) : gram D (π e) (π e') = gram D' e e' := by
    have := isometry (single e 1) (single e' 1)
    rw [eq, eq, matrixForm_single, matrixForm_single] at this
    rcases sign e with h | h <;> rcases sign e' with h' | h' <;> rw [h, h'] at this <;> omega
  -- It takes rows to rows and columns to columns.
  have lines (e e' : ι × ι) : ((π e).1 = (π e').1 ↔ e.1 = e'.1) ∧ ((π e).2 = (π e').2 ↔ e.2 = e'.2) := by
    obtain rfl | ne := eq_or_ne e e'
    · simp
    have h := same e e'
    have := large (π e)
    simp only [gram, ite_eq_right ne, Prod.ext_iff (x := π e)] at h
    grind
  have rows : Function.Injective fun i => (π (i, i)).1 := fun i j => (lines (i, i) (j, j)).1.1
  have columns : Function.Injective fun i => (π (i, i)).2 := fun i j => (lines (i, i) (j, j)).2.1
  refine ⟨.ofBijective _ rows.bijective_of_finite, .ofBijective _ columns.bijective_of_finite, fun i j => ?_⟩
  show D ((π (i, i)).1, (π (j, j)).2) = _
  rw [(lines (i, i) (i, j)).1.2 rfl, (lines (j, j) (i, j)).2.2 rfl]
  simpa [gram] using same (i, j) (i, j)

end MappingClasses.Hardness
