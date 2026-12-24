import ShiftConjugacy.Equivalences
import ShiftConjugacy.PolynomialGraphs.Markings
/-!
An integer matrix A is the polynomial graph tA, with presentation I - tA. The inverse of this is Σ t^k A^k, which
translates statements about its module and its paths into statements about the powers of A.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι κ : Type}

/-- An integer matrix, as a matrix of constant series. -/
def toSeries (A : Matrix ι κ ℤ) : Matrix ι κ Series := A.map (C : ℤ →+* Series)

theorem toSeries_apply (A : Matrix ι κ ℤ) (i : ι) (j : κ) : toSeries A i j = C (A i j) := rfl

theorem toSeries_polys (A : Matrix ι κ ℤ) : MatrixIn polys (toSeries A) := fun _ _ => C_mem_polys _

theorem Nonneg.toSeries {A : Matrix ι κ ℤ} (h : Nonneg A) : EntriesNonneg (toSeries A) := fun i j => C_nonneg (h i j)

theorem toSeries_mul [Fintype ι] (A : Matrix τ ι ℤ) (B : Matrix ι κ ℤ) : toSeries (A * B) = toSeries A * toSeries B :=
  Matrix.map_mul

@[simp] theorem toSeries_one [DecidableEq ι] : toSeries (1 : Matrix ι ι ℤ) = 1 := map_one_matrix _

variable [Fintype ι] [DecidableEq ι]

/-- I - tA. -/
def presentationOf (A : Matrix ι ι ℤ) : SeriesMatrix ι := 1 - (X : Series) • toSeries A

theorem one_sub_presentationOf (A : Matrix ι ι ℤ) (i j : ι) : (1 - presentationOf A) i j = X * C (A i j) := by
  rw [presentationOf, sub_sub_cancel]; rfl

theorem acyclic_presentationOf (A : Matrix ι ι ℤ) : Acyclic (presentationOf A) :=
  acyclic_of_const fun i j => by rw [one_sub_presentationOf]; simp

theorem plain_presentationOf {A : Matrix ι ι ℤ} (h : ∀ i j, 0 ≤ A i j) : Plain (presentationOf A) :=
  ⟨MatrixIn.one.sub fun _ _ => mul_mem X_mem_polys (C_mem_polys _),
    fun i j => by rw [one_sub_presentationOf]; exact mul_nonneg X_nonneg (C_nonneg (h i j)),
    fun i j => by rw [one_sub_presentationOf]; simp⟩

theorem coeff_presentationOf_inv (A : Matrix ι ι ℤ) (k : ℕ) (i j : ι) :
    coeff k ((presentationOf A)⁻¹ i j) = (A ^ k) i j := by
  induction k generalizing i with
  | zero =>
    rw [(acyclic_presentationOf A).inv_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, one_sub_presentationOf, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [(acyclic_presentationOf A).inv_eq, pow_succ']
    simp only [Matrix.add_apply, Matrix.mul_apply, one_sub_presentationOf, map_add, map_sum, mul_assoc,
      coeff_succ_X_mul, coeff_C_mul, ih, Matrix.one_apply]
    split_ifs <;> simp [coeff_one]

/-- Integer vectors that agree in D_A up to powers of t become equal after multiplication by powers of A. -/
theorem SameModRows.eq_mul_pow [Fintype τ] {A : Matrix ι ι ℤ} {R R' : Matrix τ ι ℤ} {a b : ℕ}
    (h : (X ^ a : Series) • toSeries R ≡ (X ^ b : Series) • toSeries R' [ROWS presentationOf A]) :
    ∃ k l : ℕ, R * A ^ k = R' * A ^ l := by
  obtain ⟨Y, hY, h⟩ := h
  obtain ⟨n, hn⟩ := eventually_atTop.1 (eventually_all.2 fun i => eventually_all.2 fun j => mem_polys.1 (hY i j))
  have paths (R : Matrix τ ι ℤ) (a k : ℕ) (i : τ) (j : ι) :
      coeff (k + a) (((X ^ a : Series) • toSeries R * (presentationOf A)⁻¹) i j) = (R * A ^ k) i j := by
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, coeff_X_pow_mul]
    simp only [Matrix.mul_apply, map_sum, toSeries_apply, coeff_C_mul, coeff_presentationOf_inv]
  refine ⟨n + b, n + a, Matrix.ext fun i j => ?_⟩
  rw [← paths R a, ← paths R' b, h, Matrix.add_mul, Matrix.mul_assoc Y, (acyclic_presentationOf A).mul_inv,
    Matrix.mul_one, Matrix.add_apply, map_add, hn _ (by omega), add_zero, add_right_comm]

/-- In a mixing graph, paths of every length end at every vertex. -/
theorem Mixing.exists_path_to {A : Matrix ι ι ℤ} (hA : Mixing A) (k : ℕ) (j : ι) : ∃ i, 1 ≤ (A ^ k) i j := by
  obtain ⟨c, two⟩ := hA.two_paths
  obtain _ | c := c
  · simpa using two j j
  induction k with
  | zero => exact ⟨j, by simp⟩
  | succ k ih =>
    obtain ⟨l, path⟩ := ih
    have cycle := (two_pos.trans_le (two l l)).ne'
    rw [pow_succ, Matrix.mul_apply] at cycle
    obtain ⟨i, -, last⟩ := exists_ne_zero_of_sum_ne_zero cycle
    have edge : 1 ≤ A i l := lt_of_le_of_ne' (hA.nonneg i l) (right_ne_zero_of_mul last)
    rw [pow_succ']
    exact ⟨i, (one_le_mul_of_one_le_of_one_le edge path).trans (hA.nonneg.le_mul (hA.nonneg.pow k) i l j)⟩

/-- Each further stretch at least doubles the number of paths. -/
theorem Mixing.exists_many_paths {A : Matrix ι ι ℤ} (hA : Mixing A) (n : ℕ) : ∃ k, ∀ i j, (n : ℤ) < (A ^ k) i j := by
  obtain ⟨c, two⟩ := hA.two_paths
  induction n with
  | zero => exact ⟨c, fun i j => lt_of_lt_of_le (by simp) (two i j)⟩
  | succ n ih =>
    obtain ⟨k, many⟩ := ih
    refine ⟨k + c, fun i j => ?_⟩
    rw [pow_add]
    push_cast
    nlinarith [(hA.nonneg.pow k).le_mul (hA.nonneg.pow c) i j j, many i j, two j j]

/-- In a mixing graph the numbers of paths tend to infinity. -/
theorem Mixing.rich {A : Matrix ι ι ℤ} (hA : Mixing A) : Rich (presentationOf A) := by
  refine ⟨plain_presentationOf hA.nonneg, fun i j => grows_iff.2 fun b => ?_⟩
  obtain ⟨n, many⟩ := hA.exists_many_paths b.toNat
  refine eventually_atTop.2 ⟨n, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨l, last⟩ := hA.exists_path_to k j
  rw [coeff_presentationOf_inv, pow_add]
  calc b ≤ (A ^ n) i l := (Int.self_le_toNat b).trans (many i l).le
    _ ≤ (A ^ n) i l * (A ^ k) l j := le_mul_of_one_le_right (hA.nonneg.pow n i l) last
    _ ≤ (A ^ n * A ^ k) i j := (hA.nonneg.pow n).le_mul (hA.nonneg.pow k) i l j

end
end ShiftConjugacy
