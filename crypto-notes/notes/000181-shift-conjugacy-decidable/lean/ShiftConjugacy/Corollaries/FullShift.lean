import ShiftConjugacy.Periods.Determinant
import ShiftConjugacy.Williams.EssentialVertices
import ShiftConjugacy.Corollaries.FirstReturns
/-!
# Shifts with the periodic points of a full shift

Let A have no source or sink, and d^k closed paths of each length k. Then A is primitive, and shift equivalent to the
1 × 1 matrix (d). The paper reads this off the dimension module. Here a power of A has rank one, and its two factors are
the shift equivalence.
-/
namespace ShiftConjugacy.FullShifts
open Matrix Finset
variable {ι : Type} {d : ℕ}

/-- One vertex with `d` loops. -/
def rose (d : ℕ) : Mat 1 := of fun _ _ => d

/-- The edge shift of the rose is the full shift. -/
theorem conjugate_rose (d : ℕ) : Conjugate (edgeShift (rose d)) (Set.univ : Set (ℤ → Fin d)) := by
  let numbers : edgeShift (rose d) ≃ (Set.univ : Set (ℤ → Fin d)) :=
    { toFun := fun x => ⟨fun i => ⟨(x.1 i).num, (x.2 i).1⟩, trivial⟩
      invFun := fun y => ⟨fun i => ⟨0, 0, y.1 i⟩, fun i => ⟨(y.1 i).2, rfl⟩⟩
      left_inv := fun x => Subtype.ext (funext fun i => Edge.ext (Subsingleton.elim ..) (Subsingleton.elim ..) rfl)
      right_inv := fun _ => rfl }
  exact ⟨numbers, .of_symbols fun _ _ _ _ h => Fin.ext (congrArg Edge.num h),
    .of_symbols fun _ _ _ _ h => congrArg (fun a : Fin d => (⟨0, 0, a⟩ : Edge (Fin 1))) h⟩

theorem rose_periods (hd : 2 ≤ d) : ∀ k, 2 ≤ k → ∃ x ∈ edgeShift (rose d), leastPeriod x = k :=
  all_periods_of_loop (o := 0) (w := 0) (a := 1) (b := 0) (c := 1) hd (show 0 < d by omega) hd (by simp)

/-- Deleting the vertices that lie on no bi-infinite path does not change the shift. -/
theorem conjugate_essential (A : Matrix ι ι ℕ) :
    Conjugate (edgeShift A) (edgeShift (A.submatrix (Subtype.val (p := Essential A)) Subtype.val)) := by
  let same : edgeShift A ≃ edgeShift (A.submatrix (Subtype.val (p := Essential A)) Subtype.val) :=
    { toFun := fun x => ⟨fun i => ⟨⟨(x.1 i).src, x, i, rfl⟩, ⟨(x.1 i).tgt, x, _, (x.2 i).2.symm⟩, (x.1 i).num⟩,
        fun i => ⟨(x.2 i).1, Subtype.ext (x.2 i).2⟩⟩
      invFun := fun y => ⟨fun i => ⟨(y.1 i).src, (y.1 i).tgt, (y.1 i).num⟩,
        fun i => ⟨(y.2 i).1, congrArg Subtype.val (y.2 i).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨same, .of_symbols fun x y i j h => ?_, .of_symbols fun x y i j h => ?_⟩
  all_goals obtain ⟨src, tgt, num⟩ := Edge.ext_iff.1 h
  · exact Edge.ext (Subtype.ext src) (Subtype.ext tgt) num
  · exact Edge.ext (congrArg Subtype.val src) (congrArg Subtype.val tgt) num

variable [Fintype ι]

/-- A non-negative integer matrix of rank one is a column times a row, both of non-negative integers. For the row, take
row `i` divided by the greatest common divisor of its entries. -/
theorem exists_column_mul_row {M : Matrix ι ι ℤ} (hM : Nonneg M) {i : ι} (pivot : M i i ≠ 0)
    (minors : ∀ j k, M i i * M j k = M j i * M i k) :
    ∃ u v : ι → ℤ, (∀ j, 0 ≤ u j ∧ 0 ≤ v j) ∧ ∀ j k, M j k = u j * v k := by
  obtain ⟨z, hz⟩ := univ.gcd_eq_sum_mul (M i)
  choose v hv using fun k => gcd_dvd (f := M i) (mem_univ k)
  set g := univ.gcd (M i)
  have g_pos : 0 < g :=
    (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd).lt_of_ne' (left_ne_zero_of_mul (hv i ▸ pivot))
  have column (j) : M i i * (M *ᵥ z) j = M j i * g := by
    simp only [hz, mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
    exact sum_congr rfl fun k _ => by rw [minors]
  refine ⟨M *ᵥ z, v, fun j => ⟨?_, ?_⟩, fun j k => mul_left_cancel₀ pivot ?_⟩
  · exact nonneg_of_mul_nonneg_right (column j ▸ mul_nonneg (hM j i) g_pos.le) ((hM i i).lt_of_ne' pivot)
  · exact nonneg_of_mul_nonneg_right (hv j ▸ hM i j) g_pos
  · rw [minors, ← mul_assoc, column, hv k, mul_assoc]

variable [DecidableEq ι]

/-- A power of A has rank one, so it is a column `u` times a row `v`, and these are eigenvectors. -/
theorem exists_eigenvectors {A : Matrix ι ι ℤ} (hA : Nonneg A) (hd : 0 < d)
    (traces : ∀ k, 0 < k → (A ^ k).trace = (d : ℤ) ^ k) :
    ∃ (l : ℕ) (u v : ι → ℤ), 0 < l ∧ (∀ j, 0 ≤ u j ∧ 0 ≤ v j) ∧ (∀ j k, (A ^ l) j k = u j * v k) ∧
      A *ᵥ u = (d : ℤ) • u ∧ v ᵥ* A = (d : ℤ) • v := by
  -- The only non-zero eigenvalue is d, and A^(l+1) = d A^l. So A^l is d^l times an idempotent of trace 1.
  obtain ⟨l, hl, next⟩ := Periods.exists_pow_succ_eq A traces
  have later (n : ℕ) : A ^ n * A ^ l = (d : ℤ) ^ n • A ^ l := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, ← pow_succ', next, Matrix.mul_smul, ih, smul_smul, pow_succ']
  have ne : (d : ℤ) ^ l ≠ 0 := by positivity
  obtain ⟨i, -, pivot⟩ := exists_ne_zero_of_sum_ne_zero (f := fun i => (A ^ l) i i) ((traces l hl).trans_ne ne)
  obtain ⟨u, v, nonneg, power⟩ :=
    exists_column_mul_row (hA.pow l) pivot (Periods.rank_one ne (later l) (traces l hl) pivot)
  obtain ⟨ui, vi⟩ := mul_ne_zero_iff.1 (power i i ▸ pivot)
  refine ⟨l, u, v, hl, nonneg, power, funext fun k => mul_right_cancel₀ vi ?_, funext fun k => mul_left_cancel₀ ui ?_⟩
  · have column : ∑ j, A k j * (A ^ l) j i = d * (A ^ l) k i := congrFun₂ ((pow_succ' A l).symm.trans next) k i
    simp only [power, ← mul_assoc, ← Finset.sum_mul] at column
    exact column
  · have row : ∑ j, (A ^ l) i j * A j k = d * (A ^ l) i k := congrFun₂ ((pow_succ A l).symm.trans next) i k
    simp only [power, mul_assoc, ← Finset.mul_sum] at row
    exact row.trans (mul_left_comm ..)

/-- With no sink, paths of every length leave every vertex. -/
theorem exists_edge_pow {A : Matrix ι ι ℤ} (hA : Nonneg A) (succ : ∀ i, ∃ j, A i j ≠ 0) (l : ℕ) (i : ι) :
    ∃ j, 0 < (A ^ l) i j := by
  induction l with
  | zero => exact ⟨i, by simp⟩
  | succ l ih =>
    obtain ⟨j, pos⟩ := ih
    obtain ⟨k, edge⟩ := succ j
    exact ⟨k, pow_succ A l ▸ (mul_pos pos ((hA j k).lt_of_ne' edge)).trans_le ((hA.pow l).le_mul hA i j k)⟩

/-- **The matrix is primitive, and shift equivalent to the rose** by R = v and S = u. -/
theorem equivalent_rose {A : Matrix ι ι ℕ} (hd : 0 < d) (traces : ∀ k, 0 < k → (toInt A ^ k).trace = (d : ℤ) ^ k)
    (succ : ∀ i, ∃ j, A i j ≠ 0) (pred : ∀ j, ∃ i, A i j ≠ 0) :
    Primitive A ∧ ∃ R, IsPositiveEquivalence (toInt (rose d)) (toInt A) R := by
  obtain ⟨l, u, v, hl, nonneg, power, hu, hv⟩ := exists_eigenvectors (nonneg_toInt A) hd traces
  -- No row or column of A^l vanishes, so no entry of u or v does.
  have positive (j k) : 0 < (A ^ l) j k := by
    obtain ⟨_, out⟩ := exists_edge_pow (nonneg_toInt A) (by simpa using succ) l j
    obtain ⟨_, into⟩ := exists_edge_pow (nonneg_toInt A).transpose (by simpa using pred) l k
    rw [power] at out
    rw [← transpose_pow, transpose_apply, power] at into
    have := mul_ne_zero (left_ne_zero_of_mul out.ne') (right_ne_zero_of_mul into.ne')
    rw [← power, ← toInt_pow, toInt_apply] at this
    omega
  refine ⟨primitive_iff.2 ⟨l, hl, positive⟩, of fun _ k => v k, of fun j _ => u j, l, ⟨?_, ?_, ?_, ?_⟩,
    fun _ k => (nonneg k).2, fun j _ => (nonneg j).1⟩
  · ext i k; rw [Matrix.mul_apply, Fin.sum_univ_one]; exact (congrFun hv k).symm
  · ext j i; exact (congrFun hu j).trans ((mul_comm ..).trans (Fin.sum_univ_one fun _ => u j * d).symm)
  · ext i j
    rw [show toInt (rose d) = diagonal fun _ => (d : ℤ) by ext i j; simp [rose, Subsingleton.elim i j], diagonal_pow,
      Subsingleton.elim i j, diagonal_apply_eq, Pi.pow_apply, ← traces l hl]
    exact sum_congr rfl fun k _ => (mul_comm ..).trans (power k k).symm
  · ext j k; rw [Matrix.mul_apply, Fin.sum_univ_one]; exact (power j k).symm

end ShiftConjugacy.FullShifts
