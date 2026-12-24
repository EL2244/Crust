import AndGates.Background.Fields
import AndGates.Background.Ryser
import Shared.Algebra.MvPolynomial.Differences

/-!
# Derivatives of a monomial are Moore determinants (Lemma 3.2)

The power `x ^ (2 ^ r - 1)` is the product of `r` neighboring conjugates of `x`, each of which is linear in `x`. So its
`r`-th derivative is a determinant.
-/

noncomputable section

namespace AndGates.Monomial

open Complexity Finset
open scoped fwdDiff

variable {n r : ℕ} {L : BinaryField n}

/-- The derivative of `f` in each of the directions `a 0, …, a (r - 1)` in turn is the sum of `f` over a cube. -/
theorem iteratedDifference_eq_sum (a : Fin r → L) (f : L → 𝔽₂) (x : L) :
    iteratedDifference (.ofFn a) f x = ∑ s : Vec r, f (x + ∑ i, s i • a i) := by
  induction r generalizing f with
  | zero => simp [iteratedDifference]
  | succ r ih =>
    rw [List.ofFn_succ, iteratedDifference, ih, ← (Fin.consEquiv fun _ => 𝔽₂).sum_comp, Fintype.sum_prod_type, F2.sum_univ,
      ← sum_add_distrib]
    simp only [sub_eq_neg_add, CharTwo.neg_eq]
    simp [Fin.sum_univ_succ, add_assoc, add_comm (a 0)]

/-- The Moore matrix, whose columns are the first `r` conjugates of the elements `a i`. -/
def moore (a : Fin r → L) : Matrix (Fin r) (Fin r) L := .of fun b i => a i ^ 2 ^ b.val

/-- The paper's form `M_(r,β)`. -/
def mooreForm (β : L) (a : Fin r → L) : 𝔽₂ := Algebra.trace 𝔽₂ L (β * (moore a).det)

theorem prod_window (x : L) (r : ℕ) : ∏ b : Fin r, x ^ 2 ^ b.val = x ^ (2 ^ r - 1) := by
  simp [prod_pow_eq_pow_sum, ← sum_range (2 ^ ·), Nat.geomSum_eq]

/-- **Lemma 3.2(i).** -/
theorem iteratedDifference_monomial (α : L) (a : Fin r → L) (x : L) :
    iteratedDifference (.ofFn a) (fun x => Algebra.trace 𝔽₂ L (α * x ^ (2 ^ r - 1))) x = mooreForm α a := by
  have linear (c : 𝔽₂) (y : L) (b : ℕ) : (c • y) ^ 2 ^ b = c • y ^ 2 ^ b := by
    obtain rfl | rfl := F2.eq_zero_or_one c <;> simp
  rw [iteratedDifference_eq_sum, mooreForm, ← sum_prod_affine_eq_det (moore a) fun b => x ^ 2 ^ b.val, mul_sum, map_sum]
  simp only [← prod_window, add_pow_char_pow, sum_pow_char_pow, linear, moore, Matrix.of_apply]

/-- One element can be taken out of a Moore determinant. -/
theorem det_moore_cons (d : L) (a : Fin r → L) :
    (moore (Fin.cons d a)).det = d * (moore fun i => a i ^ 2 + d * a i).det := by
  -- The matrix `T` adds `d ^ 2 ^ b` times row `b` to row `b + 1`, which clears the column of `d` below its first entry.
  let T : Matrix (Fin (r + 1)) (Fin (r + 1)) L :=
    1 + .of (Fin.cons 0 fun b c => if c = b.castSucc then d ^ 2 ^ b.val else 0)
  have upper (b c) (le : b ≤ c) : T b c = (1 : Matrix _ _ L) b c := by
    cases b using Fin.cases with
    | zero => simp [T]
    | succ b => simp [T, (Fin.castSucc_lt_succ.trans_le le).ne']
  have unimodular : T.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular T fun b c (lt : b < c) => (upper b c lt.le).trans (Matrix.one_apply_ne lt.ne)]
    simp [upper]
  have first (y : Fin (r + 1) → L) (i) : (T * moore y) 0 i = y i := by
    rw [add_mul, one_mul]
    simp [Matrix.mul_apply, moore]
  have rest (y : Fin (r + 1) → L) (b : Fin r) (i) : (T * moore y) b.succ i = (y i ^ 2 + d * y i) ^ 2 ^ b.val := by
    rw [add_mul, one_mul, add_pow_char_pow, mul_pow, ← pow_mul, ← pow_succ']
    simp [Matrix.mul_apply, moore]
  have minor : (T * moore (Fin.cons d a)).submatrix Fin.succ Fin.succ = moore fun i => a i ^ 2 + d * a i :=
    Matrix.ext fun b i => rest ..
  rw [← one_mul (moore _).det, ← unimodular, ← Matrix.det_mul, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [first, rest, minor, ← sq d, CharTwo.add_self_eq_zero]

/-- **Lemma 3.2(ii).** Up to terms of lower degree, a derivative of one monomial of the family is the one before it,
after the substitution `x ↦ x ^ 2 + d x`. -/
theorem iteratedDifference_fwdDiff_monomial (α d : L) (a : Fin r → L) (x : L) :
    iteratedDifference (.ofFn a) (Δ_[d] fun x => Algebra.trace 𝔽₂ L (α * x ^ (2 ^ (r + 1) - 1))) x =
      mooreForm (α * d) fun i => a i ^ 2 + d * a i := by
  rw [mooreForm, mul_assoc, ← det_moore_cons]
  simpa only [List.ofFn_cons, iteratedDifference] using! iteratedDifference_monomial α (Fin.cons d a) x

end AndGates.Monomial
