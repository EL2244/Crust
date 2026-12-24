import PlantedXor.Additive
import PlantedXor.Lookup.Lines
import PlantedXor.Lookup.Shifts

/-!
# A lookup by shifts (Lemma 11.2)

Write the extended table along the diagonal of a matrix, shift it by `π` and rescale by `ζ`. Position `v` of the diagonal
now holds the value at `π + ζ v`, so after summing over `ζ` every position holds `f(π)`. The secret enters only through the
two shifts. Replacing them by their Taylor polynomials gives a polynomial of low degree in `π`, and an error of low rank.
-/

noncomputable section
namespace PlantedXor.Lookup
open Complexity Finset
open scoped Kronecker

variable {Z A B : Type} [Fintype Z] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-! ## The exact lookup -/

section Exact
variable {G : Type} [Fintype G] [DecidableEq G]

/-- The operator `X` acts on the first half of a point, and leaves all other index bits alone. -/
def onAddress (A : Type) [DecidableEq A] (X : Matrix G G F2) : Matrix (A × G × G) (A × G × G) F2 :=
  (1 : Matrix A A F2) ⊗ₖ (X ⊗ₖ (1 : Matrix G G F2))

theorem onAddress_add (X Y : Matrix G G F2) : onAddress A (X + Y) = onAddress A X + onAddress A Y := by
  rw [onAddress, Matrix.add_kronecker, Matrix.kronecker_add, onAddress, onAddress]

theorem rank_onAddress (X : Matrix G G F2) : (onAddress A X).rank = Fintype.card A * (X.rank * Fintype.card G) := by
  simp [onAddress, Matrix.rank_kronecker]

theorem onAddress_shift [AddCommGroup G] (π : G) (i j : A × G × G) :
    onAddress A (shift π) i j = if (i.1, (π, 0) + i.2) = j then 1 else 0 := by
  simp only [onAddress, Matrix.kroneckerMap_apply, Matrix.one_apply, shift_apply, ite_zero_mul_ite_zero]
  simp [Prod.ext_iff, add_comm]

variable (scale : Z → G × G → G × G) (extension : G → G × G → F2) (f : G → Matrix A B F2)

/-- The matrix `f̃`, which has the extension of the table `f` along its diagonal. -/
def extendedTable : Matrix (A × G × G) (B × G × G) F2 := Matrix.blockDiagonal fun x => ∑ k, extension k x • f k

/-- The right side of equation (3.2), with arbitrary operators `X` and `Y` in place of the two shifts. -/
def lookupWith (X Y : Matrix G G F2) : Matrix (A × G × G) (B × G × G) F2 :=
  ∑ ζ, (onAddress A X * extendedTable extension f * (onAddress B Y).transpose).submatrix
    (fun i : A × G × G => (i.1, scale ζ i.2)) fun j : B × G × G => (j.1, scale ζ j.2)

theorem lookupWith_add_left (X X' Y : Matrix G G F2) : lookupWith scale extension f (X + X') Y =
    lookupWith scale extension f X Y + lookupWith scale extension f X' Y := by
  simp only [lookupWith, onAddress_add, Matrix.add_mul, ← sum_add_distrib]
  rfl

theorem lookupWith_add_right (X Y Y' : Matrix G G F2) : lookupWith scale extension f X (Y + Y') =
    lookupWith scale extension f X Y + lookupWith scale extension f X Y' := by
  simp only [lookupWith, onAddress_add, Matrix.transpose_add, Matrix.mul_add, ← sum_add_distrib]
  rfl

/-- If either operator has low rank, so has the whole sum. -/
theorem rank_lookupWith_le {N r : ℕ} (hA : Fintype.card A ≤ N) (hB : Fintype.card B ≤ N) {X Y : Matrix G G F2}
    (low : X.rank = r ∨ Y.rank = r) :
    (lookupWith scale extension f X Y).rank ≤ Fintype.card Z * (N * (r * Fintype.card G)) := by
  have term : (onAddress A X * extendedTable extension f * (onAddress B Y).transpose).rank ≤ N * (r * Fintype.card G) := by
    obtain rfl | rfl := low
    · grw [Matrix.rank_mul_le_left, Matrix.rank_mul_le_left, rank_onAddress, hA]
    · grw [Matrix.rank_mul_le_right, Matrix.rank_transpose, rank_onAddress, hB]
  exact (Matrix.rank_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun ζ _ => (Matrix.rank_submatrix_le _ _ _).trans term)

variable {scale extension}

/-- **Lemma 11.2(a).** A lookup is made of two shifts. -/
theorem lookupWith_shift [AddCommGroup G] (h : SelfCorrects scale extension) (π : G) :
    lookupWith scale extension f (shift π) (shift π) = f π ⊗ₖ (1 : Matrix (G × G) (G × G) F2) := by
  have shifted (T : Matrix (A × G × G) (B × G × G) F2) (i j) :
      (onAddress A (shift π) * T * (onAddress B (shift π)).transpose) i j = T (i.1, (π, 0) + i.2) (j.1, (π, 0) + j.2) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, onAddress_shift, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
      mul_zero, sum_ite_eq, mem_univ, ite_true]
  ext i j
  simp only [lookupWith, Matrix.sum_apply, Matrix.submatrix_apply, shifted]
  simp only [extendedTable, Matrix.blockDiagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, add_right_inj,
    (h.injective _).eq_iff, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs
  · rw [sum_comm]
    simp only [← sum_mul, h.sum_line, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_one]
  · rw [sum_const_zero, mul_zero]

end Exact

/-! ## The lookup as a polynomial -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] (scale : Z → (ι → F2) × (ι → F2) → (ι → F2) × (ι → F2))
  (extension : (ι → F2) → (ι → F2) × (ι → F2) → F2) (f : (ι → F2) → Matrix A B F2)

/-- The public matrix `Φ_J`, the coefficient of the monomial `π^J`. -/
def coefficient (k : ℕ) (J : Finset ι) : Matrix (A × (ι → F2) × (ι → F2)) (B × (ι → F2) × (ι → F2)) F2 :=
  ∑ J₁ ∈ monomials ι k, ∑ J₂ ∈ monomials ι k,
    if J₁ ∪ J₂ = J then lookupWith scale extension f (derivative J₁) (derivative J₂) else 0

theorem sum_coefficient (k : ℕ) (π : ι → F2) :
    ∑ J ∈ monomials ι (2 * k), (∏ i ∈ J, π i) • coefficient scale extension f k J =
      lookupWith scale extension f (taylor k π) (taylor k π) := by
  refine Eq.trans ?_ (map_combination (lookupWith scale extension f · (taylor k π))
    (fun X X' => lookupWith_add_left scale extension f X X' _) _ _).symm
  simp only [taylor, map_combination (lookupWith scale extension f _) (lookupWith_add_right scale extension f _),
    coefficient, smul_sum, smul_ite, smul_zero]
  refine sum_comm.trans (sum_congr rfl fun J₁ h₁ => sum_comm.trans (sum_congr rfl fun J₂ h₂ => ?_))
  have mem : J₁ ∪ J₂ ∈ monomials ι (2 * k) := by
    simp only [monomials, mem_filter, mem_univ, true_and] at h₁ h₂ ⊢
    have := card_union_le J₁ J₂
    omega
  rw [sum_ite_eq, ite_eq_left mem, F2.prod_union, mul_smul]

variable {scale extension}

/-- **Lemma 11.2(b).** Up to an error of low rank, `f(π) ⊗ I` is a polynomial of degree `2 k` in the bits of `π`. -/
theorem rank_lookup_sub_polynomial (h : SelfCorrects scale extension) {N : ℕ} (hA : Fintype.card A ≤ N)
    (hB : Fintype.card B ≤ N) (k : ℕ) (π : ι → F2) :
    ((f π ⊗ₖ (1 : Matrix ((ι → F2) × (ι → F2)) _ F2) -
        ∑ J ∈ monomials ι (2 * k), (∏ i ∈ J, π i) • coefficient scale extension f k J).rank : ℝ) ≤
      4 * Fintype.card Z * Real.exp (-(k : ℝ) ^ 2 / (2 * Fintype.card ι)) * (N * 4 ^ Fintype.card ι) := by
  have low := rank_shift_sub_taylor k π
  obtain ⟨rest, split⟩ : ∃ rest, shift π = taylor k π + rest := ⟨shift π - taylor k π, by abel⟩
  rw [split, add_sub_cancel_left] at low
  have error : lookupWith scale extension f (shift π) (shift π) - lookupWith scale extension f (taylor k π) (taylor k π) =
      lookupWith scale extension f (taylor k π) rest + lookupWith scale extension f rest (shift π) := by
    rw [split, lookupWith_add_left, lookupWith_add_right scale extension f (taylor k π)]
    abel
  rw [sum_coefficient, ← lookupWith_shift f h, error]
  grw [Matrix.rank_add_le, rank_lookupWith_le scale extension f hA hB (X := taylor k π) (.inr rfl),
    rank_lookupWith_le scale extension f hA hB (X := rest) (.inl rfl)]
  rw [Fintype.card_fun, ZMod.card, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  push_cast
  linear_combination 2 * (Fintype.card Z : ℝ) * N * 2 ^ Fintype.card ι * low

end PlantedXor.Lookup
