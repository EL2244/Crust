import Mathlib
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.Rank
/-! The fraction of matrices over a finite field that have full rank, and lower bounds on it. -/

namespace Toolkit
open Matrix Finset

/-- Some `n` rows of the `m × n` matrix `A` form an invertible matrix. -/
def HasPivots {R m n : Type} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix m n R) : Prop :=
  ∃ p : n → m, IsUnit (A.submatrix p id).det

section
variable {R m n : Type} [CommRing R] [Fintype n] [DecidableEq n]

theorem injective_of_pivots [Nontrivial R] {A : Matrix m n R} {p : n → m}
    (h : IsUnit (A.submatrix p id).det) : Function.Injective p := by
  intro i j hij
  by_contra hne
  rw [det_zero_of_row_eq hne (by funext k; simp [hij])] at h
  exact not_isUnit_zero h

theorem submatrix_eq_one_mul [Fintype m] [DecidableEq m] {l k : Type} (A : Matrix m k R) (p : l → m) :
    A.submatrix p id = (1 : Matrix m m R).submatrix p id * A := (one_submatrix_mul p (.refl m) A).symm

theorem hasPivots_square (A : Matrix n n R) : HasPivots A ↔ IsUnit A.det := by
  refine ⟨fun ⟨p, h⟩ => ?_, fun h => ⟨id, h⟩⟩
  rw [submatrix_eq_one_mul, det_mul] at h
  exact isUnit_of_mul_isUnit_right h

end

section
variable {K m n : Type} [Field K] [Fintype m] [Fintype n] [DecidableEq n]

/-- Over a field, `A` has pivots exactly when it has full column rank. -/
theorem hasPivots_iff_rank (A : Matrix m n K) : HasPivots A ↔ A.rank = Fintype.card n := by
  refine ⟨fun ⟨p, h⟩ => A.rank_le_card_width.antisymm (card_le_rank_of_det_submatrix_ne_zero p id h.ne_zero), fun h => ?_⟩
  obtain ⟨rows, full⟩ := exists_rows_rank_eq h.ge
  refine ⟨rows ∘ Fintype.equivFin n, (rank_eq_card_iff_det_ne_zero.1 ?_).isUnit⟩
  exact (rank_submatrix (A.submatrix rows id) (Fintype.equivFin n) (.refl n)).trans full

theorem hasPivots_iff (A : Matrix m n K) : HasPivots A ↔ ∀ x, A *ᵥ x = 0 → x = 0 :=
  (hasPivots_iff_rank A).trans rank_eq_card_width_iff

end

/-- The probability that a uniform `(n + k) × n` matrix over a field of `q` elements has full rank.
It is `spanProbability` with a real number for the size of the field. -/
noncomputable def fullRank (q : ℝ) (n k : ℕ) : ℝ := ∏ i ∈ range n, (1 - q⁻¹ ^ (k + i + 1))

theorem fullRank_succ (q : ℝ) (n k : ℕ) : fullRank q (n + 1) k = fullRank q n (k + 1) * (1 - q⁻¹ ^ (k + 1)) := by
  unfold fullRank
  rw [prod_range_succ']
  congr 1
  exact prod_congr rfl fun i _ => by congr 2; omega

theorem independentFraction_eq_fullRank {q : ℝ} (hq : q ≠ 0) (n k : ℕ) :
    independentFraction q (n + k) n = fullRank q n k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add_right_comm, independentFraction_succ_succ hq, ih, fullRank, fullRank, prod_range_succ, one_div, inv_pow,
      add_comm n]

theorem pr_hasPivots_field {K m n : Type} [Field K] [Fintype K] [Fintype m] [Fintype n] [DecidableEq n] {k : ℕ}
    (hk : Fintype.card m = Fintype.card n + k) :
    (unif (Matrix m n K)).pr HasPivots = fullRank (Fintype.card K) (Fintype.card n) k := by
  have two := two_le_cast_card K
  have square := quarter_lt_independentFraction two (le_refl (Fintype.card n))
  rw [funext fun A : Matrix m n K => propext (hasPivots_iff_rank A), Matrix.pr_rank_eq (by omega) le_rfl, Nat.sub_self,
    mul_zero, pow_zero, div_one, mul_div_cancel_right₀ _ (by linarith), hk, independentFraction_eq_fullRank (by linarith)]

theorem fullRank_pos {q : ℝ} (hq : 1 < q) (n k : ℕ) : 0 < fullRank q n k :=
  prod_pos fun _ _ => sub_pos.2 (pow_lt_one₀ (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hq) (by omega))

/-- With `k` spare rows the rank is full except with probability `q⁻ᵏ / (q - 1)`. -/
theorem le_fullRank {q : ℝ} (hq : 2 ≤ q) (n k : ℕ) : 1 - q⁻¹ ^ k / (q - 1) ≤ fullRank q n k := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q - 1 := by linarith
  rw [← independentFraction_eq_fullRank h0.ne', sub_le_comm]
  calc _ ≤ (q ^ n - 1) / ((q - 1) * q ^ (n + k)) := one_sub_independentFraction_le hq
    _ ≤ q ^ n / ((q - 1) * q ^ (n + k)) := by gcongr; linarith
    _ = _ := by rw [inv_pow, pow_add]; field_simp

/-- Over any finite field the probability is at least `2 / 7`. -/
theorem two_sevenths_le_fullRank {q : ℝ} (hq : 2 ≤ q) (n k : ℕ) : 2 / 7 ≤ fullRank q n k := by
  have mono : fullRank 2 n 0 ≤ fullRank q n k := by
    refine prod_le_prod₀ (fun i _ => sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))) fun i _ => ?_
    have a : q⁻¹ ^ (k + i + 1) ≤ (2 : ℝ)⁻¹ ^ (k + i + 1) :=
      pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ (by norm_num) hq) _
    have b : (2 : ℝ)⁻¹ ^ (k + i + 1) ≤ 2⁻¹ ^ (0 + i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  refine le_trans ?_ mono
  match n with
  | 0 | 1 | 2 => norm_num [fullRank, prod_range_succ]
  | n + 3 =>
    have := le_fullRank (q := 2) (by norm_num) n 3
    rw [fullRank_succ, fullRank_succ, fullRank_succ]
    norm_num at this ⊢
    linarith

end Toolkit
