import PolynomialFactoring.Mixing.Projection
import PolynomialFactoring.Mixing.MatrixRank
import Shared.LinearAlgebra.Projections

/-!
# Small dimension means constant (Proposition 11.4)

Put a vector of dimension less than `n ^ (1/3)` at each point, so that the inner products are invariant. Then all the
points of a class have the same vector. (The paper's statement is the case where the vectors are the rows of an
orthonormal basis of an invariant subspace.)

No invariant symmetric matrix has rank between `n ^ (1/3)` and `n ^ (2/3)`, so those of smaller rank are closed under
sums and entrywise products, and hence under all entrywise functions. The relation of having the same vector is such a
function of the inner products. So it has few blocks, and few means one. This takes the place of the paper's Step 1.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

open scoped Matrix

variable {Ω A B ι : Type} [Fintype Ω] [Fintype ι] [Coding Ω A] [Coding Ω B] {M : Coloring Ω}

local notation "ν" => grain Ω

/-- A function of an invariant Hermitian matrix is invariant, because it is a polynomial in the matrix. -/
protected theorem Invariant.cfc [Fintype A] [M.Short 100 A] [M.Short 100 B] {𝕜 : Type} [RCLike 𝕜] {G : Matrix A A 𝕜}
    {b : B} (h : M.Invariant b fun p : A × A => G p.1 p.2) (hermitian : G.IsHermitian) (f : ℝ → ℝ) :
    M.Invariant b fun p : A × A => cfc f G p.1 p.2 := by
  obtain ⟨g, hg, agree⟩ := interpolation_induction (univ.image hermitian.eigenvalues)
    (P := fun f => M.Invariant b fun p : A × A => cfc f G p.1 p.2)
    (fun c => by simp only [hermitian.cfc_const, Matrix.smul_apply, Matrix.one_apply]; invariant)
    (by simpa only [hermitian.cfc_id] using h)
    (fun f g _ _ => by simp only [hermitian.cfc_add f g, Matrix.add_apply]; invariant)
    (fun f g _ _ => by simp only [hermitian.cfc_mul f g, Matrix.mul_apply]; invariant) f
  rwa [hermitian.cfc_congr (g := g) fun i => agree _ (mem_image_of_mem _ (mem_univ i))]

/-- An invariant symmetric matrix on a class has rank less than `n ^ (1/3)` or more than `n ^ (2/3)`. -/
theorem rank_gap (deep : 2 * rounds Ω ≤ M.depth + 10) {o : Ω} (one : M.rank o = 1) {G : Matrix Ω Ω ℝ}
    (h : M.Invariant () fun p : Ω × Ω => G p.1 p.2) (hermitian : G.IsHermitian)
    (support : ∀ x y, x ∉ M.tp o () → G x y = 0) (upper : G.rank ≤ ν ^ 40) : G.rank < ν ^ 20 := by
  obtain ⟨E, hE⟩ : ∃ E, E = cfc (fun t : ℝ => if t ≠ 0 then 1 else 0) G := ⟨_, rfl⟩
  have projection : IsStarProjection E := hE ▸ hermitian.isProjection_cfc _
  have trace : ∑ x, E x x = G.rank := by
    refine projection.trace_eq_rank.trans (congrArg _ ?_)
    rw [hE, (hermitian.isDiagonalization.cfc _).rank_eq, hermitian.rank_eq_card_eigenvalues_ne_zero]
    exact congrArg _ (filter_congr fun i _ => by simp)
  have multiple : E = G * cfc (fun t : ℝ => t⁻¹) G := by
    have := hermitian.cfc_mul (fun t => t) (·⁻¹)
    rw [hermitian.cfc_id] at this
    rw [hE, ← this]
    exact cfc_congr fun t _ => by by_cases zero : t = 0 <;> simp [zero]
  rw [← trace] at upper ⊢
  refine trace_gap deep one (E := fun x y => E x y) (hE ▸ h.cfc hermitian _) (fun x y => ?_)
    (fun x y outside => ?_) upper
  · have : E * Eᴴ = E := by rw [projection.conjTranspose_eq, projection.mul_self]
    exact congrFun (congrFun this x) y
  · rw [multiple, Matrix.mul_apply]
    exact sum_eq_zero fun i _ => by rw [support x i outside, zero_mul]

/-- A rank below the gap stays below it when any function is applied to the entries, because that function is a
polynomial, and neither a sum nor a product can cross the gap. -/
theorem rank_entrywise_lt (deep : 2 * rounds Ω ≤ M.depth + 10) {o : Ω} (one : M.rank o = 1) (G : Ω → Ω → ℝ)
    (h : M.Invariant () fun p : Ω × Ω => G p.1 p.2) (symm : ∀ x y, G x y = G y x)
    (small : (matrixOn (M.tp o ()) G).rank < ν ^ 20) (f : ℝ → ℝ) :
    (matrixOn (M.tp o ()) fun x y => f (G x y)).rank < ν ^ 20 := by
  have pos := pow_pos M.grain_pos 20
  let H (f : ℝ → ℝ) := matrixOn (M.tp o ()) fun x y => f (G x y)
  have gap (f : ℝ → ℝ) : (H f).rank ≤ ν ^ 40 → (H f).rank < ν ^ 20 :=
    rank_gap deep one (by simp only [H, matrixOn_apply]; invariant)
      (Matrix.ext fun x y => show H f y x = H f x y by simp only [H, matrixOn_apply, symm y x]; split_ifs <;> rfl)
      fun x y outside => ite_eq_right outside
  obtain ⟨polynomial, few, agree⟩ := interpolation_induction (univ.image fun p : Ω × Ω => G p.1 p.2)
    (P := fun f => (matrixOn (M.tp o ()) fun x y => f (G x y)).rank < ν ^ 20)
    (fun c => (Nat.cast_le.2 (rank_matrixOn_const _ c)).trans_lt
      (by push_cast; linarith only [M.mul_grain_pow_le 0 20]))
    small
    (fun f g hf hg => gap (fun t => f t + g t) ((Nat.cast_le.2 (rank_matrixOn_add _ _ _)).trans
      (by push_cast; linarith only [hf, hg, pos, M.mul_grain_pow_le 20 40])))
    (fun f g hf hg => gap (fun t => f t * g t) ((Nat.cast_le.2 (rank_matrixOn_mul _ _ _)).trans
      (by push_cast; linarith only [mul_le_mul hf.le hg.le (Nat.cast_nonneg _) pos.le]))) f
  simpa only [fun x y => agree (G x y) (mem_image.2 ⟨(x, y), mem_univ _, rfl⟩)] using few

/-- Inner products tell whether two vectors are equal. -/
theorem eq_iff_dotProduct {u v : ι → ℝ} : u = v ↔ u ⬝ᵥ u + v ⬝ᵥ v = 2 * (u ⬝ᵥ v) := by
  rw [← sub_eq_zero, ← dotProduct_self_eq_zero, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u]
  constructor <;> intro h <;> linarith

/-- **Proposition 11.4**, for points. Vectors of dimension less than `n ^ (1/3)` are invariant if their inner products
are. -/
theorem invariant_on_points (deep : 2 * rounds Ω ≤ M.depth + 10) (small : Fintype.card ι < ν ^ 20) {φ : Ω → ι → ℝ}
    (gram : M.Invariant () fun p : Ω × Ω => φ p.1 ⬝ᵥ φ p.2) : M.Invariant () φ := by
  intro o o' same
  by_cases zero : M.rk o () = 0
  · exact congrArg φ ((determines_of_rk_eq_zero zero).eq same)
  have one : M.rank o = 1 := by ranks [M.rk_point_le o ()]
  have few := rank_entrywise_lt deep one (φ · ⬝ᵥ φ ·) gram (fun _ _ => dotProduct_comm _ _)
    ((Nat.cast_le.2 (rank_matrixOn_dotProduct _ φ φ)).trans_lt small) fun t => if t = φ o ⬝ᵥ φ o then 1 else 0
  -- The vectors of the class have one length, so this function of the inner product tells whether two are equal.
  have length : M.Invariant () fun x => φ x ⬝ᵥ φ x := by invariant
  have blocks (x : Ω) (hx : x ∈ M.tp o ()) (y : Ω) (hy : y ∈ M.tp o ()) :
      (if φ x ⬝ᵥ φ y = φ o ⬝ᵥ φ o then 1 else 0 : ℝ) ≠ 0 ↔ φ x = φ y := by
    have first : φ o ⬝ᵥ φ o = φ x ⬝ᵥ φ x := length (mem_tp.1 hx)
    have second : φ o ⬝ᵥ φ o = φ y ⬝ᵥ φ y := length (mem_tp.1 hy)
    rw [eq_iff_dotProduct (u := φ x)]
    split_ifs with equal
    · exact iff_of_true one_ne_zero (by linarith only [first, second, equal])
    · exact iff_of_false (· rfl) fun h => equal (by linarith only [first, second, h])
  have count := (Nat.cast_le.2 (card_image_le_rank_matrixOn _ _ φ blocks)).trans few.le
  refine eq_of_few_blocks (by simp only [eq_iff_dotProduct]; invariant) ?_ same
  rw [size_eq]
  linarith only [mul_le_mul M.slack_le_grain count (Nat.cast_nonneg _) M.grain_pos.le, M.mul_grain_pow_le 21 60,
    pow_pos M.grain_pos 21]

end PolynomialFactoring.Coloring
