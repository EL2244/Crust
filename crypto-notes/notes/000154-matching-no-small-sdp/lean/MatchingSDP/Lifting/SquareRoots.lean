import MatchingSDP.Lifting.Averages
import Shared.LinearAlgebra.TraceNorm

/-!
# Square roots merge close psd matrices into one (Lemmas 5.10 and 5.11)

Given psd matrices `W s`, one for each string `s` of `d` bits, we find a single psd matrix from which each `W s` is read
off by weighting the rows and columns. The weights carry a factor `1/Λ` wherever they depend on `s`. If the `W s` are
close to each other, this costs little in norm, because their square roots are then close too. -/

noncomputable section

namespace MatchingSDP

open Finset Matrix

variable {m n T : Type} [Fintype m] [Fintype n] [Fintype T] {d : ℕ} {Λ : ℝ}

@[inherit_doc] scoped notation "‖" A "‖_F" => Matrix.frobeniusNorm A

/-- Lemma 5.10 in a basis of eigenvectors of `A - B`. The diagonal of `A² - B²` is already large enough. -/
theorem norm_sub_sq_le_of_diagonal [DecidableEq m] {A B : Matrix m m ℝ} {δ : m → ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (diff : A - B = diagonal δ) : ‖(A - B) * (A - B)‖_F ≤ ‖A * A - B * B‖_F := by
  obtain rfl := eq_add_of_sub_eq diff
  refine le_of_pow_le_pow_left₀ two_ne_zero (frobeniusNorm_nonneg _) ?_
  rw [frobeniusNorm_sq_real, frobeniusNorm_sq_real]
  refine sum_le_sum fun i _ => le_trans ?_ (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i))
  have entry : ((diagonal δ + B) * (diagonal δ + B) - B * B) i i = δ i * (δ i + 2 * B i i) := by
    simp [Matrix.add_mul, Matrix.mul_add]
    ring
  have hAi : 0 ≤ δ i + B i i := by simpa using hA.diag_nonneg (i := i)
  have := mul_nonneg (sq_nonneg (δ i)) (mul_nonneg hAi (hB.diag_nonneg (i := i)))
  rw [entry, diff, diagonal_mul_diagonal, sum_eq_single i (fun j _ h => by simp [h.symm]) (by simp), diagonal_apply_eq]
  linarith

/-- **Lemma 5.10** (Birman, Koplienko and Solomyak). The square of the difference of two psd matrices is no larger than
the difference of their squares, whether or not they commute. -/
theorem norm_sub_sq_le {A B : Matrix m m ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖(A - B) * (A - B)‖_F ≤ ‖A * A - B * B‖_F := by
  classical
  obtain ⟨U, δ, h⟩ : ∃ U δ, (A - B).IsDiagonalization U δ := ⟨_, _, (hA.1.sub hB.1).isDiagonalization⟩
  have unitary : U * Uᴴ = 1 := h.1.2
  have norm (X : Matrix m m ℝ) : ‖Uᴴ * X * U‖_F = ‖X‖_F := by
    rw [frobeniusNorm_mul_coisometry _ unitary, frobeniusNorm_isometry_mul (by rwa [conjTranspose_conjTranspose])]
  have sub (X Y : Matrix m m ℝ) : Uᴴ * X * U - Uᴴ * Y * U = Uᴴ * (X - Y) * U := by rw [mul_sub, sub_mul]
  have mul (X Y : Matrix m m ℝ) : Uᴴ * X * U * (Uᴴ * Y * U) = Uᴴ * (X * Y) * U := by
    simp only [← mul_assoc]
    rw [mul_assoc _ U, unitary, mul_one]
  simpa only [sub, mul, norm] using norm_sub_sq_le_of_diagonal (hA.conjTranspose_mul_mul_same U)
    (hB.conjTranspose_mul_mul_same U) ((sub A B).trans h.conj_eq)

theorem norm_mul_transpose (R : Matrix n m ℝ) : ‖R * Rᴴ‖_F = ‖Rᴴ * R‖_F := by
  rw [← sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)]
  simp only [frobeniusNorm_sq_eq_re_trace, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem norm_le_trace {A : Matrix m m ℝ} (hA : A.PosSemidef) : ‖A‖_F ≤ A.trace := by
  classical
  exact A.frobeniusNorm_le_traceNorm.trans hA.traceNorm_eq.le

/-- The values of the `d` variables at a node. The string of zeros is `⊥`. -/
abbrev Bits (d : ℕ) := Fin d → Bool

/-- The paper's vector `pₛ`, which is `e₀` for `s = 0` and `e₀ + eₛ / Λ` otherwise. -/
def weight (Λ : ℝ) (s : Bits d) (t : Bits d) : ℝ := if t = ⊥ then 1 else if s = t then Λ⁻¹ else 0

/-- `(p ⊗ I)ᵀ W (p ⊗ I)`: the sum of the blocks of `W`, with weights `p` on its rows and columns of blocks. -/
def compress (p : T → ℝ) (W : Matrix (T × m) (T × m) ℝ) : Matrix m m ℝ :=
  .of fun i j => ∑ t, ∑ t', p t * p t' * W (t, i) (t', j)

/-- The matrix with the blocks `R t * R t'`, which arises when the square of `∑ p t • R t` is multiplied out. -/
theorem exists_matrix_of_products (R : T → Matrix m m ℝ) (symm : ∀ t, (R t).IsHermitian) :
    ∃ W : Matrix (T × m) (T × m) ℝ, W.PosSemidef ∧ ‖W‖_F = ‖∑ t, R t * R t‖_F ∧
      ∀ p, compress p W = (∑ t, p t • R t) * ∑ t, p t • R t := by
  have swap (t i j) : R t j i = R t i j := (symm t).apply i j
  let stacked : Matrix (T × m) m ℝ := .of fun a j => R a.1 a.2 j
  refine ⟨stacked * stackedᴴ, posSemidef_self_mul_conjTranspose _, ?_, fun p => ?_⟩
  · rw [norm_mul_transpose]
    congr 1
    ext i j
    simp [stacked, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, swap _ i]
  · ext i j
    simp only [sum_mul_sum, smul_mul_smul_comm, Matrix.sum_apply, Matrix.smul_apply]
    simp [compress, stacked, Matrix.mul_apply, swap _ j]

/-- **Lemma 5.11.** The psd matrices `W s` can be merged into one. -/
theorem exists_merge (hΛ : Λ ≠ 0) (W : Bits d → Matrix m m ℝ) (psd : ∀ s, (W s).PosSemidef) :
    ∃ W' : Matrix (Bits d × m) (Bits d × m) ℝ, W'.PosSemidef ∧ (∀ s, W s = compress (weight Λ s) W') ∧
      ‖W'‖_F ≤ ‖W ⊥‖_F + Λ ^ 2 * ∑ s ∈ univ.erase ⊥, ‖W s - W ⊥‖_F := by
  classical
  let R (s : Bits d) := if s = ⊥ then (W ⊥).sqrt else Λ • ((W s).sqrt - (W ⊥).sqrt)
  have symm (s) : (R s).IsHermitian := by
    by_cases hs : s = ⊥ <;>
      simp only [R, hs, IsHermitian, ite_true, ite_false, conjTranspose_smul, conjTranspose_sub, conjTranspose_sqrt,
        star_trivial]
  have root (s) : ∑ t, weight Λ s t • R t = (W s).sqrt := by
    by_cases hs : s = ⊥
    · rw [Fintype.sum_eq_single ⊥ fun t ht => by simp [weight, hs, ht, ht.symm]]
      simp [weight, R, hs]
    · rw [Fintype.sum_eq_add s ⊥ hs fun t ht => by simp [weight, ht.2, ht.1.symm]]
      simp [weight, R, hs, smul_smul, hΛ]
  have small (s) (hs : s ≠ ⊥) : ‖R s * R s‖_F ≤ Λ ^ 2 * ‖W s - W ⊥‖_F := by
    have := norm_sub_sq_le (posSemidef_sqrt (W s)) (posSemidef_sqrt (W ⊥))
    rw [(psd s).sqrt_mul_self, (psd ⊥).sqrt_mul_self] at this
    simp only [R, ite_eq_right hs, smul_mul_smul_comm, frobeniusNorm_real_smul, abs_mul_self, sq]
    exact mul_le_mul_of_nonneg_left this (mul_self_nonneg Λ)
  obtain ⟨W', psd', norm, square⟩ := exists_matrix_of_products R symm
  refine ⟨W', psd', fun s => by rw [square, root, (psd s).sqrt_mul_self], ?_⟩
  calc ‖W'‖_F ≤ ∑ s, ‖R s * R s‖_F := norm.trans_le (frobeniusNorm_sum_le ..)
    _ = ‖W ⊥‖_F + ∑ s ∈ univ.erase ⊥, ‖R s * R s‖_F := by
      rw [← add_sum_erase _ _ (mem_univ ⊥), show R ⊥ = (W ⊥).sqrt from ite_eq_left rfl, (psd ⊥).sqrt_mul_self]
    _ ≤ _ := by
      rw [mul_sum]
      exact add_le_add le_rfl (sum_le_sum fun s hs => small s (ne_of_mem_erase hs))

end MatchingSDP
