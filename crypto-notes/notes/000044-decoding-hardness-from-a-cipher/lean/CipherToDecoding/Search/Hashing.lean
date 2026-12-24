import Shared.Complexity.Math.F2
import Shared.Probability.Basic

/-!
# A uniform matrix as a hash function
-/

namespace CipherToDecoding.Search
open Complexity Matrix

variable {ι : Type} [Fintype ι]

/-- A uniform matrix stays uniform when a fresh uniform vector is added to its values wherever the form `a` is 1. -/
theorem ex_add_outer (a : ι → F2) (φ : Matrix ι ι F2 → ℝ) :
    (unif _).ex φ = (unif (Matrix ι ι F2)).ex fun X => (unif (ι → F2)).ex fun w => φ (X + vecMulVec w a) := by
  rw [Law.ex_comm, Law.ex_congr _ fun w => ex_unif_comp (law_add_right (vecMulVec w a)) φ, Law.ex_const]

/-- Some linear form is 1 on a given non-zero vector and 0 on a given other vector. -/
theorem exists_separating_form {x y : ι → F2} (nonzero : x ≠ 0) (ne : x ≠ y) : ∃ a, a ⬝ᵥ x = 1 ∧ a ⬝ᵥ y = 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 nonzero
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  obtain ⟨c, d, h⟩ := (by decide : ∀ x x' y y' : F2, x ≠ 0 → x' ≠ y' → ∃ c d, c * x + d * x' = 1 ∧ c * y + d * y' = 0)
    (x i) (x j) (y i) (y j) hi hj
  exact ⟨Pi.single i c + Pi.single j d, by simpa only [add_dotProduct, single_dotProduct] using h⟩

/-- The hashes of distinct non-zero vectors are pairwise independent. So if no input `h ω` is likely, most matrices make
the hashes look uniform to a test `g`. -/
theorem ex_sq_hash_le {Ω : Type} (μ : Law Ω) (h : Ω → ι → F2) {g : Ω → (ι → F2) → ℝ} {p : ℝ}
    (bounded : ∀ ω w, |g ω w| ≤ 1) (centred : ∀ ω, (unif _).ex (g ω) = 0) (spread : ∀ x, μ.pr (h · = x) ≤ p) :
    ((unif (Matrix ι ι F2)).ex fun X => (μ.ex fun ω => g ω (X *ᵥ h ω)) ^ 2) ≤ 2 * p := by
  have expand (X : Matrix ι ι F2) : (μ.ex fun ω => g ω (X *ᵥ h ω)) ^ 2 =
      μ.ex fun ω' => μ.ex fun ω => g ω (X *ᵥ h ω) * g ω' (X *ᵥ h ω') := by
    simp only [Law.ex_mul_const, Law.ex_const_mul, sq]
  rw [Law.ex_congr _ expand, Law.ex_comm]
  refine Law.ex_le_const _ fun ω' => ?_
  rw [Law.ex_comm]
  refine (μ.ex_le_add_pr (bad := fun ω => h ω = 0 ∨ h ω = h ω') le_rfl (fun ω => Law.ex_le_const _ fun X => ?_)
    fun ω good => ?_).trans (by linarith [μ.pr_or_le (h · = 0) (h · = h ω'), spread 0, spread (h ω')])
  · exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_one₀ (bounded _ _) (abs_nonneg _) (bounded _ _))
  · obtain ⟨a, one, zero⟩ := exists_separating_form (not_or.1 good).1 (not_or.1 good).2
    rw [ex_add_outer a]
    refine Law.ex_le_const _ fun X => ?_
    simp only [add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, one, zero, one_smul, zero_smul, add_zero]
    rw [Law.ex_mul_const, ex_unif_comp (law_add_left _) (g ω), centred, zero_mul]

end CipherToDecoding.Search
