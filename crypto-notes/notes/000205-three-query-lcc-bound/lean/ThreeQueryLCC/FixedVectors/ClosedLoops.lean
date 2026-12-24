import Shared.LinearAlgebra.SchurForm
import ThreeQueryLCC.FixedVectors.PowerSums

/-!
# A fixed vector gives closed loops (Lemma 10.2)

The trace of a power of `S` is the sum over the closed loops of that length. It is also a power sum of the eigenvalues,
one of which is `1`, and by Schur's inequality the eigenvalues have a bounded sum of squares.
-/

namespace ThreeQueryLCC.FixedVectors

open Matrix Polynomial

variable {m : Type} [Fintype m] [DecidableEq m]

/-- **Lemma 10.2.** A matrix with a fixed vector and a bounded sum of squares has a small even power with a large
trace. -/
theorem exists_large_trace {S : Matrix m m ℝ} {s : ℕ} (hS : S.frobeniusNorm ^ 2 ≤ s) {g : m → ℝ} (hg : g ≠ 0)
    (fixed : S *ᵥ g = g) : ∃ a, 2 ≤ a ∧ a ≤ 11 * s ∧ 1 / (11 * s) < |(S ^ (2 * a)).trace| := by
  obtain ⟨z, factors, traces, schur⟩ := (S.map Complex.ofRealHom).exists_complex_eigenvalues
  have same_norm : (S.map Complex.ofRealHom).frobeniusNorm = S.frobeniusNorm := by simp [frobeniusNorm_def]
  obtain ⟨i, hi⟩ : ∃ i, 1 = z i := by
    have root : S.charpoly.eval 1 = 0 :=
      (S.eval_charpoly 1).trans (exists_mulVec_eq_zero_iff.1 ⟨g, hg, by simp [sub_mulVec, fixed]⟩)
    have := congrArg (eval 1) factors.symm
    rw [charpoly_map, eval_one_map, root] at this
    simpa [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using this
  obtain ⟨a, lower, upper, large⟩ := exists_large_power_sum (schur.trans (same_norm ▸ hS)) hi.symm
  refine ⟨2 * a, by omega, by omega, ?_⟩
  rw [← traces, ← Matrix.map_pow, ← AddMonoidHom.map_trace] at large
  rw [← mul_assoc]
  exact large.trans_eq (Complex.norm_real _)

end ThreeQueryLCC.FixedVectors
