import Shared.Algebra.Counting.RandomMatrix
import Shared.Probability.Basic

/-!
# Uniform matrices

The blocks of a uniform matrix are uniform and independent, and invertible row operations keep it uniform.
-/

noncomputable section
namespace OneInstance
open Matrix

/-- A one-to-one map of a finite set to itself preserves the uniform distribution. -/
theorem ex_unif_injective {Ω : Type} [Finite Ω] [Nonempty Ω] {f : Ω → Ω} (injective : f.Injective) (φ : Ω → ℝ) :
    ((unif Ω).ex fun ω => φ (f ω)) = (unif Ω).ex φ :=
  ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 injective)) φ

variable {F m m' n n' : Type} [Field F] [Fintype F] [Fintype m] [Fintype m'] [Fintype n] [Fintype n']

theorem ex_unif_fromCols (φ : Matrix m (n ⊕ n') F → ℝ) :
    (unif _).ex φ = (unif (Matrix m n F)).ex fun A => (unif (Matrix m n' F)).ex fun B => φ (fromCols A B) := by
  let join : Matrix m n F × Matrix m n' F ≃ Matrix m (n ⊕ n') F :=
    ⟨fun p => fromCols p.1 p.2, fun M => (M.toCols₁, M.toCols₂), fun _ => rfl, fromCols_toCols⟩
  exact (ex_unif_equiv join φ).symm.trans (ex_unif_pair _)

theorem ex_unif_fromRows (φ : Matrix (m ⊕ m') n F → ℝ) :
    (unif _).ex φ = (unif (Matrix m n F)).ex fun A => (unif (Matrix m' n F)).ex fun B => φ (fromRows A B) := by
  let join : Matrix m n F × Matrix m' n F ≃ Matrix (m ⊕ m') n F :=
    ⟨fun p => fromRows p.1 p.2, fun M => (M.toRows₁, M.toRows₂), fun _ => rfl, fromRows_toRows⟩
  exact (ex_unif_equiv join φ).symm.trans (ex_unif_pair _)

variable [DecidableEq m] {U : Matrix m m F}

theorem ex_unif_mul (invertible : IsUnit U) (φ : Matrix m n F → ℝ) :
    ((unif (Matrix m n F)).ex fun A => φ (U * A)) = (unif _).ex φ := by
  have := invertible.invertible
  exact ex_unif_injective (mul_right_injective_of_invertible U) φ

theorem ex_unif_mulVec (invertible : IsUnit U) (φ : (m → F) → ℝ) :
    ((unif (m → F)).ex fun y => φ (U *ᵥ y)) = (unif _).ex φ :=
  ex_unif_injective (mulVec_injective_of_isUnit invertible) φ

/-- The matrix `(V A | V)` is almost uniform, because `V` is singular with probability at most `1 / (q - 1)`. -/
theorem almost_uniform {φ : Matrix m (n ⊕ m) F → ℝ} (nonneg : ∀ M, 0 ≤ φ M) (le_one : ∀ M, φ M ≤ 1) :
    (unif _).ex φ - 1 / (Fintype.card F - 1)
      ≤ (unif (Matrix m n F)).ex fun A => (unif (Matrix m m F)).ex fun V => φ (fromCols (V * A) V) := by
  classical
  refine (sub_le_sub_left (pr_not_isUnit_le (K := F) (n := m)) _).trans ?_
  rw [ex_unif_fromCols, Law.ex_comm, Law.ex_comm (unif (Matrix m n F)), Law.pr_eq, ← Law.ex_sub]
  refine Law.ex_mono _ fun V => ?_
  by_cases invertible : IsUnit V
  · rw [ite_eq_right (not_not.2 invertible), sub_zero, ex_unif_mul invertible fun A => φ (fromCols A V)]
  · rw [ite_eq_left invertible]
    exact (sub_nonpos.2 (Law.ex_le_const _ fun _ => le_one _)).trans (Law.ex_nonneg _ _ fun _ => nonneg _)

end OneInstance
