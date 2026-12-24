import AdviceCollisions.Memory.Branches
import Shared.LinearAlgebra.Orthonormal

/-!
# A run cannot make use of a large workspace (Lemma 5.3)

Consider the span of all the states that a computation could be in, for any oracle. A query acts only on the register `Q`, so it
enlarges this span by only twice as many qubits as `Q` has. We restrict the computation to these spans, one query at a time.
-/

noncomputable section
namespace AdviceCollisions.Memory
open Matrix Shared.Quantum
open scoped Kronecker
variable {K Q In Out Work : Type} [Fintype Q] [DecidableEq Q] [Fintype In] [Fintype Out] [Fintype Work]

/-- The states that `C` prepares all lie in `Q ⊗ W`, for a subspace `W` of the workspace of dimension at most `|Q| |In|`. The
columns of `J` are an orthonormal basis of `W`. -/
theorem exists_small_workspace (C : Matrix (Q × Work) In ℂ) : ∃ (n : ℕ) (J : Matrix Work (Fin n) ℂ),
    n ≤ Fintype.card Q * Fintype.card In ∧ IsIsometry J ∧ (1 : Op Q) ⊗ₖ (J * Jᴴ) * C = C := by
  let slice (p : Q × In) : Ket Work := fun w => C (p.1, w) p.2
  obtain ⟨J, isometry, range⟩ := exists_isometry_range_eq (Submodule.span ℂ (Set.range slice)) (Fintype.card_fin _)
  refine ⟨_, J, (finrank_range_le_card slice).trans_eq (Fintype.card_prod Q In), isometry, ?_⟩
  ext ⟨q, w⟩ a
  obtain ⟨v, hv⟩ : slice (q, a) ∈ LinearMap.range J.mulVecLin := range.ge (Submodule.subset_span ⟨_, rfl⟩)
  have fixed : (J * Jᴴ) *ᵥ slice (q, a) = slice (q, a) := by
    rw [← hv, mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, isometry, Matrix.mul_one]
  exact (one_kronecker_mulVec (J * Jᴴ) (fun x => C x a) (q, w)).trans (congrFun fixed w)

/-- **Lemma 5.3.** Whatever workspace a branch was written with, it fits in the qubits of its input and, for each query, twice
those of the query register. -/
theorem IsBranch.fits {O : K → Op Q} {t : ℕ} {E : K → Matrix Out In ℂ} (h : IsBranch O t E) :
    Fits O (Fintype.card In * Fintype.card Q ^ (2 * t)) t E := by
  obtain ⟨D, h⟩ := h
  induction t generalizing In with
  | zero =>
    obtain ⟨C, hC, eq⟩ := h.exists_const
    exact (Fits.const hC).congr fun k => (eq k).symm
  | succ t ih =>
    obtain ⟨C, rest, hC, later, eq⟩ := h.exists_first le_rfl
    obtain ⟨n, J, small, isometry, lossless⟩ := exists_small_workspace C
    have hJ := opNorm_le_one_of_isometry isometry
    have now : Fintype.card (Fin n) ≤ Fintype.card In * Fintype.card Q ^ (2 * (t + 1)) := by
      rw [Fintype.card_fin, Nat.mul_comm]
      exact small.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
    have afterwards : Fintype.card (Q × Fin n) * Fintype.card Q ^ (2 * t) ≤ Fintype.card In * Fintype.card Q ^ (2 * (t + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)).trans_eq (by ring)
    exact (Fits.query now (opNorm_mul_le_one ((opNorm_one_kronecker_le _).trans ((opNorm_conjTranspose J).trans_le hJ)) hC)
      ((ih (later.mul_const ((opNorm_one_kronecker_le J).trans hJ))).mono afterwards)).congr
        fun k => (move_workspace _ _ lossless).trans (eq k).symm

end AdviceCollisions.Memory
