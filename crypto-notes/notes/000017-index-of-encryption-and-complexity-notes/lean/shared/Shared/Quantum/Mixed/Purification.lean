import Shared.Quantum.Mixed.PartialTrace
import Shared.LinearAlgebra.SingularValues

/-! # Purifications and the Schmidt decomposition

A vector of two registers is a matrix `A`, and its reduced state is `A Aᴴ`. So these are facts about factoring matrices. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker ComplexOrder
variable {ι κ μ : Type}

/-- A vector of two registers, read as a matrix. -/
def coeffMatrix (ψ : Ket (ι × κ)) : Matrix ι κ ℂ := of fun i k => ψ (i, k)

theorem coeffMatrix_injective : (coeffMatrix : Ket (ι × κ) → _).Injective := fun _ _ h => funext fun p => congrFun₂ h p.1 p.2

variable [Fintype κ]

theorem traceRight_ketbra_self (ψ : Ket (ι × κ)) : traceRight (ketbra ψ ψ) = coeffMatrix ψ * (coeffMatrix ψ)ᴴ := rfl

variable [Fintype ι]

theorem braket_eq_trace (φ ψ : Ket (ι × κ)) : braket φ ψ = ((coeffMatrix φ)ᴴ * coeffMatrix ψ).trace :=
  (Fintype.sum_prod_type _).trans sum_comm

theorem isState_of_isDensity_traceRight {ψ : Ket (ι × κ)} (h : IsDensity (traceRight (ketbra ψ ψ))) : IsState ψ :=
  isDensity_ketbra_iff.1 ⟨posSemidef_ketbra ψ, (trace_traceRight _).symm.trans h.trace_eq_one⟩

theorem coeffMatrix_kronecker_one_mulVec [DecidableEq κ] (A : Matrix μ ι ℂ) (ψ : Ket (ι × κ)) :
    coeffMatrix (A ⊗ₖ (1 : Op κ) *ᵥ ψ) = A * coeffMatrix ψ := by ext m k; exact kronecker_one_mulVec A ψ (m, k)

variable [DecidableEq ι]

theorem coeffMatrix_one_kronecker_mulVec (W : Matrix μ κ ℂ) (ψ : Ket (ι × κ)) :
    coeffMatrix ((1 : Op ι) ⊗ₖ W *ᵥ ψ) = coeffMatrix ψ * Wᵀ := by
  ext i m; exact (one_kronecker_mulVec W ψ (i, m)).trans (sum_congr rfl fun _ _ => mul_comm _ _)

/-- The standard purification (√ρ ⊗ 1) ∑ |i⟩|i⟩. -/
def purification (ρ : Op ι) : Ket (ι × ι) := fun p => ρ.sqrt p.1 p.2

theorem traceRight_purification {ρ : Op ι} (h : ρ.PosSemidef) : traceRight (ketbra (purification ρ) (purification ρ)) = ρ :=
  show ρ.sqrt * ρ.sqrtᴴ = ρ by rw [conjTranspose_sqrt, h.sqrt_mul_self]

theorem IsDensity.isState_purification {ρ : Op ι} (h : IsDensity ρ) : IsState (purification ρ) :=
  isState_of_isDensity_traceRight (by rwa [traceRight_purification h.posSemidef])

/-- Every state is a part of a pure state. -/
theorem IsDensity.exists_purification {ρ : Op ι} (h : IsDensity ρ) :
    ∃ ψ : Ket (ι × ι), IsState ψ ∧ Quantum.traceRight (ketbra ψ ψ) = ρ :=
  ⟨_, h.isState_purification, traceRight_purification h.posSemidef⟩

/-- Two purifications of one state differ by an isometry on the purifying register. -/
theorem exists_isometry_of_traceRight_eq [DecidableEq κ] [Fintype μ] {ψ : Ket (ι × κ)} {φ : Ket (ι × μ)}
    (card : Fintype.card κ ≤ Fintype.card μ) (h : traceRight (ketbra ψ ψ) = traceRight (ketbra φ φ)) :
    ∃ W : Matrix μ κ ℂ, IsIsometry W ∧ (1 : Op ι) ⊗ₖ W *ᵥ ψ = φ := by
  classical
  have gram := congrArg transpose h.symm
  rw [traceRight_ketbra_self, traceRight_ketbra_self, transpose_mul, transpose_mul] at gram
  obtain ⟨W, hW, e⟩ := exists_isometry_mul_eq_of_gram_eq (A := (coeffMatrix φ)ᵀ) (B := (coeffMatrix ψ)ᵀ) card gram
  refine ⟨W, hW, coeffMatrix_injective ?_⟩
  simpa only [coeffMatrix_one_kronecker_mulVec, transpose_mul, transpose_transpose] using congrArg transpose e

omit [DecidableEq ι] in
/-- The Schmidt decomposition: ψ = ∑ c u ⊗ v, with positive coefficients and two orthonormal families. -/
theorem exists_schmidt (ψ : Ket (ι × κ)) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (u : Fin n → Ket ι) (v : Fin n → Ket κ), n ≤ Fintype.card κ ∧ (∀ j, 0 < c j) ∧
      (∀ j l, braket (u j) (u l) = if j = l then 1 else 0) ∧ (∀ j l, braket (v j) (v l) = if j = l then 1 else 0) ∧
      ∑ j, c j ^ 2 = normSq ψ ∧ ψ = ∑ j, (c j : ℂ) • tensor (u j) (v j) := by
  classical
  obtain ⟨U, V, h⟩ := (coeffMatrix ψ).exists_isSVD
  let e := (Fintype.equivFin {j // (coeffMatrix ψ).singularValues j ≠ 0}).symm
  refine ⟨_, fun j => (coeffMatrix ψ).singularValues (e j), fun j i => U i (e j), fun j k => star (V k (e j)),
    Fintype.card_subtype_le _, fun j => (h.nonneg (e j)).lt_of_ne' (e j).2, fun j l => ?_, fun j l => ?_, ?_, ?_⟩
  · exact (congrFun₂ h.left (e j) (e l)).trans (by simp only [one_apply, e.injective.eq_iff])
  · refine Eq.trans ?_ ((congrFun₂ h.right (e l) (e j)).trans (by simp only [one_apply, e.injective.eq_iff, eq_comm (a := l)]))
    exact sum_congr rfl fun k _ => (congrArg (· * star (V k (e l))) (star_star (V k (e j)))).trans (mul_comm _ _)
  · exact (e.sum_comp fun j => (coeffMatrix ψ).singularValues j ^ 2).trans
      (h.frobeniusNorm_sq.symm.trans ((frobeniusNorm_sq _).trans (normSq_eq_sum_fst ψ).symm))
  · ext p
    rw [Finset.sum_apply]
    exact (h.apply_eq p.1 p.2).trans (e.sum_comp _).symm

end Shared.Quantum
