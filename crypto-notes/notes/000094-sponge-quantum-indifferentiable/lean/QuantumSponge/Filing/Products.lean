import QuantumSponge.Worlds.Masks
import Shared.LinearAlgebra.OperatorNormBounds

/-! # Tensor products with one factor for each cell of a table -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum Function
open scoped Kronecker

theorem opNorm_tensorPi_le {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : ι → Matrix β α ℂ) : (tensorPi A).opNorm ≤ ∏ i, (A i).opNorm := by
  suffices h : ∀ n (A : Fin n → Matrix β α ℂ), (tensorPi A).opNorm ≤ ∏ i, (A i).opNorm by
    have e := (Fintype.equivFin ι).symm
    have renumber : tensorPi A = (tensorPi fun k => A (e k)).submatrix (· ∘ e) (· ∘ e) := by
      ext y x; exact (e.prod_comp fun i => A i (y i) (x i)).symm
    rw [renumber, ← e.prod_comp fun i => (A i).opNorm]
    exact (opNorm_submatrix_le _ e.surjective.injective_comp_right e.surjective.injective_comp_right).trans (h _ _)
  intro n
  induction n with
  | zero => exact fun A => opNorm_le_of_row_col_sums (by simp) (by simp [tensorPi_apply]) (by simp [tensorPi_apply])
  | succ n ih =>
    intro A
    have split : tensorPi A =
        (A 0 ⊗ₖ tensorPi fun i : Fin n => A i.succ).submatrix (Fin.consEquiv fun _ => β).symm (Fin.consEquiv fun _ => α).symm := by
      ext y x; exact Fin.prod_univ_succ _
    rw [split, Fin.prod_univ_succ]
    exact ((opNorm_submatrix_le _ (Equiv.injective _) (Equiv.injective _)).trans_eq (opNorm_kronecker _ _)).trans
      (mul_le_mul_of_nonneg_left (ih _) (opNorm_nonneg _))

/-- Exchanges one cell of a table with a spare value. -/
theorem sum_swap_cell {ι α R : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [AddCommMonoid R] (i : ι) (F : (ι → α) → α → R) :
    ∑ f : ι → α, ∑ a, F (update f i a) (f i) = ∑ f, ∑ a, F f a := by
  have swap : (fun c : (ι → α) × α => (update c.1 i c.2, c.1 i)).Involutive := fun c => by simp
  simpa [Fintype.sum_prod_type] using swap.bijective.sum_comp fun c : (ι → α) × α => F c.1 c.2

/-- Bounds for the single cells multiply, also for an input that is entangled between the cells. -/
theorem prob_tensor_le {P α β U K : Type} [Fintype P] [DecidableEq P] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype U] [DecidableEq U] [Fintype K] {cells : K → (P → β) × U} (inj : cells.Injective) (A : P → Matrix β α ℂ)
    (allowed : P → α → Prop) (E : P → β → Prop) (c : P → ℝ) (hc : ∀ p, 0 ≤ c p)
    (bound : ∀ p ζ, (∀ s, ζ s ≠ 0 → allowed p s) → outcomeProb (A p *ᵥ ζ) (E p) ≤ c p * normSq ζ)
    (y : Ket ((P → α) × U)) (hy : ∀ x, y x ≠ 0 → ∀ p, allowed p (x.1 p)) :
    outcomeProb ((tensorPi A ⊗ₖ (1 : Op U)).submatrix cells id *ᵥ y) (fun k => ∀ p, E p ((cells k).1 p)) ≤ (∏ p, c p) * normSq y := by
  let B (p : P) := proj (E p) * A p * proj (allowed p)
  have factor (p) : (B p).opNorm ≤ √(c p) := opNorm_le_bound (Real.sqrt_nonneg _) fun ζ => norm₂_le_sqrt_mul <| by
    simp only [B, ← mulVec_mulVec, proj_eq_mask, normSq_mask]
    exact (bound p _ fun s hs => (mask_ne_zero.1 hs).1).trans (mul_le_mul_of_nonneg_left (normSq_mask_le _ _) (hc p))
  have product : mask (fun k => ∀ p, E p ((cells k).1 p)) ((tensorPi A ⊗ₖ (1 : Op U)).submatrix cells id *ᵥ y) =
      (tensorPi B ⊗ₖ (1 : Op U)).submatrix cells id *ᵥ y := by
    funext k
    by_cases all : ∀ p, E p ((cells k).1 p)
    · refine (ite_eq_left all).trans (sum_congr rfl fun x _ => ?_)
      by_cases hx : y x = 0
      · rw [hx, mul_zero, mul_zero]
      · exact congrArg (· * (1 : Op U) (cells k).2 x.2 * y x) (prod_congr rfl fun p _ => by simp [B, proj, all p, hy x hx p])
    · obtain ⟨p, hp⟩ := not_forall.1 all
      exact (ite_eq_right all).trans (sum_eq_zero fun x _ =>
        mul_eq_zero_of_left (mul_eq_zero_of_left (prod_eq_zero (mem_univ p) (by simp [B, proj, hp])) _) _).symm
  have norm : ((tensorPi B ⊗ₖ (1 : Op U)).submatrix cells id).opNorm ≤ ∏ p, √(c p) :=
    (opNorm_submatrix_le _ inj injective_id).trans <| (opNorm_kronecker_one_le _).trans <|
      (opNorm_tensorPi_le B).trans (prod_le_prod₀ (fun _ _ => opNorm_nonneg _) fun p _ => factor p)
  have := (norm_le_iff_normSq_le (prod_nonneg fun _ _ => Real.sqrt_nonneg _)).1 (l2Norm_mulVec_le_of_opNorm_le norm y)
  rw [← product, normSq_mask, ← prod_pow] at this
  simpa only [Real.sq_sqrt (hc _)] using this

end QuantumSponge
