import AffineExtractors.Rank.Exterior
import AffineExtractors.Rank.SquareZero

/-!
# Two polynomials side by side

Let `Q` and `Q'` have their variables in the two halves of `σ ⊕ τ`. Then the matrix of their product is the Kronecker
product of their matrices. So `ρ` obeys the rules for the probability that a product or a sum of independent bits is 1.
-/

namespace AffineExtractors

open Exterior Kronecker MvPolynomial

variable {σ τ 𝕃 : Type} [Fintype σ] [Fintype τ] [Field 𝕃] (Q : MvPolynomial σ 𝕃) (Q' : MvPolynomial τ 𝕃)

section

variable [DecidableEq σ] [DecidableEq τ]

theorem Exterior.mulMatrix_rename_mul (S T : σ → Bool) (S' T' : τ → Bool) :
    mulMatrix (rename .inl Q * rename .inr Q') (Sum.elim S S') (Sum.elim T T') =
      mulMatrix Q S T * mulMatrix Q' S' T' := by
  induction Q using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, Matrix.add_apply, hp, hq]
  | monomial s a =>
    induction Q' using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, mul_add, Matrix.add_apply, hp, hq]
    | monomial t b =>
      simp only [rename_monomial, monomial_mul_monomial, mulMatrix_monomial, ite_zero_mul_ite_zero]
      refine if_congr ?_ rfl rfl
      simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range]

/-- The rows and columns of the matrix may be indexed by pairs of monomials. -/
theorem ρ_eq_rank_pairs {P : MvPolynomial (σ ⊕ τ) 𝕃} (M : Matrix ((σ → Bool) × (τ → Bool)) ((σ → Bool) × (τ → Bool)) 𝕃)
    (h : ∀ S T S' T', mulMatrix P (Sum.elim S S') (Sum.elim T T') = M (S, S') (T, T')) :
    ρ P = M.rank / (2 ^ Fintype.card σ * 2 ^ Fintype.card τ) := by
  let pairs := (Equiv.sumArrowEquivProdArrow σ τ Bool).symm
  rw [ρ_eq_rank, Fintype.card_sum, pow_add, ← Matrix.rank_submatrix _ pairs pairs,
    show (mulMatrix P).submatrix pairs pairs = M from Matrix.ext fun _ _ => h ..]

end

theorem ρ_mul_sideBySide : ρ (rename Sum.inl Q * rename Sum.inr Q') = ρ Q * ρ Q' := by
  classical
  rw [ρ_eq_rank_pairs (mulMatrix Q ⊗ₖ mulMatrix Q') (mulMatrix_rename_mul Q Q'), Matrix.rank_kronecker, Nat.cast_mul,
    ρ_eq_rank, ρ_eq_rank, div_mul_div_comm]

/-- Variables that do not occur do not change `ρ`. -/
theorem ρ_rename_inl : ρ (rename (Sum.inl (β := τ)) Q) = ρ Q := by
  simpa only [map_one, mul_one, ρ_one] using ρ_mul_sideBySide (τ := τ) Q 1

theorem ρ_add_sideBySide [CharP 𝕃 2] (h : Q.coeff 0 = 0) (h' : Q'.coeff 0 = 0) :
    1 - 2 * ρ (rename Sum.inl Q + rename Sum.inr Q') = (1 - 2 * ρ Q) * (1 - 2 * ρ Q') := by
  classical
  obtain ⟨E, hE⟩ := exists_isHomology (mulMatrix_mul_self h)
  obtain ⟨F, hF⟩ := exists_isHomology (mulMatrix_mul_self h')
  have relative {m : Type} [Fintype m] [DecidableEq m] {A E : Matrix m m 𝕃} (hE : IsHomology A E) {size : ℝ}
      (card : Fintype.card m = size) (pos : 0 < size) : 1 - 2 * (A.rank / size) = E.rank / size := by
    rw [← hE.rank_eq] at card
    push_cast at card
    field_simp
    linarith
  rw [ρ_eq_rank_pairs (mulMatrix Q ⊗ₖ 1 + 1 ⊗ₖ mulMatrix Q') fun S T S' T' => by
      simpa using congrArg₂ (· + ·) (mulMatrix_rename_mul Q 1 S T S' T') (mulMatrix_rename_mul 1 Q' S T S' T'),
    ρ_eq_rank, ρ_eq_rank, relative hE (by simp) (by positivity), relative hF (by simp) (by positivity),
    relative (hE.kronecker hF) (by simp) (by positivity), Matrix.rank_kronecker, Nat.cast_mul, div_mul_div_comm]

end AffineExtractors
