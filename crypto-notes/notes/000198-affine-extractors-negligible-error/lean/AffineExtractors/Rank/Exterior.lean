import AffineExtractors.Definitions
import Shared.LinearAlgebra.Rank

/-!
# The matrix behind `ρ`

Under the rule `y² = 0` the multilinear monomials are a basis. In that basis, multiplication by `Q` is a square matrix
whose entries are coefficients of `Q`, and `ρ Q` is its rank divided by its size. In characteristic 2 a polynomial
without a constant term has square zero, so `ρ` is at most `1/2`.
-/

noncomputable section

namespace AffineExtractors

open Module MvPolynomial

variable {σ 𝕃 : Type} [Field 𝕃] {Q : MvPolynomial σ 𝕃}

namespace Exterior

/-- A polynomial, read under the rule `y² = 0`. -/
def reduce : MvPolynomial σ 𝕃 →ₐ[𝕃] Exterior σ 𝕃 := Ideal.Quotient.mkₐ 𝕃 _

theorem reduce_surjective : Function.Surjective (reduce : MvPolynomial σ 𝕃 → _) := Ideal.Quotient.mk_surjective

theorem reduce_X_sq (i : σ) : (reduce (X i) : Exterior σ 𝕃) ^ 2 = 0 :=
  (map_pow reduce _ 2).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))

/-- In characteristic 2 sums are squared term by term, so the rule `y² = 0` holds for more than the variables. -/
theorem reduce_sq [CharP 𝕃 2] (h : Q.coeff 0 = 0) : reduce Q ^ 2 = 0 := by
  suffices ∀ Q : MvPolynomial σ 𝕃, reduce (Q ^ 2) = (reduce (C (constantCoeff Q) ^ 2) : Exterior σ 𝕃) by
    simpa [constantCoeff_eq, h] using this Q
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C a => rw [constantCoeff_C]
  | add p q hp hq => simp only [map_add, add_pow_char, hp, hq]
  | mul_X p i _ => simp [mul_pow, reduce_X_sq]

variable [Fintype σ]

/-- The exponents of the product of the variables that `S` marks. -/
def exponents (S : σ → Bool) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (S i).toNat

@[simp] theorem exponents_apply (S : σ → Bool) (i : σ) : exponents S i = (S i).toNat := rfl

theorem exponents_injective : Function.Injective (exponents (σ := σ)) := fun _ _ h =>
  funext fun i => (by decide : ∀ a b : Bool, a.toNat = b.toNat → a = b) _ _ (DFunLike.congr_fun h i)

/-- The rule removes exactly the terms that are not multilinear. -/
theorem reduce_eq_zero_iff : reduce Q = 0 ↔ ∀ S, Q.coeff (exponents S) = 0 := by
  have monomials : squares σ 𝕃 = .span ((monomial · 1) '' .range fun i : σ => Finsupp.single i 2) := by
    simp only [squares, ← Set.range_comp, Function.comp_def, X_pow_eq_monomial]
  refine (Ideal.Quotient.eq_zero_iff_mem (I := squares σ 𝕃) (a := Q)).trans ?_
  simp only [monomials, mem_ideal_span_monomial_image, Set.exists_range_iff, Finsupp.single_le_iff,
    MvPolynomial.mem_support_iff]
  refine ⟨fun h S => by_contra fun ne => (h _ ne).elim fun i => (S i).toNat_lt.not_ge, fun h s ne => ?_⟩
  by_contra! small
  have eq : exponents (fun i => s i = 1) = s := Finsupp.ext fun i => by
    obtain e | e : s i = 0 ∨ s i = 1 := by have := small i; omega
    all_goals simp [e]
  exact ne (eq ▸ h _)

variable [DecidableEq σ]

theorem reduce_eq_sum_iff {c : (σ → Bool) → 𝕃} :
    reduce Q = ∑ S, c S • reduce (monomial (exponents S) 1) ↔ ∀ S, Q.coeff (exponents S) = c S := by
  simp only [← map_smul, ← map_sum]
  rw [← sub_eq_zero, ← map_sub, reduce_eq_zero_iff]
  simp [coeff_sum, coeff_monomial, exponents_injective.eq_iff, sub_eq_zero]

variable (σ 𝕃) in
/-- The basis of multilinear monomials. -/
def basis : Basis (σ → Bool) 𝕃 (Exterior σ 𝕃) :=
  .mk (v := fun S => reduce (monomial (exponents S) 1))
    (Fintype.linearIndependent_iff.2 fun _ h S => (reduce_eq_sum_iff.1 ((map_zero reduce).trans h.symm) S).symm)
    fun a _ => by
      obtain ⟨Q, rfl⟩ := reduce_surjective a
      exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (reduce_eq_sum_iff.2 fun _ => rfl).symm⟩

theorem basis_apply (S : σ → Bool) : basis σ 𝕃 S = reduce (monomial (exponents S) 1) := Basis.mk_apply ..

theorem repr_reduce (Q : MvPolynomial σ 𝕃) (S : σ → Bool) : (basis σ 𝕃).repr (reduce Q) S = Q.coeff (exponents S) :=
  (reduce_eq_sum_iff.1 (by simpa only [basis_apply] using ((basis σ 𝕃).sum_repr (reduce Q)).symm) S).symm

instance : FiniteDimensional 𝕃 (Exterior σ 𝕃) := Module.Finite.of_basis (basis σ 𝕃)

theorem finrank_eq : finrank 𝕃 (Exterior σ 𝕃) = 2 ^ Fintype.card σ := by
  simp [finrank_eq_card_basis (basis σ 𝕃)]

/-- The matrix of multiplication by a polynomial. -/
def mulMatrix : MvPolynomial σ 𝕃 →ₐ[𝕃] Matrix (σ → Bool) (σ → Bool) 𝕃 := (Algebra.leftMulMatrix (basis σ 𝕃)).comp reduce

theorem mulMatrix_monomial (s : σ →₀ ℕ) (a : 𝕃) (S T : σ → Bool) :
    mulMatrix (monomial s a) S T = if ∀ i, s i + (T i).toNat = (S i).toNat then a else 0 := by
  rw [mulMatrix, AlgHom.comp_apply, Algebra.leftMulMatrix_eq_repr_mul, basis_apply, ← map_mul, repr_reduce,
    monomial_mul_monomial, coeff_monomial, mul_one]
  exact if_congr Finsupp.ext_iff rfl rfl

theorem mulMatrix_mul_self [CharP 𝕃 2] (h : Q.coeff 0 = 0) : mulMatrix Q * mulMatrix Q = 0 := by
  rw [mulMatrix, AlgHom.comp_apply, ← map_mul, ← sq, reduce_sq h, map_zero]

end Exterior

open Exterior

variable [Fintype σ]

theorem ρ_eq_rank [DecidableEq σ] (Q : MvPolynomial σ 𝕃) : ρ Q = (mulMatrix Q).rank / 2 ^ Fintype.card σ := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (basis σ 𝕃) (basis σ 𝕃), mulMatrix, AlgHom.comp_apply,
    Algebra.leftMulMatrix_apply, Matrix.toLin_toMatrix]
  rfl

theorem ρ_nonneg (Q : MvPolynomial σ 𝕃) : 0 ≤ ρ Q := div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem ρ_one : ρ (1 : MvPolynomial σ 𝕃) = 1 := by classical simp [ρ_eq_rank, Matrix.rank_one]

theorem ρ_C_mul {c : 𝕃} (hc : c ≠ 0) (Q : MvPolynomial σ 𝕃) : ρ (C c * Q) = ρ Q := by
  classical rw [ρ_eq_rank, ρ_eq_rank, C_mul', map_smul, Matrix.rank_smul hc]

theorem ρ_le_half [CharP 𝕃 2] (h : Q.coeff 0 = 0) : ρ Q ≤ 1 / 2 := by
  classical
  have := Matrix.rank_add_rank_le_card_of_mul_eq_zero (mulMatrix_mul_self h)
  have : ((mulMatrix Q).rank + (mulMatrix Q).rank : ℝ) ≤ 2 ^ Fintype.card σ := mod_cast this.trans (by simp)
  rw [ρ_eq_rank, div_le_iff₀ (by positivity)]
  linarith

end AffineExtractors
