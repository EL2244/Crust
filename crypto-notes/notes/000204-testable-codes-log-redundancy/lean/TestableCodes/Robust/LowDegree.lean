import Shared.Algebra.Fields.Linearized
import Shared.Algebra.MvPolynomial.Lines
import TestableCodes.Robust.TensorCode
import TestableCodes.TannerCode.Code

/-!
# The local codes lie in Reed–Solomon codes

Identify `F³` with the field of `q³` elements. A linear form is then a polynomial of degree at most `q²` in one
variable. So the words of a local code, which have degree at most `δ q` after a change of variables, become polynomials
of degree at most `δ q³`.
-/

namespace TestableCodes.Robust
open Finset Function LinearCode Polynomial

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- A linear form on a cubic extension is a combination of `z`, `z ^ q` and `z ^ q²`. -/
theorem exists_polynomial_eq_form [FiniteDimensional F K] (cubic : Module.finrank F K = 3) (ℓ : K →ₗ[F] F) :
    ∃ p : K[X], p.natDegree ≤ Fintype.card F ^ 2 ∧ ∀ z, p.eval z = algebraMap F K (ℓ z) := by
  obtain ⟨c, hc⟩ := FiniteField.exists_linearized (Algebra.linearMap F K ∘ₗ ℓ)
  refine ⟨∑ i, C (c i) * X ^ Fintype.card F ^ i.val, natDegree_sum_le_of_forall_le _ _ fun i _ => ?_, fun z => ?_⟩
  · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))
  · simpa [eval_finsetSum] using (hc z).symm

/-- Over the field of `q³` elements, `Λₖ` lies in a Reed–Solomon code of degree `q³ / 100`. -/
theorem isLowDegree_code [Alphabet F] {r : ℕ} {δ : ℝ} (Λ : LocalCodes F r δ) (k : ZMod 3) :
    IsLowDegree (FiniteField.Extension F 2 3) (Λ.code k) := by
  obtain ⟨y, d, small, lowDegree⟩ := Λ.low_degree k
  have cubic := FiniteField.finrank_extension F 2 3
  let basis := Module.finBasisOfFinrankEq F _ cubic
  choose coordinate degree value using fun i => exists_polynomial_eq_form cubic (.proj i ∘ₗ basis.equivFun.toLinearMap)
  have room : d * Fintype.card F ^ 2 ≤ Fintype.card (Fin 3 → F) / 100 := by
    have : (d * 100 : ℝ) ≤ Fintype.card F := by
      linarith [mul_le_mul_of_nonneg_right Λ.δ_le (Nat.cast_nonneg (Fintype.card F))]
    rw [Nat.le_div_iff_mul_le (by omega), Fintype.card_fun, Fintype.card_fin, pow_succ' _ 2, mul_right_comm]
    exact Nat.mul_le_mul_right _ (by exact_mod_cast this)
  -- The point x of F³ becomes the element whose coordinates are those of x, raised to the power 2 ^ y.
  refine ⟨fun x => basis.equivFun.symm fun i => x i ^ 2 ^ y,
    basis.equivFun.symm.injective.comp (iterateFrobenius F 2 y).injective.comp_left, fun c hc => ?_⟩
  -- Substitute the three coordinates into the polynomial that gives c.
  obtain ⟨p, total, hp⟩ := HasDegreeLEIn.map (algebraMap F (FiniteField.Extension F 2 3)) (lowDegree hc)
  refine mem_reedSolomon_succ.2 ⟨_, (p.aeval_natDegree_le total coordinate degree).trans room, ?_⟩
  simp only [MvPolynomial.polynomial_eval_aeval, value, hp, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.proj_apply]

end TestableCodes.Robust
