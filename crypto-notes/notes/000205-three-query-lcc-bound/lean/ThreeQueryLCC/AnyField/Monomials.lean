import Shared.Algebra.MvPolynomial.Dimension
import ThreeQueryLCC.AnyField.CountingMonomials
import ThreeQueryLCC.AnyField.Lopsided
import ThreeQueryLCC.AnyField.Reducible

/-!
# Counting polynomials instead of vectors (Lemma 11.2)

Let `v₁, …, vₙ` span `Fᵏ`, and suppose that every set of more than `s` of them contains a reducible set. For a nonzero
homogeneous polynomial `P` on `Fᵏ`, the most lopsided monomial of `P (y₁ v₁ + … + yₙ vₙ)` repeats no positive exponent
more than `s` times. So there are no more independent polynomials than there are such monomials, and `k = O(s log² n)`.
-/

noncomputable section

namespace ThreeQueryLCC.AnyField

open Finset MvPolynomial
open Real (exp log)
open Fintype (card)

variable {F ι : Type} [Field F] [Fintype ι] {k s D : ℕ} {v : ι → Fin k → F} {P : MvPolynomial (Fin k) F}

/-- The polynomial `P (y₁ v₁ + … + yₙ vₙ)` in the variables `y`. -/
def pullback (v : ι → Fin k → F) : MvPolynomial (Fin k) F →ₐ[F] MvPolynomial ι F :=
  bind₁ (Matrix.of v).transpose.toMvPolynomial

theorem isHomogeneous_pullback (hP : P.IsHomogeneous D) : (pullback v P).IsHomogeneous D :=
  one_mul D ▸ hP.aeval _ (Matrix.toMvPolynomial_isHomogeneous _)

theorem pullback_injective (span : Submodule.span F (Set.range v) = ⊤) : Function.Injective (pullback v) := by
  obtain ⟨A, inverse⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.1 <|
    LinearMap.range_eq_top.1 ((range_vecMulLinear (.of v)).trans span)
  refine Function.LeftInverse.injective (g := bind₁ A.transpose.toMvPolynomial) fun P => ?_
  simp [pullback, bind₁_bind₁, ← Matrix.toMvPolynomial_mul, ← Matrix.transpose_mul, inverse]

/-- Two ways of writing the same vector give the same shift. -/
theorem taylor_pullback {β γ : ι → F} (h : ∑ j, β j • v j = ∑ j, γ j • v j) :
    taylor β (pullback v P) = taylor γ (pullback v P) := by
  have moved (β : ι → F) :
      taylor β (pullback v P) = bind₁ (fun a => ∑ j, X j * C (v j a) + C ((∑ j, β j • v j) a)) P := by
    simp [taylor, pullback, bind₁_bind₁, Matrix.toMvPolynomial, ← C_mul_X_eq_monomial, mul_add, sum_add_distrib,
      mul_comm]
  rw [moved, moved, h]

variable [DecidableEq ι] (span : Submodule.span F (Set.range v) = ⊤)
  (reducible : ∀ S : Finset ι, s < #S → ∃ T ⊆ S, Reducible F v T)
include span reducible

/-- Every nonzero homogeneous polynomial shows up on a monomial that repeats no exponent more than `s` times. -/
theorem exists_fewRepeats (hP : P.IsHomogeneous D) (ne : P ≠ 0) : ∃ α ∈ (pullback v P).support, FewRepeats s α := by
  obtain ⟨α, lopsided⟩ : ∃ α, MostLopsided (pullback v P) α := exists_max_image _ (fun a : ι →₀ ℕ => ∑ j, a j ^ 2) <|
    support_nonempty.2 fun zero => ne (pullback_injective span (zero.trans (map_zero _).symm))
  refine ⟨α, lopsided.1, fun d => not_lt.1 fun many => ?_⟩
  obtain ⟨T, hT, β, γ, T', hβ, fewer, same⟩ := reducible _ many
  exact lopsided.taylor_ne (β := fun j => if j ∈ T then β j else 0) (γ := fun j => if j ∈ T' then γ j else 0)
    (isHomogeneous_pullback hP) d.succ_pos (fun j hj => (mem_filter.1 (hT hj)).2) (fun j => by grind)
    (fun j hj => ite_eq_right hj) fewer (taylor_pullback (by simpa using same))

open Classical in
/-- There are at least as many such monomials of degree `D` as there are independent polynomials of degree `D`. -/
theorem choose_le_card_fewRepeats (D : ℕ) :
    (k + D - 1).choose D ≤ #{α ∈ monomialsOfDegree ι D | FewRepeats s α} := by
  set A := {α ∈ monomialsOfDegree ι D | FewRepeats s α}
  let coefficients : homogeneousSubmodule (Fin k) F D →ₗ[F] A → F :=
    .pi fun α => lcoeff F α.1 ∘ₗ (pullback v).toLinearMap ∘ₗ Submodule.subtype _
  have injective : Function.Injective coefficients := (injective_iff_map_eq_zero _).2 fun ⟨P, hP⟩ zero => by
    rw [mem_homogeneousSubmodule] at hP
    by_contra ne
    obtain ⟨α, hα, few⟩ := exists_fewRepeats span reducible hP fun zero => ne (Subtype.ext zero)
    exact mem_support_iff.1 hα (congrFun zero ⟨α, mem_filter.2
      ⟨mem_monomialsOfDegree.2 (α.sum_id_eq_sum ▸ isHomogeneous_iff.1 (isHomogeneous_pullback hP) α hα), few⟩⟩)
  simpa [finrank_homogeneousSubmodule] using LinearMap.finrank_le_finrank_of_injective injective

/-- **Lemma 11.2.** If every set of more than `s` vectors contains a reducible set, then `k = O(s log² n)`. -/
theorem dim_le_of_reducible : k ≤ 12 * s * (log (1 + card ι) + log (1 + card ι) ^ 2) := by
  classical
  let A := {α ∈ monomialsUpToDegree ι k | FewRepeats s α}
  have degree (α) (hα : α ∈ A) : ∑ j, α j ≤ k := mem_monomialsUpToDegree.1 (mem_filter.1 hα).1
  have upper := sum_fewRepeats_le (A := A) fun α hα => ⟨(mem_filter.1 hα).2, fun j =>
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (degree α hα)⟩
  have lower : (1 / 2 + 1 : ℝ) ^ k ≤ ∑ α ∈ A, (1 / 2 : ℝ) ^ ∑ j, α j := by
    rw [add_pow, ← sum_fiberwise_of_maps_to' (g := fun α : ι →₀ ℕ => ∑ j, α j) (t := range (k + 1))
      fun α hα => mem_range.2 (Nat.lt_succ_of_le (degree α hα))]
    refine sum_le_sum fun D hD => ?_
    have count : k.choose D ≤ #{α ∈ A | ∑ j, α j = D} := calc
      _ ≤ (k + D - 1).choose D := by cases D; simp; exact Nat.choose_le_choose _ (by omega)
      _ ≤ _ := choose_le_card_fewRepeats span reducible D
      _ ≤ _ := card_le_card fun α => by
        simp only [A, mem_filter, mem_monomialsOfDegree, mem_monomialsUpToDegree, mem_range] at hD ⊢; grind
    rw [sum_const, nsmul_eq_mul, one_pow, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (mod_cast count) (by positivity)
  have logs := Real.log_le_log (by positivity) (lower.trans upper)
  rw [Real.log_pow, Real.log_exp] at logs
  have third : 1 / 3 ≤ log (1 / 2 + 1) := (Real.one_sub_inv_le_log_of_pos (by norm_num)).trans' (by norm_num)
  linarith [mul_le_mul_of_nonneg_left third k.cast_nonneg]

end ThreeQueryLCC.AnyField
