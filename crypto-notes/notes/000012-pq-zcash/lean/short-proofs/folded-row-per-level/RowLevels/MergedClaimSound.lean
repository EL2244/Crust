import RowLevels.FixedWordTest
import LayoutProtocol.LastStageExtraction
/-! merged_claim_sound. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStep.FoldedRowProofs
open PolyMultLevels
variable {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd]
  [Module F Rd] {ν μ : ℕ} {Dom : Finset B} {σ : Split B B (Fin ν → Bool) μ} (θ : Basis (Fin 3) B F)
  (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X]) (V : Dom → F) {p : (Fin ν → Bool) → Rd} {o : End F Rd ν} {n t N As : ℕ}

theorem merged_claim_sound (h1 : θ 0 = 1) {ℓ w t₁ A₁ : ℕ} {Q : Type} [Fintype Q] (Dom₁ : Finset B) (pts : Q → Fin t₁ → B)
    (hp : ∀ q i, pts q i ∈ Dom₁) {εq : ℝ} (h0 : 0 ≤ εq)
    (cov : ∀ S : Finset B, #S < A₁ → ClaimLayer.Pr (fun q => ∀ i, pts q i ∈ S) ≤ εq) (s : Fin ℓ → F × F)
    (v γ' : Fin ℓ → F) (m z : B[X]) (R' : Fin w → B[X]) (U : B → Fin w → B) (d₀ : F) :
    ClaimLayer.Off εq fun q => ∀ ϱ : Fin t₁ → B × B, ClaimLayer.Off (t₁ / Fintype.card F) fun γ : F =>
      (∀ i j, algebraMap B F (pts q i) ≠ (s j).1) →
      d₀ + ∑ i : Fin t₁, γ ^ (i + 1 : ℕ) * (algebraMap B F (z.eval (pts q i) - ∑ a, (R' a).eval (pts q i) * U (pts q i) a) +
        (ϱ i).1 • θ 1 + (ϱ i).2 • θ 2 - m.eval (pts q i) • ∑ j, γ' j * ((∑ a, U (pts q i) a • (s j).2 ^ (a : ℕ) - v j) /
          (algebraMap B F (pts q i) - (s j).1))) = 0 →
      d₀ = 0 ∧ A₁ ≤ #{a ∈ Dom₁ | ClaimLayer.AgrL (θ.coord 0) s v γ' m R' z a (U a)} := by
  set S := {a ∈ Dom₁ | ClaimLayer.AgrL (θ.coord 0) s v γ' m R' z a (U a)}
  refine ⟨fun q => #S < A₁ ∧ ∀ i, pts q i ∈ S, ?_, fun q hq ϱ => ?_⟩
  · by_cases h : #S < A₁
    · exact (ClaimLayer.Pr_mono fun _ h => h.2).trans (cov S h)
    · exact (ClaimLayer.Pr_false fun _ h' => h h'.1).trans_le h0
  generalize hd : (fun i => algebraMap B F (z.eval (pts q i) - ∑ a, (R' a).eval (pts q i) * U (pts q i) a) +
    (ϱ i).1 • θ 1 + (ϱ i).2 • θ 2 - m.eval (pts q i) • ∑ j, γ' j * ((∑ a, U (pts q i) a • (s j).2 ^ (a : ℕ) - v j) /
      (algebraMap B F (pts q i) - (s j).1))) = d
  simp only [fun i => congrFun hd i]
  let P : F[X] := C d₀ + ∑ i : Fin t₁, monomial (i + 1 : ℕ) (d i)
  by_cases hP : P = 0
  · refine ⟨fun _ => False, (ClaimLayer.Pr_false fun _ h => h).trans_le (by positivity), fun γ _ hx _ =>
      ⟨by simpa [P, finsetSum_coeff, coeff_monomial] using congrArg (coeff · 0) hP, not_lt.1 fun h => hq ⟨h, fun i =>
        mem_filter.2 ⟨hp q i, hx i, ?_⟩⟩⟩⟩
    have e : d i = 0 := by
      simpa [P, finsetSum_coeff, coeff_monomial, coeff_C, Fin.val_inj] using congrArg (coeff · (i + 1)) hP
    have := congrArg (θ.coord 0) ((congrFun hd i).trans e)
    rw [Algebra.algebraMap_eq_smul_one, ← h1] at this
    simp only [map_sub, map_add, map_smul, Basis.coord_apply, Basis.repr_self, smul_eq_mul, map_zero] at this ⊢
    simp only [Finsupp.single_apply, Fin.reduceEq, if_true, if_false, one_ne_zero] at this
    linear_combination this
  · refine ⟨fun γ => P.eval γ = 0, Pr_zero hP (natDegree_add_le_of_degree_le (by simp)
      (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (by omega))),
      fun γ h _ e => (h ?_).elim⟩
    simpa only [P, eval_add, eval_finsetSum, eval_monomial, eval_C, mul_comm (d _)] using e
end FoldedRowStep.FoldedRowProofs
