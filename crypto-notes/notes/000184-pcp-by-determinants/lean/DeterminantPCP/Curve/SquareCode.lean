import Shared.Probability.Basic

/-! # What is needed from the curve -/

noncomputable section

namespace DeterminantPCP

variable {F ι σ : Type} [Field F] [Finite ι] [Nonempty ι] [Fintype σ] [DecidableEq σ]

/-- The vectors `u a` of Lemma 6.2. They are the columns of a generator matrix for a systematic code, in which the products
of two words span a code of relative distance at least `1 - δ`. -/
structure IsSquareCode (u : ι → σ → F) (δ : ℝ) : Prop where
  /-- They include the standard basis. -/
  basis : ∀ i, ∃ a, u a = Pi.single i 1
  /-- A quadratic form that is nonzero on one of them is zero on few. -/
  distance : ∀ Q : QuadraticForm F (σ → F), (∃ a, Q (u a) ≠ 0) → (unif ι).pr (fun a => Q (u a) = 0) ≤ δ

/-- The quadratic forms are the functions `vᵀ Λ v`, also in characteristic 2. -/
theorem exists_quadraticForm_iff (f : (σ → F) → F) :
    (∃ Q : QuadraticForm F (σ → F), ⇑Q = f) ↔ ∃ Λ : σ → σ → F, ∀ v, f v = ∑ i, ∑ i', Λ i i' * (v i * v i') := by
  have value (Λ : Matrix σ σ F) (v : σ → F) : Λ.toQuadraticForm' v = ∑ i, ∑ i', Λ i i' * (v i * v i') := by
    simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply, mul_comm (Λ _ _), mul_assoc]
  refine ⟨?_, fun ⟨Λ, same⟩ => ⟨_, funext fun v => (value (.of Λ) v).trans (same v).symm⟩⟩
  rintro ⟨Q, rfl⟩
  obtain ⟨Λ, rfl⟩ := LinearMap.BilinMap.toQuadraticMap_surjective.comp Matrix.toBilin'.surjective Q
  exact ⟨Λ, value Λ⟩

/-- The vectors `uₐ ⊗ uₐ'`. -/
def tensorSquare (u : ι → σ → F) (a : ι × ι) (i : σ × σ) : F := u a.1 i.1 * u a.2 i.2

/-- **Remark 6.3.** A quadratic form in `v ⊗ w` is a quadratic form in each of `v` and `w`, so we can apply the bound to one
after the other. -/
theorem IsSquareCode.tensor {u : ι → σ → F} {δ : ℝ}
    (code : IsSquareCode u δ) (nonneg : 0 ≤ δ) : IsSquareCode (tensorSquare u) (δ + δ) where
  basis := fun (i, j) => by
    obtain ⟨⟨a, ha⟩, b, hb⟩ := code.basis i, code.basis j
    refine ⟨(a, b), funext fun (i', j') => ?_⟩
    by_cases same : j' = j <;> simp [tensorSquare, ha, hb, Pi.single_apply, same]
  distance := fun Q ⟨(a₀, b₀), nonzero⟩ => by
    let tensor : (σ → F) →ₗ[F] (σ → F) →ₗ[F] σ × σ → F :=
      (LinearMap.mul F (σ × σ → F)).compl₁₂ (.funLeft F F Prod.fst) (.funLeft F F Prod.snd)
    have first : (unif ι).pr (fun a => Q (tensorSquare u (a, b₀)) = 0) ≤ δ :=
      code.distance (Q.comp (tensor.flip (u b₀))) ⟨a₀, nonzero⟩
    have second (a : ι) (ha : ¬ Q (tensorSquare u (a, b₀)) = 0) : (unif ι).pr (fun b => Q (tensorSquare u (a, b)) = 0) ≤ δ :=
      code.distance (Q.comp (tensor (u a))) ⟨b₀, ha⟩
    rw [pr_unif_prod]
    exact ((unif ι).ex_le_add_pr nonneg (fun _ => Law.pr_le_one _ _) second).trans (by linarith)

end DeterminantPCP
