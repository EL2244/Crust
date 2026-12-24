import Shared.LinearAlgebra.MatrixFunctions
import TestableCodes.Walk.Fourier

/-!
# The eigenvalues and the expansion of a Cayley graph

The characters diagonalize the random walk, so its eigenvalues are those of the noise operator. The probability that a
step stays in a set is the noise stability of its indicator, divided by its density. Neither depends on the coordinates
in which the vertices are written.
-/

namespace TestableCodes.Walk
open Finset Matrix Module

variable {U V : Type} [AddCommGroup U] [Module F₂ U] [Finite U] [AddCommGroup V] [Module F₂ V] [Fintype V]
  [DecidableEq V]

/-! ## Eigenvalues -/

/-- The graph is undirected, so the walk has a full list of real eigenvalues. -/
theorem _root_.TestableCodes.isHermitian_cayleyWalk (𝒟 : Law V) : (cayleyWalk 𝒟).IsHermitian :=
  Matrix.ext fun v v' => 𝒟.pr_congr fun c => by rw [← eq_sub_iff_add_eq, ZModModule.sub_eq_add, eq_comm]

theorem cayleyWalk_apply (𝒟 : Law V) (v v' : V) :
    cayleyWalk 𝒟 v v' = (∑ w : Dual F₂ V, bitSign (w v) * eigenvalue 𝒟 w * bitSign (w v')) / Nat.card V := by
  refine eq_div_of_mul_eq (Nat.cast_ne_zero.2 Nat.card_pos.ne') ?_
  calc cayleyWalk 𝒟 v v' * Nat.card V
    _ = 𝒟.ex fun c => ∑ w : Dual F₂ V, bitSign (w (v + c)) * bitSign (w v') := by
      rw [cayleyWalk, of_apply, Law.pr_eq, ← Law.ex_mul_const]
      exact 𝒟.ex_congr fun c => by rw [sum_bitSign_mul_bitSign]; split_ifs <;> simp
    _ = ∑ w : Dual F₂ V, bitSign (w v) * eigenvalue 𝒟 w * bitSign (w v') := by
      simp only [Law.ex_sum, map_add, bitSign_add, Law.ex_mul_const, Law.ex_const_mul, eigenvalue]

/-- The characters, normalized and listed in any order `σ`, are an orthonormal basis of eigenvectors. -/
theorem isDiagonalization_cayleyWalk (𝒟 : Law V) (σ : V ≃ Dual F₂ V) : (cayleyWalk 𝒟).IsDiagonalization
    (.of fun v i => bitSign (σ i v) / √(Nat.card V)) fun i => eigenvalue 𝒟 (σ i) := by
  have root : √(Nat.card V) * √(Nat.card V) = Nat.card V := Real.mul_self_sqrt (Nat.cast_nonneg _)
  refine ⟨mem_unitaryGroup_iff.2 (Matrix.ext fun v v' => ?_), Matrix.ext fun v v' => ?_⟩
  · simp only [Matrix.mul_apply, star_apply, of_apply, star_trivial, div_mul_div_comm, root, ← sum_div]
    rw [σ.sum_comp fun w => bitSign (w v) * bitSign (w v'), sum_bitSign_mul_bitSign, Matrix.one_apply]
    split_ifs <;> simp
  · rw [cayleyWalk_apply, Matrix.mul_apply, ← σ.sum_comp, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_diagonal, conjTranspose_apply, of_apply, of_apply, star_trivial, div_mul_eq_mul_div, div_mul_div_comm,
      root]
    rfl

/-- **The eigenvalues of the walk**, counted with multiplicity, are those of the characters. -/
theorem card_eigenvalues (𝒟 : Law V) (p : ℝ → Prop) [DecidablePred p] :
    #{i | p ((isHermitian_cayleyWalk 𝒟).eigenvalues i)} = #{w | p (eigenvalue 𝒟 w)} := by
  obtain ⟨σ⟩ := Finite.card_eq.1 (card_dual (V := V)).symm
  have count := (isDiagonalization_cayleyWalk 𝒟 σ).sum_eigenvalues fun x => if p x then 1 else 0
  rw [σ.sum_comp fun w => if p (eigenvalue 𝒟 w) then (1 : ℝ) else 0] at count
  simpa using count

theorem card_eigenvalues_map (𝒟 : Law U) (e : U ≃ₗ[F₂] V) (p : ℝ → Prop) [DecidablePred p] :
    #{i | p ((isHermitian_cayleyWalk (𝒟.map e)).eigenvalues i)} = #{w | p (eigenvalue 𝒟 w)} := by
  have same (w : Dual F₂ V) : eigenvalue (𝒟.map e) w = eigenvalue 𝒟 (e.dualMap w) := 𝒟.ex_map _ _
  rw [card_eigenvalues]
  exact card_equiv e.dualMap.toEquiv fun w => by simp [same]

/-! ## Expansion -/

/-- **The expansion of a set**, in terms of the noise stability of its indicator. -/
theorem expansion_cayleyWalk (𝒟 : Law V) {S : Finset V} (nonempty : S.Nonempty) :
    expansion (cayleyWalk 𝒟) S = 1 - (stability 𝒟 fun v => if v ∈ S then 1 else 0) / (#S / Fintype.card V) := by
  have leaves (v : V) : ∑ v' ∈ Sᶜ, cayleyWalk 𝒟 v v' = 1 - 𝒟.pr fun c => v + c ∈ S := by
    rw [← Law.pr_not]
    exact ((𝒟.map (v + ·)).pr_mem Sᶜ).symm.trans (by simp)
  have stays : (stability 𝒟 fun v => if v ∈ S then 1 else 0) =
      (∑ v ∈ S, 𝒟.pr fun c => v + c ∈ S) / Fintype.card V := by
    simp only [stability, Law.ex_const_mul, ← Law.pr_eq, ex_unif]
    simp
  rw [stays, div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  simp [expansion, leaves, sub_div, nonempty.ne_empty]

/-- Small sets expand if their indicators have little noise stability. An indicator is a function with `A ^ 2 = A`. -/
theorem le_expansion_map {𝒟 : Law U} (e : U ≃ₗ[F₂] V) {β η : ℝ} (hη : 0 ≤ η)
    (unstable : ∀ A : U → ℝ, (∀ f, A f ^ 2 = A f) → (unif U).ex A ≤ β → stability 𝒟 A ≤ η * (unif U).ex A)
    {S : Finset V} (nonempty : S.Nonempty) (small : #S ≤ β * Fintype.card V) :
    1 - η ≤ expansion (cayleyWalk (𝒟.map e)) S := by
  let A (v : V) : ℝ := if v ∈ S then 1 else 0
  have density : ((unif U).ex fun f => A (e f)) = #S / Fintype.card V := by
    rw [ex_unif_comp (law_bijective e.bijective), ← Law.pr_eq, pr_unif_mem]
  have same : (stability 𝒟 fun f => A (e f)) = stability (𝒟.map e) A := by
    rw [stability, stability, ← ex_unif_comp (law_bijective e.bijective)]
    simp only [Law.ex_map, map_add]
  have stays := unstable (fun f => A (e f)) (by simp [A])
    (by rwa [density, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)])
  rw [same, density] at stays
  rw [expansion_cayleyWalk _ nonempty, sub_le_sub_iff_left]
  exact div_le_of_le_mul₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hη stays

end TestableCodes.Walk
