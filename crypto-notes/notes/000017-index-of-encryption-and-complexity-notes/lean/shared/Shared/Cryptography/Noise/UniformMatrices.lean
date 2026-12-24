import Shared.Probability.Basic

/-! # Uniform vectors and matrices -/

noncomputable section
namespace Cryptography.Noise
open Matrix Function
open Fintype (card)

variable {R F ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

/-- An additive map that is onto takes the uniform law to the uniform law. -/
theorem law_additive {G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H] {f : G → H}
    (add : ∀ x y, f (x + y) = f x + f y) (onto : Surjective f) : law f = unif H :=
  law_of_surjective (AddMonoidHom.mk' f add) onto

section
variable [AddCommGroup R] [Finite R]

theorem law_subvector {f : ι' → ι} (hf : Injective f) : (law fun v : ι → R => v ∘ f) = unif _ :=
  law_additive (fun _ _ => rfl) fun w => ⟨extend f w 0, funext (hf.extend_apply w 0)⟩

theorem law_submatrix {f : ι' → ι} {g : κ' → κ} (hf : Injective f) (hg : Injective g) :
    (law fun A : Matrix ι κ R => A.submatrix f g) = unif _ :=
  law_additive (fun _ _ => rfl) fun B => ⟨of (extend f (fun i => extend g (B i) 0) 0),
    Matrix.ext fun i j => by simp [hf.extend_apply, hg.extend_apply]⟩

end

variable [Field F] [Fintype F]

/-- A nonzero vector has a partner with inner product 1. -/
theorem exists_dotProduct_eq_one {s : κ → F} (h : s ≠ 0) : ∃ t, t ⬝ᵥ s = 1 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨Pi.single j (s j)⁻¹, by rw [single_dotProduct]; exact inv_mul_cancel₀ hj⟩

theorem law_dotProduct {s : κ → F} (h : s ≠ 0) : (law fun r : κ → F => r ⬝ᵥ s) = unif F := by
  obtain ⟨t, ht⟩ := exists_dotProduct_eq_one h
  exact law_additive (fun _ _ => add_dotProduct ..) fun c => ⟨c • t, by simp [ht]⟩

theorem outer_mulVec (u : ι → F) (r s : κ → F) : (of fun i j => u i * r j) *ᵥ s = (r ⬝ᵥ s) • u := by
  ext i
  simp only [mulVec, dotProduct, of_apply, mul_assoc, ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

theorem law_mulVec {s : κ → F} (h : s ≠ 0) : (law fun A : Matrix ι κ F => A *ᵥ s) = unif _ := by
  obtain ⟨t, ht⟩ := exists_dotProduct_eq_one h
  exact law_additive (fun _ _ => add_mulVec ..) fun u => ⟨of fun i j => u i * t j, by simp only [outer_mulVec, ht, one_smul]⟩

/-- The columns of a tall uniform matrix are independent. -/
theorem pr_dependent_columns :
    ((unif (Matrix ι κ F)).pr fun A => ¬∀ s, A *ᵥ s = 0 → s = 0) ≤ (card F : ℝ) ^ card κ / (card F : ℝ) ^ card ι := by
  classical
  simp only [not_forall, exists_prop]
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / (card F : ℝ) ^ card ι) fun s => ?_).trans (by simp [div_eq_mul_inv])
  by_cases hs : s = 0
  · rw [Law.pr_eq_zero _ fun _ h => h.2 hs]
    positivity
  · exact (Law.pr_mono _ fun _ h => h.1).trans ((pr_eq_of_unif (law_mulVec hs) 0).trans (by simp)).le

/-- The rows of a wide uniform matrix are independent. -/
theorem pr_dependent_rows :
    ((unif (Matrix ι κ F)).pr fun A => ¬∀ s, Aᵀ *ᵥ s = 0 → s = 0) ≤ (card F : ℝ) ^ card ι / (card F : ℝ) ^ card κ :=
  (pr_unif_comp (law_additive (f := fun A : Matrix ι κ F => Aᵀ) (fun _ _ => rfl) fun B => ⟨Bᵀ, rfl⟩)
    fun A => ¬∀ s, A *ᵥ s = 0 → s = 0).trans_le pr_dependent_columns

end Cryptography.Noise
