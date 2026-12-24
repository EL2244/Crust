import DeterminantPCP.Definitions
import Shared.Probability.Basic

/-!
# Evading directions

The whole space is evading, and so is a product of evading directions (Lemma 5.3).
-/

noncomputable section

namespace DeterminantPCP

variable {F X Y : Type} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {H : Law X} {K : Law Y} {η η' : ℝ}

/-- A nonzero linear form takes each value equally often. -/
theorem evading_unif [Fintype F] [Finite X] : Evading F (unif X) (1 / Fintype.card F) := fun β hβ a =>
  (pr_eq_of_unif (law_of_surjective β.toAddMonoidHom (β.surjective hβ)) a).le

namespace Evading

theorem mono (hH : Evading F H η) (le : η ≤ η') : Evading F H η' := fun β hβ a => (hH β hβ a).trans le

/-- The property does not depend on coordinates. -/
theorem map (hH : Evading F H η) (E : X ≃ₗ[F] Y) : Evading F (H.map E) η := fun β hβ a =>
  hH (β ∘ₗ E.toLinearMap) (fun h => hβ (LinearMap.ext fun y => by simpa using LinearMap.congr_fun h (E.symm y))) a

/-- A nonzero form on a product is nonzero on some factor. Fix the other one. -/
theorem prod (hH : Evading F H η) (hK : Evading F K η) : Evading F (H.prod K) η := fun β hβ a => by
  have split (x y) : β (x, y) = (β ∘ₗ LinearMap.inl F X Y) x + (β ∘ₗ LinearMap.inr F X Y) y := by
    simp [← map_add]
  by_cases left : β ∘ₗ LinearMap.inl F X Y = 0
  · have right : β ∘ₗ LinearMap.inr F X Y ≠ 0 := fun right => hβ (LinearMap.prod_ext left right)
    rw [Law.pr_prod]
    exact H.ex_le_const fun x => (K.pr_congr fun y => by rw [split, ← eq_sub_iff_add_eq']).trans_le (hK _ right _)
  · rw [Law.pr_prod']
    exact K.ex_le_const fun y => (H.pr_congr fun x => by rw [split, ← eq_sub_iff_add_eq]).trans_le (hH _ left _)

/-- The same holds for any number of independent copies. -/
theorem iid (hH : Evading F H η) (ι : Type) [Fintype ι] : Evading F (H.iid ι) η := fun β hβ a => by
  classical
  obtain ⟨i, hi⟩ : ∃ i, β ∘ₗ LinearMap.single F (fun _ => X) i ≠ 0 := not_forall.1 fun h => hβ (LinearMap.pi_ext' h)
  rw [Law.pr_pi_update _ i]
  refine Law.ex_le_const _ fun x => (H.pr_congr fun h => ?_).trans_le (hH _ hi (a - β (Function.update x i 0)))
  have split : Function.update x i h = Pi.single i h + Function.update x i 0 := funext fun k => by
    by_cases hk : k = i <;> simp [hk]
  rw [split, map_add, eq_sub_iff_add_eq]
  rfl

end Evading

end DeterminantPCP
