import Join.LaidKnowledgeHiding
import Extraction.Basic
/-! Tools for zero knowledge as means, with the simulator to be the uniform law on the accepted views: the mean over a set, its invariance under bijections (`mean_bij`), and the uniform law's expectation as a mean (`mean_eq`). -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open TapeTheorems

/-- The mean of g over a set (0 if it is empty or infinite). -/
noncomputable def mean {α : Type} (s : Set α) (g : α → ℝ) : ℝ := (∑ᶠ a ∈ s, g a) / s.ncard
theorem mean_bij {α β : Type} {s : Set α} {t : Set β} {f : α → β} (h : Set.BijOn f s t) (g : β → ℝ) :
    mean s (fun a => g (f a)) = mean t g := by
  rw [mean, mean, finsum_mem_eq_of_bijOn f h fun _ _ => rfl, ← h.image_eq, h.injOn.ncard_image]
theorem mean_eq {α : Type} (s : Set α) [Fintype s] [Nonempty s] (g : α → ℝ) :
    (Law.uniform s).E (fun a => g a) = mean s g := by
  rw [mean, finsum_mem_eq_toFinset_sum, Set.ncard_eq_toFinset_card', Set.toFinset_card, ← sum_set_coe, Law.E, sum_div]
  exact sum_congr rfl fun a _ => one_div_mul_eq_div _ _

end LoggedLedger.ApprovalProof
