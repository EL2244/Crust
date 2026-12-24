import Bisection.Background.Gaussians
import Bisection.Background.Tree
import Bisection.Statements

/-! # A local rule looks the same everywhere

An automorphism of the tree only renames the Gaussians, and it can take any arc to any other. -/

open MeasureTheory

namespace Bisection

variable {R : ℕ} {col : Rule}

/-- Automorphisms keep the law of the coloring. -/
theorem IsLocalRule.invariant (rule : IsLocalRule R col) (γ : tree ≃g tree) {A : Set (Vertex → Bool)}
    (hA : MeasurableSet A) : (gaussians Site).real {Z | col Z ∘ γ ∈ A} = (gaussians Site).real {Z | col Z ∈ A} := by
  have renamed (Z : Site → ℝ) : col Z ∘ γ = col (Z ∘ Site.map γ) := funext fun v => (rule.commutes γ Z v).symm
  simp only [renamed]
  exact gaussians_real_comp (Site.map_injective γ) (rule.measurable hA)

/-- It does not matter at which vertex or edge the probabilities of a local rule are measured. -/
theorem same_everywhere : SameEverywhere := by
  refine fun R col rule => ⟨fun v => ?_, fun u v adj => ?_⟩
  · obtain ⟨γ, rfl, -⟩ := exists_automorphism root v (.refl _)
    exact rule.invariant γ (A := {c | c root = true}) (by measurable_set)
  · obtain ⟨γ, rfl, rfl⟩ := exists_automorphism_of_adj (root.adj_step 0) adj
    exact rule.invariant γ (A := {c | c root ≠ c root'}) (by measurable_set)

end Bisection
