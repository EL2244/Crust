import Shared.Probability.Basic

/-! # Masking by a subgroup -/

noncomputable section
namespace AnyHardCode
open MulAction

/-- A group from which masks are drawn. -/
abbrev Masking (G : Type) [Group G] : Type := Subgroup G

variable {G X : Type} [Group G] [Finite G] [MulAction G X] {H : Masking G} {g : G} {y z : X}

/-- A uniform mask. -/
def Masking.draw (H : Masking G) : Law G := law fun h : H => (h : G)

@[simp] theorem Masking.mem_draw : g ∈ H.draw.support ↔ g ∈ H := by simp [draw]

/-- The paper's `[y]_H`: a copy of the object `y` under a fresh mask from `H`. -/
def masked (H : Masking G) (y : X) : Law X := H.draw.map fun h => h • y

/-- The masked copies of `y` make up its orbit. -/
theorem mem_masked : z ∈ (masked H y).support ↔ z ∈ orbit H y := mem_support_law (X := fun h : H => h • y)

theorem mem_support_masked : z ∈ (masked H y).support ↔ ∃ h ∈ H, h • y = z := by simp [masked]

theorem masked_smul (hg : g ∈ H) (y : X) : masked H (g • y) = masked H y := by
  simpa [masked, Masking.draw, mul_smul] using congrArg (Law.map · fun h : H => (h : G) • y) (law_mul_right (⟨g, hg⟩ : H))

/-- Masking forgets everything but the orbit. -/
theorem masked_eq (copy : z ∈ orbit H y) : masked H z = masked H y := by
  obtain ⟨g, rfl⟩ := copy
  exact masked_smul g.2 y

end AnyHardCode
