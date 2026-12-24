import AESIndependence.Blocks.TwoShears

/-! # The toy of Section 3 -/

noncomputable section
namespace AESIndependence

variable (F : Type) [Field F] [Fintype F] [CharP F 2]

/-- On a state of three words, the steps that add a multiple of word `j` to word `i`. -/
def toySteps (i j : Fin 3) : Subgroup (Equiv.Perm (Fin 3 → F)) :=
  shears (.word F i) (Submodule.span F {fun v : Fin 3 → F => v j}).toAddSubgroup

/-- **Example 3.1.** The steps `x += c y` and `y += c z` have cosine at most `1 / √q` in every representation, and so
for every number of states. -/
theorem cosLE_toy :
    CosLE (toySteps F 0 1 ⊔ toySteps F 1 2) (toySteps F 0 1) (toySteps F 1 2) (√(Fintype.card F))⁻¹ := by
  classical
  let _ := ZMod.algebra F 2
  refine cosLE_shears_field (K := F) _ _ _ _ ?_ ?_ ?_ <;> intro f hf <;>
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
  · simp [Ignores]
  · simp [Ignores]
  · exact ⟨c • .id, by simp [mul_add]⟩

end AESIndependence
