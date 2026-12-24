import BeyondAlekhnovich.Conventions.Cosets

/-!
# Many independent elements of one subspace
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

variable {I V W : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W] {𝒜 ℬ : Submodule F2 V}

/-- The tuples all of whose entries lie in `𝒜`. A uniform one consists of independent uniform elements of `𝒜`. -/
def tuplesIn (I : Type) (𝒜 : Submodule F2 V) : Submodule F2 (I → V) := Submodule.pi Set.univ fun _ => 𝒜

@[simp] theorem mem_tuplesIn {T : I → V} : T ∈ tuplesIn I 𝒜 ↔ ∀ i, T i ∈ 𝒜 := by simp [tuplesIn, Submodule.mem_pi]

theorem tuplesIn_bot : tuplesIn I (⊥ : Submodule F2 V) = ⊥ := Submodule.pi_univ_bot

theorem tuplesIn_sup : tuplesIn I (𝒜 ⊔ ℬ) = tuplesIn I 𝒜 ⊔ tuplesIn I ℬ := Submodule.ext fun T => by
  simp only [mem_tuplesIn, Submodule.mem_sup]
  refine ⟨fun h => ?_, fun ⟨a, ha, b, hb, h⟩ i => ⟨a i, ha i, b i, hb i, congrFun h i⟩⟩
  choose a ha b hb h using h
  exact ⟨a, ha, b, hb, funext h⟩

theorem tuplesIn_map (Λ : V →ₗ[F2] W) : tuplesIn I (𝒜.map Λ) = (tuplesIn I 𝒜).map (Λ.compLeft I) := Submodule.ext fun T => by
  simp only [mem_tuplesIn, Submodule.mem_map]
  refine ⟨fun h => ?_, fun ⟨a, ha, h⟩ i => ⟨a i, ha i, congrFun h i⟩⟩
  choose a ha h using h
  exact ⟨a, ha, funext h⟩

theorem tuplesIn_range (Λ : V →ₗ[F2] W) : tuplesIn I (LinearMap.range Λ) = LinearMap.range (Λ.compLeft I) :=
  (Λ.range_compLeft I).symm

/-- These are the tuples of combinations of one list. -/
theorem range_combinations {κ : Type} [Fintype κ] (A : κ → V) :
    LinearMap.range ((Fintype.linearCombination F2 A).compLeft I) = tuplesIn I (Submodule.span F2 (Set.range A)) := by
  rw [← tuplesIn_range, Fintype.range_linearCombination]

end BeyondAlekhnovich
