import MappingClasses.Groups.Induced

/-!
# Conjugacy in terms of the free group

Let `M` be a once-punctured surface with a free basis of its fundamental group, in which the word `W` runs around the
puncture. We give a sufficient and a necessary condition for two classes to be conjugate, in terms of their actions on
the free group. Both hold whether or not the puncture is filled in. The first is the theorem of Dehn, Nielsen and Baer,
and the second holds because the loop around the puncture vanishes in homology.
-/

noncomputable section

namespace MappingClasses.Hardness

open Equiv Triangulation

variable {α : Type} {W : List (α × Bool)} {ψ f f' : FreeGroup α →* FreeGroup α} {F F' : Perm Cusp}

/-- The surface, with or without its puncture. -/
def surface (M : Marking W) (long : 8 ≤ W.length) (closed : Bool) : Surface :=
  ⟨M.T, closed, fun _ => ⟨M.vertices_eq, by have := M.size_eq; rw [genus, M.vertices_eq]; omega⟩⟩

variable {M : Marking W} (long : 8 ≤ W.length) (closed : Bool) (hF : M.Induces F f) (hF' : M.Induces F' f')

/-- A homomorphism that fixes the boundary word and carries `f` over to `f'` gives a conjugator. -/
theorem conjugate_of_comp_eq (fixed : ψ (.mk W) = .mk W) (conj : ψ.comp f = f'.comp ψ) :
    Conjugate ⟨surface M long closed, F, hF.isLift⟩ ⟨surface M long closed, F', hF'.isLift⟩ := by
  obtain ⟨φ, hφ⟩ := M.exists_induces fixed
  have eq : φ * F = F' * φ := (hφ.mul hF).unique (conj ▸ hF'.mul hφ)
  exact ⟨rfl, φ, hφ.isLift, 1, one_mem _, fun γ _ => by simp [eq]⟩

/-- Conjugate classes are conjugate in homology, by a homomorphism that fixes the boundary word. -/
theorem exists_hom_of_conjugate (hW : IsBoundaryWord W)
    (h : Conjugate ⟨surface M long closed, F, hF.isLift⟩ ⟨surface M long closed, F', hF'.isLift⟩) :
    ∃ ψ : FreeGroup α →* FreeGroup α, ψ (.mk W) = .mk W ∧
      ∀ (b : FreeGroup α →* Multiplicative ℤ) w, b (ψ (f w)) = b (f' (ψ w)) := by
  obtain ⟨-, φ, hφ : IsLift M.T M.T φ, δ, mem, isotopic⟩ := h
  obtain ⟨v, rfl⟩ := M.exists_word mem
  obtain ⟨ψ, acts⟩ := M.exists_action hφ
  -- Pass to a lift that fixes the cusp `∞`.
  obtain ⟨u, top⟩ := M.exists_apply_eq_top (φ ⊤)
  have inner : M.Induces (M.iso u).1 (MulAut.conj u).toMonoidHom := ⟨.of_mem (M.iso u).2, by simp⟩
  refine ⟨_, (inner.mul acts).apply_top_iff.1 top, fun b w => ?_⟩
  have contractible : (M.iso (ψ (f w) * (v * f' (ψ w) * v⁻¹)⁻¹)).1 ∈ (surface M long closed).contractible := by
    simpa [← acts.conj, ← hF.conj, ← hF'.conj, mul_assoc] using isotopic _ (M.iso (f' (ψ w))).2
  have := M.eq_one_of_contractible hW b _ contractible
  rw [map_mul, map_inv, mul_inv_eq_one] at this
  simpa using this

end MappingClasses.Hardness
