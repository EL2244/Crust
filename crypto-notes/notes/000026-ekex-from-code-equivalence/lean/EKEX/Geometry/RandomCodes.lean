import EKEX.Geometry.Witt
import EKEX.Geometry.Averaging

/-! # A uniform self-orthogonal code

By Witt's theorem the self-orthogonal codes of one dimension form one orbit. So a distribution on them that the isometries
keep is the uniform one. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I J : Type} [Fintype I] [Fintype J] {h : ℕ} {X : Code p I}

theorem mem_support_randomCode (d : 2 * h ≤ Fintype.card I) : X ∈ (randomCode p I h).support ↔ SelfOrthogonal h X :=
  mem_support_uniformOn (exists_selfOrthogonal d)

theorem randomCode_eq_orbit (s : SelfOrthogonal h X) : randomCode p I h = (fixing (⊥ : Code p I)).map fun g => g • X :=
  (fixing_orbit fun _ => ⟨fun t => (s.witt t).imp fun g e => ⟨fixes_bot g, e⟩,
    fun ⟨_, _, e⟩ => e ▸ selfOrthogonal_smul.2 s⟩).symm

theorem randomCode_map_equiv (e : Code p I ≃ Code p J) (bot : e ⊥ = ⊥)
    (same : ∀ X, SelfOrthogonal h (e X) ↔ SelfOrthogonal h X) : (randomCode p I h).map e = randomCode p J h := by
  by_cases ex : ∃ X : Code p I, SelfOrthogonal h X
  · exact map_uniformOn_equiv ex e same
  · rw [randomCode, randomCode, uniformOn_of_not ex,
      uniformOn_of_not fun ⟨Y, s⟩ => ex ⟨e.symm Y, (same _).1 (by simpa using s)⟩, Law.map_pure]
    exact congrArg _ bot

theorem randomCode_smul (g : Isom p I) (h : ℕ) : ((randomCode p I h).map fun X => g • X) = randomCode p I h :=
  randomCode_map_equiv (MulAction.toPerm g) (Submodule.smul_bot' g) fun _ => selfOrthogonal_smul

theorem stable_randomCode (W : Code p I) (h : ℕ) : Stable W (randomCode p I h) :=
  fun g _ f => congrArg (Law.ex · f) (randomCode_smul g h)

theorem ex_randomCode_smul (g : Isom p I) (f : Code p I → ℝ) :
    ((randomCode p I h).ex fun X => f (g • X)) = (randomCode p I h).ex f := stable_randomCode ⊥ h g (fixes_bot g) f

/-- A distribution on self-orthogonal codes that all isometries keep is uniform. -/
theorem eq_randomCode {μ : Law (Code p I)} (on : ∀ X ∈ μ.support, SelfOrthogonal h X)
    (kept : ∀ g : Isom p I, (μ.map fun X => g • X) = μ) : μ = randomCode p I h :=
  eq_uniformOn on fun X _ s t => by
    obtain ⟨g, rfl⟩ := s.witt t
    rw [← μ.mass_map_of_injective (MulAction.injective g) X, kept g]

omit [Fintype I] [Fintype J] in
theorem mem_restrict_equiv (e : J ≃ I) {y : J → ZMod p} : y ∈ X.restrict e ↔ y ∘ e.symm ∈ X :=
  mem_restrict.trans ⟨by rintro ⟨c, m, rfl⟩; simpa [Function.comp_def] using m, fun m => ⟨_, m, by ext; simp⟩⟩

omit [Fintype I] [Fintype J] in
theorem restrict_restrict_symm (e : J ≃ I) (X : Code p I) : (X.restrict e).restrict e.symm = X := by
  ext x; simp [mem_restrict_equiv, Function.comp_def]

theorem _root_.EKEX.SelfOrthogonal.restrict (s : SelfOrthogonal h X) (e : J ≃ I) : SelfOrthogonal h (X.restrict e) :=
  ⟨fun x m y k => (e.symm.sum_comp fun j => y j * x j).symm.trans
      (s.1 ((mem_restrict_equiv e).1 m) _ ((mem_restrict_equiv e).1 k)),
    (Submodule.finrank_map_of_injective (f := LinearMap.funLeft (ZMod p) (ZMod p) e)
      (fun _ _ k => e.surjective.injective_comp_right k) X).trans s.2⟩

theorem selfOrthogonal_restrict (e : J ≃ I) : SelfOrthogonal h (X.restrict e) ↔ SelfOrthogonal h X :=
  ⟨fun s => restrict_restrict_symm e X ▸ s.restrict e.symm, (·.restrict e)⟩

/-- Permuting or renaming the coordinates keeps a code uniform. -/
theorem randomCode_restrict (e : J ≃ I) (h : ℕ) : ((randomCode p I h).map fun X => X.restrict e) = randomCode p J h :=
  randomCode_map_equiv ⟨fun X => X.restrict e, fun Y => Y.restrict e.symm, restrict_restrict_symm e,
    restrict_restrict_symm e.symm⟩ (Submodule.map_bot _) fun _ => selfOrthogonal_restrict e

end EKEX.Geometry
