import ThreeXors.Background.Probability.HybridOverSubspaces
import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorFromComponents
import ThreeXors.ThinTables.Tables.SubspacesAndPublicSeeds

/-! # The generator on spaces of role sums

The output of a generator depends only on its role sums, and these are independent and uniform in sums of spaces Bl(W).
So security can be stated for any family of spaces (`QuadraticOn`), which is the form that the reduction proves. Lemma
21.20(b) leads back to components. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

/-- If each `y o` lies in the sum of the spaces of the class `o`, then all `y o` can be split at once into components
from these spaces. -/
theorem exists_sum_fiber {M Γ O : Type} [AddCommGroup M] [Module F2 M] [Fintype Γ] [DecidableEq O] {cls : Γ → O}
    {S : Γ → Submodule F2 M} {y : O → M} (h : ∀ o, y o ∈ ⨆ (γ) (_ : cls γ = o), S γ) :
    ∃ t : Γ → M, (∀ γ, t γ ∈ S γ) ∧ ∀ o, ∑ γ with cls γ = o, t γ = y o := by
  have split (o) : ∃ t : ∀ γ, S γ, ∑ γ with cls γ = o, (t γ : M) = y o :=
    (Submodule.mem_iSup_finset_iff_exists_sum (s := {γ | cls γ = o}) S (y o)).1 (by simpa using h o)
  choose t ht using split
  exact ⟨fun γ => t (cls γ) γ, fun γ => (t _ γ).2, fun o =>
    .trans (Finset.sum_congr rfl fun γ hγ => by simp only [(Finset.mem_filter.1 hγ).2]) (ht o)⟩

variable {X Pr Co : Type} [Fintype X] [Fintype Pr] {s : ℕ} {ε : ℝ}

/-- Y₀ + Σ_t Y_{t,0} · Y_{t,1} looks like a uniform table when the table of each role `o` is independent and uniform in
the space `W o`. -/
def QuadraticOn (W : Option (Pr × Fin 2) → Keys.Sub X) (s : ℕ) (ε : ℝ) : Prop :=
  Pseudorandom s ε fun t : ∀ o, W o => (t none : Table X) + ∑ π, (t (some (π, 0)) : Table X) * t (some (π, 1))

/-- **Lemma 21.20(b),** in one direction. A generator is secure if it is so on the spaces of its role sums, because
independent uniform components add up to a uniform element of the sum of their spaces. -/
theorem QuadraticOn.holdsOn [DecidableEq X] [Fintype Co] {W : Option (Pr × Fin 2) → Keys.Sub X} (h : QuadraticOn W s ε)
    (q : Quadratic X Pr Co) (eq : ∀ o, W o = ⨆ (γ) (_ : q.word γ = o), Bl (q.win γ)) : q.HoldsOn ∅ s ε := by
  have mem (t : ∀ γ, Bl (∅ ∪ q.win γ)) (o) : Quadratic.total q.word (fun γ => (t γ : Table X)) o ∈ W o :=
    eq o ▸ sum_mem fun γ hγ => Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hγ).2
      (Bl.mono (t γ).2 Finset.subset_union_right))
  have onto := law_of_surjective (AddMonoidHom.mk' (fun t o => (⟨_, mem t o⟩ : W o)) fun t t' =>
    funext fun o => Subtype.ext (Quadratic.total_add _ _ _ o)) fun y => by
      obtain ⟨t, ht, sum⟩ := exists_sum_fiber (y := fun o => (y o : Table X)) fun o => (eq o).le (y o).2
      exact ⟨fun γ => ⟨t γ, by simpa using ht γ⟩, funext fun o => Subtype.ext (sum o)⟩
  rw [QuadraticOn, Pseudorandom, ← law_comp onto, ← unifOn_top, ← Bl_empty] at h
  exact h

end Pke.IndependentFactors
