import Shared.Probability.Duality.Caratheodory
import Shared.Probability.Duality.Minimax

/-!
# Replacing a measure by a law with finite support

On a compact space, finitely many continuous functions have the same means under a given probability measure as under some law
with finite support. This is a consequence of Carathéodory's theorem on convex hulls.
-/

noncomputable section
namespace TwoWeak
open MeasureTheory
variable {G ι : Type} [TopologicalSpace G] [CompactSpace G] [Fintype ι]

/-- The vectors of means form a closed set, because a bounded number of points is enough for each of them. -/
theorem isClosed_range_ex {F : ι → G → ℝ} (continuous : ∀ i, Continuous (F i)) :
    IsClosed (Set.range fun (ρ : Law G) i => ρ.ex (F i)) := by
  classical
  have union : (Set.range fun (ρ : Law G) i => ρ.ex (F i)) = ⋃ k : Fin (Fintype.card ι + 2),
      (fun (p : (Fin k → ℝ) × (Fin k → G)) i => ∑ j, p.1 j * F i (p.2 j)) '' stdSimplex ℝ (Fin k) ×ˢ Set.univ := by
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun k => ?_)
    · rintro _ ⟨ρ, rfl⟩
      obtain ⟨t, -, few, w, pos, total, same⟩ := caratheodory (fun g i => F i g) ρ.support ρ.mass fun g _ => ρ.mass_nonneg g
      have listed (f : G → ℝ) : ∑ j, f (t.equivFin.symm j) = ∑ g ∈ t, f g :=
        (t.equivFin.symm.sum_comp fun g => f g).trans (t.sum_coe_sort f)
      exact Set.mem_iUnion.2 ⟨⟨t.card, by omega⟩, (fun j => w (t.equivFin.symm j), fun j => t.equivFin.symm j),
        ⟨⟨fun j => (pos _ (t.equivFin.symm j).2).le, (listed w).trans (total.trans ρ.sum_support_mass)⟩, trivial⟩,
        funext fun i => (listed fun g => w g * F i g).trans ((same i).trans (ρ.ex_eq_sum_support _).symm)⟩
    · rintro _ ⟨⟨w, x⟩, ⟨⟨nonneg, total⟩, -⟩, rfl⟩
      exact ⟨(Law.ofMass w nonneg total).map x, rfl⟩
  rw [union]
  exact (isCompact_iUnion fun k => ((isCompact_stdSimplex ℝ _).prod isCompact_univ).image (by fun_prop)).isClosed

/-- The vector of integrals lies in that closed convex set. -/
theorem exists_law_ex_eq_integral [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] {F : ι → G → ℝ}
    (continuous : ∀ i, Continuous (F i)) :
    ∃ ρ : Law G, ∀ w : ι → ℝ, (ρ.ex fun g => ∑ i, w i * F i g) = ∫ g, ∑ i, w i * F i g ∂μ := by
  have integrable (i : ι) : Integrable (F i) μ := (continuous i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have convex : Convex ℝ (Set.range fun (ρ : Law G) i => ρ.ex (F i)) := by
    rintro _ ⟨ρ, rfl⟩ _ ⟨ρ', rfl⟩ a b ha hb one
    exact (ρ.exists_mixture ρ' ha hb one).imp fun _ mixture => funext fun i => mixture (F i)
  obtain ⟨ρ, same⟩ := convex.integral_mem (μ := μ) (f := fun g i => F i g) (isClosed_range_ex continuous)
    (.of_forall fun g => ⟨.pure g, rfl⟩) (.of_eval integrable)
  refine ⟨ρ, fun w => ?_⟩
  rw [integral_finsetSum _ fun i _ => (integrable i).const_mul (w i)]
  simp only [integral_const_mul, Law.ex_sum, Law.ex_const_mul, ← eval_integral (f := fun g i => F i g) integrable, ← same]

end TwoWeak
