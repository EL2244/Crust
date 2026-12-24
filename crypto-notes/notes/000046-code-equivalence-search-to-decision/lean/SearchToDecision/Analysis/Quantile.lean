import SearchToDecision.Analysis.Mean

/-!
# Quantiles
-/

noncomputable section
namespace SearchToDecision

/-- Every random variable has a `δ`-quantile. -/
theorem exists_quantile {Ω : Type} [Finite Ω] (μ : Law Ω) (f : Ω → ℝ) {δ : ℝ} (nonneg : 0 ≤ δ) (le_one : δ ≤ 1) :
    ∃ a, (μ.pr fun x => f x < a) ≤ δ ∧ δ ≤ μ.pr fun x => f x ≤ a := by
  classical
  have := Fintype.ofFinite Ω
  have := μ.nonempty
  -- Take the least value `a` of `f` with `δ ≤ Pr[f ≤ a]`.
  obtain ⟨top, -, greatest⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  have certain : (μ.pr fun x => f x ≤ f top) = 1 := μ.pr_eq_one fun x => greatest x (Finset.mem_univ x)
  obtain ⟨x₀, enough, least⟩ := (Finset.univ.filter fun x₀ => δ ≤ μ.pr fun x => f x ≤ f x₀).exists_min_image f
    ⟨top, by simpa [certain] using le_one⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at enough least
  refine ⟨f x₀, ?_, enough⟩
  by_cases below : ∃ x, f x < f x₀
  · obtain ⟨x₁, less, closest⟩ := (Finset.univ.filter fun x => f x < f x₀).exists_max_image f
      (below.imp fun x hx => by simpa using hx)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at less closest
    exact (μ.pr_mono closest).trans (not_le.1 fun h => not_le.2 less (least x₁ h)).le
  · exact (μ.pr_eq_zero fun x hx => below ⟨x, hx⟩).trans_le nonneg

end SearchToDecision
