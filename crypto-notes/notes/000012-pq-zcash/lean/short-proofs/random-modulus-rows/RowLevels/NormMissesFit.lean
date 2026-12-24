import ProjectedQuotients.GeneralSampleNames
/-! Names.fit with m ≥ r₀ for the norm plus the misses. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_or_le Pr_count Pr_nonneg)
variable {B W ι Ω : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] [Fintype Ω] {d n s As r : ℕ} {x : ι → B}
  {U : ι → W → B} {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}
theorem fit_m {r₀ c' m : ℕ} (hm : r₀ ≤ m) {O : Finset W} {a b : ℝ} (h : Names d x U ψ s As r r₀ c' O a b)
    (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (hc' : 2 ≤ c') (hgap : ∀ o, Gap B (R o) 2) :
    NamesFit d x U ψ s As r m r₀ c' O a (b + wt (Fintype.card B) n s 0 (m + 1)) := by
  have hQ := Q_gt (B := B)
  refine (Pr_mono fun o => mt fun h v => (h v).imp fun φs h => ⟨h.1, fun R' _ _ _ _ _ g ψ' v' => ?_⟩).trans h
  have hM : Gap B (R o × R') 2 := (hgap o).prod (g.mono hc')
  have k : Pr (fun γ : (R o × R') × (O → B) →ₗ[B] Fin s → B => ∃ φ ∈ φs, (nrm d φ ≤ r₀ ∧ m + 1 ≤ n) ∧
      ∃ S, Wh d x U O (fun i => (ψ o i, ψ' i)) (v, v') As φ S ∧ m + 1 - nrm d φ ≤ #{p ∈ S | ¬ Fits x U φ p} ∧
        ∀ a ∈ IS d x U O (fun i => (ψ o i, ψ' i)) (v, v') S, γ a = 0) ≤ wt (Fintype.card B) n s 0 (m + 1) := by
    by_cases h' : ∃ φ ∈ φs, nrm d φ ≤ r₀ ∧ m + 1 ≤ n
    swap
    · rw [Pr_false fun γ ⟨φ, b1, b2, _⟩ => h' ⟨φ, b1, b2⟩]; exact wt_nonneg ..
    obtain ⟨φ, rfl, b2, b3⟩ := h'
    refine (Pr_mono ?_).trans ((Pr_whole (x := x) (U := U) (O := O) (ψ := fun i => (ψ o i, ψ' i)) (v := (v, v'))
      hM hn (show d ≤ As by omega) (h.1 φ rfl).1 (m + 1 - nrm d φ)).trans ?_)
    · rintro γ ⟨φ', ⟨⟩, -, b⟩; exact b
    refine (div_le_self (wt_nonneg ..) (one_le_pow₀ hQ.le)).trans ?_
    have h0 : 0 < w0 (Fintype.card B) n s := Real.exp_pos _
    rw [wt, wt, show nrm d φ + (m + 1 - nrm d φ) = 0 + (m + 1) by omega]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (pow_fact_mono _ (by omega) b3) h0.le
  refine (Pr_mono fun γ => not_imp_comm.1 fun hγ g' S s1 s2 s3 => ?_).trans
    ((Pr_or_le _ _).trans (add_le_add (h.2 R' g ψ' v') k))
  obtain ⟨φ, f1, ⟨f2, f3⟩, f4, f5⟩ := not_not.1 (not_or.1 hγ).1 g' S s1 s2 s3
  have := (card_le_univ S).trans hn
  exact ⟨φ, f1, ⟨f2, not_lt.1 fun h' => hγ (.inr ⟨φ, f1, ⟨f2, by omega⟩, S, ⟨s1, s2, f5⟩, by omega,
    (agrees_iff hM s1 (by omega) γ).1 ⟨g', s3⟩⟩)⟩, f4, f5⟩
end ProjQuotientTest
