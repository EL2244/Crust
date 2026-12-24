import DenseCNF.Matroids.Rank
import Shared.LinearAlgebra.RankNormalForm
import Shared.Probability.Basic
/-!
# A uniform solution of independent equations
-/
noncomputable section
namespace DenseCNF.WellSpread
open Finset
variable {E ι : Type} [AddCommGroup E] [Module 𝔽₂ E] [Finite E]

/-- A uniform point guesses the values of `d` independent forms with probability `2⁻ᵈ`. -/
theorem pr_unif_agree (X : Space E) (x : Point E) : (unif (Point E)).pr (Agree X x) = 1 / 2 ^ dim X := by
  obtain ⟨b, independent, spans⟩ := X.exists_linearIndependent_span_eq (d := dim X) rfl
  have uniform : law (fun (y : Point E) i => y (b i)) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' (fun (y : Point E) i => y (b i)) fun _ _ => rfl)
      fun w => (independent.exists_linearMap_apply_eq w).imp fun _ => funext
  have agree (y : Point E) : Agree X x y ↔ (fun i => y (b i)) = fun i => x (b i) := by
    conv_lhs => rw [← spans]
    simp [LinearMap.eqOn_span_iff, funext_iff, eq_comm]
  rw [Law.pr_congr _ agree, pr_unif_comp uniform (· = _), ← Law.mass_def, mass_unif]
  simp

/-- A uniform solution of independent equations guesses a space `Z` with probability at most `2⁻ᵈ`, where `d` is the
dimension that `Z` adds to the equations. -/
theorem exists_uniform_solution [Fintype ι] {v : ι → E} (independent : Fintype.card ι ≤ dim (spanOf v univ))
    (value : ι → 𝔽₂) : ∃ ν : Law (Point E), (∀ x ∈ ν.support, ∀ i, x (v i) = value i) ∧
      ∀ Z guess, ν.pr (Agree Z guess) ≤ 2 ^ Fintype.card ι / 2 ^ dim (Z ⊔ spanOf v univ) := by
  have full := independent.antisymm (dim_spanOf_le v univ)
  obtain ⟨x₀, solves⟩ := (linearIndependent_iff_card_eq_finrank_span (R := 𝔽₂) (b := v) |>.2
    (by rwa [spanOf, coe_univ, Set.image_univ] at full)).exists_linearMap_apply_eq value
  have possible : 0 < (unif (Point E)).pr (Agree (spanOf v univ) x₀) := by rw [pr_unif_agree]; simp
  refine ⟨(unif (Point E)).cond (Agree (spanOf v univ) x₀), fun x hx i => ?_, fun Z guess => ?_⟩
  · exact (((Law.mem_support_cond possible).1 hx).2 (mem_spanOf v (mem_univ i))).symm.trans (solves i)
  rw [Law.pr_cond possible, pr_unif_agree, ← full, div_div_eq_mul_div, div_one, mul_comm, div_eq_mul_one_div (2 ^ _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases both : ∃ x, Agree (spanOf v univ) x₀ x ∧ Agree Z guess x
  · obtain ⟨x, h, h'⟩ := both
    rw [← pr_unif_agree _ x]
    exact Law.pr_mono _ fun y hy => LinearMap.eqOn_sup (h'.symm.trans hy.2) (h.symm.trans hy.1)
  · rw [Law.pr_eq_zero _ (not_exists.1 both)]; positivity

end DenseCNF.WellSpread
