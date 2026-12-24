import PlantedClique.Hardness.HardPattern.Matrices
import Shared.Probability.Concentration.Binomial

/-!
# Keeping only some of the points

A circuit can take points out of the clique without knowing where the clique is: it replaces their cells by fresh signs.
If it keeps each point with probability `γ`, then about a fraction `γ` of the clique is left, and on average the signed
count is multiplied by `γ ^ (v + 1)`.
-/

noncomputable section

namespace PlantedClique.Pattern

open CliqueToHypergraph Finset

variable {v m : ℕ} (H : Pattern v) {γ : ℝ}

/-- Keep the cells with both points in the sets `kept`, and replace the others by fresh signs. -/
def restrict (kept : PointSets v m) (z : H.Cell m → Bool) : Law (H.Cell m → Bool) :=
  signs fun q => H.cellsIn kept q * sgn (z q)

/-- This removes the other points from the clique. -/
theorem bind_restrict (K kept : PointSets v m) :
    (H.matrices K).bind (H.restrict kept) = H.matrices fun u => K u ∩ kept u := by
  refine (signs_bind_signs (H.abs_cellsIn_le kept) (H.abs_cellsIn_le K)).trans (congrArg signs (funext fun q => ?_))
  simp only [cellsIn, ite_zero_mul_ite_zero, mul_one, mem_inter, forall_and, and_comm]

/-- Each point of each node is kept with probability `γ`. -/
def thinning (v m : ℕ) (γ : ℝ) : Law (PointSets v m) := (randomSubset (Fin m) γ).iid _

/-- The mean of `F` on a thinned copy of the matrices `z`. -/
def thinned (γ : ℝ) (F : (H.Cell m → Bool) → ℝ) (z : H.Cell m → Bool) : ℝ :=
  (thinning v m γ).ex fun kept => (H.restrict kept z).ex F

/-- The number of points of `K` that are kept is binomial, so it obeys Chernoff's bounds. -/
theorem subPoisson_thinning (low : 0 ≤ γ) (high : γ ≤ 1) (K : Finset (Fin m)) (u : Fin (v + 1)) :
    (thinning v m γ).SubPoisson (fun kept => #(K ∩ kept u)) (#K * γ) := by
  intro t
  rw [thinning, Law.ex_pi_apply (fun _ => randomSubset (Fin m) γ) u fun kept => Real.exp (t * #(K ∩ kept))]
  simpa only [← randomSubset_map_card_inter low high K, Law.ex_map] using subPoisson_binomial low high #K t

/-- The term `i` of the count survives if all its `v + 1` points are kept, and otherwise has mean 0. -/
private theorem ex_term_restrict (hv : 1 ≤ v) (kept : PointSets v m) (z : H.Cell m → Bool) (i : Fin (v + 1) → Fin m) :
    ((H.restrict kept z).ex fun y => ∏ e, sgn (y (e, fun d => i (H.ends e d))))
      = (if ∀ u, i u ∈ kept u then 1 else 0) * ∏ e, sgn (z (e, fun d => i (H.ends e d))) := by
  let cell (e : H.edges) : H.Cell m := (e, fun d => i (H.ends e d))
  have distinct : Function.Injective cell := fun _ _ same => congrArg Prod.fst same
  have mean (q) : (randomSign (H.cellsIn kept q * sgn (z q))).ex sgn = H.cellsIn kept q * sgn (z q) := by
    rw [ex_randomSign_sgn, clip_of_abs_le (by simpa [abs_mul] using H.abs_cellsIn_le kept q)]
  -- Every node lies on an edge.
  have all : (∀ e d, i (H.ends e d) ∈ kept (H.ends e d)) ↔ ∀ u, i u ∈ kept u :=
    ⟨fun h u => let ⟨e, d, same⟩ := H.exists_ends_eq hv u; same ▸ h e d, fun h _ _ => h _⟩
  calc _ = ((H.restrict kept z).map fun y e => y (cell e)).ex fun s => ∏ e, sgn (s e) := rfl
    _ = ∏ e, H.cellsIn kept (cell e) * sgn (z (cell e)) := by
        rw [restrict, signs_map_comp _ distinct, signs, Law.ex_pi_prod _ fun _ => sgn]
        simp only [mean]
    _ = _ := by simp only [prod_mul_distrib, cell, cellsIn, prod_boole, mem_univ, forall_const, all]

/-- On average, thinning multiplies the signed count by `γ ^ (v + 1)`. -/
theorem thinned_signedSum (hv : 1 ≤ v) (low : 0 ≤ γ) (high : γ ≤ 1) (z : H.Cell m → Bool) :
    H.thinned γ (signedSum H.ends) z = γ ^ (v + 1) * signedSum H.ends z := by
  have survives (i : Fin (v + 1) → Fin m) : ((thinning v m γ).pr fun kept => ∀ u, i u ∈ kept u) = γ ^ (v + 1) := by
    have one (j : Fin m) : (randomSubset (Fin m) γ).pr (j ∈ ·) = γ := pr_randomSubset_mem low high j
    rw [thinning, Law.pr_pi_forall _ fun u kept => i u ∈ kept]
    simp only [one, Fin.prod_const]
  unfold thinned signedSum placementSum
  simp only [Law.ex_div_const, Law.ex_sum, H.ex_term_restrict hv, Law.ex_mul_const, ← Law.pr_eq, survives]
  rw [← mul_sum, mul_div_assoc]

end PlantedClique.Pattern
