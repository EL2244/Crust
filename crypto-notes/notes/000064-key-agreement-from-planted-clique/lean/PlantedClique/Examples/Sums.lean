import PlantedClique.TensorPca.HardNetwork.Gaussians
import PlantedClique.Patterns

/-!
# Tests of the definitions of hard sums

Signed counts and contractions have mean square 1, so their correlations are not small merely because they are small
themselves. The simplest pattern is not even 2-hard. Networks exist, and the integral in `Network.IsHard` is a true one.
-/

noncomputable section

namespace PlantedClique.Examples

open Complexity Finset MeasureTheory

variable {v k m : ℕ}

/-! ## Signed counts -/

/-- Different entries of a matrix of uniform signs are uncorrelated. -/
theorem ex_entry_mul (i j i' j' : Fin m) : ((unif (Fin m → Fin m → Bool)).ex fun z => sign (z i j) * sign (z i' j'))
    = if i = i' ∧ j = j' then 1 else 0 := by
  split_ifs with same
  · obtain ⟨rfl, rfl⟩ := same
    simp only [show ∀ b, sign b * sign b = 1 from CliqueToHypergraph.sgn_mul_self, Law.ex_const]
  have flip : Function.Involutive fun (z : Fin m → Fin m → Bool) a b => if a = i' ∧ b = j' then !z a b else z a b :=
    fun z => funext₂ fun a b => by dsimp only; split_ifs <;> simp
  have negated (b : Bool) : sign (!b) = -sign b := CliqueToHypergraph.sgn_not b
  have := ex_unif_comp (law_bijective flip.bijective) fun z => sign (z i j) * sign (z i' j')
  simp only [ite_eq_right same, and_self, ite_true, negated, mul_neg, Law.ex_neg] at this
  linarith

/-- A signed count of uniform signs has mean square 1. -/
theorem count_mean_square (H : Pattern v) (hv : 1 ≤ v) (hm : 1 ≤ m) :
    ((unif (H.edges → Fin m → Fin m → Bool)).ex fun z => (H.count fun e i j => sign (z e i j)) ^ 2) = 1 := by
  -- Every node lies on an edge, so different terms differ in some entry.
  have terms (i i' : Fin (v + 1) → Fin m) : ((unif (H.edges → Fin m → Fin m → Bool)).ex fun z =>
      ∏ e : H.edges, sign (z e (i e.1.1) (i e.1.2)) * sign (z e (i' e.1.1) (i' e.1.2))) = if i = i' then 1 else 0 := by
    rw [ex_unif_prod fun (e : H.edges) (z : Fin m → Fin m → Bool) =>
      sign (z (i e.1.1) (i e.1.2)) * sign (z (i' e.1.1) (i' e.1.2))]
    simp only [ex_entry_mul]
    split_ifs with same
    · simp [same]
    obtain ⟨u, differ⟩ := Function.ne_iff.1 same
    by_cases center : u = 0
    · exact prod_eq_zero (mem_univ ⟨_, H.star (Fin.last v) (Fin.ne_of_val_ne (by simp; omega))⟩)
        (ite_eq_right fun same => differ (center ▸ same.1))
    · exact prod_eq_zero (mem_univ ⟨_, H.star u center⟩) (ite_eq_right fun same => differ same.2)
  simp only [Pattern.count, div_pow, Law.ex_div_const]
  rw [Real.sq_sqrt (by positivity), div_eq_one_iff_eq (by positivity)]
  simp only [sq, sum_mul_sum, ← prod_mul_distrib, Law.ex_sum, terms]
  simp

/-- A single edge is not 2-hard: any one entry has correlation `1 / m` with its count. -/
theorem edge_is_not_hard (H : Pattern 1) (hm : 2 ≤ m) : ¬H.IsHard 2 m := fun hard => by
  let e : H.edges := ⟨(0, 1), H.star 1 (by decide)⟩
  let o : Fin m := ⟨0, by omega⟩
  have two : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have only (φ : H.edges → ℝ) : ∏ e', φ e' = φ e := Fintype.prod_eq_single e fun e' other =>
    absurd (Subtype.ext ((by decide : ∀ a b : Fin 2, a < b → (a, b) = (0, 1)) _ _ (H.increasing _ e'.2))) other
  -- The entry `(o, o)` is correlated with exactly one term of the count.
  have term (i : Fin 2 → Fin m) : ((unif (H.edges → Fin m → Fin m → Bool)).ex fun z =>
      sign (z e o o) * sign (z e (i e.1.1) (i e.1.2))) = if (fun _ => o) = i then 1 else 0 := by
    rw [unif_fun, Law.ex_pi_apply (fun _ => unif (Fin m → Fin m → Bool)) e
      fun z => sign (z o o) * sign (z (i e.1.1) (i e.1.2)), ex_entry_mul]
    exact if_congr (by simp [funext_iff, Fin.forall_fin_two, e]) rfl rfl
  have bound := hard (fun z => z e o o) ((IsProj.apply o).comp ((IsProj.apply o).comp (.apply e))).hasCirc
  simp only [Pattern.count, only, ← mul_div_assoc, mul_sum, Law.ex_div_const, Law.ex_sum, term] at bound
  rw [sum_ite_eq, ite_eq_left (mem_univ _), Real.sqrt_sq (by positivity), abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)] at bound
  nlinarith only [bound, two]

/-! ## Contractions -/

/-- The complete graph on four nodes is a network. -/
def tetrahedron : Network 4 where
  next := finRotate 4
  mate u := u + 2
  cycle := by decide
  involutive u := by revert u; decide
  mate_ne := by decide

/-- The correlation of a test with a contraction is the integral of an integrable function. -/
theorem correlation_is_integrable (H : Network k) {S : ℕ} {f : (Fin k × Triple m → ℝ) → ℝ}
    (circ : HasRealCirc (fun z (_ : Unit) => f z) S) (bounded : ∀ z, |f z| ≤ 1) :
    Integrable (fun z => f z * H.contraction z) (stdGaussian _) :=
  H.integrable_mul_contraction (circ.measurable.eval (a := ())) bounded

/-- The terms of a contraction are orthonormal, because different terms differ in the entry of some node. -/
theorem integral_term_mul (H : Network k) (i i' : H.Edge → Fin m) :
    ∫ z, ∏ u, z (u, fun d => i (H.edge u d)) * z (u, fun d => i' (H.edge u d)) ∂stdGaussian (Fin k × Triple m)
      = if i = i' then 1 else 0 := by
  -- The tensors of different nodes are independent.
  rw [stdGaussian, ← Measure.pi_map_uncurry, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  refine (integral_fintype_prod_eq_prod (μ := fun _ : Fin k => stdGaussian (Triple m))
    fun u z => z (fun d => i (H.edge u d)) * z fun d => i' (H.edge u d)).trans ?_
  simp only [integral_apply_mul_stdGaussian]
  split_ifs with same
  · simp [same]
  obtain ⟨e, differ⟩ := Function.ne_iff.1 same
  obtain ⟨u, d, rfl⟩ := H.exists_leg e
  exact prod_eq_zero (mem_univ u) (ite_eq_right fun same => differ (congrFun same d))

/-- So a contraction of Gaussian tensors has mean square 1. -/
theorem contraction_mean_square (H : Network k) (hm : 1 ≤ m) :
    ∫ z, H.contraction (m := m) z ^ 2 ∂stdGaussian _ = 1 := by
  have integrable (c c' : Fin k → Triple m) :
      Integrable (fun z : Fin k × Triple m → ℝ => ∏ u, z (u, c u) * z (u, c' u)) (stdGaussian _) := by
    integrable_by_growth
  simp only [H.contraction_eq, div_pow, integral_div]
  rw [pow_right_comm, Real.sq_sqrt m.cast_nonneg, div_eq_one_iff_eq (by positivity)]
  simp only [placementSum, sq, sum_mul_sum, ← prod_mul_distrib]
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable _ _,
    sum_congr rfl fun _ _ => integral_finsetSum _ fun _ _ => integrable _ _]
  simp [integral_term_mul]

end PlantedClique.Examples
