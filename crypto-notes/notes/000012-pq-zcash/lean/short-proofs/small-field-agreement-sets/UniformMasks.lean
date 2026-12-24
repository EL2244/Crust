import PolyMultipliers.UniformProbability
/-! Masks: the linear map (f, f') ↦ (z f + z' f', values on T), with f and f' of degree below k, is onto the triples that meet the obvious relations. That the image of a uniform pair is uniform is not proved here. -/
open Polynomial Finset PolyMultLevels
open scoped Classical
namespace ShortAgreementSets
variable {K : Type} [Field K]

theorem masks {z z' : K[X]} (hc : IsCoprime z z') {d k : ℕ} (hz : z.degree = d) (hz' : z'.natDegree ≤ d)
    (T : Finset K) (hT : d + #T ≤ k) {g : K[X]} (hg : g.degree < (k + d : ℕ)) (a b : K → K)
    (h : ∀ x ∈ T, g.eval x = z.eval x * a x + z'.eval x * b x) : ∃ f f' : K[X], f.degree < k ∧
    f'.degree < k ∧ z * f + z' * f' = g ∧ ∀ x ∈ T, f.eval x = a x ∧ f'.eval x = b x := by
  obtain ⟨u, v, e⟩ := hc
  have z0 : z ≠ 0 := fun h => by simp [h] at hz
  have zd := natDegree_eq_of_degree_eq_some hz
  obtain ⟨f', h1, f, h2⟩ : ∃ f' : K[X], f'.degree < d ∧ ∃ f, z * f + z' * f' = g := ⟨g * v % z,
    hz ▸ degree_mod_lt _ z0, g * u + z' * (g * v / z), by
      linear_combination z' * EuclideanDomain.div_add_mod (g * v) z + g * e⟩
  have h3 : f.degree < k := by
    have := deg_sub_lt hg (deg_mul_lt hz' h1 (by omega))
    rw [← h2, add_sub_cancel_right, deg_lt_iff] at this
    rw [deg_lt_iff, or_iff_not_imp_left]
    intro f0
    have := this.resolve_left (mul_ne_zero z0 f0)
    rw [natDegree_mul z0 f0] at this
    omega
  obtain ⟨p, h4, h5⟩ : ∃ p : K[X], p.degree < #T ∧ ∀ x ∈ T, p.eval x =
      v.eval x * (a x - f.eval x) - u.eval x * (b x - f'.eval x) :=
    ⟨_, Lagrange.degree_interpolate_lt _ (Set.injOn_id _), fun x hx =>
      Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) hx⟩
  refine ⟨f + z' * p, f' - z * p, deg_add_lt h3 (deg_mul_lt hz' h4 (by omega)), deg_sub_lt
    (deg_lt_mono h1 (by omega)) (deg_mul_lt zd.le h4 (by omega)), by linear_combination h2, fun x hx => ?_⟩
  have e1 := congrArg (eval x) e
  have e2 := (congrArg (eval x) h2).trans (h x hx)
  simp only [eval_add, eval_mul, eval_sub, eval_one, h5 x hx] at e1 e2 ⊢
  exact ⟨by linear_combination (a x - f.eval x) * e1 + u.eval x * e2,
    by linear_combination (b x - f'.eval x) * e1 + v.eval x * e2⟩
#print axioms masks
end ShortAgreementSets
