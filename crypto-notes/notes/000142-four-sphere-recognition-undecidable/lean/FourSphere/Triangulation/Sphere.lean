import FourSphere.Triangulation.Realization

/-!
# The boundary of a simplex is a PL manifold

The open star of a vertex is projected along the axis through that vertex.
-/
noncomputable section

namespace FourSphere

open Set Metric SimplicialComplex

variable {n : ℕ}

/-- The standard `n`-sphere as a subset of `ℝⁿ⁺²`: the barycentric coordinates of which one is zero. -/
def sphereModel (n : ℕ) : Set (R (n + 2)) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ i, x i = 0}

theorem verticesBelow_simplexBoundary : (simplexBoundary n).VerticesBelow (n + 1) :=
  fun _ h => Finset.mem_powerset.1 (Finset.mem_filter.1 h).1

theorem model_simplexBoundary : (simplexBoundary (n + 1)).model (n + 2) = sphereModel n := by
  refine Set.ext fun x => and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨σ, zero⟩ => ?_, fun ⟨i, zero⟩ => ?_⟩
  · obtain ⟨v, hv, no⟩ := Finset.not_subset.1 fun sub : Finset.range (n + 2) ⊆ σ.1 => by
      simpa using (Finset.card_le_card sub).trans (Finset.mem_filter.1 σ.2).2
    exact ⟨⟨v, Finset.mem_range.1 hv⟩, zero _ no⟩
  · refine ⟨⟨(Finset.range (n + 2)).erase i, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.erase_subset _ _), ?_⟩⟩,
      fun j no => ?_⟩
    · simp [Finset.card_erase_of_mem (Finset.mem_range.2 i.2)]
    · rwa [show j = i from Fin.ext (by simpa using no)]

theorem isCompact_sphereModel : IsCompact (sphereModel n) := model_simplexBoundary ▸ isCompact_model

theorem isPLHomeomorphism_sphereModel : IsPLHomeomorphism pad (sphereModel n) (standardSphere n) :=
  model_simplexBoundary ▸ verticesBelow_simplexBoundary.isPLHomeomorphism_pad

/-- The point of the boundary of the positive orthant that differs from `(0, y)` by a multiple of `(1, …, 1)`. -/
def toOrthant (y : R n) : R (n + 1) := fun j => (Fin.cons 0 y : R (n + 1)) j + ‖fun i => min (y i) 0‖

theorem toOrthant_nonneg (y : R n) : ∀ j, 0 ≤ toOrthant y j := Fin.cases (by simp [toOrthant]) fun i => by
  have : |min (y i) 0| ≤ _ := norm_le_pi_norm (fun i => min (y i) 0) i
  simp only [toOrthant, Fin.cons_succ]
  linarith [neg_abs_le (min (y i) 0), min_le_left (y i) 0]

theorem exists_toOrthant_eq_zero (y : R n) : ∃ j, toOrthant y j = 0 := by
  obtain ⟨j, -, least⟩ := Finset.univ.exists_min_image (Fin.cons 0 y : R (n + 1)) ⟨0, Finset.mem_univ _⟩
  have zero : (Fin.cons 0 y : R (n + 1)) j ≤ 0 := least 0 (Finset.mem_univ _)
  have : ‖fun i => min (y i) 0‖ ≤ -(Fin.cons 0 y : R (n + 1)) j := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (min_le_right ..)]
    exact neg_le_neg (le_min (least i.succ (Finset.mem_univ _)) zero)
  exact ⟨j, le_antisymm (by unfold toOrthant; linarith) (toOrthant_nonneg y j)⟩

theorem toOrthant_differences {w : R (n + 1)} (nonneg : ∀ j, 0 ≤ w j) {k : Fin (n + 1)} (zero : w k = 0) :
    toOrthant (fun i => w i.succ - w 0) = w := by
  obtain ⟨c, eq⟩ : ∃ c, ∀ j, toOrthant (fun i => w i.succ - w 0) j = w j + c :=
    ⟨‖fun i : Fin n => min (w i.succ - w 0) 0‖ - w 0,
      Fin.cases (by simp [toOrthant]) fun i => by simp [toOrthant]; ring⟩
  obtain ⟨l, hl⟩ := exists_toOrthant_eq_zero fun i => w i.succ - w 0
  have := toOrthant_nonneg (fun i => w i.succ - w 0) k
  exact funext fun j => by linarith [eq j, eq k, eq l, nonneg l]

theorem continuous_toOrthant : Continuous (toOrthant (n := n)) :=
  continuous_pi (Fin.cases (by simp only [toOrthant, Fin.cons_zero]; fun_prop) fun i => by
    simp only [toOrthant, Fin.cons_succ]; fun_prop)

/-- Every point of the sphere lies in an open set that is embedded with rational data. -/
theorem sphereModel_exists_emb {x : R (n + 2)} (hx : x ∈ sphereModel n) : ∃ (U : Set (R n)) (ψ : R n → R (n + 2)),
    IsSemilinear U ∧ IsOpen U ∧ IsPLEmb ψ U (sphereModel n) ∧ x ∈ ψ '' U := by
  obtain ⟨k, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.2.1.trans_ne one_ne_zero)
  obtain ⟨π, rfl⟩ : ∃ π : Equiv.Perm (Fin (n + 2)), π 0 = k := ⟨Equiv.swap 0 k, by simp⟩
  let ψ (y : R n) : R (n + 2) := fun j => weights (toOrthant y) (π.symm j)
  let g (x : R (n + 2)) : R n := fun i => x (π i.succ.succ) - x (π (Fin.succ 0))
  have cont (j) : Continuous fun y : R n => weights (toOrthant y) j :=
    (continuous_apply j).comp (continuous_weights.comp continuous_toOrthant)
  have right (x) (hx : x ∈ {x | 0 < x (π 0)} ∩ sphereModel n) : ψ (g x) = x := by
    obtain ⟨pos, nonneg, one, l, zero⟩ := hx
    obtain ⟨l, rfl⟩ := π.surjective l
    cases l using Fin.cases with
    | zero => exact (pos.ne' zero).elim
    | succ l =>
      simp only [ψ, g, toOrthant_differences (w := fun j => x (π j.succ)) (fun _ => nonneg _) zero,
        weights_tail (x := fun j => x (π j)) ((Equiv.sum_comp π x).trans one), Equiv.apply_symm_apply]
  have back : MapsTo g ({x | 0 < x (π 0)} ∩ sphereModel n) {y | 0 < ψ y (π 0)} := fun x hx => by
    rw [mem_ofPred_eq, right x hx]; exact hx.1
  have mem : x ∈ {x | 0 < x (π 0)} ∩ sphereModel n := ⟨(hx.1 _).lt_of_ne' ne, hx⟩
  refine ⟨{y | 0 < ψ y (π 0)}, ψ, by semilinear, isOpen_lt continuous_const (cont _), ⟨?_, by semilinear⟩,
    g x, back mem, right x mem⟩
  refine .of_inverse (g := g) (B := {x | 0 < x (π 0)} ∩ sphereModel n)
    (continuous_pi fun j => cont _).continuousOn (Continuous.continuousOn (by unfold g; fun_prop))
    (fun y hy => ⟨hy, ?_, (Equiv.sum_comp π.symm _).trans (sum_weights _), ?_⟩) back (fun y _ => ?_) right
    ⟨_, isOpen_lt continuous_const (continuous_apply _), rfl⟩
  · exact π.surjective.forall.2 (Fin.cases (le_of_lt hy) fun j => by simpa [ψ, weights] using toOrthant_nonneg y j)
  · obtain ⟨j, zero⟩ := exists_toOrthant_eq_zero y
    exact ⟨π j.succ, by simpa [ψ, weights] using zero⟩
  · simp only [g, ψ, Equiv.symm_apply_apply, weights, Fin.cons_succ, toOrthant, Fin.cons_zero, zero_add,
      add_sub_cancel_right]

theorem isPLManifold_sphereModel : IsPLManifold n (sphereModel n) := fun x hx => by
  obtain ⟨U, ψ, hU, isOpen, emb, c, hc, rfl⟩ := sphereModel_exists_emb hx
  obtain ⟨χ, chart, rfl⟩ := isPLManifold_of_isOpen isOpen c hc
  exact ⟨_, emb.isChart hU chart, rfl⟩

/-- **The standard sphere is a PL manifold.** -/
theorem isPLManifold_standardSphere (n : ℕ) : IsPLManifold n (standardSphere n) :=
  PLHomeomorphic.isPLManifold ⟨_, isPLHomeomorphism_sphereModel⟩ (.of_coords _) (isFiniteDimensional _)
    isPLManifold_sphereModel

theorem sphereModel_exists_ball (n : ℕ) : ∃ χ : R n → R (n + 2), IsPLEmb χ (ball 0 1) (sphereModel n) := by
  obtain ⟨U, ψ, hU, isOpen, emb, c, hc, -⟩ := sphereModel_exists_emb (x := weights (0 : R (n + 1)))
    ⟨Fin.cases (by simp [weights]) fun _ => le_rfl, sum_weights _, Fin.succ 0, rfl⟩
  exact emb.exists_ball hU isOpen ⟨c, hc⟩

end FourSphere
