import RelationGap.Background.Homology.AcyclicModels

/-!
# Barycentric subdivision

Subdividing a cycle does not change its homology class, and after enough subdivisions each simplex lies in one member of a
given open cover. This is Proposition 2.21 of Hatcher's *Algebraic Topology*.
-/

noncomputable section

open Set Filter Topology
open Finsupp (single)
open stdSimplex (barycenter)

namespace RelationGap

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] {k m n : ℕ} {A B : Set X}

/-- The subdivided simplex is the cone from the barycentre on the subdivided boundary. -/
def Δ.subdivided : (n : ℕ) → Chain (Δ n) n
  | 0 => Δ.self 0
  | n + 1 => cone barycenter (substitute (Δ.subdivided n) (boundary (Δ.self (n + 1))))

theorem Δ.subdivided_mem_affineChains (n : ℕ) : Δ.subdivided n ∈ affineChains _ n := by
  cases n
  exacts [Δ.self_mem_affineChains, cone_mem_affineChains _ _]

theorem Δ.boundary_subdivided (n : ℕ) :
    boundary (Δ.subdivided (n + 1)) = substitute (Δ.subdivided n) (boundary (Δ.self (n + 1))) := by
  induction n with
  | zero => exact boundary_cone_zero _ (by rw [Δ.subdivided, substitute_self, augmentation_boundary])
  | succ n ih =>
    refine boundary_cone _ (substitute_mem_affineChains (Δ.subdivided_mem_affineChains _)
      (boundary_mem_affineChains Δ.self_mem_affineChains)) ?_
    rw [boundary_substitute ih, boundary_boundary, map_zero]

/-- The k-fold barycentric subdivision. -/
def subdivide : ℕ → Chain X n →ₗ[ℤ] Chain X n
  | 0 => .id
  | k + 1 => substitute (Δ.subdivided n) ∘ₗ subdivide k

theorem subdivide_succ (z : Chain X n) : subdivide (k + 1) z = substitute (Δ.subdivided n) (subdivide k z) := rfl

theorem boundary_subdivide (z : Chain X (n + 1)) : boundary (subdivide k z) = subdivide k (boundary z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [subdivide_succ, boundary_substitute (Δ.boundary_subdivided n), ih, subdivide_succ]

theorem map_subdivide (f : C(X, Y)) (z : Chain X n) : Chain.map f (subdivide k z) = subdivide k (Chain.map f z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [subdivide_succ, map_substitute, ih, subdivide_succ]

theorem subdivide_mem_chainsIn (k : ℕ) {z : Chain X n} (hz : z ∈ chainsIn A n) : subdivide k z ∈ chainsIn A n := by
  induction k with
  | zero => exact hz
  | succ k ih => exact substitute_mem_chainsIn _ ih

theorem subdivide_mem_relCycles (k : ℕ) {z : Chain X n} (hz : z ∈ relCycles B A n) : subdivide k z ∈ relCycles B A n := by
  cases n
  · exact subdivide_mem_chainsIn k hz
  · exact mem_relCycles_succ.2 ⟨subdivide_mem_chainsIn k hz.1, boundary_subdivide z ▸ subdivide_mem_chainsIn k hz.2⟩

theorem subdivide_homologous (k : ℕ) {z : Chain X n} (hz : z ∈ relCycles B A n) :
    subdivide k z - z ∈ relBoundaries B A n := by
  induction k with
  | zero => simp [subdivide]
  | succ k ih =>
    have : Chain.map (.id X) (subdivide (k + 1) z) - Chain.map (.id X) (subdivide k z) ∈ relBoundaries B A n :=
      CuttingRule.ends_mem_relBoundaries ⟨Δ.subdivided, Δ.subdivided_mem_affineChains, rfl, Δ.boundary_subdivided⟩
        ⟨Prod.snd, continuous_snd⟩ (fun _ _ h => h) (fun _ _ h => h) (subdivide_mem_relCycles k hz)
    rw [Chain.map_id, Chain.map_id] at this
    exact mem_of_rearrange (add_mem this ih)

/-! ## The pieces become small -/

/-- The affine function on the simplex with values `u` at the vertices. -/
def Δ.interpolate (u : Fin (n + 1) → ℝ) (x : Δ n) : ℝ := ∑ i, x i * u i

theorem Δ.interpolate_affine (u : Fin (m + 1) → ℝ) (v : Fin (n + 1) → Δ m) (x : Δ n) :
    Δ.interpolate u (affine v x) = Δ.interpolate (fun i => Δ.interpolate u (v i)) x := by
  simp only [Δ.interpolate, Δ.coe_affine, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem Δ.abs_interpolate_sub_le {u : Fin (n + 1) → ℝ} {c d : ℝ} (h : ∀ i, |u i - c| ≤ d) (x : Δ n) :
    |Δ.interpolate u x - c| ≤ d := (convex_closedBall c d).sum_mem (fun i _ => x.2.1 i) x.2.2 fun i _ => h i

theorem Δ.interpolate_oscillation {u : Fin (n + 1) → ℝ} {d : ℝ} (h : ∀ i j, |u i - u j| ≤ d) (x y : Δ n) :
    |Δ.interpolate u x - Δ.interpolate u y| ≤ d :=
  Δ.abs_interpolate_sub_le (fun i => (abs_sub_comm _ _).trans_le (Δ.abs_interpolate_sub_le (h · i) y)) x

/-- The barycentre is within n/(n+1) diameters of every point. -/
theorem Δ.interpolate_barycentre {u : Fin (n + 1) → ℝ} {d θ : ℝ} (h : ∀ i j, |u i - u j| ≤ d) (hθ : n ≤ θ * (n + 1))
    (x : Δ n) : |Δ.interpolate u x - Δ.interpolate u barycenter| ≤ θ * d := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hd : 0 ≤ d := (abs_nonneg _).trans (h 0 0)
  refine Δ.abs_interpolate_sub_le (fun i => ?_) x
  have e : u i - Δ.interpolate u barycenter = (∑ j, (u i - u j)) / (n + 1) := by
    have weight (j : Fin (n + 1)) : (barycenter : Δ n) j = (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ := rfl
    simp only [Δ.interpolate, weight, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    field_simp
  rw [e, abs_div, abs_of_pos hn, div_le_iff₀ hn, Fin.sum_univ_succAbove _ i, sub_self, zero_add]
  calc _ ≤ ∑ _ : Fin n, d := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h _ _)
    _ = n * d := by simp
    _ ≤ θ * d * (n + 1) := by linarith [mul_le_mul_of_nonneg_right hθ hd]

/-- The simplex τ is affine, and every affine function varies on it by at most θ times as much as on the whole of Δⁿ. -/
def Shrunk (θ : ℝ) (τ : C(Δ k, Δ n)) : Prop :=
  ∃ v, τ = affine v ∧ ∀ (u : Fin (n + 1) → ℝ) (d : ℝ), (∀ i j, |u i - u j| ≤ d) →
    ∀ i j, |Δ.interpolate u (v i) - Δ.interpolate u (v j)| ≤ θ * d

theorem shrunk_affine (v : Fin (k + 1) → Δ n) : Shrunk 1 (affine v) :=
  ⟨v, rfl, fun _ d h _ _ => (one_mul d).symm ▸ Δ.interpolate_oscillation h _ _⟩

theorem Shrunk.dist_le {θ : ℝ} {τ : C(Δ k, Δ n)} (h : Shrunk θ τ) (x y : Δ k) : dist (τ x) (τ y) ≤ θ := by
  obtain ⟨v, rfl, h⟩ := h
  have coordinate (j : Fin (n + 1)) : |affine v x j - affine v y j| ≤ θ := by
    have := Δ.interpolate_oscillation (h (vertex j) 1 fun a b => by simp only [vertex_apply]; split_ifs <;> simp) x y
    simpa [Δ.interpolate, Δ.coe_affine] using this
  exact (dist_pi_le_iff ((abs_nonneg _).trans (coordinate 0))).2 coordinate

theorem substitute_shrunk {θ θ' : ℝ} {z : Chain (Δ m) n} {c : Chain (Δ n) k} (hz : z ∈ spanned (Shrunk θ))
    (hc : c ∈ spanned (Shrunk θ')) : substitute c z ∈ spanned (Shrunk (θ * θ')) := by
  refine apply_mem_of_spanned _ hz ?_
  rintro _ ⟨v, rfl, hv⟩
  rw [substitute_single]
  refine map_mem_spanned hc ?_
  rintro _ ⟨w, rfl, hw⟩
  refine ⟨_, affine_comp_affine v w, fun u d h i j => ?_⟩
  rw [Δ.interpolate_affine, Δ.interpolate_affine]
  exact (hw _ _ (hv u d h) i j).trans_eq (by ring)

theorem shrunk_of_affine {z : Chain (Δ n) k} (hz : z ∈ affineChains _ k) : z ∈ spanned (Shrunk 1) :=
  spanned_mono (fun _ ⟨v, h⟩ => h ▸ shrunk_affine v) hz

/-- One subdivision shrinks the n-simplex by the factor n/(n+1). -/
theorem Δ.subdivided_shrunk {θ : ℝ} (hθ : n ≤ θ * (n + 1)) (h₁ : θ ≤ 1) : Δ.subdivided n ∈ spanned (Shrunk θ) := by
  induction n with
  | zero =>
    refine single_mem_spanned ⟨vertex, affine_vertex_eq_id.symm, fun u d h i j => ?_⟩
    exact Subsingleton.elim barycenter (vertex j) ▸ Δ.interpolate_barycentre h hθ _
  | succ n ih =>
    have faces := substitute_shrunk (shrunk_of_affine (boundary_mem_affineChains (Δ.self_mem_affineChains (n := n + 1))))
      (ih (by push_cast at hθ; linarith))
    refine apply_mem_of_spanned (cone _) faces ?_
    rintro _ ⟨v, rfl, hv⟩
    rw [cone_single]
    refine single_mem_spanned ⟨_, rfl, fun u d h i j => ?_⟩
    cases j using Fin.cases with
    | zero => exact Δ.interpolate_barycentre h hθ _
    | succ j =>
      cases i using Fin.cases with
      | zero => exact (abs_sub_comm _ _).trans_le (Δ.interpolate_barycentre h hθ _)
      | succ i => simpa using hv u d h i j

/-- The chains each of whose simplices lies in one of the sets `U i`. -/
def smallChains (U : ι → Set X) (n : ℕ) : Submodule ℤ (Chain X n) := spanned fun σ => ∃ i, ∀ x, σ x ∈ U i

/-- Repeated subdivision makes any chain small. -/
theorem eventually_small {U : ι → Set X} (hU : ∀ x, ∃ i, U i ∈ 𝓝 x) (z : Chain X n) :
    ∀ᶠ k in atTop, subdivide k z ∈ smallChains U n := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hθ : (n / (n + 1) : ℝ) < 1 := (div_lt_one hn).2 (lt_add_one _)
  have shrunk (k : ℕ) : subdivide k (Δ.self n) ∈ spanned (Shrunk ((n / (n + 1)) ^ k)) := by
    induction k with
    | zero => rw [pow_zero]; exact shrunk_of_affine Δ.self_mem_affineChains
    | succ k ih =>
      rw [pow_succ]
      exact substitute_shrunk ih (Δ.subdivided_shrunk (div_mul_cancel₀ _ hn.ne').ge hθ.le)
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h h' => filter_upwards [h, h'] with k h h' using map_add (subdivide k) z z' ▸ add_mem h h'
  | single σ m =>
    obtain ⟨δ, hδ, lebesgue⟩ := lebesgue_number_lemma_of_metric (c := fun i => σ ⁻¹' interior (U i)) isCompact_univ
      (fun _ => isOpen_interior.preimage σ.continuous) fun x _ => by simpa [mem_interior_iff_mem_nhds] using hU (σ x)
    have limit := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hθ
    filter_upwards [limit.eventually (eventually_lt_nhds hδ)] with k hk
    rw [← Finsupp.smul_single_one, map_smul, ← Δ.map_self, ← map_subdivide]
    exact Submodule.smul_mem _ _ <| map_mem_spanned (shrunk k) fun τ hτ =>
      (lebesgue (τ (vertex 0)) trivial).imp fun _ h x => interior_subset (h ((hτ.dist_le x _).trans_lt hk))

end RelationGap
