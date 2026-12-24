import Lueck.Topology.Subdivision

/-!
# Small chains

The homology of a space can be computed from the singular simplices that lie in a single set of an open cover (Hatcher,
*Algebraic Topology*, Proposition 2.21), because repeated subdivision makes every simplex that small.
-/

noncomputable section

open Filter Finsupp

namespace Lueck

open DeltaSet singular

variable (k : Type) [Field k] {X ι : Type} [TopologicalSpace X] (U : ι → Set X) {n r : ℕ}

/-- The singular simplices that lie in one of the sets `U i`. -/
@[reducible] def small : DeltaSet where
  Simplex n := {σ : C(Δ n, X) // ∃ i, ∀ t, σ t ∈ U i}
  face i σ := ⟨(singular X).face i σ.1, σ.2.imp fun _ h _ => h _⟩
  face_face σ h := Subtype.ext ((singular X).face_face σ.1 h)

/-- The singular chains that consist of such simplices. -/
abbrev smallChains (n : ℕ) : Submodule k (C(Δ n, X) →₀ k) := supported k k {σ | ∃ i, ∀ t, σ t ∈ U i}

/-- The simplex is small on every ball whose radius is what `r` subdivisions leave of its diameter. -/
def SmallAfter (r : ℕ) (σ : C(Δ n, X)) : Prop :=
  ∀ s : Δ n, ∃ i, ∀ t : Δ n, ∑ a, |s a - t a| ≤ 2 * (n / (n + 1) : ℝ) ^ r → σ t ∈ U i

variable {k U} {c : C(Δ n, X) →₀ k}

theorem SmallAfter.small {σ : C(Δ n, X)} (h : SmallAfter U 0 σ) : ∃ i, ∀ t, σ t ∈ U i := by
  obtain ⟨s⟩ : Nonempty (Δ n) := inferInstance
  refine (h s).imp fun i inside t => inside t ((Finset.sum_le_sum fun a _ => abs_sub _ _).trans_eq ?_)
  simp [abs_of_nonneg, Finset.sum_add_distrib, one_add_one_eq_two]

theorem subdivision_mem (h : c ∈ supported k k {σ | SmallAfter U (r + 1) σ}) :
    deform (prism k X) n c ∈ supported k k {σ | SmallAfter U r σ} := by
  refine map_mem_of_supported _ h fun σ hσ => ?_
  rw [subdivision_single]
  refine map_mem_of_supported _ (straight.subdivision_mem _) fun w ⟨j, close⟩ => ?_
  rw [Hom.chains_single]
  refine single_mem_supported _ _ fun s => (hσ (affine w s)).imp fun i inside t near =>
    inside _ ((affine_shrinks close s t).trans ?_)
  rw [pow_succ, ← mul_assoc]
  gcongr

theorem prism_mem (h : c ∈ smallChains k U n) : prism k X n c ∈ smallChains k U (n + 1) := by
  refine map_mem_of_supported _ h fun σ ⟨i, inside⟩ => ?_
  rw [prism, linearCombination_single, one_smul]
  refine map_mem_of_supported _ (mem_supported_support _ _) fun w _ => ?_
  rw [Hom.chains_single]
  exact single_mem_supported _ _ ⟨i, fun _ => inside _⟩

theorem boundary_mem {c : C(Δ (n + 1), X) →₀ k} (h : c ∈ smallChains k U (n + 1)) :
    (singular X).boundary k n c ∈ smallChains k U n := by
  refine map_mem_of_supported _ h fun σ ⟨i, inside⟩ => ?_
  rw [boundary_single]
  exact sum_mem fun _ _ => Submodule.smul_mem _ _ (single_mem_supported _ _ ⟨i, fun _ => inside _⟩)

variable (isOpen : ∀ i, IsOpen (U i)) (covers : ∀ x, ∃ i, x ∈ U i)

include isOpen covers

/-- Enough subdivisions make any simplex small, by Lebesgue's lemma. -/
theorem eventually_smallAfter (σ : C(Δ n, X)) : ∀ᶠ r in atTop, SmallAfter U r σ := by
  obtain ⟨δ, pos, inside⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun i => (isOpen i).preimage σ.continuous)
    fun t _ => Set.mem_iUnion.2 (covers (σ t))
  have shrinks := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (n / (n + 1) : ℝ)) (by positivity)
    ((div_lt_one (by positivity)).2 (lt_add_one _))
  filter_upwards [shrinks.eventually_lt_const (half_pos pos)] with r lt s
  refine (inside s trivial).imp fun i ball t near => ball (Metric.mem_ball'.2 ((dist_pi_lt_iff pos).2 fun a => ?_))
  exact (Finset.single_le_sum (fun a _ => abs_nonneg (s a - t a)) (Finset.mem_univ a)).trans_lt (by linarith)

/-- A chain with a small boundary differs from a small chain by a boundary. -/
theorem mem_of_boundary_mem {c : C(Δ (n + 1), X) →₀ k} (h : (singular X).boundary k n c ∈ smallChains k U n) :
    c ∈ smallChains k U (n + 1) ⊔ (singular X).boundaries k (n + 1) := by
  obtain ⟨r, after⟩ : ∃ r, c ∈ supported k k {σ | SmallAfter U r σ} :=
    (c.support.eventually_all.2 fun σ _ => eventually_smallAfter isOpen covers σ).exists
  induction r generalizing c with
  | zero => exact Submodule.mem_sup_left (supported_mono (fun _ => SmallAfter.small) after)
  | succ r ih =>
    have finer := ih (by simpa [deform, (singular X).boundary_boundary] using sub_mem h (boundary_mem (prism_mem h)))
      (subdivision_mem after)
    exact (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left (prism_mem h))).1 <|
      (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_right (LinearMap.mem_range_self _ (prism k X _ c)))).1 finer

/-- **The small chains have the same homology as all chains.** -/
theorem betti_small (n : ℕ) : (small U).betti k n = (singular X).betti k n := by
  let f := Hom.chains k (A := small U) (B := singular X) ⟨fun _ => Subtype.val, fun _ _ _ => rfl⟩
  have image (n) : smallChains k U n = LinearMap.range (f.map n) := by
    rw [← Submodule.map_top, ← supported_univ]
    exact ((lmapDomain_supported ..).trans (congrArg _ (Set.image_univ.trans Subtype.range_coe_subtype))).symm
  refine f.betti_eq (fun z _ ⟨c, fills⟩ => ?_) fun z cycle => ?_
  · have split := mem_of_boundary_mem isOpen covers ((image n).ge ⟨z, fills.symm⟩)
    obtain ⟨_, ⟨c, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (image _ ▸ split)
    rw [map_add, boundary_boundary, add_zero, f.boundary_map] at fills
    exact ⟨c, mapDomain_injective Subtype.val_injective fills⟩
  · have split : z ∈ smallChains k U n ⊔ (singular X).boundaries k n := by
      obtain _ | n := n
      · exact Submodule.mem_sup_left fun σ _ => (covers _).imp fun _ =>
          (Unique.forall_iff (α := stdSimplex ℝ (Fin 1))).2
      · exact mem_of_boundary_mem isOpen covers ((LinearMap.mem_ker.1 cycle).symm ▸ zero_mem _)
    obtain ⟨_, ⟨c, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (image _ ▸ split)
    refine ⟨c, ?_, -b, by simp⟩
    obtain _ | n := n
    · trivial
    · rw [cycles, LinearMap.mem_ker, map_add, boundary_boundary, add_zero, f.boundary_map] at cycle
      exact mapDomain_injective Subtype.val_injective cycle

end Lueck
