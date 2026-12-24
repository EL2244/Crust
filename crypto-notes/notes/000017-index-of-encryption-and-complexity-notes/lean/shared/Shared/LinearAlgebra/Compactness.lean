import Mathlib

/-! # Compactness

Some consequences of compactness in elementary terms, and two ways to recognize a compact set of vectors. -/

open Filter Topology Set Metric

/-- Along an ultrafilter, a function with values in a compact set converges. -/
theorem IsCompact.exists_tendsto_ultrafilter {X ι : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    (l : Ultrafilter ι) {u : ι → X} (hu : ∀ᶠ i in l, u i ∈ s) : ∃ x ∈ s, Tendsto u l (𝓝 x) :=
  hs.ultrafilter_le_nhds (l.map u) (le_principal_iff.2 hu)

/-- A continuous function that is positive on a compact set is bounded away from zero there. -/
theorem IsCompact.exists_pos_forall_le {X : Type*} {s : Set X} [TopologicalSpace X] {f : X → ℝ} (hs : IsCompact s)
    (hf : ContinuousOn f s) (h : ∀ x ∈ s, 0 < f x) : ∃ c > 0, ∀ x ∈ s, c ≤ f x :=
  hs.exists_forall_le' hf h

/-- The probability vectors on a finite type form a compact set. -/
theorem isCompact_probabilityVectors (ι : Type*) [Fintype ι] : IsCompact {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} :=
  isCompact_stdSimplex ℝ ι

/-- A closed set of vectors with bounded entries is compact. -/
theorem IsClosed.isCompact_of_norm_apply_le {ι E : Type*} [SeminormedAddCommGroup E] [ProperSpace E] {s : Set (ι → E)}
    (hc : IsClosed s) (C : ℝ) (h : ∀ v ∈ s, ∀ i, ‖v i‖ ≤ C) : IsCompact s :=
  (isCompact_univ_pi fun _ => isCompact_closedBall (0 : E) C).of_isClosed_subset hc
    fun v hv i _ => mem_closedBall_zero_iff.2 (h v hv i)

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {s : Set X}

/-- A compact set is covered by finitely many balls of any given radius. -/
theorem IsCompact.exists_finset_net (hs : IsCompact s) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset X, (∀ y ∈ N, y ∈ s) ∧ ∀ x ∈ s, ∃ y ∈ N, dist x y < ε := by
  obtain ⟨N, inside, cover⟩ := hs.elim_nhds_subcover (ball · ε) fun x _ => ball_mem_nhds x hε
  exact ⟨N, inside, fun x hx => by simpa using cover hx⟩

/-- A continuous function on a compact set is uniformly continuous. -/
theorem IsCompact.exists_forall_dist_lt (hs : IsCompact s) {f : X → Y} (hf : ContinuousOn f s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) < ε :=
  Metric.uniformContinuousOn_iff.1 (hs.uniformContinuousOn_of_continuous hf) ε hε
