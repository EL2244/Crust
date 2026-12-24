import Mathlib
/-! # Compactness of a product of finite sets -/
namespace PRFDepth
open Filter

/-- By Tychonoff's theorem, every family of oracles has a limit point: on any finite set of calls, they frequently agree with
it. -/
theorem exists_limit_point {ι Q : Type} {R : Q → Type} [∀ q, Finite (R q)] (l : Filter ι) [l.NeBot] (O : ι → ∀ q, R q) :
    ∃ limit : ∀ q, R q, ∀ s : Set Q, s.Finite → ∃ᶠ i in l, ∀ q ∈ s, O i q = limit q := by
  let _ (q : Q) : TopologicalSpace (R q) := ⊥
  have (q : Q) : DiscreteTopology (R q) := ⟨rfl⟩
  obtain ⟨limit, cluster⟩ := exists_clusterPt_of_compactSpace (l.map O)
  exact ⟨limit, fun s finite => cluster.frequently (set_pi_mem_nhds (s := fun q => {limit q}) finite (by simp))⟩

end PRFDepth
