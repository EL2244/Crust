import Certificates.StaggeredLayerGroup
/-! The staggered layers (`group5`). The bits of a layer are those that its target asks before grinding,
rounded up to a tenth. `row_staggered` turns `RowStaggered.Holds` into `NamesStaggered`, the conclusion of the staggered test. -/
namespace ProjQuotientTest
theorem staggered_layers_hold : ∀ ρ ∈ group5, ρ.1.Holds := group5_ok

theorem staggered_layers_count : group5.length = 54 := by decide +kernel

/-- No round is asked for fewer than 106 bits, and the domain fits in the field. -/
theorem staggered_targets : group5.all fun ρ => 1060 ≤ min ρ.1.b₁ (min ρ.1.b₂ ρ.1.b₃) ∧ ρ.1.n ≤ ρ.1.Q := by
  decide +kernel

/-- The round of points: `C(A-1, q)/C(n, q) · t/2^64 ≤ 2^-λ`, with `λ ≥ 128`. -/
theorem staggered_points : ∀ ρ ∈ group5, 128 ≤ ρ.2.2.2 ∧
    (ρ.1.A - 1).choose ρ.2.1 * ρ.2.2.1 * 2 ^ ρ.2.2.2 ≤ ρ.1.n.choose ρ.2.1 * 2 ^ 64 := by
  simp only [← PolyMultLevels.ch_eq]
  decide +kernel

/-- Before grinding, the round of points has at least 102 bits. -/
theorem staggered_points_bits : ∀ ρ ∈ group5, (ρ.1.A - 1).choose ρ.2.1 * 2 ^ 102 ≤ ρ.1.n.choose ρ.2.1 := by
  simp only [← PolyMultLevels.ch_eq]
  decide +kernel
end ProjQuotientTest
