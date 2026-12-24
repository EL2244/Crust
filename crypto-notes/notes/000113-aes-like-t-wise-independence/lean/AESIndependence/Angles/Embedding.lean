import AESIndependence.Angles.Functions

/-!
# Carrying inequalities from one representation to another

If `ρ` lies in a sum of copies of `σ`, then an inequality between squared lengths passes from `σ` to `ρ`, by summing
over the copies. Every representation lies in a sum of copies of the regular one, through its matrix coefficients.
-/

noncomputable section
namespace AESIndependence
open scoped RealInnerProductSpace

variable {G H E E' E'' : Type} [Group G] [Group H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']

namespace OrthRep

variable {ρ : OrthRep G E} {σ : OrthRep G E'} {τ : OrthRep G E''}

/-- `φ` commutes with the group. -/
abbrev Intertwines (ρ : OrthRep G E) (σ : OrthRep G E') (φ : E →ₗ[ℝ] E') : Prop := ρ.act.IsIntertwiningMap σ.act φ

theorem Intertwines.avg [Finite G] {φ : E →ₗ[ℝ] E'} (h : Intertwines ρ σ φ) (X : Subgroup G) (f : E) :
    φ (ρ.avg X f) = σ.avg X (φ f) :=
  ρ.map_avg σ φ (fun g _ => h.isIntertwining g) f

theorem EmbedsIn.trans (h : ρ.EmbedsIn σ) (h' : σ.EmbedsIn τ) : ρ.EmbedsIn τ := by
  obtain ⟨ι, _, φ, hφ, sum⟩ := h
  obtain ⟨κ, _, ψ, hψ, sum'⟩ := h'
  refine ⟨ι × κ, inferInstance, fun p => ψ p.2 ∘ₗ φ p.1, by simp [hφ, hψ], fun f => ?_⟩
  rw [sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => sum' _

theorem EmbedsIn.comp (h : ρ.EmbedsIn σ) (ψ : H →* G) : (ρ.comp ψ).EmbedsIn (σ.comp ψ) := by
  obtain ⟨ι, _, φ, hφ, sum⟩ := h
  exact ⟨ι, ‹_›, φ, fun i g => hφ i (ψ g), sum⟩

/-- An inequality passes from `σ` to `ρ`. The operators `A` and `A'` are made in the same way from group elements, and
so are `B` and `B'`. -/
theorem EmbedsIn.transfer (h : ρ.EmbedsIn σ) {A B : E → E} {A' B' : E' → E'} {a b : ℝ}
    (hA : ∀ φ, Intertwines ρ σ φ → ∀ f, φ (A f) = A' (φ f)) (hB : ∀ φ, Intertwines ρ σ φ → ∀ f, φ (B f) = B' (φ f))
    (bound : ∀ f, ‖A' f‖ ^ 2 ≤ a * ‖f‖ ^ 2 + b * ‖B' f‖ ^ 2) (f : E) : ‖A f‖ ^ 2 ≤ a * ‖f‖ ^ 2 + b * ‖B f‖ ^ 2 := by
  obtain ⟨ι, _, φ, hφ, sum⟩ := h
  rw [sum (A f), sum f, sum (B f), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [hA _ ⟨hφ i⟩, hB _ ⟨hφ i⟩]; exact bound _

theorem embedsIn_regular [Fintype G] (ρ : OrthRep G E) : ρ.EmbedsIn (onFunctions G G) := by
  have := ρ.finite
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin (Module.finrank ℝ E) → E →ₗ[ℝ] EuclideanSpace ℝ G,
      ∀ i f g, φ i f g = (√(Fintype.card G))⁻¹ * ⟪e i, ρ g⁻¹ f⟫ :=
    ⟨fun i => (WithLp.linearEquiv 2 ℝ (G → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun g => (√(Fintype.card G))⁻¹ • innerₗ E (e i) ∘ₗ ρ g⁻¹, fun _ _ _ => rfl⟩
  refine ⟨_, inferInstance, φ, fun i h f => PiLp.ext fun g => by simp [hφ], fun f => ?_⟩
  simp only [EuclideanSpace.real_norm_sq_eq, hφ, mul_pow]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, e.sum_sq_inner_right, norm_map, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

end OrthRep
end AESIndependence
