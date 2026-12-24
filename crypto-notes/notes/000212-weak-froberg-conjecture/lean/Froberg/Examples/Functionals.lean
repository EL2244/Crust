import Froberg.Background.GradedRings
/-!
# A certificate that a quotient is nonzero

To show that forms leave something in degree e, it suffices to exhibit a linear map that vanishes on their
multiples of that degree, but not on all forms.
-/
namespace Froberg.Examples
open PowerSeries (coeff coeff_mk)

variable {F R M α : Type*} [Field F] [CommRing R] [Algebra F R] [AddCommGroup M] [Module F M] [Fintype α]
  {forms : ℕ → Submodule F R} [ConnectedGrading forms]

theorem one_le_coeff_hilbertSeries {f : α → R} {d c : ℕ} (hf : ∀ i, f i ∈ forms d) (φ : R →ₗ[F] M)
    (kills : ∀ i, ∀ a ∈ forms c, φ (f i * a) = 0) {p : R} (hp : p ∈ forms (d + c)) (survives : φ p ≠ 0) :
    1 ≤ coeff (d + c) (hilbertSeries forms f) := by
  rw [hilbertSeries, coeff_mk, Nat.one_le_cast, Nat.one_le_iff_ne_zero, Ne, dimModulo_eq_zero_iff]
  refine fun le => survives ?_
  -- If p = ∑ᵢ aᵢ fᵢ, then each aᵢ may be replaced by its component of degree c.
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show p ∈ Ideal.span (Set.range f) from le hp)
  rw [← DirectSum.decompose_of_mem_same forms hp, ← GradedAlgebra.proj_apply, ← ha, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_comm, GradedAlgebra.proj_apply, DirectSum.coe_decompose_mul_add_of_left_mem forms (hf i)]
  exact kills i _ (SetLike.coe_mem _)

end Froberg.Examples
