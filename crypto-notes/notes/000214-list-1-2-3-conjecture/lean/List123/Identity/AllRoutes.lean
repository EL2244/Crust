import List123.Identity.Independence
import List123.Identity.Routes

/-!
# All routes give the same identity (Section 5.5)

No one route need be safe for all the flats. But `M_w` is free, so a prime factor `λ(X)` that some route avoids cancels from
the identity of every route. When all of them are gone we can set the parameters to zero, and obtain equation (3.1).
-/

open Finset
open MvPolynomial hiding X C
open MvPolynomial renaming X → param, C → const

namespace List123

variable {K σ E : Type*} [Field K] [CharZero K] [Fintype σ] [Fintype E] [DecidableEq E] [Arrangement K σ E]
  {B₀ X : Finset E} {w : E → ℤ}

/-- The prime `λ(X)` divides none of the other factors, because each is nonzero at some zero of `λ(X)`. -/
theorem allowsAllBut_primeTo (hX : X.Nonempty) : AllowsAllBut X (primeTo (prime_sum_X hX)) := by
  have key {D : ParamOp E σ K} (z : E → ℤ) (hz : ∑ e ∈ X, z e = 0) (hD : eval (fun e => (z e : DiffOp σ K)) D ≠ 0) :
      D ∈ primeTo (prime_sum_X hX) := by
    rw [mem_primeTo]
    rintro ⟨Q, rfl⟩
    simp [← Int.cast_sum, hz] at hD
  refine ⟨fun v hv => key 0 (by simp) (by simpa using linear_ne_zero hv), fun Y k ⟨y, hy⟩ _ hk => ?_⟩
  suffices ∃ z : E → ℤ, ∑ e ∈ X, z e = 0 ∧ ∑ e ∈ Y, z e + k ≠ 0 from
    let ⟨z, hz, h⟩ := this
    key z hz (by simpa [factor] using (Int.cast_ne_zero (α := DiffOp σ K)).2 h)
  obtain hk0 | rfl := ne_or_eq k 0
  · exact ⟨0, by simpa⟩
  by_cases hYX : Y ⊆ X
  · obtain ⟨x, hxX, hxY⟩ := not_subset.1 fun h => hk (hYX.antisymm h) rfl
    exact ⟨ε y - ε x, by simp [hy, hYX hy, hxX, hxY]⟩
  · obtain ⟨y, hyY, hyX⟩ := not_subset.1 hYX
    exact ⟨ε y, by simp [hyY, hyX]⟩

variable (E) in
/-- The operators that stay nonzero when the parameters are set to zero. -/
noncomputable def surviving : Submonoid (ParamOp E σ K) := (nonZeroDivisors (DiffOp σ K)).comap constantCoeff

/-- All the factors `λ(X)` can be avoided at once. -/
theorem avoid_all_factors (hB₀ : IsBasis B₀) (hw : CanExchange B₀ w) :
    const (frac 0 B₀) ∈ saturation (surviving E) (generated w) := by
  -- Any route gives a product `D` of primes `λ(X)` and of operators that survive. This needs characteristic zero.
  let 𝒟 := Submonoid.closure {D : ParamOp E σ K | D ∈ surviving E ∨ ∃ X : Finset E, X.Nonempty ∧ ∑ e ∈ X, param e = D}
  have h𝒟 : AllowsAllBut ∅ 𝒟 := by
    refine ⟨fun v hv => Submonoid.subset_closure (.inl ?_), fun Y k hY _ _ => Submonoid.subset_closure ?_⟩
    · simpa [surviving] using linear_ne_zero hv
    obtain rfl | hk := eq_or_ne k 0
    · exact .inr ⟨Y, hY, by simp [factor]⟩
    · exact .inl (by simpa [surviving, factor])
  obtain ⟨D, hD, h⟩ := mem_saturation.1 (safe_route hB₀ hw h𝒟)
  -- Remove the factors of `D` one by one.
  suffices ∀ P : ParamOp E σ K, (D * P) • const (frac 0 B₀) ∈ saturation (surviving E) (generated w) →
      P • const (frac 0 B₀) ∈ saturation (surviving E) (generated w) by
    simpa using this 1 (le_saturation (by rwa [mul_one]))
  clear h
  induction hD using Submonoid.closure_induction with
  | one => simp
  | mul D D' _ _ ih ih' => exact fun P h => ih' P (ih _ (by rwa [← mul_assoc]))
  | mem D hD =>
    obtain hD | ⟨X, hX, rfl⟩ := hD
    · exact fun P h => mem_saturation_of_smul hD (by rwa [← mul_smul])
    -- To remove `λ(X)`, compare with the route that is safe for `X`.
    intro P hP
    obtain ⟨D, hD, h⟩ := mem_saturation.1 hP
    have safe := safe_route hB₀ hw (allowsAllBut_primeTo hX)
    refine mem_saturation.2 ⟨D, hD, ?_⟩
    rw [generated_eq_span] at h safe ⊢
    refine mem_span_of_two_denominators (linearIndependent_standard w) (prime_sum_X hX) (fun g hg => ?_)
      (by rwa [mul_smul, smul_comm D] at h) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ safe))
    simp only [sum_smul, param_smul, ← sum_mul] at hg
    exact (mul_eq_zero.1 hg).resolve_left (prime_sum_X hX).ne_zero

/-- **Equation (3.1).** Some nonzero derivative `D(∂) g₀` is a sum of derivatives of the fractions `f^w / f_B`. -/
theorem exists_identity (hB₀ : IsBasis B₀) (hw : CanExchange B₀ w) :
    ∃ D : DiffOp σ K, D ≠ 0 ∧ ∃ P : StandardBasis E → DiffOp σ K, D • frac 0 B₀ = ∑ r, P r • frac w r.1 := by
  obtain ⟨D, hD, h⟩ := mem_saturation.1 (avoid_all_factors hB₀ hw)
  rw [generated_eq_span, Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨P, hP⟩ := h
  exact ⟨constantCoeff D, nonZeroDivisors.ne_zero hD, fun r => constantCoeff (P r), by
    simpa [constantCoeff_smul, standard] using congrArg constantCoeff hP.symm⟩

end List123
