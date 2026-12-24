import Mathlib

/-! # Membership in a submodule, up to a denominator -/

namespace List123

variable {T M ι : Type*} [CommRing T] [AddCommGroup M] [Module T M]

/-- The elements that some multiplier from `𝒟` takes into `N`. -/
def saturation (𝒟 : Submonoid T) (N : Submodule T M) : Submodule T M := (Submodule.torsion' T (M ⧸ N) 𝒟).comap N.mkQ

variable {𝒟 : Submonoid T} {N N' : Submodule T M} {g : M} {D p : T}

theorem mem_saturation : g ∈ saturation 𝒟 N ↔ ∃ D ∈ 𝒟, D • g ∈ N := by
  simp [saturation, Submodule.mem_torsion'_iff, ← Submodule.Quotient.mk_smul]

theorem le_saturation : N ≤ saturation 𝒟 N := fun _ h => mem_saturation.2 ⟨1, one_mem _, by simpa using h⟩

theorem mem_saturation_of_smul (hD : D ∈ 𝒟) (h : D • g ∈ saturation 𝒟 N) : g ∈ saturation 𝒟 N :=
  let ⟨D', hD', h⟩ := mem_saturation.1 h
  mem_saturation.2 ⟨D' * D, mul_mem hD' hD, by rwa [mul_smul]⟩

theorem saturation_le (h : N ≤ saturation 𝒟 N') : saturation 𝒟 N ≤ saturation 𝒟 N' := fun _ hg =>
  let ⟨_, hD, hg⟩ := mem_saturation.1 hg
  mem_saturation_of_smul hD (h hg)

/-- The elements that the prime `p` does not divide. -/
def primeTo (hp : Prime p) : Submonoid T := (Ideal.span {p}).primeCompl (hp := Ideal.isPrime_span_singleton_of_prime hp)

theorem mem_primeTo {hp : Prime p} : D ∈ primeTo hp ↔ ¬ p ∣ D := Ideal.mem_span_singleton.not

variable [Fintype ι] {s : ι → M}

/-- A number that can be written both with denominator 2 and with denominator 3 is an integer. Likewise for the span of
independent elements, given one denominator `p` and another that `p` does not divide. -/
theorem mem_span_of_two_denominators (hs : LinearIndependent T s) (hp : Prime p) (hcancel : ∀ g : M, p • g = 0 → g = 0)
    (h : p • g ∈ Submodule.span T (Set.range s)) (h' : g ∈ saturation (primeTo hp) (Submodule.span T (Set.range s))) :
    g ∈ Submodule.span T (Set.range s) := by
  obtain ⟨D, hD, h'⟩ := mem_saturation.1 h'
  rw [Submodule.mem_span_range_iff_exists_fun] at h h' ⊢
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  -- The two expressions for `D p g` have equal coefficients.
  have same := Fintype.linearIndependent_iffₛ.1 hs (fun r => D * P r) (fun r => p * P' r) <| by
    simp only [mul_smul, ← Finset.smul_sum, hP, hP', smul_comm D p g]
  choose Q hQ using fun r => (hp.dvd_or_dvd ⟨_, same r⟩).resolve_left (mem_primeTo.1 hD)
  refine ⟨Q, sub_eq_zero.1 (hcancel _ ?_)⟩
  simp only [smul_sub, ← hP, hQ, Finset.smul_sum, mul_smul, sub_self]

end List123
