import TestableCodes.Walk.Defect
import TestableCodes.Walk.RandomHash
import TestableCodes.Walk.Smoothing

/-!
# Majority is Stablest on the space of checks (Theorem 8.1)

The space `V` has only polynomially many elements, but it is full of cubes of constant dimension, one for each hash. We
apply the theorem of Mossel, O'Donnell and Oleszkiewicz (`Stablest.lean`) on a random one of them. The noise is the one
that gives the expanders of Theorem 1.2.

1. Add a little noise. This hardly changes the noise stability, and by testability it removes the high degrees.
2. Restrict to a random cube. On average the restriction is at least as stable, and it has nearly the same mean.
3. By hypercontractivity, the restriction usually has small influences.
-/

namespace TestableCodes
open Filter Finset Module

namespace Walk
variable {K n d : ℕ} {γ ρ ε σ τ : ℝ} {V : LinearCode F₂ (Position n)} {Φ : Law (Hash K n)} {B : V → ℝ}

/-- The theorem on the cube of one hash, averaged over the translates of the cube. -/
theorem StablestUpToDefect.on_translates (cubes : StablestUpToDefect ρ ε σ) (hσ : 0 < σ) {φ : Hash K n}
    (hφ : ∀ x : (Fin K → F₂) → F₂, (fun z => x (φ.mulVec z)) ∈ V) (distance : (4 * d : ℕ) < V.dual.minDist)
    (bounded : ∀ f, B f ∈ Set.Icc 0 1) :
    ∑ w, coeff B w ^ 2 * ρ ^ #(oddSet φ.mulVec w) ≤ gaussianStability ρ ((unif V).ex B) + ε +
      (hiddenWeight φ.mulVec B + 9 ^ d * ∑ y, influence (oddSet φ.mulVec) d B y ^ 2 + highWeight d B) / σ := by
  have influences := sum_le_sum fun y (_ : y ∈ univ) => ex_influence_restrict_sq_le hφ B distance y
  calc ∑ w, coeff B w ^ 2 * ρ ^ #(oddSet φ.mulVec w)
    _ = (unif V).ex fun f => ∑ S, ρ ^ #S * Cube.coeff (restrict hφ B f) S ^ 2 := (ex_stability_restrict hφ B ρ).symm
    _ ≤ (unif V).ex fun f => gaussianStability ρ ((unif V).ex B) + ε +
          defect ((unif V).ex B) (restrict hφ B f) (restrict hφ (lowPart d B) f) / σ :=
      Law.ex_mono _ fun f => cubes _ _ _ _ fun _ => bounded _
    _ ≤ _ := by
      simp only [defect, Law.ex_add, Law.ex_const, Law.ex_div_const, Law.ex_sum]
      grw [ex_mean_restrict, ex_restrict_sub_sq, influences, mul_sum]

/-- **Steps 2 and 3: the theorem on a random cube.** The numerator bounds the mean defect of the restriction. -/
theorem StablestUpToDefect.on_random_cube (cubes : StablestUpToDefect ρ ε σ) (hσ : 0 < σ) (h : CountsErrors V Φ d γ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hτ : 0 ≤ τ) (bounded : ∀ f, B f ∈ Set.Icc 0 1)
    (small : ∀ z, lowInfluence d B z ≤ τ) :
    stability (noise V Φ ρ) B ≤
      gaussianStability ρ ((unif V).ex B) + ε + (2 * highWeight d B + γ + 9 ^ d * (d * (τ + γ))) / σ := by
  have each_hash := Φ.ex_mono_support fun φ hφ =>
    cubes.on_translates (d := d) hσ (h.comp_mem hφ) (h.lt_minDist hγ₁ (by omega)) bounded
  grw [stability_le_ex h hρ₀ hρ₁, each_hash]
  simp only [Law.ex_add, Law.ex_const, Law.ex_div_const, Law.ex_const_mul]
  grw [ex_hiddenWeight_le h hγ₀ bounded, ex_sum_influence_sq_le h hγ₀ hγ₁ hτ bounded small]
  exact le_of_eq (by ring)

/-- **Theorem 8.1 (c)** holds, with `τ = γ`, whenever a random hash counts enough errors with a small enough loss. -/
theorem stablest_of_countsErrors (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hε : 0 < ε) :
    ∃ d ≥ 1, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ {K n V} {Φ : Law (Hash K n)}, CountsErrors V Φ d γ →
      ∀ A : V → ℝ, (∀ f, A f ∈ Set.Icc 0 1) → (∀ z, lowInfluence d A z ≤ γ) →
        stability (noise V Φ ρ) A ≤ gaussianStability ρ ((unif V).ex A) + 4 * ε := by
  obtain ⟨σ, hσ, cubes⟩ := exists_stablestUpToDefect hρ₀ hρ₁ hε
  have pos : 0 < ρ ^ (ε / 2) := Real.rpow_pos_of_pos hρ₀ _
  have lt_one : ρ ^ (ε / 2) < 1 := Real.rpow_lt_one hρ₀.le hρ₁ (half_pos hε)
  -- Choose d large, and then γ small, so that the mean defect will be at most ε σ.
  obtain ⟨d, hd, deep⟩ := exists_pow_le pos.le lt_one (by positivity : 0 < ε * σ / 3)
  obtain ⟨γ, hγ₀, half, tiny⟩ : ∃ γ > 0, γ ≤ 1 / 2 ∧ γ * (1 + 2 * 9 ^ d * d) ≤ ε * σ / 3 :=
    ⟨min (1 / 2) (ε * σ / 3 / (1 + 2 * 9 ^ d * d)), by positivity, min_le_left _ _,
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  have hγ₁ : γ < 1 := by linarith
  refine ⟨d, hd, γ, ⟨hγ₀, hγ₁⟩, fun {K n V Φ} h A bounded small => ?_⟩
  let B := smooth (noise V Φ (ρ ^ (ε / 2))) A
  have high : highWeight d B ≤ (ρ ^ (ε / 2)) ^ d := highWeight_smooth_le h pos lt_one.le bounded half
  have flat (z) : lowInfluence d B z ≤ γ := (lowInfluence_smooth_le (h.lt_minDist hγ₁ (by omega)) _ A z).trans (small z)
  have defects : (2 * highWeight d B + γ + 9 ^ d * (d * (γ + γ))) / σ ≤ ε := (div_le_iff₀ hσ).2 (by linarith)
  calc stability (noise V Φ ρ) A
    _ ≤ stability (noise V Φ ρ) B + ε := stability_le_smooth h hρ₀ hρ₁.le bounded hε.le
    _ ≤ gaussianStability ρ ((unif V).ex B) + 2 * ε + ε + ε := by
      grw [cubes.on_random_cube (B := B) hσ h hγ₀.le hγ₁ hρ₀ hρ₁.le hγ₀.le (smooth_mem_Icc _ bounded) flat, defects]
    _ = gaussianStability ρ ((unif V).ex A) + 4 * ε := by rw [ex_smooth]; ring

end Walk

open Walk in
/-- **Theorem 8.1 follows from Theorem 7.1.** -/
theorem ManyOddBuckets.majorityIsStablestOnChecks (many : ManyOddBuckets) : MajorityIsStablestOnChecks := by
  intro ρ ε hρ₀ hρ₁ hε
  obtain ⟨d, hd, γ, ⟨hγ₀, hγ₁⟩, stablest⟩ := stablest_of_countsErrors hρ₀ hρ₁ (by positivity : 0 < ε / 4)
  obtain ⟨K, -, C, codes⟩ := many.exists_countsErrors hd hγ₀ 0
  refine ⟨C, γ, hγ₀, d, hd, frequently_atTop.2 fun n₀ => ?_⟩
  obtain ⟨n, length, V, Φ, dimension, h⟩ := codes (n₀ + 1) (by omega)
  have constants : 1 ∈ V := h.comp_mem Φ.support_nonempty.choose_spec 1
  have size : Nat.card V ≤ (2 ^ n) ^ C := by
    rw [V.natCard_eq, ZMod.card, ← pow_mul']
    exact Nat.pow_le_pow_right two_pos dimension
  exact ⟨n, Nat.le_of_succ_le (mem_Icc.1 length).1, V, noise V Φ ρ, h.invariant, noise_translate h hρ₀ hρ₁.le,
    constants, size, h.lt_minDist hγ₁ (by omega), pr_noise_flips h hρ₀ hρ₁.le,
    fun A bounded small => (stablest h A bounded small).trans_eq (by ring)⟩

end TestableCodes
