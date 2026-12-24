import TestableCodes.Stablest.Averaging

/-!
# Majority is Stablest on the cube (equation 8.3)

The paper cites this theorem of Mossel, O'Donnell and Oleszkiewicz. We prove it, following the discrete argument of De,
Mossel and Neeman.

The noise stability of `h` is the mean of `h x * h y` over two points with correlation `ρ`. Replace the product by the
Gaussian copula `J (h x, h y)`, which is no smaller (`Stablest/Copula`). This function is as good as concave for one
pair of correlated bits (`TwoPoint`). So its mean hardly decreases when we average `h` over a coordinate of small
influence. After all the coordinates, `h` has become its mean `p`, and `J (p, p)` is the Gaussian noise stability
(`Averaging`). To keep the errors small we first smooth `h`, and pull its values away from `0` and `1` (`Smoothing`).
-/

namespace TestableCodes
open Finset Stablest

/-- The Gaussian noise stability is `2`-Lipschitz. -/
theorem gaussianStability_le_add {ρ : ℝ} (hρ : |ρ| ≤ 1) (p p' : ℝ) :
    gaussianStability ρ p ≤ gaussianStability ρ p' + 2 * |p - p'| := by
  rw [gaussianStability_eq, gaussianStability_eq]
  linarith [copula_le_add ρ p p' p, copula_comm hρ p' p, copula_le_add ρ p p' p']

/-- **Majority is Stablest** (Mossel, O'Donnell and Oleszkiewicz). If no coordinate has a large influence on `h`, then
the noise stability of `h` hardly exceeds the Gaussian noise stability of its mean. -/
theorem majority_is_stablest {ρ ε : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hε : 0 < ε) :
    ∃ τ > (0 : ℝ), ∀ (I : Type) [Fintype I] [DecidableEq I] (h : (I → F₂) → ℝ), (∀ x, h x ∈ Set.Icc 0 1) →
      (∀ y, Cube.influence h y ≤ τ) →
        ∑ S : Finset I, ρ ^ #S * Cube.coeff h S ^ 2 ≤ gaussianStability ρ ((unif (I → F₂)).ex h) + ε := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ₁⟩
  -- Choose the amount η of smoothing, then the constant C of the inequality for one bit, and last τ.
  obtain ⟨η, pos, le_one, little⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ ε * (1 - ρ) / 10 :=
    ⟨min 1 _, lt_min one_pos (by have := sub_pos.2 hρ₁; positivity), min_le_left _ _, min_le_right _ _⟩
  have hη : η ∈ Set.Icc 0 1 := ⟨pos.le, le_one⟩
  have inside : Set.Icc (η / 2) (1 - η / 2) ⊆ Set.Ioo 0 1 := Set.Icc_subset_Ioo (by linarith) (by linarith)
  obtain ⟨C, hC, concave⟩ := copula_nearlyConcave hρ₀.le hρ inside pos
  obtain ⟨τ, hτ, balance⟩ : ∃ τ > 0, C * τ ^ η = η :=
    ⟨(η / C) ^ η⁻¹, by positivity, by rw [Real.rpow_inv_rpow (by positivity) pos.ne', mul_div_cancel₀ _ hC.ne']⟩
  refine ⟨τ, hτ, fun I _ _ h bounded small => ?_⟩
  let g := Cube.noiseOp (1 - η) (shrink η h)
  have values (x : I → F₂) : g x ∈ Set.Ioo 0 1 := inside (noiseOp_mem_Icc hη (shrink_mem_Icc hη bounded) x)
  calc ∑ S : Finset I, ρ ^ #S * Cube.coeff h S ^ 2
    -- Smoothing costs little.
    _ ≤ noisyMean ρ (· * ·) g + ε / 2 := by
      rw [noisyMean_mul hρ.le]
      refine (stability_le_smoothed hρ₀.le hρ₁ hη bounded).trans (add_le_add le_rfl ?_)
      exact (div_le_iff₀ (by linarith)).2 (by linarith [little])
    -- The copula lies above the product.
    _ ≤ noisyMean ρ (copula ρ) g + ε / 2 :=
      add_le_add (Law.ex_mono _ fun x => Law.ex_mono _ fun y =>
        mul_le_copula hρ₀.le hρ (Set.Ioo_subset_Icc_self (values x)) (values y)) le_rfl
    -- Average out the coordinates.
    _ ≤ gaussianStability ρ ((unif _).ex (shrink η h)) + 2 * (η + C * τ ^ η) + ε / 2 :=
      add_le_add (concave.smoothed_le_const hρ.le hη pos.le hC.le hτ.le (by linarith) (by linarith)
        (shrink_mem_Icc hη bounded) fun i => (influence_shrink_le hη i).trans (small i)) le_rfl
    -- The mean has hardly moved.
    _ ≤ gaussianStability ρ ((unif _).ex h) + ε := by
      linarith [gaussianStability_le_add hρ.le ((unif _).ex (shrink η h)) ((unif _).ex h),
        abs_ex_shrink_sub_le pos.le bounded, little, mul_pos hε hρ₀]

end TestableCodes
