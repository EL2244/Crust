import PlantedClique.Contiguity.Weakening
import PlantedClique.TensorPca.LowDegrees.Moments
import PlantedClique.TensorPca.LowDegrees.RareEvents

/-!
# Signs with tame means are faint

A law of signs is *faint* if no small test is much larger on it than its root mean square on uniform signs. The signs
that the reduction tosses are contiguous, so a little more noise makes them faint (`faint_of_contiguous`, from Part II).
Their means are not quite linear in the signal, because of clipping. But the entries of a tame vector are hardly ever
large, so the difference is negligible.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

/-- The tossed signs, weakened by `θ`, nearly have the means `θ S / (4 ν)`. For each sign, the error from clipping
decreases faster than every power of `1 / ν`. -/
theorem tossed_nearly_linear (j : ℕ) {q : ℕ} (pos : 0 < q) : ∃ c : ℕ, ∀ (I : Type) [Fintype I] (n : ℕ)
    (μ : Random (I → ℝ)) (ν θ : ℝ) (φ : (I → Bool) → ℝ), 0 < n → 0 < ν → |θ| ≤ 1 → Tame n j 1 μ → (∀ y, |φ y| ≤ 1) →
      |(weaken θ (tossed ν μ)).ex φ - μ.ex fun S => (signs ((θ / (4 * ν)) • S)).ex φ|
        ≤ Fintype.card I * ((2 / ν) ^ (2 * q) * c) := by
  classical
  obtain ⟨c, -, moments⟩ := tame_moments j q
  obtain ⟨c', linear⟩ := tossMean_nearly_linear (q := 2 * q) (by omega)
  refine ⟨c + c', fun I _ n μ ν θ φ hn hν hθ tame bounded => ?_⟩
  have entry (i : I) : μ.MeanLE (fun S => |tossMean ν (S i) - S i / ν|) ((2 / ν) ^ (2 * q) * (c + c' : ℕ)) := by
    have moment := moments I n 1 μ (Pi.single i 1) hn zero_le_one tame (by simp)
    refine (((moment.add (.const c'.cast_nonneg)).const_mul (c := (2 / ν) ^ (2 * q)) (by positivity)).of_le
      (ae_of_all _ fun S => ?_)).mono (by simp)
    simpa [(even_two_mul q).pow_abs] using linear ν (S i) hν
  have means (t : ℝ) : |tossMean ν t / 4| ≤ 1 := by grw [abs_div, abs_tossMean_le]; norm_num
  have scaled (t : ℝ) : |θ * (tossMean ν t / 4) - θ / (4 * ν) * t| ≤ |tossMean ν t - t / ν| := by
    rw [show θ * (tossMean ν t / 4) - θ / (4 * ν) * t = θ / 4 * (tossMean ν t - t / ν) by ring, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by grw [abs_div, hθ]; norm_num)
  rw [ex_weaken hθ, tossed, μ.ex_mixture, μ.ex_congr fun S => ex_signs_noiseOp hθ (fun i => means (S i)) φ]
  exact ((Random.MeanLE.sum univ fun i _ => entry i).of_le (ae_of_all _ fun S =>
    (abs_ex_signs_sub_le _ _ bounded).trans (sum_le_sum fun i _ => scaled (S i)))).abs_ex_sub_le.trans (by simp)

/-- A law that is statistically close to a faint one is faint. -/
theorem faint_of_near {I : Type} [Fintype I] {P Q : Law (I → Bool)} {Z Z' : ℕ} {δ : ℝ} (faint : Faint Z' P)
    (near : ∀ φ : (I → Bool) → ℝ, (∀ y, |φ y| ≤ 1) → |P.ex φ - Q.ex φ| ≤ δ) (size : Z ≤ Z')
    (errors : 1 / Z' + δ ≤ 1 / Z) : Faint Z Q := fun f test => by
  linarith [faint f (test.mono size), (abs_le.1 (near (|f ·|) (by simpa using test.bounded))).1]

/-- The reduction divides by `ν = 2 n ^ (1/4)`. This is small enough that the signal can be made stronger to make up for
it, and large enough that clipping hardly matters. -/
private theorem exists_divisor (C c : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ ν : ℝ, 1 ≤ ν ∧
    4 * ν * Real.log n * (1 / (n * √n)) ≤ 0.005 / n ∧
    1 / (n ^ (C + 1) : ℕ) + (n ^ C : ℕ) * ((2 / ν) ^ (2 * (8 * C + 1)) * c) ≤ 1 / (n ^ C : ℕ) := by
  have light : ∀ᶠ n : ℕ in atTop, 1 ≤ 2 * √(√n) ∧ 4 * (2 * √(√n)) * Real.log n * (1 / (n * √n)) ≤ 0.005 / n := by growth
  have first : ∀ᶠ n : ℕ in atTop, (1 / (n ^ (C + 1) : ℕ) : ℝ) ≤ 1 / (n ^ C : ℕ) / 2 := by growth
  have second : ∀ᶠ n : ℕ in atTop, (n ^ C : ℕ) * ((√(√n))⁻¹ ^ (2 * (8 * C + 1)) * c) ≤ 1 / (n ^ C : ℕ) / 2 := by growth
  filter_upwards [light, first, second] with n ⟨large, light⟩ first second
  exact ⟨2 * √(√n), large, light, by rw [div_mul_cancel_left₀ two_ne_zero]; linarith⟩

/-- **Signs whose means are tame, with the weight `n ^ (-3/2)`, are faint.** -/
theorem faint_of_tame (odd : HardAtOddOrders) (j C : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I]
    (μ : Random (I → ℝ)), Fintype.card I ≤ n ^ C → Tame n j (1 / (n * √n)) μ → Faint (n ^ C) (μ.mixture signs) := by
  obtain ⟨cost, contiguous⟩ := contiguous_of_tame odd j
  obtain ⟨C', weakens⟩ := faint_of_contiguous cost (C + 1)
  obtain ⟨c, linear⟩ := tossed_nearly_linear j (q := 8 * C + 1) (by omega)
  have large : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ Real.log n ∧ (0.005 / n : ℝ) ≤ 1 := by growth
  filter_upwards [contiguous (C + C'), weakens, exists_divisor C c, large]
    with n contiguous weakens ⟨ν, hν, light, errors⟩ ⟨hn, log, lighter⟩ I _ μ few tame
  obtain ⟨posν, posLog⟩ : 0 < ν ∧ 0 < Real.log n := ⟨by linarith, by linarith⟩
  have noise : |1 / Real.log n| = 1 / Real.log n := abs_of_pos (by positivity)
  have grows {a b : ℕ} (le : a ≤ b) : n ^ a ≤ n ^ b := Nat.pow_le_pow_right hn le
  -- Tossing loses a factor `4 ν` and weakening a factor `ln n`, so we start from a signal that is that much stronger.
  let stronger := μ.map ((4 * ν * Real.log n) • ·)
  have stillTame : Tame n j (0.005 / n) stronger := (tame.smul _).mono le_rfl (by rwa [abs_of_pos (by positivity)])
  have contiguous : Contiguous ((n : ℝ) ^ cost) (n ^ C') (tossed ν stronger) :=
    (contiguous I _ ν (few.trans (grows (by omega))) hν stillTame).mono le_rfl (Nat.pow_pos hn) (grows (by omega))
  have faint : Faint (n ^ (C + 1)) (weaken (1 / Real.log n) (tossed ν stronger)) := weakens I _ _ contiguous noise.le
  -- Apart from clipping, the means of these signs are the original signal.
  refine faint_of_near faint (fun φ bounded => ?_) (grows C.le_succ) errors
  have close := linear I n stronger ν _ φ hn posν (noise.trans_le ((div_le_one posLog).2 log))
    (stillTame.mono le_rfl lighter) bounded
  have cancels : 1 / Real.log n / (4 * ν) * (4 * ν * Real.log n) = 1 := by field_simp
  rw [μ.ex_map] at close
  simp only [smul_smul, cancels, one_smul] at close
  rw [μ.ex_mixture]
  exact close.trans (by gcongr)

end PlantedClique.Pca
