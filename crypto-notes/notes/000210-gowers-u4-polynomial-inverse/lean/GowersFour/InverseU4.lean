import GowersFour.InverseU3
import GowersFour.FreimanRuzsa
/-!
# The inverse theorem for `U⁴` (Sections 8.3 and 9)

Many derivatives of `f` correlate with quadratic phases. The matrices of these phases are additive rarely and roughly,
so Theorem 2.1 fits a linear map to them, which is a trilinear form. We make that form integrable, integrate it, and
find the terms of lower degree with the inverse theorem for `U³`.
-/

noncomputable section

open Finset

namespace GowersFour

variable {p n : ℕ} [Fact p.Prime]

/-- The second derivative of a quadratic is a bilinear form. -/
theorem exists_hessian {Q : (Fin n → ZMod p) → ZMod p} (h : HasDegreeLE Q 2) :
    ∃ B : BilinearForm p (Fin n → ZMod p), ∀ a b x, ∂ b (∂ a Q) x = B a b := by
  have constant (a b x) : ∂ b (∂ a Q) x = ∂ b (∂ a Q) 0 := by
    obtain ⟨c, hc⟩ := hasDegreeLEIn_zero_iff.1 ((h.difference a).difference b)
    exact (hc x).trans (hc 0).symm
  have add (a b b') : ∂ (b + b') (∂ a Q) 0 = ∂ b (∂ a Q) 0 + ∂ b' (∂ a Q) 0 := by
    rw [← constant a b' b]
    simp only [fwdDiff, zero_add]
    ring
  have symm (a b) : ∂ b (∂ a Q) 0 = ∂ a (∂ b Q) 0 := by simp only [fwdDiff, zero_add, add_comm a b]; ring
  exact ⟨linearOfAdd (fun a => linearOfAdd (∂ · (∂ a Q) 0) (add a)) fun a a' => LinearMap.ext fun b =>
    (symm _ b).trans ((add b a a').trans (congrArg₂ _ (symm b a) (symm b a'))), constant⟩

/-- Steps 1 and 2 of Proposition 8.3: quadratic phases for many derivatives fit together into a trilinear form. -/
theorem trilinear_of_quadratics {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G] {f : G → ℂ} {A : Set G} {r : ℝ}
    (hf : OneBounded f) (hr : 1 ≤ r) (dense : Large p r Pr[a, a ∈ A]) (Q : G → G → ZMod p) (φ : G → BilinearForm p G)
    (hessian : ∀ a ∈ A, ∀ b c x, ∂ c (∂ b (Q a)) x = φ a b c)
    (correlates : ∀ a ∈ A, Large p r (correlation (Δ a f) fun x => ω (Q a x))) :
    ∃ T : TrilinearForm p G, Large p (1300 * (rankConstant p + 1) * r) (twisted₃ f T) := by
  -- A biased quadratic has small rank, so `φ` respects many quadruples up to small rank.
  have quadruples := many_quadruples hf dense correlates φ (rank · ≤ 18 * r) fun a₁ h₁ a₂ h₂ a₃ h₃ a₄ h₄ u v biased => by
    refine (large_rpow_iff.1 ((biased.pow 2).trans (mean_quadratic_phase fun b c x => ?_))).trans (by push_cast; linarith)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, ← hessian a₁ h₁ b c (u + x), ← hessian a₂ h₂ b c (v + x),
      ← hessian a₃ h₃ b c (u + x), ← hessian a₄ h₄ b c (v + x), fwdDiff, ← add_assoc]
    ring
  obtain ⟨T, B, affine⟩ := rank_freiman_ruzsa (r := 18 * r) (by linarith) (quadruples.mono (by linarith))
  -- An error of small rank costs little correlation.
  have mean := affine.mean (X := fun a => twisted₂ (Δ a f) (T a + B)) (s := 4 * (2 * (rankConstant p * (18 * r)) + 4 * r))
    (fun a ⟨ha, near⟩ => by
      have own : Large p (4 * r) (twisted₂ (Δ a f) (φ a)) := by
        rw [twisted₂_eq_gowersNorm (g := fun x => ω (Q a x)) (by simp only [Δ_phase, hessian a ha, implies_true])]
        exact ((correlates a ha).trans (norm_mean_le_gowersNorm 2 _)).pow 4
      exact own.twisted₂_of_agree (hf.deriv a) ((codim_ker _).trans_le near) fun b hb c _ =>
        (sub_eq_zero.1 (LinearMap.congr_fun (LinearMap.mem_ker.1 hb) c)).symm)
    fun _ => twisted₂_nonneg _ _
  refine ⟨T, ((mean.pow 8).trans (twisted₃_of_affine hf T B)).mono ?_⟩
  push_cast
  linarith [mul_nonneg (rankConstant_nonneg p) (zero_le_one.trans hr)]

variable (p)

/-- **Proposition 8.3.** If the `U⁴` norm is large, then the third derivatives correlate with a trilinear form. -/
theorem exists_trilinear : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} {f : (Fin n → ZMod p) → ℂ} {r : ℝ}, OneBounded f → 1 ≤ r →
    Large p r (gowersNorm 4 f) → ∃ T : TrilinearForm p (Fin n → ZMod p), Large p (C * r) (twisted₃ f T) := by
  obtain ⟨C, hC, inverse⟩ := inverse_U3 p
  refine ⟨1300 * (rankConstant p + 1) * (C * 17),
    one_le_mul_of_one_le_of_one_le (by linarith [rankConstant_nonneg p]) (by linarith), fun {n f r} hf hr h => ?_⟩
  let A := {a | Large p (16 * r + 1) (gowersNorm 3 (Δ a f))}
  have dense : Large p (16 * r + 1) Pr[a, a ∈ A] := .popular ((h.pow 16).trans <| (gowersNorm_succ 2 f).trans_le <|
    expect_le_expect fun a _ => gowersNorm_pow_le (hf.deriv a) 3) fun a => gowersNorm_le_one (hf.deriv a) 3
  choose! Q quadratic correlates using fun a (ha : a ∈ A) =>
    inverse (r := 17 * r) (hf.deriv a) (by linarith) (Large.mono ha (by linarith))
  choose! φ hessian using fun a ha => exists_hessian (quadratic a ha)
  have grows : 17 * r ≤ C * (17 * r) := le_mul_of_one_le_left (by linarith) hC
  rw [mul_assoc _ _ r, mul_assoc C]
  exact trilinear_of_quadratics hf (by linarith) (dense.mono (by linarith)) Q φ hessian correlates

/-- **Theorem 1.1(a).** -/
theorem inverse_U4_odd (odd : p ≠ 2) : ∃ C : ℝ, ∀ {n : ℕ} {f : (Fin n → ZMod p) → ℂ} {r : ℝ}, OneBounded f → 1 ≤ r →
    Large p r (gowersNorm 4 f) → ∃ P, HasDegreeLE P 3 ∧ Large p (C * r) (correlation f fun x => ω (P x)) := by
  have two : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨C, hC, trilinear⟩ := exists_trilinear p
  obtain ⟨C₂, -, inverse⟩ := inverse_U3 p
  refine ⟨C₂ * 32 * 584 * C, fun {n f r} hf hr h => ?_⟩
  have hCr := one_le_mul_of_one_le_of_one_le hC hr
  obtain ⟨_, h⟩ := trilinear hf hr h
  obtain ⟨_, symm, h⟩ := h.exists_symmetric hf
  obtain ⟨T, P, derivative, h⟩ := h.exists_cubic hf (by linarith) two symm
  rw [twisted₃_eq_gowersNorm (g := fun x => ω (P x)) (by simp only [Δ_phase, derivative, implies_true])] at h
  have bounded := hf.mul (oneBounded_phase P).conj
  obtain ⟨Q, quadratic, h⟩ := inverse bounded (by linarith) (h.trans (gowersNorm_pow_le bounded 3))
  have cubic : HasDegreeLE P 3 := hasDegreeLE_succ_iff.2 fun a => hasDegreeLE_succ_iff.2 fun b =>
    hasDegreeLE_succ_iff.2 fun c => hasDegreeLEIn_zero_iff.2 ⟨_, derivative a b c⟩
  exact ⟨fun x => P x + Q x, cubic.add (quadratic.mono (by omega)), by simpa only [correlation_add, mul_assoc] using h⟩

theorem phase_embed (t : ZMod 2) : ω (embed t) = ω t := by
  have value : ∀ t, (embed t).val = 4 * t.val := by decide
  rw [ZMod.stdAddChar_eq_exp_val, ZMod.stdAddChar_eq_exp_val, value]
  exact congrArg _ (by push_cast; ring)

/-- **Theorem 1.1(b)**, with the non-classical cubic taking values in `(1/8)ℤ/ℤ`. -/
theorem inverse_U4_two : ∃ C : ℝ, ∀ {n : ℕ} {f : (Fin n → ZMod 2) → ℂ} {r : ℝ}, OneBounded f → 1 ≤ r →
    Large 2 r (gowersNorm 4 f) → ∃ P : (Fin n → ZMod 2) → ZMod 8,
      (∀ a b c d x, ∂ d (∂ c (∂ b (∂ a P))) x = 0) ∧ Large 2 (C * r) (correlation f fun x => ω (P x)) := by
  obtain ⟨C, hC, trilinear⟩ := exists_trilinear 2
  obtain ⟨C₂, -, inverse⟩ := inverse_U3 2
  refine ⟨C₂ * 104 * 584 * C, fun {n f r} hf hr h => ?_⟩
  have hCr := one_le_mul_of_one_le_of_one_le hC hr
  obtain ⟨_, h⟩ := trilinear hf hr h
  obtain ⟨_, symm, h⟩ := h.exists_symmetric hf
  obtain ⟨T, symm, balanced, h⟩ := h.exists_balanced hf rfl symm
  obtain ⟨P, derivative⟩ := integrate_nonclassical symm balanced
  rw [twisted₃_eq_gowersNorm (g := fun x => ω (P x)) (by simp only [Δ_phase, derivative, phase_embed, implies_true])] at h
  have bounded := hf.mul (oneBounded_phase P).conj
  obtain ⟨Q, quadratic, h⟩ := inverse bounded (by linarith) (h.trans (gowersNorm_pow_le bounded 3))
  obtain ⟨B, hessian⟩ := exists_hessian quadratic
  refine ⟨fun x => P x + embed (Q x), fun a b c d x => ?_, by simpa only [correlation_add, phase_embed, mul_assoc] using h⟩
  simp only [← Pi.add_def, fwdDiff_add, fwdDiff_comp, funext (derivative a b c), funext (hessian a b)]
  simp [fwdDiff]

end GowersFour
