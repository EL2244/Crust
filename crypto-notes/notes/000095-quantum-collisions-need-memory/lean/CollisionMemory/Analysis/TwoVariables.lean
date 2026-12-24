import CollisionMemory.Analysis.Taylor
import CollisionMemory.Analysis.Gram

/-!
# Taylor coefficients in two variables

If `K β α` is the inner product of the vectors `v[conj β]` and `w[α]`, then its coefficient of `β^k α^i` is the inner product of
the Taylor coefficients `v_k` and `w_i`. So the coefficients of an entire Gram kernel form a Gram kernel.
-/

noncomputable section
namespace CollisionMemory
open Finset Filter ComplexConjugate
open scoped InnerProductSpace
variable {σ : Type} {F F' : ℂ → ℂ → ℂ}

/-- An entire function of two variables. -/
abbrev Entire₂ (F : ℂ → ℂ → ℂ) : Prop := Entire fun z : ℂ × ℂ => F z.1 z.2

/-- The coefficient of `β^k α^i` in `F β α`. -/
def taylorCoeff₂ (k i : ℕ) (F : ℂ → ℂ → ℂ) : ℂ := taylorCoeff i fun α => taylorCoeff k fun β => F β α

/-- A Taylor coefficient in one variable is an entire function of the others. -/
theorem entire_taylorCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ → ℂ}
    (hF : Entire fun z : E × ℂ => F z.1 z.2) (k : ℕ) : Entire fun w => taylorCoeff k (F w) := by
  refine ContDiff.div_const ?_ _
  induction k generalizing F with
  | zero => exact hF.comp (contDiff_id.prodMk contDiff_const)
  | succ k ih =>
    simp only [iteratedDeriv_succ']
    exact ih (ContDiff.fderiv_apply (f := fun z : E × ℂ => F z.1) (hF.comp (contDiff_fst.fst.prodMk contDiff_snd))
      contDiff_snd contDiff_const le_top)

namespace Entire₂

theorem apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (hF : Entire₂ F) {a b : E → ℂ} (ha : Entire a)
    (hb : Entire b) : Entire fun z => F (a z) (b z) :=
  ContDiff.comp hF (ha.prodMk hb)

theorem left (hF : Entire₂ F) (α : ℂ) : Entire fun β => F β α := hF.apply contDiff_id contDiff_const

theorem diagonal (hF : Entire₂ F) : Entire fun θ => F θ θ := hF.apply contDiff_id contDiff_id

theorem coeff (hF : Entire₂ F) (k : ℕ) : Entire fun α => taylorCoeff k fun β => F β α :=
  entire_taylorCoeff (F := fun α β => F β α) (hF.apply contDiff_snd contDiff_fst) k

/-- Cauchy's estimate on a torus. -/
theorem norm_taylorCoeff₂_le (hF : Entire₂ F) {r B : ℝ} (hr : 0 < r) (h : ∀ β α, ‖β‖ = r → ‖α‖ = r → ‖F β α‖ ≤ B)
    (k i : ℕ) : ‖taylorCoeff₂ k i F‖ ≤ B / r ^ k / r ^ i :=
  norm_taylorCoeff_le (hF.coeff k) hr (fun α hα => norm_taylorCoeff_le (hF.left α) hr (fun β hβ => h β α hβ hα) k) i

/-- The coefficients of the restriction to the diagonal. -/
theorem taylorCoeff_diagonal (hF : Entire₂ F) (n : ℕ) :
    taylorCoeff n (fun θ => F θ θ) = ∑ k ∈ range (n + 1), taylorCoeff₂ k (n - k) F := by
  have term (k : ℕ) : Entire fun θ => θ ^ k * taylorCoeff k fun β => F β θ := (contDiff_id.pow k).mul (hF.coeff k)
  have head := ContDiff.sum (s := range (n + 1)) fun k _ => term k
  obtain ⟨B, le⟩ := (isCompact_closedBall (0 : ℂ × ℂ) 1).exists_bound_of_continuousOn (ContDiff.continuous hF).continuousOn
  -- The remainder is of order θ^(n+1), so it does not contribute.
  have zero : taylorCoeff n (fun θ => F θ θ - ∑ k ∈ range (n + 1), θ ^ k * taylorCoeff k fun β => F β θ) = 0 := by
    refine norm_le_zero_iff.1 (nonpos_of_le_mul (C := 2 * B) fun r pos small => ?_)
    refine (norm_taylorCoeff_le (hF.diagonal.sub head) pos (B := B * r ^ (n + 1) * 2) (fun θ hθ => ?_) n).trans_eq
      ((div_eq_iff (pow_pos pos n).ne').2 (by ring))
    simpa only [hθ, mul_comm (θ ^ _)] using norm_sub_taylor_le (hF.left θ) (B := B) (z := θ)
      (fun β hβ => le (β, θ) (by simp [hβ]; linarith)) (hθ.trans_le small) (n + 1)
  rw [taylorCoeff_sub hF.diagonal head, sub_eq_zero, taylorCoeff_sum _ term] at zero
  refine zero.trans (sum_congr rfl fun k hk => ?_)
  rw [taylorCoeff₂, ← taylorCoeff_pow_mul (hF.coeff k) (n - k) k, Nat.sub_add_cancel (mem_range_succ_iff.1 hk)]

end Entire₂

theorem taylorCoeff₂_zero_zero (F : ℂ → ℂ → ℂ) : taylorCoeff₂ 0 0 F = F 0 0 := by simp [taylorCoeff₂]

theorem taylorCoeff₂_sub (hF : Entire₂ F) (hF' : Entire₂ F') (k i : ℕ) :
    taylorCoeff₂ k i (fun β α => F β α - F' β α) = taylorCoeff₂ k i F - taylorCoeff₂ k i F' :=
  (congrArg (taylorCoeff i) (funext fun α => taylorCoeff_sub (hF.left α) (hF'.left α) k)).trans
    (taylorCoeff_sub (hF.coeff k) (hF'.coeff k) i)

theorem taylorCoeff₂_pow_mul (hF : Entire₂ F) (k : ℕ) : taylorCoeff₂ k k (fun β α => (β * α) ^ k * F β α) = F 0 0 := by
  have shift {f : ℂ → ℂ} (hf : Entire f) : taylorCoeff k (fun z => z ^ k * f z) = f 0 := by
    simpa using taylorCoeff_pow_mul hf 0 k
  simp only [taylorCoeff₂, mul_pow, mul_assoc, fun α => shift ((contDiff_const (c := α ^ k)).mul (hF.left α))]
  exact shift (hF.apply contDiff_const contDiff_id)

/-! ## Vectors that depend on a setting -/

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : ℂ → H}

theorem continuous_of_continuous_inner (h : Continuous fun z : ℂ × ℂ => ⟪v z.1, v z.2⟫_ℂ) : Continuous v := by
  have distance (w : ℂ) : Continuous fun z => ‖v z - v w‖ := by
    have inner {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b) := h.comp (ha.prodMk hb)
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_sub_self]
    exact (Complex.continuous_re.comp ((((inner continuous_id continuous_id).sub (inner continuous_id continuous_const)).sub
      (inner continuous_const continuous_id)).add continuous_const)).sqrt
  exact continuous_iff_continuousAt.2 fun w => tendsto_iff_norm_sub_tendsto_zero.2 ((distance w).tendsto' w 0 (by simp))

/-- Cauchy's integral gives the `k`-th Taylor coefficient of `v` as a vector. -/
theorem exists_coefficient [CompleteSpace H] (hv : Continuous v) (k : ℕ) :
    ∃ w : H, ∀ x, (Entire fun z => ⟪x, v z⟫_ℂ) → taylorCoeff k (fun z => ⟪x, v z⟫_ℂ) = ⟪x, w⟫_ℂ := by
  refine ⟨(2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(0, 1), (1 / z ^ (k + 1)) • v z, fun x entire => ?_⟩
  have integrable : CircleIntegrable (fun z => (1 / z ^ (k + 1)) • v z) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one (by fun_prop (disch := intro z hz; aesop))
  have inside : ⟪x, ∮ z in C(0, 1), (1 / z ^ (k + 1)) • v z⟫_ℂ = ∮ z in C(0, 1), (1 / (z - 0) ^ (k + 1)) • ⟪x, v z⟫_ℂ := by
    simpa only [circleIntegral, map_smul, innerSL_apply_apply, sub_zero] using
      ((innerSL ℂ x).intervalIntegral_comp_comm integrable.out).symm
  rw [inner_smul_right, inside, taylorCoeff,
    (entire.differentiable (by simp)).differentiableOn.circleIntegral_one_div_sub_center_pow_smul one_pos, smul_eq_mul]
  field_simp

end

/-- **The Taylor coefficients of analytic vectors are vectors.** -/
theorem IsGram.taylorCoeff₂ {K : σ → σ → ℂ → ℂ → ℂ} (h : IsGram fun p q : ℂ × σ => K p.2 q.2 (conj p.1) q.1)
    (entire : ∀ s t, Entire₂ (K s t)) : IsGram fun p q : ℕ × σ => taylorCoeff₂ p.1 q.1 (K p.2 q.2) := by
  obtain ⟨H, _, _, _, v, eq⟩ := h.exists_vectors
  have continuous (s : σ) : Continuous fun α => v (α, s) := continuous_of_continuous_inner <|
    ((ContDiff.continuous (entire s s)).comp (Complex.continuous_conj.prodMap continuous_id)).congr fun z => eq (z.1, s) (z.2, s)
  choose w hw using fun p : ℕ × σ => exists_coefficient (continuous p.2) p.1
  have first (k : ℕ) (s t : σ) (α : ℂ) : taylorCoeff k (fun β => K s t β α) = ⟪w (k, s), v (α, t)⟫_ℂ := by
    rw [← inner_conj_symm, ← hw, ← taylorCoeff_conj]
    · exact congrArg _ (funext fun β => by simpa using eq (conj β, s) (α, t))
    · simp only [← eq]
      exact (entire t s).apply contDiff_const contDiff_id
  refine (isGram_inner w).congr fun (k, s) (i, t) => ?_
  simp only [CollisionMemory.taylorCoeff₂, first]
  exact (hw (i, t) _ (by simpa only [first] using (entire s t).coeff k)).symm

end CollisionMemory
