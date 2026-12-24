import Shared.Quantum.Definitions.Information
import Shared.Quantum.Entropy.Weights
import Shared.LinearAlgebra.Loewner

/-! # Klein's inequality and the monotonicity of relative entropy

If `ρ` and `σ` have the eigenvalues aᵢ, bⱼ and the eigenvectors uᵢ, vⱼ, then their relative entropy is that of the weights
p = aᵢ |⟨uᵢ|vⱼ⟩|² and q = bⱼ |⟨uᵢ|vⱼ⟩|² (Nussbaum and Szkoła). That gives Klein's inequality. For monotonicity it is enough to
show that a channel does not increase ∑ p² / (t p + q). This sum is the maximum over operators `X` of a quadratic expression
(Pusz and Woronowicz; Kosaki). By the Schwarz inequality, pulling `X` back through the channel does not decrease that
expression. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped ComplexOrder
variable {ι κ ε : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ε] {ρ σ : Op ι}

/-! ## The weights of Nussbaum and Szkoła -/

/-- The weights p = aᵢ |⟨uᵢ|vⱼ⟩|². -/
def leftWeight (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (p : ι × ι) : ℝ :=
  hρ.eigenvalues p.1 * ‖(hρ.eigenvectorsᴴ * hσ.eigenvectors) p.1 p.2‖ ^ 2

/-- The weights q = bⱼ |⟨uᵢ|vⱼ⟩|². -/
def rightWeight (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (p : ι × ι) : ℝ :=
  hσ.eigenvalues p.2 * ‖(hρ.eigenvectorsᴴ * hσ.eigenvectors) p.1 p.2‖ ^ 2

private theorem re_trace_eq (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (f g : ℝ → ℝ) : (cfc f ρ * cfc g σ).trace.re =
    ∑ p : ι × ι, f (hρ.eigenvalues p.1) * g (hσ.eigenvalues p.2) * ‖(hρ.eigenvectorsᴴ * hσ.eigenvectors) p.1 p.2‖ ^ 2 := by
  rw [hρ.trace_cfc_mul_cfc hσ, Fintype.sum_prod_type]; exact Complex.ofReal_re _

theorem sum_leftWeight (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ∑ p, leftWeight hρ hσ p = ρ.trace.re := by
  simpa only [hρ.cfc_id, hσ.cfc_one, mul_one, leftWeight] using (re_trace_eq hρ hσ (fun x => x) fun _ => 1).symm

theorem sum_rightWeight (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ∑ p, rightWeight hρ hσ p = σ.trace.re := by
  simpa only [hσ.cfc_id, hρ.cfc_one, one_mul, rightWeight] using (re_trace_eq hρ hσ (fun _ => 1) fun x => x).symm

theorem relativeEntropy_eq_sum_weights (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (h : Dominated (leftWeight hρ hσ) (rightWeight hρ hσ)) : relativeEntropy ρ σ =
      (∑ p, leftWeight hρ hσ p * (Real.log (leftWeight hρ hσ p) - Real.log (rightWeight hρ hσ p))) / Real.log 2 := by
  have h₁ := re_trace_eq hρ hσ (fun x => x * Real.logb 2 x) fun _ => 1
  have h₂ := re_trace_eq hρ hσ (fun x => x) (Real.logb 2)
  rw [hσ.cfc_one, mul_one, ← hρ.self_mul_cfc] at h₁
  rw [hρ.cfc_id] at h₂
  rw [relativeEntropy, mul_sub, trace_sub, Complex.sub_re, h₁, h₂, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun p _ => ?_
  trans leftWeight hρ hσ p * (Real.log (hρ.eigenvalues p.1) - Real.log (hσ.eigenvalues p.2)) / Real.log 2
  · simp only [leftWeight, Real.logb]; ring
  rcases h.zero_or_pos p with e | ⟨hp, hq⟩
  · simp [e]
  · rw [leftWeight, rightWeight, Real.log_mul (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne'),
      Real.log_mul (left_ne_zero_of_mul hq.ne') (right_ne_zero_of_mul hq.ne')]
    ring

theorem SupportedOn.dominated (h : SupportedOn ρ σ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Dominated (leftWeight hρ.1 hσ.1) (rightWeight hρ.1 hσ.1) where
  left_nonneg _ := mul_nonneg (hρ.eigenvalues_nonneg _) (sq_nonneg _)
  right_nonneg _ := mul_nonneg (hσ.eigenvalues_nonneg _) (sq_nonneg _)
  eq_zero := fun (i, j) e => by
    rcases mul_eq_zero.1 e with hb | hw
    · have col : ∀ k, (ρ * hσ.1.eigenvectors) k j = 0 :=
        congrFun (h (hσ.1.eigenvectorsᵀ j) (by rw [hσ.isHermitian.mulVec_eigenvectors, hb, zero_smul]))
      have : (hρ.1.eigenvectorsᴴ * (ρ * hσ.1.eigenvectors)) i j = 0 := by rw [mul_apply]; simp [col]
      rw [← Matrix.mul_assoc, hρ.isHermitian.isDiagonalization.conjTranspose_mul_eq, Matrix.mul_assoc, diagonal_mul] at this
      simpa [leftWeight] using this
    · exact mul_eq_zero_of_right _ hw

/-- Klein's inequality, for operators that need not have trace one. -/
theorem sub_trace_div_le_relativeEntropy (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SupportedOn ρ σ) :
    (ρ.trace.re - σ.trace.re) / Real.log 2 ≤ relativeEntropy ρ σ := by
  rw [relativeEntropy_eq_sum_weights hρ.1 hσ.1 (h.dominated hρ hσ), ← sum_leftWeight hρ.1 hσ.1, ← sum_rightWeight hρ.1 hσ.1]
  exact div_le_div_of_nonneg_right (h.dominated hρ hσ).gibbs (Real.log_nonneg one_le_two)

/-- Klein's inequality. -/
theorem relativeEntropy_nonneg (hρ : IsDensity ρ) (hσ : IsDensity σ) (h : SupportedOn ρ σ) : 0 ≤ relativeEntropy ρ σ := by
  simpa [hρ.trace_eq_one, hσ.trace_eq_one] using sub_trace_div_le_relativeEntropy hρ.posSemidef hσ.posSemidef h

/-! ## The variational formula -/

private def quadratic (ρ σ : Op ι) (t : ℝ) (X : Op ι) : ℝ :=
  2 * expectation X ρ - t * expectation (X * Xᴴ) ρ - expectation (Xᴴ * X) σ

private theorem expectation_eq_sum (hρ : ρ.IsHermitian) {B : Op ι} (Y Z : Op ι)
    (h : hρ.eigenvectorsᴴ * B * hρ.eigenvectors = Y * Zᴴ) :
    expectation B ρ = ∑ i, ∑ j, hρ.eigenvalues i * ((Y i j).re * (Z i j).re + (Y i j).im * (Z i j).im) := by
  rw [expectation, trace_mul_comm, hρ.isDiagonalization.trace_mul_eq, h]
  simp [mul_apply, mul_sum]

/-- In the two eigenbases, the quadratic expression is a sum of terms that each involve one entry of `X`. -/
private theorem quadratic_eq (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (t : ℝ) {X Z W : Op ι}
    (hZ : hρ.eigenvectorsᴴ * X * hσ.eigenvectors = Z) (hW : hρ.eigenvectorsᴴ * hσ.eigenvectors = W) :
    quadratic ρ σ t X = ∑ i, ∑ j, (2 * hρ.eigenvalues i * ((Z i j).re * (W i j).re + (Z i j).im * (W i j).im) -
      (t * hρ.eigenvalues i + hσ.eigenvalues j) * ((Z i j).re ^ 2 + (Z i j).im ^ 2)) := by
  have cancel {τ : Op ι} (h : τ.IsHermitian) (M : Op ι) : h.eigenvectors * (h.eigenvectorsᴴ * M) = M := by
    rw [← Matrix.mul_assoc, h.isDiagonalization.mul_conjTranspose_self, Matrix.one_mul]
  rw [quadratic, expectation_eq_sum hρ Z W (by simp [← hZ, ← hW, Matrix.mul_assoc, cancel hσ]),
    expectation_eq_sum hρ Z Z (by simp [← hZ, Matrix.mul_assoc, cancel hσ]),
    (expectation_eq_sum hσ Zᴴ Zᴴ (by simp [← hZ, Matrix.mul_assoc, cancel hρ])).trans sum_comm]
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp; ring

/-- One term: its distance from its maximum is a square. -/
private theorem term_eq {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (z w : ℂ) :
    2 * a * (z.re * w.re + z.im * w.im) - (t * a + b) * (z.re ^ 2 + z.im ^ 2) =
      (a * ‖w‖ ^ 2) ^ 2 / (t * (a * ‖w‖ ^ 2) + b * ‖w‖ ^ 2) - (t * a + b) * ‖z - (a / (t * a + b) : ℝ) * w‖ ^ 2 := by
  have e : (a * ‖w‖ ^ 2) ^ 2 / (t * (a * ‖w‖ ^ 2) + b * ‖w‖ ^ 2) = a * (a / (t * a + b)) * ‖w‖ ^ 2 := by
    by_cases hw : ‖w‖ ^ 2 = 0
    · rw [hw]; simp
    · rw [← mul_assoc, ← add_mul, sq, mul_div_assoc, mul_div_mul_right _ _ hw]; ring
  have hr : (t * a + b) * (a / (t * a + b)) = a := by
    rcases ha.eq_or_lt with rfl | pos
    · simp
    · exact mul_div_cancel₀ _ (by positivity)
  rw [e]
  generalize a / (t * a + b) = r at hr
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (r * (w.re ^ 2 + w.im ^ 2) - 2 * (z.re * w.re + z.im * w.im)) * hr

private theorem quadratic_le (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {t : ℝ} (ht : 0 < t) (X : Op ι) :
    quadratic ρ σ t X ≤ ∑ p, leftWeight hρ.1 hσ.1 p ^ 2 / (t * leftWeight hρ.1 hσ.1 p + rightWeight hρ.1 hσ.1 p) := by
  rw [quadratic_eq hρ.1 hσ.1 t rfl rfl, Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have ha := hρ.eigenvalues_nonneg i
  have hb := hσ.eigenvalues_nonneg j
  rw [term_eq ha hb ht]
  exact sub_le_self _ (by positivity)

private theorem exists_quadratic_eq (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ∃ X, quadratic ρ σ t X = ∑ p, leftWeight hρ.1 hσ.1 p ^ 2 / (t * leftWeight hρ.1 hσ.1 p + rightWeight hρ.1 hσ.1 p) := by
  let Z : Op ι := of fun i j =>
    (hρ.1.eigenvalues i / (t * hρ.1.eigenvalues i + hσ.1.eigenvalues j) : ℝ) * (hρ.1.eigenvectorsᴴ * hσ.1.eigenvectors) i j
  refine ⟨hρ.1.eigenvectors * Z * hσ.1.eigenvectorsᴴ, ?_⟩
  rw [quadratic_eq hρ.1 hσ.1 t (Z := Z) _ rfl, Fintype.sum_prod_type]
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [term_eq (hρ.eigenvalues_nonneg i) (hσ.eigenvalues_nonneg j) ht]
    simp [Z, leftWeight, rightWeight]
  · simp only [← Matrix.mul_assoc, hρ.1.isDiagonalization.conjTranspose_mul_self, Matrix.one_mul]
    rw [Matrix.mul_assoc, hσ.1.isDiagonalization.conjTranspose_mul_self, Matrix.mul_one]

/-! ## Channels -/

variable {K : ε → Matrix κ ι ℂ}

omit [DecidableEq ι] [DecidableEq κ] in
private theorem expectation_pullBack (K : ε → Matrix κ ι ℂ) (Y : Op κ) (ρ : Op ι) :
    expectation Y (∑ e, K e * ρ * (K e)ᴴ) = expectation (∑ e, (K e)ᴴ * Y * K e) ρ := by
  simp only [expectation, Finset.mul_sum, Finset.sum_mul, trace_sum]
  refine congrArg Complex.re (sum_congr rfl fun e _ => ?_)
  rw [← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq κ] in
/-- The Schwarz inequality for the adjoint of a channel. -/
theorem schwarz (hK : ∑ e, (K e)ᴴ * K e = 1) (Y : Op κ) :
    (∑ e, (K e)ᴴ * (Yᴴ * Y) * K e - (∑ e, (K e)ᴴ * Y * K e)ᴴ * ∑ e, (K e)ᴴ * Y * K e).PosSemidef := by
  generalize hX : ∑ e, (K e)ᴴ * Y * K e = X
  have expand (e : ε) : (Y * K e - K e * X)ᴴ * (Y * K e - K e * X) = (K e)ᴴ * (Yᴴ * Y) * K e - ((K e)ᴴ * Y * K e)ᴴ * X -
      Xᴴ * ((K e)ᴴ * Y * K e) + Xᴴ * ((K e)ᴴ * K e) * X := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  have := posSemidef_sum univ fun e _ => posSemidef_conjTranspose_mul_self (Y * K e - K e * X)
  simpa only [expand, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← conjTranspose_sum, hX, hK,
    mul_one, sub_add_cancel] using this

omit [DecidableEq κ] in
private theorem quadratic_pullBack (hK : ∑ e, (K e)ᴴ * K e = 1) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {t : ℝ} (ht : 0 < t)
    (Y : Op κ) :
    quadratic (∑ e, K e * ρ * (K e)ᴴ) (∑ e, K e * σ * (K e)ᴴ) t Y ≤ quadratic ρ σ t (∑ e, (K e)ᴴ * Y * K e) := by
  have key {τ : Op ι} (hτ : τ.PosSemidef) (Y : Op κ) : expectation ((∑ e, (K e)ᴴ * Y * K e)ᴴ * ∑ e, (K e)ᴴ * Y * K e) τ ≤
      expectation (∑ e, (K e)ᴴ * (Yᴴ * Y) * K e) τ := by
    have := (schwarz hK Y).re_trace_mul_nonneg hτ
    rwa [sub_mul, trace_sub, RCLike.re_to_complex, Complex.sub_re, sub_nonneg] at this
  have adj : ∑ e, (K e)ᴴ * Yᴴ * K e = (∑ e, (K e)ᴴ * Y * K e)ᴴ := by simp [conjTranspose_sum, Matrix.mul_assoc]
  have h₁ := key hρ Yᴴ
  rw [adj, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h₁
  simp only [quadratic, expectation_pullBack]
  linarith [key hσ Y, mul_le_mul_of_nonneg_left h₁ ht.le]

omit [DecidableEq κ] in
theorem SupportedOn.kraus (h : SupportedOn ρ σ) (hσ : σ.PosSemidef) (K : ε → Matrix κ ι ℂ) :
    SupportedOn (∑ e, K e * ρ * (K e)ᴴ) (∑ e, K e * σ * (K e)ᴴ) := fun v hv => by
  have zero : ∑ e, star ((K e)ᴴ *ᵥ v) ⬝ᵥ σ *ᵥ (K e)ᴴ *ᵥ v = 0 := by
    have := congrArg (star v ⬝ᵥ ·) hv
    simpa only [sum_mulVec, dotProduct_sum, dotProduct_zero, ← mulVec_mulVec, star_mulVec, conjTranspose_conjTranspose,
      ← dotProduct_mulVec] using this
  rw [sum_eq_zero_iff_of_nonneg fun e _ => hσ.dotProduct_mulVec_nonneg _] at zero
  rw [sum_mulVec]
  refine sum_eq_zero fun e he => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, h _ (hσ.dotProduct_mulVec_zero_iff.1 (zero e he)), mulVec_zero]

/-- The monotonicity of relative entropy (Lindblad; Uhlmann), for a channel given by Kraus operators. -/
theorem relativeEntropy_kraus_le (hK : ∑ e, (K e)ᴴ * K e = 1) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SupportedOn ρ σ) :
    relativeEntropy (∑ e, K e * ρ * (K e)ᴴ) (∑ e, K e * σ * (K e)ᴴ) ≤ relativeEntropy ρ σ := by
  have pos {τ : Op ι} (hτ : τ.PosSemidef) : (∑ e, K e * τ * (K e)ᴴ).PosSemidef :=
    posSemidef_sum _ fun e _ => hτ.mul_mul_conjTranspose_same _
  have before := h.dominated hρ hσ
  have after := (h.kraus hσ K).dominated (pos hρ) (pos hσ)
  rw [relativeEntropy_eq_sum_weights hρ.1 hσ.1 before, relativeEntropy_eq_sum_weights (pos hρ).1 (pos hσ).1 after]
  refine div_le_div_of_nonneg_right (before.sum_mul_log_le after ?_ fun t ht => ?_) (Real.log_nonneg one_le_two)
  · rw [sum_leftWeight hρ.1 hσ.1, sum_leftWeight (pos hρ).1 (pos hσ).1]
    simpa only [expectation, Matrix.mul_one, hK, Matrix.one_mul] using expectation_pullBack K 1 ρ
  · obtain ⟨Y, hY⟩ := exists_quadratic_eq (pos hρ) (pos hσ) ht
    exact hY.ge.trans ((quadratic_pullBack hK hρ hσ ht Y).trans (quadratic_le hρ hσ ht _))

omit [DecidableEq κ] in
theorem IsChannel.supportedOn {Φ : Op ι → Op κ} (hΦ : IsChannel Φ) (hσ : σ.PosSemidef) (h : SupportedOn ρ σ) :
    SupportedOn (Φ ρ) (Φ σ) := by
  obtain ⟨n, K, -, e⟩ := hΦ
  rw [e, e]; exact h.kraus hσ K

/-- A channel does not increase the relative entropy. -/
theorem IsChannel.relativeEntropy_le {Φ : Op ι → Op κ} (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : SupportedOn ρ σ) : relativeEntropy (Φ ρ) (Φ σ) ≤ relativeEntropy ρ σ := by
  obtain ⟨n, K, hK, e⟩ := hΦ
  rw [e, e]; exact relativeEntropy_kraus_le hK hρ hσ h

end Shared.Quantum
