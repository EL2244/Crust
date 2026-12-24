import GowersFour.Correlation.Quadruples
import GowersFour.Forms.Symmetry
import Shared.Algebra.MvPolynomial.Differences
/-!
# The inverse theorems for `U²` and `U³` (Theorem 5.3)

The paper cites the polynomial inverse theorem for `U³`. Its proof is the proof for `U⁴` one degree down, where the
derivatives have linear phases and the quadruples are respected exactly.
-/

noncomputable section

open BigOperators Finset ComplexConjugate

namespace GowersFour

variable {p n : ℕ} [Fact p.Prime]

/-- The inverse theorem for `U²`, by Parseval's identity. -/
theorem inverse_U2 {f : (Fin n → ZMod p) → ℂ} (hf : OneBounded f) :
    ∃ ℓ : LinearForm p (Fin n → ZMod p), gowersNorm 2 f ^ 4 ≤ (correlation f fun x => ω (ℓ x)) ^ 2 := by
  have coeff (g : (Fin n → ZMod p) → ℂ) (ψ) : AddChar.coeff g ψ = 𝔼 x, g x * conj (ψ x) :=
    (Fintype.expect_eq_sum_div_card _).symm
  have parseval (g : (Fin n → ZMod p) → ℂ) := (AddChar.parseval g).trans (ex_unif_eq_expect _)
  have autocorrelation (ψ) : ‖AddChar.coeff (fun h => 𝔼 x, Δ h f x) ψ‖ = ‖AddChar.coeff f ψ‖ ^ 2 := by
    rw [← Complex.norm_of_nonneg (sq_nonneg _), coeff, coeff, ← meanDerivative_one]
    have character (h x) : Δ h ψ x = ψ h := by rw [Δ, ← AddChar.map_sub_eq_mul_conj, add_sub_cancel_left]
    simp only [meanDerivative, Δ_mul_conj, character, ← expect_mul]
  obtain ⟨ψ, largest⟩ := Finite.exists_max fun ψ => ‖AddChar.coeff f ψ‖ ^ 2
  obtain ⟨y, rfl⟩ := (ZMod.isPrimitive_stdAddChar p).dot_bijective.2 ψ
  refine ⟨linearOfAdd (y ⬝ᵥ ·) (dotProduct_add y), ?_⟩
  calc _ = 𝔼 h, ‖𝔼 x, Δ h f x‖ ^ 2 := (gowersNorm_succ 0 f).trans (expect_congr rfl fun _ _ => gowersNorm_one _)
    _ = ∑ ψ, ‖AddChar.coeff f ψ‖ ^ 2 * ‖AddChar.coeff f ψ‖ ^ 2 := by simp only [← parseval, autocorrelation, ← sq]
    _ ≤ (𝔼 x, ‖f x‖ ^ 2) * ‖AddChar.coeff f (ω.dot y)‖ ^ 2 := by
      rw [← parseval, Finset.sum_mul]
      exact Finset.sum_le_sum fun ψ _ => mul_le_mul_of_nonneg_left (largest ψ) (sq_nonneg _)
    _ ≤ _ := by
      rw [coeff]
      exact mul_le_of_le_one_left (sq_nonneg _) (expect_le univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (hf x))

/-- The linear phases of the derivatives fit together into a bilinear form. -/
theorem exists_bilinear {f : (Fin n → ZMod p) → ℂ} {r : ℝ} (hf : OneBounded f) (hr : 1 ≤ r)
    (h : Large p r (gowersNorm 3 f)) :
    ∃ B : BilinearForm p (Fin n → ZMod p), Large p (2000 * (martonConstant p + 1) * r) (twisted₂ f B) := by
  choose ℓ linear using fun a => inverse_U2 (hf.deriv a)
  have le_one (a) := correlation_le_one (hf.deriv a) (oneBounded_phase (ℓ a))
  let A := {a | Large p (8 * r + 1) (correlation (Δ a f) fun x => ω (ℓ a x))}
  have dense : Large p (8 * r + 1) Pr[a, a ∈ A] := .popular ((h.pow 8).trans <| (gowersNorm_succ 1 f).trans_le <|
    expect_le_expect fun a _ => (linear a).trans (pow_le_of_le_one (correlation_nonneg _ _) (le_one a) two_ne_zero)) le_one
  have quadruples := many_quadruples hf dense (fun _ ha => ha) ℓ (· = 0) fun a₁ _ a₂ _ a₃ _ a₄ _ u v biased =>
    by_contra fun ne => norm_pos_iff.1 biased.pos <| mean_linear_phase (fun a x => by
      simp only [fwdDiff, map_add, LinearMap.add_apply, LinearMap.sub_apply]; ring) ne
  obtain ⟨B, c, affine⟩ := exact_freiman_ruzsa quadruples
  have mean := affine.mean (X := fun a => twisted₁ (Δ a f) (B a + c)) (fun a ha => sub_eq_zero.1 ha.2 ▸ Large.pow ha.1 2)
    fun _ => twisted₁_nonneg _ _
  refine ⟨B, ((mean.pow 4).trans (twisted₂_of_affine hf B c)).mono ?_⟩
  push_cast
  linarith [martonConstant_nonneg p, mul_le_mul_of_nonneg_left hr (martonConstant_nonneg p)]

variable (p) in
/-- **Theorem 5.3, the polynomial inverse theorem for `U³`**, with bounds of the form `p ^ (-r)`. -/
theorem inverse_U3 : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} {f : (Fin n → ZMod p) → ℂ} {r : ℝ}, OneBounded f → 1 ≤ r →
    Large p r (gowersNorm 3 f) → ∃ Q, HasDegreeLE Q 2 ∧ Large p (C * r) (correlation f fun x => ω (Q x)) := by
  have nonneg := martonConstant_nonneg p
  refine ⟨152 * (2000 * (martonConstant p + 1)), by linarith, fun {n f r} hf hr h => ?_⟩
  obtain ⟨_, h⟩ := exists_bilinear hf hr h
  obtain ⟨B, Q, hessian, h⟩ := h.exists_quadratic hf (one_le_mul_of_one_le_of_one_le (by linarith) hr)
  rw [twisted₂_eq_gowersNorm (g := fun x => ω (Q x)) (by simp only [Δ_phase, hessian, implies_true]), ← mul_assoc] at h
  have bounded := hf.mul (oneBounded_phase Q).conj
  obtain ⟨ℓ, linear⟩ := inverse_U2 bounded
  have degree : HasDegreeLE Q 2 :=
    hasDegreeLE_succ_iff.2 fun a => hasDegreeLE_succ_iff.2 fun b => hasDegreeLEIn_zero_iff.2 ⟨_, hessian a b⟩
  refine ⟨fun x => Q x + ℓ x, degree.add (ℓ.hasDegreeLE.mono one_le_two), h.trans (linear.trans ?_)⟩
  rw [correlation_add]
  exact pow_le_of_le_one (correlation_nonneg _ _) (correlation_le_one bounded (oneBounded_phase _)) two_ne_zero

end GowersFour
