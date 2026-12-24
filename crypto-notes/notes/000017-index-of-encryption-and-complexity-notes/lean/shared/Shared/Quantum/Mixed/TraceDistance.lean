import Shared.Quantum.Mixed.Dilation
import Shared.Quantum.Definitions.Information
import Shared.LinearAlgebra.TraceNorm

/-! # Trace distance

The trace distance of two states is the largest advantage with which a measurement tells them apart. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker ComplexOrder
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ σ M : Op ι}

/-! ## It is a metric -/

theorem traceDist_nonneg (ρ σ : Op ι) : 0 ≤ traceDist ρ σ := div_nonneg (traceNorm_nonneg _) zero_le_two

@[simp] theorem traceDist_self (ρ : Op ι) : traceDist ρ ρ = 0 := by simp [traceDist, traceNorm_zero]

theorem traceDist_eq_zero : traceDist ρ σ = 0 ↔ ρ = σ := by simp [traceDist, traceNorm_eq_zero, sub_eq_zero]

theorem traceDist_comm (ρ σ : Op ι) : traceDist ρ σ = traceDist σ ρ := by rw [traceDist, traceNorm_sub_comm, traceDist]

theorem traceDist_triangle (ρ σ τ : Op ι) : traceDist ρ τ ≤ traceDist ρ σ + traceDist σ τ := by
  unfold traceDist; linarith [traceNorm_sub_le_add_sub ρ σ τ]

theorem traceDist_le_sum_range (ρ : ℕ → Op ι) : ∀ t, traceDist (ρ 0) (ρ t) ≤ ∑ s ∈ range t, traceDist (ρ s) (ρ (s + 1))
  | 0 => by simp
  | t + 1 => by rw [sum_range_succ]; linarith [traceDist_triangle (ρ 0) (ρ t) (ρ (t + 1)), traceDist_le_sum_range ρ t]

theorem traceDist_smul {c : ℝ} (hc : 0 ≤ c) (ρ σ : Op ι) : traceDist (c • ρ) (c • σ) = c * traceDist ρ σ := by
  rw [traceDist, ← smul_sub, traceNorm_real_smul, abs_of_nonneg hc, traceDist, mul_div_assoc]

theorem traceDist_sum_le (s : Finset α) (ρ σ : α → Op ι) :
    traceDist (∑ a ∈ s, ρ a) (∑ a ∈ s, σ a) ≤ ∑ a ∈ s, traceDist (ρ a) (σ a) := by
  simp only [traceDist, ← sum_sub_distrib, ← sum_div]
  exact div_le_div_of_nonneg_right (traceNorm_sum_le _ _) zero_le_two

/-- Joint convexity. -/
theorem traceDist_mixture_le {s : Finset α} {p : α → ℝ} (hp : ∀ a ∈ s, 0 ≤ p a) (ρ σ : α → Op ι) :
    traceDist (∑ a ∈ s, p a • ρ a) (∑ a ∈ s, p a • σ a) ≤ ∑ a ∈ s, p a * traceDist (ρ a) (σ a) :=
  (traceDist_sum_le s _ _).trans_eq (sum_congr rfl fun a ha => traceDist_smul (hp a ha) _ _)

theorem IsDensity.traceNorm_eq (h : IsDensity ρ) : ρ.traceNorm = 1 := h.posSemidef.traceNorm_eq.trans h.re_trace

theorem traceDist_le_one (hρ : IsDensity ρ) (hσ : IsDensity σ) : traceDist ρ σ ≤ 1 := by
  unfold traceDist; linarith [traceNorm_sub_le ρ σ, hρ.traceNorm_eq, hσ.traceNorm_eq]

/-! ## The theorem of Holevo and Helstrom -/

theorem IsEffect.abs_expectation_le_traceNorm (hM : IsEffect M) (X : Op ι) : |expectation M X| ≤ X.traceNorm :=
  (Complex.abs_re_le_norm _).trans (norm_trace_mul_le_traceNorm (hM.posSemidef.opNorm_le_one hM.le_one) X)

theorem IsEffect.abs_expectation_sub_le_of_trace_eq (hM : IsEffect M) (h : ρ.trace = σ.trace) :
    |expectation M ρ - expectation M σ| ≤ traceDist ρ σ := by
  have := norm_two_mul_trace_sub_le_traceNorm hM.posSemidef hM.le_one (ρ - σ)
  rw [trace_sub, h, sub_self, sub_zero, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp] at this
  rw [← expectation_sub_right, traceDist, expectation]
  linarith [Complex.abs_re_le_norm (M * (ρ - σ)).trace]

/-- No test has an advantage above the trace distance. -/
theorem IsEffect.abs_expectation_sub_le (hM : IsEffect M) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    |expectation M ρ - expectation M σ| ≤ traceDist ρ σ :=
  hM.abs_expectation_sub_le_of_trace_eq (hρ.trace_eq_one.trans hσ.trace_eq_one.symm)

/-- Some projective test attains the trace distance. -/
theorem exists_projection_eq_traceDist (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    ∃ P : Op ι, IsStarProjection P ∧ expectation P ρ - expectation P σ = traceDist ρ σ := by
  obtain ⟨P, hP, e⟩ := (hρ.isHermitian.sub hσ.isHermitian).exists_projection_traceNorm
  change 2 * expectation P (ρ - σ) - (ρ - σ).trace.re = _ at e
  rw [trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self, Complex.zero_re, expectation_sub_right] at e
  exact ⟨P, hP, by unfold traceDist; linarith⟩

theorem traceDist_le_iff (hρ : IsDensity ρ) (hσ : IsDensity σ) {ε : ℝ} :
    traceDist ρ σ ≤ ε ↔ ∀ P : Op ι, IsStarProjection P → expectation P ρ - expectation P σ ≤ ε :=
  ⟨fun h _ hP => (le_abs_self _).trans (((isEffect_of_isProjection hP).abs_expectation_sub_le hρ hσ).trans h), fun h =>
    let ⟨P, hP, e⟩ := exists_projection_eq_traceDist hρ hσ; e ▸ h P hP⟩

/-! ## Channels do not increase it -/

theorem traceNorm_traceRight_le (X : Op (ι × κ)) : (traceRight X).traceNorm ≤ X.traceNorm := by
  obtain ⟨U, hU, e⟩ := exists_unitary_trace_mul_eq_traceNorm (traceRight X)
  have := re_trace_mul_le_traceNorm (opNorm_le_one_of_isometry ((isUnitary_iff_mem.2 hU).kronecker (isUnitary_one (ι := κ)))) X
  rwa [← trace_mul_traceRight, e, RCLike.ofReal_re] at this

theorem IsChannel.traceNorm_le {Φ : Op ι → Op κ} (h : IsChannel Φ) (X : Op ι) : (Φ X).traceNorm ≤ X.traceNorm := by
  obtain ⟨V, hV, e⟩ := h.exists_isometry
  exact e X ▸ (traceNorm_traceRight_le _).trans_eq (traceNorm_isometry_conj hV X)

theorem IsChannel.traceDist_le {Φ : Op ι → Op κ} (h : IsChannel Φ) (ρ σ : Op ι) : traceDist (Φ ρ) (Φ σ) ≤ traceDist ρ σ :=
  div_le_div_of_nonneg_right (h.hasKraus.map_sub ρ σ ▸ h.traceNorm_le (ρ - σ)) zero_le_two

theorem traceDist_traceRight_le (ρ σ : Op (ι × κ)) : traceDist (traceRight ρ) (traceRight σ) ≤ traceDist ρ σ :=
  isChannel_traceRight.traceDist_le ρ σ

theorem traceDist_traceLeft_le (ρ σ : Op (ι × κ)) : traceDist (traceLeft ρ) (traceLeft σ) ≤ traceDist ρ σ :=
  isChannel_traceLeft.traceDist_le ρ σ

theorem IsIsometry.traceDist_conj {V : Matrix κ ι ℂ} (h : IsIsometry V) (ρ σ : Op ι) :
    traceDist (V * ρ * Vᴴ) (V * σ * Vᴴ) = traceDist ρ σ := by
  rw [traceDist, ← Matrix.sub_mul, ← Matrix.mul_sub, traceNorm_isometry_conj h, traceDist]

/-! ## Products and classical states -/

theorem IsDensity.traceDist_kronecker_right {τ : Op κ} (h : IsDensity τ) (ρ σ : Op ι) :
    traceDist (ρ ⊗ₖ τ) (σ ⊗ₖ τ) = traceDist ρ σ := by
  rw [traceDist, show ρ ⊗ₖ τ - σ ⊗ₖ τ = (ρ - σ) ⊗ₖ τ by ext; simp [sub_mul], traceNorm_kronecker, h.traceNorm_eq, mul_one, traceDist]

theorem IsDensity.traceDist_kronecker_left {τ : Op κ} (h : IsDensity τ) (ρ σ : Op ι) :
    traceDist (τ ⊗ₖ ρ) (τ ⊗ₖ σ) = traceDist ρ σ := by
  rw [traceDist, show τ ⊗ₖ ρ - τ ⊗ₖ σ = τ ⊗ₖ (ρ - σ) by ext; simp [mul_sub], traceNorm_kronecker, h.traceNorm_eq, one_mul, traceDist]

theorem traceDist_kronecker_le (ρ : Op ι) (hσ : IsDensity σ) {τ : Op κ} (hτ : IsDensity τ) (ω : Op κ) :
    traceDist (ρ ⊗ₖ τ) (σ ⊗ₖ ω) ≤ traceDist ρ σ + traceDist τ ω := by
  simpa only [hτ.traceDist_kronecker_right, hσ.traceDist_kronecker_left] using traceDist_triangle (ρ ⊗ₖ τ) (σ ⊗ₖ τ) (σ ⊗ₖ ω)

/-- For diagonal states it is the statistical distance. -/
theorem traceDist_diagonal (p q : ι → ℂ) : traceDist (diagonal p) (diagonal q) = (∑ i, ‖p i - q i‖) / 2 := by
  rw [traceDist, diagonal_sub, traceNorm_diagonal]

theorem traceDist_controlled [Fintype α] [DecidableEq α] (ρ σ : α → Op ι) :
    traceDist (controlled ρ) (controlled σ) = ∑ a, traceDist (ρ a) (σ a) := by
  have : controlled ρ - controlled σ = (blockDiagonal fun a => ρ a - σ a).submatrix (Equiv.prodComm α ι) (Equiv.prodComm α ι) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases e : a = b <;> simp [controlled_apply, blockDiagonal_apply, e]
  rw [traceDist, this, traceNorm_submatrix_equiv, traceNorm_blockDiagonal, sum_div]; rfl

/-- The outcomes of a measurement are within the trace distance. -/
theorem IsPOVM.sum_abs_expectation_sub_le [Fintype α] {M : α → Op ι} (h : IsPOVM M) (ρ σ : Op ι) :
    (∑ a, |expectation (M a) ρ - expectation (M a) σ|) / 2 ≤ traceDist ρ σ := by
  classical
  refine le_trans ?_ (h.isChannel.traceDist_le ρ σ)
  rw [traceDist_diagonal]
  exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => Complex.abs_re_le_norm ((M a * ρ).trace - (M a * σ).trace)) zero_le_two

/-! ## Pure states -/

theorem traceDist_ketbra_le_mul (φ ψ : Ket ι) : traceDist (ketbra φ φ) (ketbra ψ ψ) ≤ ‖φ - ψ‖₂ * ‖φ + ψ‖₂ / 2 :=
  div_le_div_of_nonneg_right (traceNorm_vecMulVec_sub_le φ ψ) zero_le_two

theorem traceDist_ketbra_le {φ ψ : Ket ι} (hφ : IsState φ) (hψ : IsState ψ) : traceDist (ketbra φ φ) (ketbra ψ ψ) ≤ ‖φ - ψ‖₂ := by
  have := norm₂_add_le φ ψ
  rw [hφ.norm₂_eq, hψ.norm₂_eq] at this
  linarith [traceDist_ketbra_le_mul φ ψ, mul_le_mul_of_nonneg_left this (norm₂_nonneg (φ - ψ))]

theorem traceDist_ketbra {φ ψ : Ket ι} (hφ : IsState φ) (hψ : IsState ψ) :
    traceDist (ketbra φ φ) (ketbra ψ ψ) = √(1 - ‖braket φ ψ‖ ^ 2) := by
  -- With s = 1 - |⟨φ|ψ⟩|², the difference X has X³ = s X and tr X² = 2 s.
  have idem {u : Ket ι} (h : IsState u) : ketbra u u * ketbra u u = ketbra u u := by
    rw [mul_ketbra, ketbra_mulVec, h.braket_self, one_smul]
  have three (u v : Ket ι) : ketbra u u * ketbra v v * ketbra u u = (‖braket u v‖ ^ 2) • ketbra u u := by
    rw [mul_ketbra, ← mulVec_mulVec, ketbra_mulVec v, mulVec_smul, ketbra_mulVec, smul_smul, ← star_braket u v, mul_comm,
      Complex.star_def, Complex.mul_conj, Complex.sq_norm]
    ext; simp [ketbra_apply, mul_assoc]
  have PQP := three φ ψ
  have QPQ := three ψ φ
  have tr := expectation_ketbra_ketbra φ ψ
  rw [norm_braket_comm] at QPQ
  have hP := hφ.isDensity
  have hQ := hψ.isDensity
  have PP := idem hφ
  have QQ := idem hψ
  generalize ketbra φ φ = P at *
  generalize ketbra ψ ψ = Q at *
  generalize ‖braket φ ψ‖ ^ 2 = t at *
  obtain ⟨U, x, d⟩ : ∃ U x, (P - Q).IsDiagonalization U x := ⟨_, _, (hP.isHermitian.sub hQ.isHermitian).isDiagonalization⟩
  have cube : (P - Q) * (P - Q) * (P - Q) = (1 - t) • (P - Q) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, PP, QQ, PQP, QPQ, Matrix.mul_assoc Q P P, Matrix.mul_assoc P Q Q, sub_smul, smul_sub, one_smul]
    abel
  have square : ∑ i, x i * x i = 2 * (1 - t) := by
    rw [← (d.mul d).re_trace_eq]
    change expectation (P - Q) (P - Q) = _
    simp only [expectation_sub_left, expectation_sub_right, expectation_comm Q P, tr]
    simp only [expectation, PP, QQ, hP.re_trace, hQ.re_trace]; ring
  have each (i) : |x i| = x i * x i / √(1 - t) := by
    have := congrFun₂ ((cube ▸ ((d.mul d).mul d).conj_eq).symm.trans (d.smul (1 - t)).conj_eq) i i
    rw [diagonal_apply_eq, diagonal_apply_eq, RCLike.ofReal_inj, mul_eq_mul_right_iff] at this
    rcases this with h | h
    · rw [← h, Real.div_sqrt, Real.sqrt_mul_self_eq_abs]
    · simp [h]
  rw [traceDist, d.traceNorm_eq, sum_congr rfl fun i _ => each i, ← sum_div, square, mul_div_assoc, Real.div_sqrt]; ring

end Shared.Quantum
