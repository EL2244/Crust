import Shared.Quantum.Mixed.TraceDistance
import Shared.Quantum.Mixed.Purification

/-! # Fidelity

Everything here rests on one formula: the fidelity of `A Aᴴ` and `B Bᴴ` is the trace norm of `Aᴴ B`. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker ComplexOrder
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] {ρ σ : Op ι}

theorem fidelity_mul_conjTranspose (A : Matrix ι κ ℂ) (B : Matrix ι μ ℂ) : fidelity (A * Aᴴ) (B * Bᴴ) = (Aᴴ * B).traceNorm := by
  -- The trace norm of X depends only on Xᴴ X.
  have step {ν ν' : Type} [Fintype ν] [Fintype ν'] [DecidableEq ν'] (C : Matrix ι ν ℂ) (X : Matrix ι ν' ℂ) :
      ((C * Cᴴ).sqrt * X).traceNorm = (Cᴴ * X).traceNorm := by
    have : ((C * Cᴴ).sqrt * X)ᴴ * ((C * Cᴴ).sqrt * X) = (Cᴴ * X)ᴴ * (Cᴴ * X) := by
      rw [Matrix.conjTranspose_mul, conjTranspose_sqrt, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ X,
        (posSemidef_self_mul_conjTranspose C).sqrt_mul_self]
      simp only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← RCLike.ofReal_inj (K := ℂ), ← trace_sqrt_eq_traceNorm, ← trace_sqrt_eq_traceNorm, this]
  rw [fidelity, step, ← traceNorm_conjTranspose, Matrix.conjTranspose_mul, conjTranspose_sqrt, step, ← Matrix.conjTranspose_mul,
    traceNorm_conjTranspose]

theorem fidelity_nonneg (ρ σ : Op ι) : 0 ≤ fidelity ρ σ := traceNorm_nonneg _

theorem fidelity_comm (ρ σ : Op ι) : fidelity ρ σ = fidelity σ ρ := by
  rw [fidelity, ← traceNorm_conjTranspose, Matrix.conjTranspose_mul, conjTranspose_sqrt, conjTranspose_sqrt, fidelity]

theorem IsDensity.fidelity_self (h : IsDensity ρ) : fidelity ρ ρ = 1 := by rw [fidelity, h.posSemidef.sqrt_mul_self, h.traceNorm_eq]

theorem fidelity_kronecker {τ ω : Op κ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ω.PosSemidef) :
    fidelity (ρ ⊗ₖ τ) (σ ⊗ₖ ω) = fidelity ρ σ * fidelity τ ω := by
  rw [fidelity, hρ.sqrt_kronecker hτ, hσ.sqrt_kronecker hω, ← mul_kronecker_mul, traceNorm_kronecker]; rfl

theorem IsIsometry.fidelity_conj {V : Matrix κ ι ℂ} (h : IsIsometry V) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity (V * ρ * Vᴴ) (V * σ * Vᴴ) = fidelity ρ σ := by
  obtain ⟨A, rfl⟩ := exists_eq_mul_conjTranspose hρ
  obtain ⟨B, rfl⟩ := exists_eq_mul_conjTranspose hσ
  have e (C : Op ι) : V * (C * Cᴴ) * Vᴴ = V * C * (V * C)ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e, e, fidelity_mul_conjTranspose, fidelity_mul_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᴴ, h.conjTranspose_mul, Matrix.one_mul]

/-- The fidelity with a pure state is √⟨ψ|ρ|ψ⟩. -/
theorem fidelity_ketbra_right (hρ : ρ.PosSemidef) (ψ : Ket ι) : fidelity ρ (ketbra ψ ψ) = √(expectation ρ (ketbra ψ ψ)) := by
  obtain ⟨A, rfl⟩ := exists_eq_mul_conjTranspose hρ
  have : ketbra ψ ψ = ketbra ψ (ket ()) * (ketbra ψ (ket ()))ᴴ := by ext; simp [mul_apply, ketbra_apply]
  conv_lhs => rw [this, fidelity_mul_conjTranspose, mul_ketbra]
  refine (traceNorm_vecMulVec (Aᴴ *ᵥ ψ) (star (ket ()))).trans ?_
  rw [expectation_ketbra, ← mulVec_mulVec, braket_mulVec_right, ← normSq_eq_re,
    show ‖star (ket ())‖₂ = 1 by simp [norm₂_eq_sqrt, normSq], mul_one, norm₂_eq_sqrt]

theorem fidelity_ketbra (φ ψ : Ket ι) : fidelity (ketbra φ φ) (ketbra ψ ψ) = ‖braket φ ψ‖ := by
  rw [fidelity_ketbra_right (posSemidef_ketbra φ), expectation_ketbra_ketbra, Real.sqrt_sq (norm_nonneg _)]

/-- For diagonal states it is the Bhattacharyya coefficient. -/
theorem fidelity_diagonal {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    fidelity (diagonal fun i => (p i : ℂ)) (diagonal fun i => (q i : ℂ)) = ∑ i, √(p i) * √(q i) := by
  have e {r : ι → ℝ} (h : ∀ i, 0 ≤ r i) : (diagonal fun i => (r i : ℂ)).sqrt = diagonal fun i => ((√(r i) : ℝ) : ℂ) :=
    (posSemidef_diagonal_iff.2 fun i => Complex.zero_le_real.2 (h i)).sqrt_eq_cfc.trans (cfc_diagonal r _)
  rw [fidelity, e hp, e hq, diagonal_mul_diagonal, traceNorm_diagonal]
  exact sum_congr rfl fun i _ => by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-! ## Uhlmann's theorem -/

theorem fidelity_traceRight_ketbra (φ : Ket (ι × κ)) (ψ : Ket (ι × μ)) :
    fidelity (traceRight (ketbra φ φ)) (traceRight (ketbra ψ ψ)) = ((coeffMatrix φ)ᴴ * coeffMatrix ψ).traceNorm :=
  fidelity_mul_conjTranspose (coeffMatrix φ) (coeffMatrix ψ)

/-- The overlap of two purifications is at most the fidelity. -/
theorem norm_braket_le_fidelity (φ ψ : Ket (ι × κ)) :
    ‖braket φ ψ‖ ≤ fidelity (traceRight (ketbra φ φ)) (traceRight (ketbra ψ ψ)) := by
  rw [fidelity_traceRight_ketbra, braket_eq_trace]; exact norm_trace_le_traceNorm _

/-- A contraction on the purifying register makes the overlap equal to the fidelity. -/
theorem uhlmann_contraction (φ : Ket (ι × κ)) (ψ : Ket (ι × μ)) : ∃ W : Matrix κ μ ℂ, W.opNorm ≤ 1 ∧
    braket φ ((1 : Op ι) ⊗ₖ W *ᵥ ψ) = fidelity (traceRight (ketbra φ φ)) (traceRight (ketbra ψ ψ)) := by
  obtain ⟨B, hB, e⟩ := exists_trace_mul_eq_traceNorm ((coeffMatrix φ)ᴴ * coeffMatrix ψ)
  refine ⟨Bᵀ, (opNorm_transpose B).trans_le hB, ?_⟩
  rw [fidelity_traceRight_ketbra, braket_eq_trace, coeffMatrix_one_kronecker_mulVec, transpose_transpose, ← Matrix.mul_assoc,
    trace_mul_comm]
  exact e

/-- If there is room, an isometry does so. Between registers of the same type it is a unitary. -/
theorem uhlmann (card : Fintype.card μ ≤ Fintype.card κ) (φ : Ket (ι × κ)) (ψ : Ket (ι × μ)) : ∃ W : Matrix κ μ ℂ, IsIsometry W ∧
    braket φ ((1 : Op ι) ⊗ₖ W *ᵥ ψ) = fidelity (traceRight (ketbra φ φ)) (traceRight (ketbra ψ ψ)) := by
  obtain ⟨V, hV, e⟩ := ((coeffMatrix φ)ᴴ * coeffMatrix ψ).exists_polar_isometry card
  refine ⟨Vᴴᵀ, ?_, ?_⟩
  · rw [IsIsometry, show Vᴴᵀᴴ = Vᵀ by ext; simp, ← transpose_mul, hV, transpose_one]
  · rw [fidelity_traceRight_ketbra, braket_eq_trace, coeffMatrix_one_kronecker_mulVec, transpose_transpose, ← Matrix.mul_assoc,
      trace_mul_comm]
    generalize (coeffMatrix φ)ᴴ * coeffMatrix ψ = X at e
    conv_lhs => rw [e, ← Matrix.mul_assoc, hV, Matrix.one_mul]
    exact trace_sqrt_eq_traceNorm X

/-- Any two states have purifications whose overlap is their fidelity. -/
theorem exists_purifications_braket_eq (hρ : IsDensity ρ) (hσ : IsDensity σ) : ∃ φ ψ : Ket (ι × ι), IsState φ ∧ IsState ψ ∧
    traceRight (ketbra φ φ) = ρ ∧ traceRight (ketbra ψ ψ) = σ ∧ braket φ ψ = fidelity ρ σ := by
  obtain ⟨φ, hφ, rfl⟩ := hρ.exists_purification
  obtain ⟨ψ, hψ, rfl⟩ := hσ.exists_purification
  obtain ⟨W, hW, e⟩ := uhlmann le_rfl φ ψ
  exact ⟨φ, _, hφ, (isUnitary_one.kronecker hW).isState_mulVec hψ, rfl, by rw [← conj_ketbra, hW.traceRight_conj], e⟩

theorem fidelity_le_one (hρ : IsDensity ρ) (hσ : IsDensity σ) : fidelity ρ σ ≤ 1 := by
  obtain ⟨φ, ψ, hφ, hψ, -, -, e⟩ := exists_purifications_braket_eq hρ hσ
  simpa only [e, hφ.norm₂_eq, hψ.norm₂_eq, Complex.ofReal_re, one_mul] using re_braket_le φ ψ

/-! ## Channels do not decrease it -/

theorem fidelity_le_traceRight {ρ σ : Op (ι × κ)} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ ≤ fidelity (traceRight ρ) (traceRight σ) := by
  rw [← traceRight_purification hρ, ← traceRight_purification hσ]
  generalize purification ρ = φ
  generalize purification σ = ψ
  obtain ⟨W, hW, e⟩ := uhlmann le_rfl φ ψ
  -- A purification of both registers also purifies the first.
  have regroup (χ : Ket ((ι × κ) × ι × κ)) : traceRight (ketbra (χ ∘ (Equiv.prodAssoc _ _ _).symm) (χ ∘ (Equiv.prodAssoc _ _ _).symm)) =
      traceRight (traceRight (ketbra χ χ)) := by ext; exact Fintype.sum_prod_type _
  have same (χ : Ket ((ι × κ) × ι × κ)) : braket (φ ∘ (Equiv.prodAssoc _ _ _).symm) (χ ∘ (Equiv.prodAssoc _ _ _).symm) = braket φ χ :=
    (Equiv.prodAssoc _ _ _).symm.sum_comp fun p => star (φ p) * χ p
  have := norm_braket_le_fidelity (φ ∘ (Equiv.prodAssoc _ _ _).symm) (((1 : Op (ι × κ)) ⊗ₖ W *ᵥ ψ) ∘ (Equiv.prodAssoc _ _ _).symm)
  rw [regroup, regroup, same, e, ← conj_ketbra, hW.traceRight_conj, Complex.norm_real] at this
  exact (le_abs_self _).trans this

theorem IsChannel.le_fidelity {Φ : Op ι → Op κ} (h : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ ≤ fidelity (Φ ρ) (Φ σ) := by
  obtain ⟨V, hV, e⟩ := h.exists_isometry
  rw [e, e, ← hV.fidelity_conj hρ hσ]
  exact fidelity_le_traceRight (hρ.mul_mul_conjTranspose_same V) (hσ.mul_mul_conjTranspose_same V)

/-! ## The inequalities of Fuchs and van de Graaf -/

theorem traceDist_le_sqrt_one_sub_fidelity_sq (hρ : IsDensity ρ) (hσ : IsDensity σ) : traceDist ρ σ ≤ √(1 - fidelity ρ σ ^ 2) := by
  obtain ⟨φ, ψ, hφ, hψ, eρ, eσ, e⟩ := exists_purifications_braket_eq hρ hσ
  have := traceDist_traceRight_le (ketbra φ φ) (ketbra ψ ψ)
  rwa [eρ, eσ, traceDist_ketbra hφ hψ, e, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this

/-- The inequality of Powers and Størmer. -/
theorem powers_stormer {A B : Op ι} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    expectation (A - B) (A - B) ≤ (A * A - B * B).traceNorm := by
  -- Test A² - B² against the sign U of D = A - B.
  have hD := hA.isHermitian.sub hB.isHermitian
  have d := hD.isDiagonalization
  have u := d.cfc fun x => if 0 ≤ x then 1 else -1
  generalize cfc (fun x : ℝ => if 0 ≤ x then 1 else -1) (A - B) = U at u
  have comm : (A - B) * U = U * (A - B) := (d.mul u).unique (u.mul d) fun _ => mul_comm _ _
  have unitary : Uᴴ * U = 1 := by
    rw [u.isHermitian.eq]; exact (u.mul u).unique (isDiagonalization_one d.1) fun i => by split_ifs <;> norm_num
  have minus := expectation_nonneg (((u.mul d).sub d).posSemidef_iff.2 fun i => by split_ifs <;> linarith) hA
  have plus := expectation_nonneg (((u.mul d).add d).posSemidef_iff.2 fun i => by split_ifs <;> linarith) hB
  have test : expectation U (A * A - B * B) ≤ _ := re_trace_mul_le_traceNorm (opNorm_le_one_of_isometry unitary) (A * A - B * B)
  have split : expectation U (A * A - B * B) = expectation (U * (A - B)) A + expectation (U * (A - B)) B := by
    rw [show A * A - B * B = (A - B) * A + B * (A - B) by rw [Matrix.sub_mul, Matrix.mul_sub]; abel, expectation_add_right]
    simp only [expectation, ← Matrix.mul_assoc]
    rw [trace_mul_cycle U B, comm]
  rw [expectation_sub_left (U * _)] at minus
  rw [expectation_add_left] at plus
  rw [expectation_sub_right]
  linarith

theorem one_sub_fidelity_le_traceDist (hρ : IsDensity ρ) (hσ : IsDensity σ) : 1 - fidelity ρ σ ≤ traceDist ρ σ := by
  have h := powers_stormer (posSemidef_sqrt ρ) (posSemidef_sqrt σ)
  have cross : expectation ρ.sqrt σ.sqrt ≤ fidelity ρ σ := (Complex.re_le_norm _).trans (norm_trace_le_traceNorm _)
  have one {τ : Op ι} (h : IsDensity τ) : expectation τ.sqrt τ.sqrt = 1 := by rw [expectation, h.posSemidef.sqrt_mul_self, h.re_trace]
  rw [hρ.posSemidef.sqrt_mul_self, hσ.posSemidef.sqrt_mul_self] at h
  simp only [expectation_sub_left, expectation_sub_right, one hρ, one hσ, expectation_comm σ.sqrt ρ.sqrt] at h
  unfold traceDist; linarith

/-- If two pure states are close when one register is ignored, then an isometry on that register brings them close. -/
theorem exists_isometry_normSq_sub_le (card : Fintype.card μ ≤ Fintype.card κ) {φ : Ket (ι × κ)} {ψ : Ket (ι × μ)}
    (hφ : IsState φ) (hψ : IsState ψ) : ∃ W : Matrix κ μ ℂ, IsIsometry W ∧
    normSq (φ - (1 : Op ι) ⊗ₖ W *ᵥ ψ) ≤ 2 * traceDist (traceRight (ketbra φ φ)) (traceRight (ketbra ψ ψ)) := by
  obtain ⟨W, hW, e⟩ := uhlmann card φ ψ
  refine ⟨W, hW, ?_⟩
  rw [normSq_sub, e, (isUnitary_one.kronecker hW).normSq_mulVec, hφ.normSq_eq, hψ.normSq_eq, Complex.ofReal_re]
  linarith [one_sub_fidelity_le_traceDist hφ.isDensity.traceRight hψ.isDensity.traceRight]

end Shared.Quantum
