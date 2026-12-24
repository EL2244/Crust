import TwoWeak.Adaptive.Distinguishers
import TwoWeak.Adaptive.Equivariance
import TwoWeak.Adaptive.Purification
import TwoWeak.Background.Minimax
import Shared.Quantum.Mixed.Fidelity

/-!
# One isometry for all equivariant states

This is Lemma 4.4. An equivariant state is non-adaptive, so it looks the same for a real and for an ideal element. Uhlmann's
theorem then gives a map from the register of the ideal element to that of the real one, and the minimax theorem gives one map
that serves for all equivariant states.
-/

noncomputable section
namespace TwoWeak
open Matrix Shared.Quantum
open scoped Kronecker ComplexOrder
variable {G X H H' : Type} [Fintype X] [DecidableEq X] [Fintype H] [Fintype H'] {μ ν : Law G} {Q : ℕ} {ε : ℝ}

/-- The overlap of the real purification of `φ` with the ideal one, seen through the map `W`. -/
def overlap (W : Matrix μ.support ν.support ℂ) (φ : G → Ket H) : ℝ :=
  ∑ i, (braket (sample μ (φ · i)) (W *ᵥ sample ν (φ · i))).re

variable [Group G]

/-- The slack in inequality (4.1), scaled so that it makes sense for states of any length. -/
def slack (ε : ℝ) (W : Matrix μ.support ν.support ℂ) (φ : G → Ket H) : ℝ := overlap W φ - (1 - ε) * normSq (φ 1)

theorem slack_mixture (W W' : Matrix μ.support ν.support ℂ) (φ : G → Ket H) {a b : ℝ} (one : a + b = 1) :
    slack ε (a • W + b • W') φ = a * slack ε W φ + b * slack ε W' φ := by
  simp only [slack, overlap, braket, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, Complex.smul_re,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination (1 - ε) * normSq (φ 1) * one

theorem slack_sumElim (W : Matrix μ.support ν.support ℂ) (φ : G → Ket H) (φ' : G → Ket H') :
    (slack ε W fun g => Sum.elim (φ g) (φ' g)) = slack ε W φ + slack ε W φ' := by
  simp only [slack, overlap, normSq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

theorem normSq_sqrt_smul {a : ℝ} (nonneg : 0 ≤ a) (ψ : Ket H) : normSq ((√a : ℂ) • ψ) = a * normSq ψ := by
  rw [normSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt nonneg]

theorem slack_sqrt_smul (W : Matrix μ.support ν.support ℂ) (φ : G → Ket H) {a : ℝ} (nonneg : 0 ≤ a) :
    (slack ε W fun g => (√a : ℂ) • φ g) = a * slack ε W φ := by
  have scaled (z : ℂ) : ((√a : ℂ) * (star (√a : ℂ) * z)).re = a * z.re := by simp [← mul_assoc, Real.mul_self_sqrt nonneg]
  have : (overlap W fun g => (√a : ℂ) • φ g) = a * overlap W φ := by
    simp only [overlap, Pi.smul_apply, smul_eq_mul, sample_const_mul, mulVec_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [braket_smul_right, braket_smul_left, scaled]
  rw [slack, this, normSq_sqrt_smul nonneg, slack]
  ring

variable [DecidableEq G] [DecidableEq H] [DecidableEq H'] {σ : UnitaryRep G X} {φ : G → Ket H}

omit [DecidableEq G] in
theorem Equivariant.smul (h : Equivariant φ) (c : ℂ) : Equivariant fun g => c • φ g :=
  fun a => (h a).imp fun S hS => ⟨hS.1, fun g => by rw [mulVec_smul, ← hS.2]⟩

omit [DecidableEq G] in
theorem Equivariant.sumElim {φ' : G → Ket H'} (h : Equivariant φ) (h' : Equivariant φ') :
    Equivariant fun g => Sum.elim (φ g) (φ' g) :=
  equivariant_iff.2 fun a g g' => (Fintype.sum_sum_type _).trans
    (Eq.trans (congrArg₂ (· + ·) (equivariant_iff.1 h a g g') (equivariant_iff.1 h' a g g'))
      (Fintype.sum_sum_type fun i => star (Sum.elim (φ g) (φ' g) i) * Sum.elim (φ g') (φ' g') i).symm)

section Secure
variable (hσ : IsSelfContained σ) (secure : LooksLike (tensorPower σ Q) 1 ε μ.ex ν.ex)
include hσ secure

/-- Inequality (4.1) for one equivariant unit vector, by the theorems of Fuchs–van de Graaf and Uhlmann. -/
theorem exists_contraction_of_isState (degree : StateHasDegree σ Q φ) (equivariant : Equivariant φ) (unit : IsState (φ 1)) :
    ∃ W : Matrix μ.support ν.support ℂ, W.opNorm ≤ 1 ∧ 0 ≤ slack ε W φ := by
  have : Nonempty H := unit.nonempty
  obtain ⟨ψ, same⟩ := equivariant.exists_input (tensorPower σ Q) fun i => (degree i).mem_coefficients hσ
  have input : IsState ψ := by
    have start := congrArg Complex.re (congrFun (congrFun same 1) 1)
    simp only [Shared.Quantum.gram, map_one, one_mulVec, ← normSq_eq_re] at start
    exact start.symm.trans unit
  have density (ρ : Law G) : IsDensity (traceRight (ketbra (purify (1 : Op ρ.support) φ) (purify (1 : Op ρ.support) φ))) :=
    IsDensity.traceRight <| IsState.isDensity <| by
      simp only [IsState, normSq_purify φ isUnitary_one, equivariant.normSq_eq, Law.ex_const]
      exact unit
  have seen (ρ : Law G) (M : Op H) :
      expectation M (traceRight (ketbra (purify (1 : Op ρ.support) φ) (purify (1 : Op ρ.support) φ))) =
      ρ.ex fun g => (braket (φ g) (M *ᵥ φ g)).re := by
    rw [expectation_traceRight, expectation_ketbra, ← purify_mulVec, braket_purify _ _ isUnitary_one, Law.re_cex]
  have close := (traceDist_le_iff (density μ) (density ν)).2 fun P projection =>
    (congrArg₂ (· - ·) (seen μ P) (seen ν P)).trans_le
      ((le_abs_self _).trans (secure.effect input same (isEffect_of_isProjection projection)))
  obtain ⟨W, norm, fidelity⟩ := uhlmann_contraction (purify (1 : Op μ.support) φ) (purify (1 : Op ν.support) φ)
  have through : (1 : Op H) ⊗ₖ W *ᵥ purify (1 : Op ν.support) φ = purify W φ :=
    funext fun p => by simp only [one_kronecker_mulVec, purify, one_mulVec]
  rw [through, braket_purify_purify, conjTranspose_one, Matrix.one_mul] at fidelity
  have value : overlap W φ = _ := (Complex.re_sum _ _).symm.trans ((congrArg Complex.re fidelity).trans (Complex.ofReal_re _))
  refine ⟨W, norm, ?_⟩
  rw [slack, unit.normSq_eq, value]
  linarith [one_sub_fidelity_le_traceDist (density μ) (density ν)]

/-- The same for a state of any length. -/
theorem exists_contraction (degree : StateHasDegree σ Q φ) (equivariant : Equivariant φ) :
    ∃ W : Matrix μ.support ν.support ℂ, W.opNorm ≤ 1 ∧ 0 ≤ slack ε W φ := by
  obtain zero | pos := (normSq_nonneg (φ 1)).eq_or_lt
  · exact ⟨0, by simp, by simp [slack, overlap, ← zero]⟩
  have inv := inv_pos.2 pos
  obtain ⟨W, contraction, good⟩ := exists_contraction_of_isState hσ secure (φ := fun g => (√(normSq (φ 1))⁻¹ : ℂ) • φ g)
    (fun i => (degree i).const_mul _) (equivariant.smul _) ((normSq_sqrt_smul inv.le _).trans (inv_mul_cancel₀ pos.ne'))
  exact ⟨W, contraction, nonneg_of_mul_nonneg_right (slack_sqrt_smul W φ inv.le ▸ good) inv⟩

open scoped Matrix.Norms.L2Operator in
/-- One contraction satisfies inequality (4.1) for all equivariant states. -/
theorem exists_contraction_forall : ∃ W : Matrix μ.support ν.support ℂ, W.opNorm ≤ 1 ∧
    ∀ (H : Type) [Fintype H] [DecidableEq H] (φ : G → Ket H), StateHasDegree σ Q φ → Equivariant φ → 0 ≤ slack ε W φ := by
  have mem_ball (W : Matrix μ.support ν.support ℂ) : W ∈ Metric.closedBall 0 1 ↔ W.opNorm ≤ 1 := by
    rw [mem_closedBall_zero_iff, opNorm_eq_norm]
  obtain ⟨W, contraction, good⟩ := exists_forall_nonneg (E := Matrix μ.support ν.support ℂ)
    (Metric.nonempty_closedBall.2 zero_le_one) (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (F := {f | ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (φ : G → Ket H),
      StateHasDegree σ Q φ ∧ Equivariant φ ∧ f = fun W => slack ε W φ})
    (mixtures := by
      rintro _ ⟨H, _, _, φ, degree, equivariant, rfl⟩ _ ⟨H', _, _, φ', degree', equivariant', rfl⟩ a b ha hb -
      refine ⟨H ⊕ H', _, _, fun g => Sum.elim ((√a : ℂ) • φ g) ((√b : ℂ) • φ' g),
        Sum.rec (fun i => (degree i).const_mul _) fun i => (degree' i).const_mul _,
        (equivariant.smul _).sumElim (equivariant'.smul _), funext fun W => ?_⟩
      rw [slack_sumElim, slack_sqrt_smul W φ ha, slack_sqrt_smul W φ' hb]
      rfl)
    (continuous := by
      rintro _ ⟨H, _, _, φ, -, -, rfl⟩
      unfold slack overlap braket
      fun_prop)
    (concave := by
      rintro _ ⟨H, _, _, φ, -, -, rfl⟩
      exact ⟨convex_closedBall 0 1, fun W _ W' _ a b _ _ one => (slack_mixture W W' φ one).ge⟩)
    (each := by
      rintro _ ⟨H, _, _, φ, degree, equivariant, rfl⟩
      simpa only [mem_ball] using exists_contraction hσ secure degree equivariant)
  exact ⟨W, (mem_ball W).1 contraction, fun H _ _ φ degree equivariant => good _ ⟨H, _, _, φ, degree, equivariant, rfl⟩⟩

end Secure

/-- One register that can hold a real element, drawn from `μ`, or an ideal one, drawn from `ν`, in such a way that the two
purifications of every equivariant state of degree `Q` are within `η` of each other. The paper's `R` and `J` are `real` and
`ideal`. -/
structure CommonRegister (σ : UnitaryRep G X) (Q : ℕ) (η : ℝ) (μ ν : Law G) : Type where
  real : Matrix (μ.support ⊕ ν.support) μ.support ℂ
  ideal : Matrix (μ.support ⊕ ν.support) ν.support ℂ
  real_isIsometry : IsIsometry real
  ideal_isIsometry : IsIsometry ideal
  close : ∀ {H : Type} [Fintype H] [DecidableEq H] {φ : G → Ket H}, StateHasDegree σ Q φ → Equivariant φ →
    ‖purify real φ - purify ideal φ‖₂ ≤ η * ‖purify ideal φ‖₂

/-- **Lemma 4.4.** Security against non-adaptive queries gives a common register, with the distance `√(2 ε)`. -/
theorem exists_commonRegister (hσ : IsSelfContained σ) (secure : LooksLike (tensorPower σ Q) 1 ε μ.ex ν.ex) :
    Nonempty (CommonRegister σ Q √(2 * ε) μ ν) := by
  obtain ⟨W, contraction, good⟩ := exists_contraction_forall hσ secure
  -- The contraction is completed to an isometry.
  obtain ⟨B, defect⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 <|
    (opNorm_le_iff_conjTranspose_mul_self_le zero_le_one).1 contraction
  rw [one_pow, one_smul] at defect
  have stacked {ι κ : Type} (A : Matrix μ.support ι ℂ) (A' : Matrix μ.support κ ℂ) (C : Matrix ν.support ι ℂ)
      (C' : Matrix ν.support κ ℂ) : (fromRows A C)ᴴ * fromRows A' C' = Aᴴ * A' + Cᴴ * C' := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have real : IsIsometry (fromRows (1 : Op μ.support) (0 : Matrix ν.support μ.support ℂ)) := by simp [IsIsometry, stacked]
  have ideal : IsIsometry (fromRows W B) := by rw [IsIsometry, stacked, ← defect, add_sub_cancel]
  refine ⟨⟨_, _, real, ideal, fun {H} _ _ φ degree equivariant => norm₂_le_sqrt_mul ?_⟩⟩
  have bound := good H φ degree equivariant
  rw [normSq_sub, normSq_purify φ real, normSq_purify φ ideal, braket_purify_purify, stacked, Complex.re_sum]
  simp only [equivariant.normSq_eq, Law.ex_const, conjTranspose_one, Matrix.one_mul, conjTranspose_zero, Matrix.zero_mul, add_zero]
  rw [slack, overlap] at bound
  linarith

end TwoWeak
