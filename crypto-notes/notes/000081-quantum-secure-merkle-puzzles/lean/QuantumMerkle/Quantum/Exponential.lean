import QuantumMerkle.Quantum.Commutators
import QuantumMerkle.Quantum.Multiplicative
import Shared.LinearAlgebra.Loewner
import Shared.LinearAlgebra.SingularValues

/-!
# From an adversary matrix to a multiplicative one

As in the proof of Lemma 5.7, let `G = Γ ⊗ X` and `M = ρ ^ (G / 2)`, which is `e ^ (-t G)` for `ρ = e ^ (-2 t)`. The weight of
`M` is small at the start, by convexity. `M` nearly commutes with a query, because `G` does. And `M Z M = Z` for the sign `Z` of
the secret bit, because `Z` anticommutes with `G`.
-/

noncomputable section
namespace QuantumMerkle.Adversary
open Matrix Complexity Cryptography Shared.Quantum
open NormedSpace (exp)
open scoped Kronecker ComplexOrder MatrixOrder
variable {Ω Ω' X : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω'] {b : ℕ} {t : ℝ} {G Γ : Op Ω}

/-! ## The exponential of a Hermitian matrix -/

open scoped Matrix.Norms.L2Operator in
theorem exp_smul_eq_cfc (herm : G.IsHermitian) (t : ℝ) : exp (t • G) = cfc (fun x => Real.exp (t * x)) G :=
  (CFC.real_exp_eq_normedSpace_exp (herm.real_smul t).isSelfAdjoint).symm.trans (herm.smul_cfc t Real.exp)

theorem exp_smul_mul_exp_neg_smul (G : Op Ω) (t : ℝ) : exp (t • G) * exp (-t • G) = 1 := by
  rw [neg_smul, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • G)).neg_right, add_neg_cancel, NormedSpace.exp_zero]

theorem exp_smul_mul_eq {G' : Op Ω'} (herm : G.IsHermitian) (herm' : G'.IsHermitian) {V : Matrix Ω Ω' ℂ}
    (intertwines : G * V = V * G') (t : ℝ) : exp (t • G) * V = V * exp (t • G') := by
  rw [exp_smul_eq_cfc herm, exp_smul_eq_cfc herm', herm.cfc_mul_eq_mul_cfc herm' intertwines]

theorem opNorm_exp_smul_le (herm : G.IsHermitian) (norm : G.opNorm ≤ 1) (t : ℝ) : (exp (t • G)).opNorm ≤ Real.exp |t| := by
  rw [exp_smul_eq_cfc herm]
  refine herm.opNorm_cfc_le (Real.exp_nonneg _) fun i => ?_
  grw [Real.abs_exp, le_abs_self (t * _), abs_mul, (herm.opNorm_le_iff_abs_eigenvalues_le zero_le_one).1 norm i, mul_one]

/-! ## The three steps -/

/-- The initial weight is small if `Γ` starts near `1`, since `ρ ^ x ≤ 1 - x + ρ` for `x` between `0` and `1`. -/
theorem normSq_exp_mulVec_le (effect : IsEffect Γ) {v : Ket Ω} (state : IsState v) (t : ℝ) :
    normSq (exp (-t • Γ) *ᵥ v) ≤ 1 + Real.exp (-(2 * t)) - meanIn v Γ := by
  have herm := effect.posSemidef.isHermitian
  have chord {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) : Real.exp (-t * x) * Real.exp (-t * x) ≤ 1 + Real.exp (-(2 * t)) - x :=
    calc _ = Real.exp ((1 - x) * 0 + x * -(2 * t)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ (1 - x) * Real.exp 0 + x * Real.exp (-(2 * t)) :=
        convexOn_exp.2 trivial trivial (sub_nonneg.2 hx.2) hx.1 (sub_add_cancel ..)
      _ ≤ _ := by rw [Real.exp_zero]; linarith [mul_le_of_le_one_left (Real.exp_nonneg (-(2 * t))) hx.2]
  generalize Real.exp (-(2 * t)) = ρ at chord
  have le : cfc (fun x => Real.exp (-t * x) * Real.exp (-t * x)) Γ ≤ cfc (fun x => 1 + ρ - x) Γ :=
    herm.cfc_le_cfc_iff.2 fun i => chord ((isEffect_iff_eigenvalues herm).1 effect i)
  rw [herm.cfc_mul, herm.cfc_sub, herm.cfc_const, herm.cfc_id] at le
  rw [exp_smul_eq_cfc herm, normSq_eq_re, braket_mulVec_left, (isHermitian_cfc Γ _).eq, mulVec_mulVec]
  refine (re_dotProduct_le_of_le le v).trans_eq ?_
  simp [sub_mulVec, smul_mulVec, ← braket_eq_dotProduct, state.braket_self, meanIn]

open scoped Matrix.Norms.L2Operator in
/-- The derivative of `e ^ (-t G) U e ^ (t G)` is `-e ^ (-t G) [G, U] e ^ (t G)`, whose norm is at most `‖[G, U]‖ e ^ (2 t)`. -/
theorem opNorm_exp_conj_le (herm : G.IsHermitian) (norm : G.opNorm ≤ 1) (U : Op Ω) (nonneg : 0 ≤ t) :
    (exp (-t • G) * U * exp (t • G)).opNorm ≤ U.opNorm + ⁅G, U⁆.opNorm * Real.exp (2 * t) / 2 := by
  have derivative (s : ℝ) :
      HasDerivAt (fun s : ℝ => exp (-s • G) * U * exp (s • G)) (-(exp (-s • G) * ⁅G, U⁆ * exp (s • G))) s := by
    simp only [neg_smul, ← smul_neg]
    refine (((hasDerivAt_exp_smul_const (-G) s).mul_const U).mul (hasDerivAt_exp_smul_const' G s)).congr_deriv ?_
    noncomm_ring [Ring.lie_def]
  have bound (s : ℝ) :
      HasDerivAt (fun s => U.opNorm + ⁅G, U⁆.opNorm * Real.exp (2 * s) / 2) (⁅G, U⁆.opNorm * Real.exp (2 * s)) s :=
    ((((hasDerivAt_const_mul 2).exp.const_mul _).div_const 2).const_add _).congr_deriv (by ring)
  rw [opNorm_eq_norm]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (HasDerivAt.continuousOn fun s _ => derivative s)
    (fun s _ => (derivative s).hasDerivWithinAt) ?_ bound (fun s hs => ?_) ⟨nonneg, le_rfl⟩
  · simp [opNorm_eq_norm, div_nonneg]
  · rw [norm_neg, ← opNorm_eq_norm]
    have growth := opNorm_exp_smul_le herm norm
    refine (opNorm_mul_le_of_le (opNorm_mul_le_of_le (growth _) le_rfl) (growth _)).trans_eq ?_
    rw [abs_neg, abs_of_nonneg hs.1, two_mul, Real.exp_add]
    ring

/-- If `Z` anticommutes with `G`, then `M Z M = Z`. -/
theorem exp_mul_mul_exp (herm : G.IsHermitian) {Z : Op Ω} (anti : G * Z = Z * -G) (t : ℝ) :
    (exp (-t • G))ᴴ * Z * exp (-t • G) = Z := by
  rw [(herm.real_smul _).exp.eq, exp_smul_mul_eq herm herm.neg anti, neg_smul_neg, Matrix.mul_assoc,
    exp_smul_mul_exp_neg_smul, Matrix.mul_one]

/-! ## With a register for the secret bit -/

/-- Adjoin a qubit in the state `|+⟩`. -/
def withPlus (Ω : Type) [DecidableEq Ω] : Matrix (Ω × F2) Ω ℂ := of fun p ω => if p.1 = ω then ((√2)⁻¹ : ℝ) else 0

theorem withPlus_mulVec (v : Ket Ω) : withPlus Ω *ᵥ v = tensor v (uniformKet F2) := by
  ext p
  simp [withPlus, mulVec, dotProduct, uniformKet, mul_comm]

theorem kronecker_pauliFlip_mul_withPlus (Γ : Op Ω) : Γ ⊗ₖ pauliFlip * withPlus Ω = withPlus Ω * Γ := by
  have plus : pauliFlip *ᵥ uniformKet F2 = uniformKet F2 := swap_mulVec ..
  exact ext_ket fun ω => by simp only [← mulVec_mulVec, withPlus_mulVec, kronecker_mulVec_tensor, plus]

/-- An `(α, β)`-adversary matrix gives a weight that starts at `α + ρ` and grows by at most `e ^ (β / ρ)` in a query. -/
theorem exists_isMultiplicative {μ : Law Ω} {H : Ω → F2 → X → Str b} {α β ρ : ℝ} (h : IsAdversaryMatrix μ H α β Γ)
    (hρ : ρ ∈ Set.Ioc 0 1) :
    ∃ M, IsMultiplicative (μ.prod (unif F2)) (fun p => H p.1 p.2) Prod.snd (α + ρ) (Real.exp (β / (2 * ρ))) M := by
  obtain ⟨t, nonneg, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ Real.exp (-(2 * t)) = ρ :=
    ⟨-Real.log ρ / 2, by linarith [Real.log_nonpos hρ.1.le hρ.2], (congrArg _ (by ring)).trans (Real.exp_log hρ.1)⟩
  have hermΓ := h.isEffect.posSemidef.isHermitian
  have herm := isHermitian_kronecker hermΓ isHermitian_pauliFlip
  have norm := (opNorm_kronecker_flip_le Γ).trans (h.isEffect.posSemidef.opNorm_le_one h.isEffect.le_one)
  refine ⟨exp (-t • Γ ⊗ₖ pauliFlip), ?start, fun x y => ?query, exp_mul_mul_exp herm ?final t⟩
  case start =>
    have product : lawKet (μ.prod (unif F2)) = withPlus Ω *ᵥ lawKet μ := by
      ext p
      simp [withPlus_mulVec, lawKet, uniformKet, Law.mass_prod, mass_unif, Real.sqrt_mul (μ.mass_nonneg _)]
    rw [product, mulVec_mulVec, exp_smul_mul_eq herm hermΓ (kronecker_pauliFlip_mul_withPlus Γ), ← mulVec_mulVec,
      withPlus_mulVec, normSq_tensor, isState_uniformKet.normSq_eq]
    linarith [normSq_exp_mulVec_le h.isEffect (isState_lawKet μ) t, h.start]
  case query =>
    let U := signs fun p : Ω × F2 => y ⬝ᵥ H p.1 p.2 x
    have small : U.opNorm ≤ 1 := opNorm_diagonal_le zero_le_one fun _ => by simp
    refine ⟨_, (opNorm_exp_conj_le herm norm U nonneg).trans (le_trans ?_ (Real.add_one_le_exp _)), ?_⟩
    · grw [small, h.query x y, Real.exp_neg]
      exact le_of_eq (by field_simp; ring)
    · rw [Matrix.mul_assoc, exp_smul_mul_exp_neg_smul, Matrix.mul_one]
  case final =>
    have flip : ∀ c : F2, Equiv.swap 0 1 c = c + 1 := by decide
    ext ⟨ω, c⟩ ⟨ω', c'⟩
    obtain rfl | ne := eq_or_ne (c + 1) c' <;> simp [signs, pauliFlip, Matrix.swap, bitSign_add, mul_comm, *]

end QuantumMerkle.Adversary
