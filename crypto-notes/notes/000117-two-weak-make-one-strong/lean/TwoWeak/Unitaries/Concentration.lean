import TwoWeak.Circuits.Approximation
import TwoWeak.Circuits.Tests
import TwoWeak.Statements.Concrete
import TwoWeak.Unitaries.Poincare
import Shared.LinearAlgebra.OperatorNormBounds

/-!
# A distinguisher accepts almost all unitaries with about the same probability

This is Lemma 8.11. As the unitary `U` moves, each of its eight oracles moves at most as fast, and a circuit with `Q` queries at
most `Q` times as fast. So the acceptance probability is a polynomial of slope `2Q`, and the Poincaré inequality applies.
-/

noncomputable section
namespace TwoWeak
open Matrix Shared.Quantum

namespace Poincare
variable {ι H K α : Type} [Fintype ι] [DecidableEq ι] [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] {v v' L : ℝ}

/-! ## The speed of an operator -/

/-- The entries of `O U` are polynomials, and in operator norm `O U` moves at most `v` times as fast as `U`. -/
def HasSpeed (v : ℝ) (O : unitaryGroup ι ℂ → Op H) : Prop :=
  ∃ O' : Op ι → unitaryGroup ι ℂ → Op H, (∀ i j, HasDerivative (O · i j) (O' · · i j)) ∧ ∀ X U, (O' X U).opNorm ≤ v * X.opNorm

theorem HasDerivative.of_entries {O : unitaryGroup ι ℂ → Op H} {O' : Op ι → unitaryGroup ι ℂ → Op H}
    (entries : ∀ i j, HasDerivative (O · i j) (O' · · i j)) (ℓ : Op H →ₗ[ℂ] ℂ) :
    HasDerivative (fun U => ℓ (O U)) fun X U => ℓ (O' X U) :=
  (HasDerivative.sum .univ fun i _ => .sum .univ fun j _ => (entries i j).mul (.const (ℓ (single i j 1)))).congr
    (fun U => (linear_eq_sum ℓ (O U)).symm) fun X U => by simp only [linear_eq_sum ℓ (O' X U), mul_zero, add_zero]

namespace HasSpeed
variable {O O' : unitaryGroup ι ℂ → Op H}

omit [DecidableEq H] in
theorem const (nonneg : 0 ≤ v) (M : Op H) : HasSpeed v fun _ : unitaryGroup ι ℂ => M :=
  ⟨fun _ _ => 0, fun _ _ => .const _, fun X _ => opNorm_zero.trans_le (by positivity)⟩

theorem self : HasSpeed 1 fun U : unitaryGroup ι ℂ => U.1 :=
  ⟨fun X U => U.1 * X, fun i j => .linear (entryLinearMap ℂ ℂ i j), fun X U => by rw [opNorm_unitary_mul U.2, one_mul]⟩

omit [DecidableEq H] in
protected theorem conjTranspose : HasSpeed v O → HasSpeed v fun U => (O U)ᴴ
  | ⟨O', entries, speed⟩ => ⟨fun X U => -(O' Xᴴ U)ᴴ, fun i j => (entries j i).conj, fun X U => by
    simpa only [opNorm_neg, opNorm_conjTranspose] using speed Xᴴ U⟩

omit [DecidableEq K] in
protected theorem map (h : HasSpeed v O) (T : Op H →ₗ[ℂ] Op K) (shrinks : ∀ M, (T M).opNorm ≤ M.opNorm) :
    HasSpeed v fun U => T (O U) :=
  let ⟨O', entries, speed⟩ := h
  ⟨fun X U => T (O' X U), fun i j => .of_entries entries (entryLinearMap ℂ ℂ i j ∘ₗ T), fun X U => (shrinks _).trans (speed X U)⟩

protected theorem transpose (h : HasSpeed v O) : HasSpeed v fun U => (O U)ᵀ :=
  h.map (transposeLinearEquiv H H ℂ ℂ).toLinearMap fun M => (opNorm_transpose M).le

omit [DecidableEq K] in
protected theorem submatrix (h : HasSpeed v O) (e : K ≃ H) : HasSpeed v fun U => (O U).submatrix e e :=
  h.map (reindexLinearEquiv ℂ ℂ e.symm e.symm).toLinearMap fun M => (opNorm_submatrix_equiv M e e).le

protected theorem onWires {O : unitaryGroup ι ℂ → Op (H → Bool)} (h : HasSpeed v O) (w : H ↪ K) :
    HasSpeed v fun U => onWires w (O U) :=
  h.map ⟨⟨onWires w, onWires_add w⟩, fun c M => onWires_smul w M c⟩ fun M =>
    opNorm_le_bound (by positivity) fun ψ => norm₂_le_of_slices w (by positivity) fun y => by
      simpa [onWires_mulVec] using l2Norm_mulVec_le M fun x => ψ (overwrite w x y)

omit [DecidableEq H] in
protected theorem controlled {O : K → unitaryGroup ι ℂ → Op H} (nonneg : 0 ≤ v) (h : ∀ c, HasSpeed v (O c)) :
    HasSpeed v fun U => controlled (O · U) := by
  choose O' entries speed using h
  refine ⟨fun X U => controlled (O' · X U), fun i j => ?_, fun X U => ?_⟩
  · simp only [controlled_apply]
    split_ifs
    exacts [entries _ _ _, .const 0]
  · exact (opNorm_submatrix_equiv (blockDiagonal (O' · X U)) (.prodComm K H) (.prodComm K H)).trans_le
      (opNorm_blockDiagonal_le (by positivity) fun c => speed c X U)

omit [DecidableEq H] in
/-- In a product of contractions, the speeds add up. -/
protected theorem mul (h : HasSpeed v O) (h' : HasSpeed v' O') (small : ∀ U, (O U).opNorm ≤ 1) (small' : ∀ U, (O' U).opNorm ≤ 1) :
    HasSpeed (v + v') fun U => O U * O' U := by
  obtain ⟨⟨D, entries, speed⟩, D', entries', speed'⟩ := And.intro h h'
  refine ⟨fun X U => D X U * O' U + O U * D' X U, fun i j => ?_, fun X U => ?_⟩
  · exact (HasDerivative.sum .univ fun k _ => (entries i k).mul (entries' k j)).congr (fun _ => rfl)
      fun _ _ => Finset.sum_add_distrib
  · have first := (opNorm_mul_le (D X U) (O' U)).trans (mul_le_of_le_one_right (by positivity) (small' U))
    have second := (opNorm_mul_le (O U) (D' X U)).trans (mul_le_of_le_one_left (by positivity) (small U))
    linarith [opNorm_add_le (D X U * O' U) (O U * D' X U), speed X U, speed' X U]

/-- The probability of an event after a unitary of speed `v` has slope `2v`. -/
theorem hasSlope (h : HasSpeed v O) (unitary : ∀ U, IsUnitary (O U)) {σ : Ket H} (unit : IsState σ) (E : H → Prop)
    (nonneg : 0 ≤ L) (le : 2 * v ≤ L) : HasSlope L fun U => outcomeProb (O U *ᵥ σ) E := by
  have projection := (isProjection_proj E).opNorm_le_one
  have small (U) : (proj E * O U).opNorm ≤ 1 := (opNorm_mul_unitary _ (isUnitary_iff_mem.1 (unitary U))).trans_le projection
  have measured := (const le_rfl (proj E)).mul h (fun _ => projection) fun U =>
    opNorm_le_one_of_unitary (isUnitary_iff_mem.1 (unitary U))
  obtain ⟨D, entries, speed⟩ := measured.conjTranspose.mul measured (fun U => (opNorm_conjTranspose _).trans_le (small U)) small
  let expectation : Op H →ₗ[ℂ] ℂ := ⟨⟨fun M => star σ ⬝ᵥ M *ᵥ σ, by simp [add_mulVec]⟩, by simp [smul_mulVec]⟩
  refine ⟨fun X U => star σ ⬝ᵥ D X U *ᵥ σ, (HasDerivative.of_entries entries expectation).congr (fun U => ?_) fun _ _ => rfl,
    fun X U => (norm_star_dotProduct_mulVec_le _ _ _).trans ?_⟩
  · rw [outcomeProb_eq_normSq, ← braket_self, braket_eq_dotProduct, mulVec_mulVec, star_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec]
    rfl
  · rw [unit.norm₂_eq, mul_one, mul_one]
    exact (speed X U).trans (mul_le_mul (by linarith) X.opNorm_le_frobeniusNorm (by positivity) nonneg)

end HasSpeed

theorem HasSlope.ex (μ : Law α) {p : α → unitaryGroup ι ℂ → ℝ} (h : ∀ a ∈ μ.support, HasSlope L fun U => p a U) :
    HasSlope L fun U => μ.ex (p · U) := by
  choose! p' derivative slope using h
  refine ⟨fun X U => ∑ a ∈ μ.support, μ.mass a * p' a X U, ?_, fun X U => (norm_sum_le _ _).trans ?_⟩
  · simpa [Law.ex_eq_sum_support] using
      HasDerivative.sum μ.support fun a ha => (HasDerivative.const (μ.mass a)).mul (derivative a ha)
  · simpa [Law.ex_eq_sum_support, abs_of_nonneg, μ.mass_nonneg] using μ.ex_le_const_support fun a ha => slope a ha X U

/-! ## Distinguishers -/

variable {S : Set UnitaryOracle} {n s Q : ℕ} {p : Unitary n → ℝ}

theorem hasSpeed_form : ∀ form : Form, HasSpeed 1 fun U : unitaryGroup ι ℂ => form.of U.1
  | .plain => .self
  | .inverse => HasSpeed.self.conjTranspose
  | .conjugate => HasSpeed.self.conjTranspose.transpose
  | .transpose => HasSpeed.self.transpose

theorem hasSpeed_oracle (a : S) : HasSpeed 1 fun U => (unitaryAccess S n).oracle U a := by
  refine (HasSpeed.controlled (O := fun (c : Block a.1.controls) (U : Unitary n) => if ∀ i, c i then a.1.form.of U.1 else 1)
    zero_le_one fun c => ?_).submatrix halves
  split_ifs
  exacts [hasSpeed_form _, .const zero_le_one 1]

theorem hasSpeed_circuit (C : (unitaryAccess S n).Circuit H) :
    HasSpeed C.queries fun U => C.op ((unitaryAccess S n).oracle U) := by
  have unitary := hasUnitaryOracles_unitaryAccess S n
  have small {V : Op (H → Bool)} (h : IsUnitary V) : V.opNorm ≤ 1 := opNorm_le_one_of_unitary (isUnitary_iff_mem.1 h)
  induction C with
  | nil => exact .const (Nat.cast_nonneg _) 1
  | cons step C ih =>
    have rest (U) := small (Access.Circuit.isUnitary unitary C U)
    obtain g | ⟨a, w⟩ := step
    · simpa [QOracleCircuit.op] using ih.mul (.const le_rfl g.op) rest fun _ => small (g.mem.2.onWires g.wires)
    · simpa [QOracleCircuit.op] using ih.mul ((hasSpeed_oracle a).onWires w) rest fun U => small ((unitary U a).onWires w)

/-- The acceptance probability after `Q` queries is a polynomial of slope `2Q`. -/
theorem hasSlope_test (h : (unitaryAccess S n).IsTest s Q p) : HasSlope (2 * Q) fun U => p U :=
  h.induction (P := fun p => HasSlope (2 * Q) fun U => p U)
    (fun _ _ _ C _ _ unit _ few => (hasSpeed_circuit C).hasSlope (C.isUnitary (hasUnitaryOracles_unitaryAccess S n)) unit _
      (by positivity) (by gcongr))
    fun _ μ _ => .ex μ

end Poincare

/-- **Lemma 8.11.** The proof gives `√12 Q / √N`, which is a little less than the paper's bound. -/
theorem concentration_for_unitaries : ConcentrationForUnitaries := fun S n s Q p large test => by
  have slope := Poincare.hasSlope_test test
  have four : (2 : ℝ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two large
  have pos : (0 : ℝ) < 2 ^ n - 2 := by linarith
  refine le_of_mul_le_mul_left ?_ two_pos
  calc 2 * (unitaryAccess S n).deviation p ≤ √(12 * (2 * Q) ^ 2 / 2 ^ n) :=
        (((isInvariantMean_haar _).abs_sub_mean slope.continuous).ge.trans slope.concentrated).trans_eq (by simp)
    _ ≤ √((2 * (4.4 * Q)) ^ 2 / (2 ^ n - 2)) :=
        Real.sqrt_le_sqrt (div_le_div₀ (by positivity) (by norm_num [mul_pow]; linarith [sq_nonneg (Q : ℝ)]) pos (by linarith))
    _ = 2 * (4.4 * Q / √(2 ^ n - 2)) := by rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), mul_div_assoc]

end TwoWeak
