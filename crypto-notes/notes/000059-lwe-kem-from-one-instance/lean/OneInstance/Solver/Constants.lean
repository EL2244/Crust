import OneInstance.Solver.Padding
import OneInstance.Solver.Success
import Shared.LinearAlgebra.Numerical

/-!
# The solver's constants (Table 2)

The constants enter the proof only through a few numerical inequalities. This file lists them, chooses the numbers of trials,
and checks the inequalities for the three parameter sets.
-/

noncomputable section
namespace OneInstance

/-- About `L / gap²` trials bring the failure probability of a vote with `k` rivals down to `β`, if `L ≥ ln (k / β)`. -/
theorem enough_trials {k β L share ε : ℝ} (k_nonneg : 0 ≤ k) (L_nonneg : 0 ≤ L) (log_le : k ≤ β * Real.exp L)
    (share_pos : 0 < share) (ε_pos : 0 < ε) (ε_le_one : ε ^ 2 ≤ 1) :
    ∃ R : ℕ, 0 < R ∧ R * ε ^ 2 ≤ L / share ^ 2 + 1 ∧ k * Real.exp (-R * (share * ε) ^ 2) ≤ β := by
  have square_pos := pow_pos ε_pos 2
  refine ⟨⌊L / share ^ 2 / ε ^ 2⌋₊ + 1, Nat.succ_pos _, ?_, ?_⟩ <;> push_cast
  · linarith [(le_div_iff₀ square_pos).1 (Nat.floor_le (a := L / share ^ 2 / ε ^ 2) (by positivity))]
  · have many := (div_lt_iff₀ (pow_pos share_pos 2)).1
      ((div_lt_iff₀ square_pos).1 (Nat.lt_floor_add_one (L / share ^ 2 / ε ^ 2)))
    calc _
      _ ≤ k * Real.exp (-L) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) k_nonneg
      _ ≤ β := by rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos L)]

/-- The elimination almost always succeeds, so it takes little from the gap between `√p₀` and `√p₁`. -/
theorem Parameters.gap_after_eliminating (P : Parameters) {p₀ p₁ δ ε : ℝ} (δ_pos : 0 < δ) (ε_eq : δ ^ 2 = 1.001 * ε ^ 2)
    (gap : √p₀ + δ ≤ √p₁) : √(P.ι * p₀) + ε < √(P.ι * p₁) := by
  have likely : 1 - P.ι ≤ 1 / 8190 :=
    (Law.pr_not _ _).ge.trans ((Matrix.pr_not_isUnit_le (K := Zq) (n := Fin P.n)).trans (by norm_num [ZMod.card]))
  have ι_nonneg : 0 ≤ P.ι := by linarith
  have remains : ε < √(P.ι * δ ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith [pow_pos δ_pos 2])
  simp only [Real.sqrt_mul ι_nonneg, Real.sqrt_sq δ_pos.le] at remains ⊢
  linarith [mul_le_mul_of_nonneg_left gap (Real.sqrt_nonneg P.ι)]

namespace Layout
variable {P : Parameters} (K : Layout P)

/-- For each gap `δ` that is not too small, fewer than `Λ / δ²` trials let the solver succeed half of the time with every
test that has this gap. -/
def Succeeds : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → P.Λ / δ ^ 2 ≤ P.Wmax / P.G →
    ∃ R₁ R₂ : ℕ, 0 < R₁ ∧ 0 < R₂ ∧ K.trials R₁ R₂ + 2 ≤ P.Λ / δ ^ 2 ∧
      ∀ D, √(P.p₀ D) + δ ≤ √(P.p₁ D) → 1 / 2 ≤ P.solves (K.solver R₁ R₂ D)

/-- The inequalities that the proof needs. Some padding fits with probability `θ`. The first stage may lose a share `φ` of
the gap, and the two stages fail with probabilities `β₁` and `β₂`. The numbers `L₁` and `L₂` are the logarithms in the
paper's `R₁` and `R₂`, rounded up. -/
structure Suffice (θ φ β₁ β₂ L₁ L₂ : ℝ) : Prop where
  signs : 0 < φ ∧ φ < 0.99 ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ 0 < P.Λ ∧ β₁ + β₂ ≤ 1 / 2
  fits : θ ≤ K.fitProb
  log₁ : K.nP ≤ β₁ * Real.exp L₁
  log₂ : 2 * P.η * P.n₀ ≤ β₂ * Real.exp L₂
  /-- The matrix is good, even for the smallest gap that `Wmax` allows. -/
  matrix : K.nP * (1 + (2 * P.η + 1) * P.n₀) / 8191 ^ K.spare * (400 ^ 2 * 1.001 * (P.Wmax / P.G / P.Λ)) ≤ 0.01
  success : 1 / 2 ≤ θ * (1 - (0.01 + (β₁ + β₂)) - 1 / 8190)
  few : 1.001 * (K.nP * (L₁ / φ ^ 2 + 1) + (2 * P.η + 1) * P.n₀ * (L₂ / (0.99 - φ) ^ 2 + 1) + 2) ≤ P.Λ

/-- With `ε² = δ² / 1.001`, the shares of the gap are `x = ε / 400`, `α = φ ε` and `β = (0.99 - φ) ε`. -/
theorem succeeds (θ φ β₁ β₂ L₁ L₂ : ℝ) (table : K.Suffice θ φ β₁ β₂ L₁ L₂) : K.Succeeds := by
  intro δ δ_pos δ_le_one limit
  obtain ⟨φ_pos, φ_lt, L₁_nonneg, L₂_nonneg, Λ_pos, rare⟩ := table.signs
  obtain ⟨ε, ε_pos, ε_eq⟩ : ∃ ε : ℝ, 0 < ε ∧ δ ^ 2 = 1.001 * ε ^ 2 :=
    ⟨√(δ ^ 2 / 1.001), Real.sqrt_pos.2 (by positivity), by rw [Real.sq_sqrt (by positivity)]; ring⟩
  have ε_le_one : ε ^ 2 ≤ 1 := by nlinarith
  obtain ⟨R₁, R₁_pos, few₁, fails₁⟩ := enough_trials (by positivity) L₁_nonneg table.log₁ φ_pos ε_pos ε_le_one
  obtain ⟨R₂, R₂_pos, few₂, fails₂⟩ := enough_trials (by positivity) L₂_nonneg table.log₂ (sub_pos.2 φ_lt) ε_pos ε_le_one
  refine ⟨R₁, R₂, R₁_pos, R₂_pos, ?_, fun D gap => ?_⟩
  · rw [le_div_iff₀ (pow_pos δ_pos 2), ε_eq, trials]
    push_cast
    linarith [table.few, mul_le_mul_of_nonneg_left few₁ (Nat.cast_nonneg K.nP),
      mul_le_mul_of_nonneg_left few₂ (show (0 : ℝ) ≤ (2 * P.η + 1) * P.n₀ by positivity)]
  -- This is the reason for the limit `Wmax`.
  have matrix : K.matrixFailure (ε / 400) ≤ 0.01 := by
    rw [matrixFailure, div_eq_mul_inv _ ((ε / 400) ^ 2)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) table.matrix
    calc ((ε / 400) ^ 2)⁻¹
      _ = 400 ^ 2 * 1.001 * (P.Λ / δ ^ 2 / P.Λ) := by rw [ε_eq]; field_simp
      _ ≤ _ := by grw [limit]
  have shares : √(P.ι * P.p₀ D) + (φ * ε + (0.99 - φ) * ε + 4 * (ε / 400)) < √(P.ι * P.p₁ D) := by
    linarith [P.gap_after_eliminating δ_pos ε_eq gap]
  refine le_trans ?_ (solver_succeeds R₁ R₂ (by positivity) (by positivity) (mul_pos (sub_pos.2 φ_lt) ε_pos).le shares)
  exact table.success.trans (mul_le_mul table.fits (by rw [voteFailure]; linarith) (by linarith) (Law.pr_nonneg _ _))

end Layout

/-! ## The three sets -/

theorem succeeds₁ : layout₁.Succeeds := by
  refine layout₁.succeeds (θ := 0.56736) (φ := 0.74) (β₁ := 0.075) (β₂ := 0.032) (L₁ := 15.59) (L₂ := 13.22)
    ⟨by and_intros <;> numerical, padding_fits₁, ?_, ?_, ?_, ?_, ?_⟩ <;> numerical

theorem succeeds₂ : layout₂.Succeeds := by
  refine layout₂.succeeds (θ := 0.56543) (φ := 0.41) (β₁ := 0.045) (β₂ := 0.059) (L₁ := 12.02) (L₂ := 12.50)
    ⟨by and_intros <;> numerical, padding_fits₂, ?_, ?_, ?_, ?_, ?_⟩ <;> numerical

theorem succeeds₃ : layout₃.Succeeds := by
  refine layout₃.succeeds (θ := 0.57297) (φ := 0.41) (β₁ := 0.050) (β₂ := 0.065) (L₁ := 12.16) (L₂ := 12.63)
    ⟨by and_intros <;> numerical, padding_fits₃, ?_, ?_, ?_, ?_, ?_⟩ <;> numerical

end OneInstance
