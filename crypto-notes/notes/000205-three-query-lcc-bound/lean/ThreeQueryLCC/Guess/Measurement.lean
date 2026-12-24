import ThreeQueryLCC.Guess.Stall

/-!
# The measurement that guesses `y`

We measure the register `E` with the operators `∫ (σ_E + t)⁻¹ φ_y φ_yᵀ (σ_E + t)⁻¹ dt`, where `φ_y` is column `y` of
`Φ`. This is an average of the rotated pretty good measurements of the paper. The file shows that it is a measurement,
that one of its outcomes serves many `x`, and that it is what the cutoffs amount to when they are integrated over all
scales.
-/

noncomputable section

namespace ThreeQueryLCC.Guess

open Matrix Finset Real
open Fintype (card)

variable {A E I K X : Type} [Fintype A] [Fintype E] [Fintype I] [Fintype K] [Fintype X]

/-! ## The energy of a sum of steps -/

/-- The integral of `(∑ i, step (r i * s) * g i) ^ 2 / s` over all scales, in closed form. -/
def energy (r g : I → ℝ) : ℝ := ∑ i, ∑ j, r i * overlap (r j / r i) * (g i * g j)

theorem hasIntegral_energy {r : I → ℝ} (hr : ∀ i, 0 < r i) (g : I → ℝ) :
    HasIntegral (fun s => (∑ i, step (r i * s) * g i) ^ 2 / s) (energy r g) := by
  refine (HasIntegral.sum fun i => .sum fun j =>
    (hasIntegral_overlap (hr i) (hr j)).const_mul (r i * (g i * g j))).congr
    (fun s hs => ?_) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  simp only [sq, sum_mul_sum, sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have := hr i
  generalize step (r j * s) = t
  unfold step
  field_simp
  ring

theorem sum_energy (r : I → ℝ) (g : I → K → ℝ) :
    ∑ k, energy r (g · k) = ∑ i, ∑ j, r i * overlap (r j / r i) * (g i ⬝ᵥ g j) := by
  simp only [energy, dotProduct, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

theorem vecMul_dotProduct_vecMul (z z' : I → ℝ) (M N : Matrix I K ℝ) : z ᵥ* M ⬝ᵥ z' ᵥ* N = z ⬝ᵥ (M * Nᵀ) *ᵥ z' := by
  rw [← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec]

/-! ## The measurement -/

variable [DecidableEq E] (Φ : Matrix E X ℝ)

/-- The probability of the outcome `y` when the register `E` is in the state `z`. -/
def outcome (z : E → ℝ) (y : X) : ℝ :=
  energy (fun e => ((spectrum Φ).value e)⁻¹) fun e => (z ᵥ* ((spectrum Φ).proj e * Φ)) y

/-- Each probability is an integral of squares of linear forms in the state. -/
theorem exists_hasIntegral_outcome (y : X) :
    ∃ v : ℝ → E → ℝ, ∀ z, HasIntegral (fun s => (z ⬝ᵥ v s) ^ 2 / s) (outcome Φ z y) := by
  refine ⟨fun s => ∑ e, step (((spectrum Φ).value e)⁻¹ * s) • ((spectrum Φ).proj e * Φ)ᵀ y, fun z => ?_⟩
  simp only [dotProduct_sum, dotProduct_smul]
  exact hasIntegral_energy (fun e => inv_pos.2 ((spectrum Φ).pos e)) _

theorem outcome_nonneg (z : E → ℝ) (y : X) : 0 ≤ outcome Φ z y :=
  let ⟨_, h⟩ := exists_hasIntegral_outcome Φ y
  (h z).nonneg fun s hs => by positivity

theorem sum_outcome_le (z : E → ℝ) : ∑ y, outcome Φ z y ≤ z ⬝ᵥ z := by
  refine le_of_eq_of_le ?_ ((spectrum Φ).sum_dotProduct_le z)
  simp only [outcome, sum_energy, vecMul_dotProduct_vecMul, Spectrum.component_mul_transpose]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single e (fun e' _ he => by simp [he.symm]) (by simp)]
  simp [overlap, ((spectrum Φ).pos e).ne', smul_mulVec]

/-- A measurement operator is at most its trace. -/
theorem outcome_le (z : E → ℝ) (y : X) : outcome Φ z y ≤ z ⬝ᵥ z * ∑ e, outcome Φ (Pi.single e 1) y := by
  obtain ⟨v, h⟩ := exists_hasIntegral_outcome Φ y
  refine (h z).mono ((HasIntegral.sum fun e => h _).const_mul _) fun s hs => ?_
  simp only [single_dotProduct, one_mul, ← sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ z (v s)) hs.le

/-- In place of Holevo's bound: if the outcome is good for `x` with probability `p`, then some one outcome is good for a
fraction `p / dim E` of all `x`. -/
theorem exists_common_outcome [Nonempty X] (hΦ : IsUniform Φ) (good : X → X → Prop) [DecidableRel good] :
    ∃ y, card X * ∑ x, ∑ y, (if good x y then outcome Φ (Φᵀ x) y else 0) ≤ card E * #{x | good x y} := by
  obtain ⟨best, -, most⟩ := exists_max_image univ (fun y => #{x | good x y}) univ_nonempty
  have hX : (0 : ℝ) < card X := Nat.cast_pos.2 Fintype.card_pos
  have traces : ∑ y, ∑ e, outcome Φ (Pi.single e 1) y ≤ card E :=
    sum_comm.trans_le ((sum_le_sum fun e _ => sum_outcome_le Φ _).trans (by simp))
  refine ⟨best, le_trans ?_ (mul_le_mul_of_nonneg_right traces (Nat.cast_nonneg _))⟩
  rw [sum_comm, mul_sum, sum_mul]
  refine sum_le_sum fun y _ => ?_
  calc card X * ∑ x, (if good x y then outcome Φ (Φᵀ x) y else 0)
      ≤ ∑ x with good x y, ∑ e, outcome Φ (Pi.single e 1) y := by
        rw [← sum_filter, mul_sum]
        exact sum_le_sum fun x _ => (le_inv_mul_iff₀ hX).1 (hΦ x ▸ outcome_le Φ _ y)
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (most y (mem_univ y))) (sum_nonneg fun _ _ => outcome_nonneg ..)

/-! ## The cutoffs perform the measurement -/

variable [DecidableEq A] (ψ : X → A → ℝ)

/-- Integrated over all scales, `cutoff s * (cutoff s)ᵀ / s` is `∑ y, ψ_y ψ_yᵀ ⊗ (the measurement operator of y)`. The
eigenvalues of `σ_AE` only rescale `s`, so they come out of the integral. -/
theorem hasIntegral_cutoff (v : A → ℝ) (z : E → ℝ) :
    HasIntegral (fun s => ∑ h, (tensor v z ᵥ* cutoff ψ Φ s) h ^ 2 / s) (∑ y, (v ⬝ᵥ ψ y) ^ 2 * outcome Φ z y) := by
  refine (HasIntegral.sum fun h => hasIntegral_energy (ratio_pos ψ Φ) fun i => (tensor v z ᵥ* component ψ Φ i) h).congr
    (fun s _ => sum_congr rfl fun h _ => ?_) ?_
  · simp only [cutoff, vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
  let ν := (spectrum Φ).value
  let part (e : E) := tensor v z ᵥ* onRight A ((spectrum Φ).proj e)
  have split (e y) : (part e ᵥ* adjoin ψ Φ) y = v ⬝ᵥ ψ y * (z ᵥ* ((spectrum Φ).proj e * Φ)) y := by
    rw [vecMul_vecMul, onRight_mul_adjoin]
    exact tensor_dotProduct v (ψ y) z (((spectrum Φ).proj e * Φ)ᵀ y)
  trans ∑ y, energy (fun e => (ν e)⁻¹) fun e => (part e ᵥ* adjoin ψ Φ) y
  · rw [sum_energy, sum_energy, Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => sum_comm.trans ((Fintype.sum_prod_type _).trans (sum_congr rfl fun e' _ => ?_))
    simp only [component, ← vecMul_vecMul]
    rw [vecMul_dotProduct_vecMul, ← (spectrum (adjoin ψ Φ)).sum_eq, sum_mulVec, dotProduct_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single a
        (fun a' _ ha => by rw [vecMul_dotProduct_vecMul]; simp [Spectrum.symm, Spectrum.mul, ha]) (by simp),
      vecMul_dotProduct_vecMul, Spectrum.symm, Spectrum.mul, ite_eq_left rfl, smul_mulVec, dotProduct_smul, ratio, ratio,
      mul_div_mul_right _ _ (Spectrum.pos _ a).ne', smul_eq_mul]
    ring
  · simp only [outcome, energy, split, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end ThreeQueryLCC.Guess
