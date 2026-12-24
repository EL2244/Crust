import ThreeQueryLCC.Guess.Registers
import ThreeQueryLCC.Guess.Scales

/-!
# Conditional entropy as a least-squares problem

Let the register `E` hold the ensemble `Φ`, and let `A` hold `ψ x`. The von Neumann entropy `H(A | E) = H(AE) - H(E)` is
the mean of `-ln (μ / ν)`, where `μ` and `ν` are eigenvalues of `σ_AE` and `σ_E`.

At each scale `s`, the operator `cutoff s` softly keeps the part of the state with `μ / ν ≥ 1 / s`. It is the solution
of a least-squares problem, and `H(A | E)` is the integral of the minimum over all scales. So if another register hardly
lowers the entropy, then it hardly changes the cutoffs. This takes the place of Lemma 9.1 and of strong subadditivity.
-/

noncomputable section

namespace ThreeQueryLCC.Guess

open Matrix Finset Real

variable {A E X : Type} [Fintype A] [DecidableEq A] [Fintype E] [Fintype X] (ψ : X → A → ℝ) (Φ : Matrix E X ℝ)

/-- The cost of an operator `Y` at the scale `s`: how far it moves the states, plus `tr (Yᵀ σ_E Y) / s`. -/
def cost (s : ℝ) (Y : Matrix (A × E) (A × E) ℝ) : ℝ := ‖adjoin ψ Φ - Y * adjoin ψ Φ‖² + ‖onRight A Φᵀ * Y‖² / s

variable [DecidableEq E]

/-- The product of a spectral projection of `σ_E` and one of `σ_AE`. -/
def component (i : E × (A × E)) : Matrix (A × E) (A × E) ℝ :=
  onRight A ((spectrum Φ).proj i.1) * (spectrum (adjoin ψ Φ)).proj i.2

/-- The ratio `μ / ν` of the two eigenvalues. -/
def ratio (i : E × (A × E)) : ℝ := ((spectrum Φ).value i.1)⁻¹ * (spectrum (adjoin ψ Φ)).value i.2

/-- The operator of least cost. -/
def cutoff (s : ℝ) : Matrix (A × E) (A × E) ℝ := ∑ i, step (ratio ψ Φ i * s) • component ψ Φ i

/-- The ensemble after the cutoff. As `s` goes from `0` to `∞`, it goes from `0` to the whole ensemble. -/
def path (s : ℝ) : Matrix (A × E) X ℝ := cutoff ψ Φ s * adjoin ψ Φ

/-- The least cost at the scale `s`. -/
def minCost (s : ℝ) : ℝ := cost ψ Φ s (cutoff ψ Φ s)

/-- What is saved by doubling the scale. -/
def saving (s : ℝ) : ℝ := minCost ψ Φ s - minCost ψ Φ (2 * s)

/-- The conditional von Neumann entropy `H(A | E)`, in nats. -/
def condEntropy : ℝ := -∑ i, ⟪adjoin ψ Φ, component ψ Φ i * adjoin ψ Φ⟫ * log (ratio ψ Φ i)

theorem ratio_pos (i) : 0 < ratio ψ Φ i := mul_pos (inv_pos.2 (Spectrum.pos _ _)) (Spectrum.pos _ _)

theorem path_eq (s : ℝ) : path ψ Φ s = ∑ i, step (ratio ψ Φ i * s) • (component ψ Φ i * adjoin ψ Φ) := by
  simp only [path, cutoff, Matrix.sum_mul, Matrix.smul_mul]

/-- The support of `σ_AE` lies in that of `σ_E`. -/
theorem sum_component_left (a : A × E) : ∑ e, component ψ Φ (e, a) = (spectrum (adjoin ψ Φ)).proj a := by
  set S := spectrum (adjoin ψ Φ)
  have h : (∑ e, onRight A ((spectrum Φ).proj e)) * adjoin ψ Φ = adjoin ψ Φ := by
    simp only [Matrix.sum_mul, onRight_mul_adjoin]
    rw [← map_sum, Spectrum.sum_proj_mul]
  have inRange : S.proj a = adjoin ψ Φ * ((S.value a)⁻¹ • ((adjoin ψ Φ)ᵀ * S.proj a)) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, S.density_mul_proj, inv_smul_smul₀ (S.pos a).ne']
  simp only [component, ← Matrix.sum_mul]
  rw [inRange, ← Matrix.mul_assoc, h]

theorem sum_component_right (e : E) :
    ∑ a, component ψ Φ (e, a) * adjoin ψ Φ = adjoin ψ ((spectrum Φ).proj e * Φ) := by
  simp only [component, Matrix.mul_assoc]
  rw [← Matrix.mul_sum, Spectrum.sum_proj_mul, onRight_mul_adjoin]

theorem sum_component : ∑ i, component ψ Φ i * adjoin ψ Φ = adjoin ψ Φ := by
  rw [Fintype.sum_prod_type]
  simp only [sum_component_right, ← map_sum, Spectrum.sum_proj_mul]

/-! ## The cutoff has the least cost -/

variable {s : ℝ}

theorem normal_equation (hs : 0 < s) :
    onRight A (Φ * Φᵀ) * cutoff ψ Φ s = s • ((adjoin ψ Φ - path ψ Φ s) * (adjoin ψ Φ)ᵀ) := by
  have rest : adjoin ψ Φ - path ψ Φ s = ∑ i, (1 - step (ratio ψ Φ i * s)) • (component ψ Φ i * adjoin ψ Φ) := by
    simp only [sub_smul, one_smul, sum_sub_distrib, sum_component, path_eq]
  rw [rest, cutoff, Matrix.mul_sum, Matrix.sum_mul, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have left : onRight A (Φ * Φᵀ) * component ψ Φ i = (spectrum Φ).value i.1 • component ψ Φ i := by
    rw [component, ← Matrix.mul_assoc, onRight_mul_onRight, Spectrum.density_mul_proj, map_smul, Matrix.smul_mul]
  have right : component ψ Φ i * adjoin ψ Φ * (adjoin ψ Φ)ᵀ = (spectrum (adjoin ψ Φ)).value i.2 • component ψ Φ i := by
    rw [component, Matrix.mul_assoc, Matrix.mul_assoc, Spectrum.proj_mul_density, Matrix.mul_smul]
  rw [Matrix.mul_smul, Matrix.smul_mul, left, right, smul_smul, smul_smul, smul_smul]
  have := (spectrum Φ).pos i.1
  have := (spectrum (adjoin ψ Φ)).pos i.2
  congr 1
  unfold step ratio
  field_simp
  ring

/-- No operator costs less than the cutoff, and one that costs little more acts on the states in nearly the same way. -/
theorem minCost_add_le (hs : 0 < s) (Y : Matrix (A × E) (A × E) ℝ) :
    minCost ψ Φ s + ‖path ψ Φ s - Y * adjoin ψ Φ‖² ≤ cost ψ Φ s Y := by
  obtain ⟨Z, rfl⟩ : ∃ Z, Y = cutoff ψ Φ s - Z := ⟨_, (sub_sub_cancel _ Y).symm⟩
  have cross : ⟪onRight A Φᵀ * Z, onRight A Φᵀ * cutoff ψ Φ s⟫ / s = ⟪Z * adjoin ψ Φ, adjoin ψ Φ - path ψ Φ s⟫ := by
    rw [frob_mul_left, ← Matrix.mul_assoc, onRight_transpose, onRight_mul_onRight, transpose_transpose,
      normal_equation ψ Φ hs, frob_smul_right, frob_mul_right, mul_div_cancel_left₀ _ hs.ne']
  have := div_nonneg (frob_self_nonneg (onRight A Φᵀ * Z)) hs.le
  simp only [minCost, cost, path, Matrix.sub_mul, Matrix.mul_sub, frob_sub_left, frob_sub_right, sub_div,
    frob_comm _ (Z * adjoin ψ Φ), frob_comm _ (onRight A Φᵀ * Z)] at cross ⊢
  linarith

/-- The saving pays both for the movement of the path and for the size of the cutoff. -/
theorem le_saving (hs : 0 < s) :
    ‖path ψ Φ (2 * s) - path ψ Φ s‖² ≤ saving ψ Φ s ∧ ‖onRight A Φᵀ * cutoff ψ Φ s‖² / s ≤ 2 * saving ψ Φ s := by
  have optimal : _ + ‖path ψ Φ (2 * s) - path ψ Φ s‖² ≤ _ := minCost_add_le ψ Φ (by positivity) (cutoff ψ Φ s)
  have halved : cost ψ Φ (2 * s) (cutoff ψ Φ s) = minCost ψ Φ s - ‖onRight A Φᵀ * cutoff ψ Φ s‖² / s / 2 := by
    unfold minCost cost
    ring
  have := div_nonneg (frob_self_nonneg (onRight A Φᵀ * cutoff ψ Φ s)) hs.le
  have := frob_self_nonneg (path ψ Φ (2 * s) - path ψ Φ s)
  unfold saving
  constructor <;> linarith

theorem minCost_eq (hs : 0 < s) : minCost ψ Φ s = ⟪adjoin ψ Φ, adjoin ψ Φ - path ψ Φ s⟫ := by
  rw [minCost, cost, frob_mul_left, ← Matrix.mul_assoc, onRight_transpose, onRight_mul_onRight, transpose_transpose,
    normal_equation ψ Φ hs, frob_smul_right, ← frob_mul_right, mul_div_cancel_left₀ _ hs.ne', path, ← frob_add_left,
    sub_add_cancel]

/-! ## The entropy is the integral of the least cost -/

variable {ψ Φ} (hψ : ∀ x, ψ x ⬝ᵥ ψ x = 1) (hΦ : ‖Φ‖² = 1)
include hψ hΦ

theorem hasIntegral_minCost : HasIntegral (fun s => minCost ψ Φ s - (1 - step s)) (condEntropy ψ Φ) := by
  refine (HasIntegral.sum fun i => (hasIntegral_step_sub one_pos (ratio_pos ψ Φ i)).const_mul
    ⟪adjoin ψ Φ, component ψ Φ i * adjoin ψ Φ⟫).congr (fun s hs => ?_) (by simp [condEntropy])
  have total : ∑ i, ⟪adjoin ψ Φ, component ψ Φ i * adjoin ψ Φ⟫ = 1 := by
    rw [← frob_sum_right, sum_component, frob_adjoin hψ, hΦ]
  rw [minCost_eq ψ Φ hs, frob_sub_right, frob_adjoin hψ, hΦ, path_eq, frob_sum_right]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, total, frob_smul_right, mul_comm (step _), one_mul]
  ring

theorem hasIntegral_saving : HasIntegral (saving ψ Φ) (log 2) :=
  have h := hasIntegral_minCost hψ hΦ
  ((h.sub (h.rescale two_pos)).add (hasIntegral_step_sub two_pos one_pos)).congr
    (fun s _ => by rw [saving, one_mul]; ring) (by simp)

/-- `H(A | E) ≤ ln dim A`, as a multiple of the identity shows. -/
theorem condEntropy_le [Nonempty A] : condEntropy ψ Φ ≤ log (Fintype.card A) := by
  have hd : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  refine ((hasIntegral_minCost hψ hΦ).mono (hasIntegral_step_sub one_pos (inv_pos.2 hd)) fun s hs => ?_).trans (by simp)
  have penalty : ‖onRight A Φᵀ‖² = Fintype.card A := by
    have : ∑ e, ∑ x, Φ e x * Φ e x = 1 := sum_comm.trans hΦ
    simp [frob, onRight_apply, Fintype.sum_prod_type_right, ← mul_sum, this]
  have trial (t : ℝ) : cost ψ Φ s (t • 1) = (1 - t) ^ 2 + t ^ 2 * Fintype.card A / s := by
    rw [cost, Matrix.smul_mul, Matrix.one_mul, frob_sub_smul_self, frob_adjoin hψ, hΦ, Matrix.mul_smul, Matrix.mul_one,
      frob_smul_left, frob_smul_right, penalty]
    ring
  have best : cost ψ Φ s ((s / (Fintype.card A + s)) • 1) = 1 - step ((Fintype.card A : ℝ)⁻¹ * s) := by
    rw [trial, step]
    field_simp
    ring
  have := (le_add_of_nonneg_right (frob_self_nonneg _)).trans ((minCost_add_le ψ Φ hs _).trans best.le)
  rw [one_mul]
  linarith

/-- `H(A | E) ≥ 0`, because the state is separable. -/
theorem condEntropy_nonneg : 0 ≤ condEntropy ψ Φ := by
  refine (hasIntegral_minCost hψ hΦ).nonneg fun s hs => ?_
  rw [minCost, cost]
  generalize cutoff ψ Φ s = Y
  have unit : ‖adjoin ψ Φ‖² = 1 := (frob_adjoin hψ Φ).trans hΦ
  -- The mean of `Y` in the state is an inner product of the penalized matrix with a unit vector `N`.
  let N : Matrix (A × X) (A × E) ℝ := of fun p h => adjoin ψ Φ h p.2 * ψ p.2 p.1
  have hN : ‖N‖² = 1 := by
    have hψ' (x) : ∑ a, ψ x a * ψ x a = 1 := hψ x
    rw [← unit, frob, frob, sum_comm (s := (univ : Finset X))]
    refine sum_congr rfl fun h _ => ?_
    simp only [N, of_apply, Fintype.sum_prod_type_right, mul_mul_mul_comm _ (ψ _ _), ← mul_sum, hψ', mul_one]
  have mean : ⟪N, onRight A Φᵀ * Y⟫ = ⟪adjoin ψ Φ, Y * adjoin ψ Φ⟫ := by
    rw [frob_comm, frob_mul_left, frob_comm (adjoin ψ Φ), frob_mul_right, onRight_transpose]
    congr 1
    ext p h
    rw [onRight_mul_apply, Matrix.mul_apply]
    exact sum_congr rfl fun x _ => by simp only [N, of_apply, transpose_apply, adjoin_apply]; ring
  have first := two_mul_frob_le (adjoin ψ Φ) (adjoin ψ Φ - Y * adjoin ψ Φ) (1 / (1 + s))
  have second := two_mul_frob_le N (onRight A Φᵀ * Y) (s / (1 + s))
  rw [frob_sub_right, unit] at first
  rw [mean, hN] at second
  have := add_le_add (sub_le_iff_le_add'.2 first) (div_le_div_of_nonneg_right (sub_le_iff_le_add'.2 second) hs.le)
  refine sub_nonneg.2 (le_of_eq_of_le ?_ this)
  unfold step
  field_simp
  ring

end ThreeQueryLCC.Guess
