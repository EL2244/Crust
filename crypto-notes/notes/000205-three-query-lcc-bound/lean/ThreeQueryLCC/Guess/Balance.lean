import ThreeQueryLCC.Guess.Mirror
import ThreeQueryLCC.Guess.Stall

/-!
# Closed loops go up as much as they go down (Steps 2 and 3 of Lemma 9.2)

The mean `E ⟨ψ x, κ x ψ x⟩` is a sum of transitions between eigenspaces of `σ_AE`. The count of Step 4 controls only
those that do not lead to a much larger eigenvalue. We show that at a stall these make up a constant share of the mean,
provided that the mean is the value of a test that treats two copies `A` and `B` of `ψ x` alike.

The path for `A` given `E` is ordered by `σ_AE / σ_E`, and the path for `A` given `BE` by `σ_ABE / σ_BE`. The test sees
neither `σ_E` nor `σ_ABE`, and cannot tell `σ_BE` from `σ_AE`, so the two paths mirror each other. Yet at a stall they
are nearly the same path.
-/

noncomputable section

namespace ThreeQueryLCC.Guess

open Matrix Finset Real

variable {A E X : Type} [Fintype A] [Fintype E] [Fintype X]

/-- `τ` is a test on two copies of `ψ x`, and `κ x` is its effect on the first copy. -/
structure IsTest (τ : Matrix (A × A) (A × A) ℝ) (ψ : X → A → ℝ) (κ : X → Matrix A A ℝ) : Prop where
  /-- The operator norm of `τ` is at most one. -/
  bounded : ∀ v v', 2 * (v ⬝ᵥ τ *ᵥ v') ≤ v ⬝ᵥ v + v' ⬝ᵥ v'
  /-- `τ` commutes with the swap of the two copies. -/
  swap : ∀ v v', (v ∘ Prod.swap) ⬝ᵥ τ *ᵥ (v' ∘ Prod.swap) = v ⬝ᵥ τ *ᵥ v'
  applies : ∀ x v v', tensor v (ψ x) ⬝ᵥ τ *ᵥ tensor v' (ψ x) = v ⬝ᵥ κ x *ᵥ v'

variable {τ : Matrix (A × A) (A × A) ℝ} {ψ : X → A → ℝ} {κ : X → Matrix A A ℝ} {Φ : Matrix E X ℝ}

/-- The test as a bilinear form on ensembles of the registers `A`, `B` and `E`. -/
def testForm (τ : Matrix (A × A) (A × A) ℝ) : Matrix (A × A × E) X ℝ →ₗ[ℝ] Matrix (A × A × E) X ℝ →ₗ[ℝ] ℝ :=
  .mk₂ ℝ (fun M N => ⟪M, act τ N⟫) (fun _ _ _ => frob_add_left ..) (fun _ _ _ => frob_smul_left ..)
    (fun _ _ _ => by rw [map_add, frob_add_right]) fun _ _ _ => by rw [map_smul, frob_smul_right, smul_eq_mul]

theorem testForm_apply (M N : Matrix (A × A × E) X ℝ) : testForm τ M N = ⟪M, act τ N⟫ := rfl

namespace IsTest

variable (hτ : IsTest τ ψ κ)
include hτ

theorem testForm_le (t : ℝ) (M N : Matrix (A × A × E) X ℝ) : 2 * t * testForm τ M N ≤ t ^ 2 * ‖M‖² + ‖N‖² ∧
    2 * t * testForm τ N M ≤ t ^ 2 * ‖M‖² + ‖N‖² := by
  have key (M N : Matrix (A × A × E) X ℝ) : 2 * testForm τ M N ≤ ‖M‖² + ‖N‖² := by
    simp only [testForm_apply, frob, sum_first_two]
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun e _ => hτ.bounded (fun q => M (q.1, q.2, e) x) fun q => N (q.1, q.2, e) x
  have left := key (t • M) N
  have right := key N (t • M)
  simp only [testForm_apply, map_smul (act τ), frob_smul_left, frob_smul_right] at left right ⊢
  constructor <;> linarith

theorem testForm_interpose (M N : Matrix (A × E) X ℝ) : testForm τ (interpose ψ M) (interpose ψ N) = effect κ M N :=
  frob_interpose_act hτ.applies M N

/-- The same with the two copies swapped. -/
theorem testForm_adjoin (M N : Matrix (A × E) X ℝ) : testForm τ (adjoin ψ M) (adjoin ψ N) = effect κ M N := by
  simp only [testForm_apply, frob, sum_first_two]
  refine sum_congr rfl fun x _ => sum_congr rfl fun e _ => ?_
  have swapped (v : A → ℝ) : tensor v (ψ x) ∘ Prod.swap = tensor (ψ x) v := funext fun _ => mul_comm _ _
  rw [← hτ.applies, ← hτ.swap, swapped, swapped]
  rfl

end IsTest

variable [DecidableEq A] [DecidableEq E]

/-- The test commutes with `σ_E`, so it sees the first path ordered by the eigenvalues of `σ_AE`. -/
theorem hasProfile_path (hτ : IsTest τ ψ κ) : HasProfile (testForm τ) (fun s => interpose ψ (path ψ Φ s))
    (spectrum (adjoin ψ Φ)).value fun a => interpose ψ ((spectrum (adjoin ψ Φ)).proj a * adjoin ψ Φ) := by
  refine ⟨E, inferInstance, fun e => ((spectrum Φ).value e)⁻¹,
    fun e a => interpose ψ (component ψ Φ (e, a) * adjoin ψ Φ),
    fun e => inv_pos.2 (Spectrum.pos _ _), fun s => ?_, fun a => ?_, fun e e' a a' he => ?_⟩
  · simp only [path_eq, map_sum, map_smul]
    exact Fintype.sum_prod_type _
  · rw [← map_sum, ← Matrix.sum_mul, sum_component_left]
  · simp only [hτ.testForm_interpose, component, Matrix.mul_assoc]
    rw [effect_onRight, ← Matrix.mul_assoc, onRight_mul_onRight, Spectrum.symm, Spectrum.mul, ite_eq_right he,
      ← hτ.testForm_interpose]
    simp

/-- The test is taken in the state `σ_ABE`, so it sees the second path ordered by the inverse eigenvalues of `σ_BE`. -/
theorem hasProfile_path_adjoin : HasProfile (testForm τ) (path ψ (adjoin ψ Φ))
    (fun a => ((spectrum (adjoin ψ Φ)).value a)⁻¹) fun a => adjoin ψ ((spectrum (adjoin ψ Φ)).proj a * adjoin ψ Φ) := by
  generalize adjoin ψ Φ = V
  refine ⟨_, inferInstance, (spectrum (adjoin ψ V)).value, fun c a => component ψ V (a, c) * adjoin ψ V,
    Spectrum.pos _, fun s => ?_, sum_component_right ψ V, fun c c' a a' hc => ?_⟩
  · rw [path_eq, Fintype.sum_prod_type_right]
    simp only [ratio, mul_comm _⁻¹]
  · simp only [testForm_apply, component, Matrix.mul_assoc]
    rw [frob_mul_right, act_mul, Matrix.mul_assoc, Spectrum.component_mul_transpose, ite_eq_right hc.symm]
    simp

variable (ψ κ Φ) in
/-- The transitions of `κ` from what is switched on between the scales `s` and `2 s` to what is still off at `s'`. -/
def descent (s s' : ℝ) : ℝ := effect κ (adjoin ψ Φ - path ψ Φ s') (path ψ Φ (2 * s) - path ψ Φ s)

/-- **The balance.** At a stall, the descending transitions carry a constant share of the mean. -/
theorem balance (hτ : IsTest τ ψ κ) (hψ : ∀ x, ψ x ⬝ᵥ ψ x = 1) (hΦ : ‖Φ‖² = 1) {η : ℝ} (hη : η ^ 2 ≤ 1)
    (stall : condMutualInfo ψ ψ Φ ≤ η ^ 2) {bound : ℝ → ℝ} {I : ℝ} (hI : HasIntegral bound I)
    (le : ∀ s > 0, 2 * η * (descent ψ κ Φ s s + descent ψ κ Φ s (2 * s)) ≤ bound s) :
    2 * η * effect κ (adjoin ψ Φ) (adjoin ψ Φ) * log 2 ≤ I + 2 * η ^ 2 * log 2 + 6 * η ^ 2 := by
  have mirror := (hasProfile_path (Φ := Φ) hτ).mirror (Ω := interpose ψ (adjoin ψ Φ)) hasProfile_path_adjoin
    (Spectrum.pos _) (by rw [← map_sum, Spectrum.sum_proj_mul])
    (by rw [← map_sum, Spectrum.sum_proj_mul, adjoin_adjoin])
    fun _ _ => by rw [hτ.testForm_adjoin, hτ.testForm_interpose]
  -- Let `e` be the difference of the two paths. Summing by parts leaves `parts (2 s) - parts s`, of integral zero.
  let e (s : ℝ) := path ψ (adjoin ψ Φ) s - interpose ψ (path ψ Φ s)
  obtain ⟨J, parts⟩ : ∃ J, HasIntegral (fun s => testForm τ (interpose ψ (adjoin ψ Φ - path ψ Φ s)) (e s)) J := by
    let v (i) := interpose ψ (component ψ Φ i * adjoin ψ Φ)
    refine ⟨_, ((hasIntegral_steps (testForm τ) (ratio_pos ψ Φ) (ratio_pos ψ (adjoin ψ Φ)) v
      fun i => component ψ (adjoin ψ Φ) i * adjoin ψ (adjoin ψ Φ)).sub
      (hasIntegral_steps (testForm τ) (ratio_pos ψ Φ) (ratio_pos ψ Φ) v v)).congr (fun s _ => ?_) rfl⟩
    simp only [v, e, ← map_smul (interpose ψ), ← map_sum (interpose ψ), ← path_eq, sum_component, ← map_sub]
  have gains := hasIntegral_gain hψ hψ hΦ
  have total := (mirror.const_mul (2 * η)).mono (((hI.add ((hasIntegral_saving hψ hΦ).const_mul (2 * η ^ 2))).add
    ((gains.const_mul 2).add ((gains.rescale two_pos).const_mul 4))).add
    (((parts.rescale two_pos).sub parts).const_mul (2 * η))) fun s hs => ?pointwise
  · rw [hτ.testForm_interpose] at total
    linarith
  -- Each of the other terms is a product of `e` with `e`, or with the movement `δ` of the first path.
  let δ := interpose ψ (path ψ Φ (2 * s) - path ψ Φ s)
  have hδ : η ^ 2 * ‖δ‖² ≤ η ^ 2 * saving ψ Φ s :=
    mul_le_mul_of_nonneg_left ((frob_interpose hψ _).trans_le (le_saving ψ Φ hs).1) (sq_nonneg η)
  have he : ‖e s‖² ≤ gain ψ ψ Φ s := path_sub_le_gain hψ hs
  have he' : ‖e (2 * s)‖² ≤ gain ψ ψ Φ (2 * s) := path_sub_le_gain hψ (by positivity)
  have small : 2 * η * (testForm τ δ (e s) - testForm τ (e (2 * s)) δ - testForm τ (e (2 * s)) (e (2 * s))
      + testForm τ (e (2 * s)) (e s)) ≤ 2 * η ^ 2 * saving ψ Φ s + 2 * gain ψ ψ Φ s + 4 * gain ψ ψ Φ (2 * s) := by
    linarith [(hτ.testForm_le η δ (e s)).1, (hτ.testForm_le (-η) δ (e (2 * s))).2,
      (hτ.testForm_le (-η) (e (2 * s)) (e (2 * s))).1, (hτ.testForm_le η (e (2 * s)) (e s)).1,
      mul_le_of_le_one_left (frob_self_nonneg (e (2 * s))) hη]
  have descents := le s hs
  simp only [descent, ← hτ.testForm_interpose, δ, e, map_sub, LinearMap.sub_apply] at small descents ⊢
  linarith

end ThreeQueryLCC.Guess
