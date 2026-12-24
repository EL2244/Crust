import UnconditionalEncryption.Degree.Bias

/-!
# From a random table to a computed one (Section 12.3)

Let the parties run a protocol on the table `o + F x`, where `x` and the offsets `o` are public and uniform. Averaging Eve over
all `x` and `o` that give the same table turns her into a bounded function of a uniform table. If the key needs high degree,
this function has a large Fourier coefficient of high degree, and such a coefficient is her correlation with a parity of `F x`.
-/

noncomputable section
namespace UnconditionalEncryption
open Finset Cube

variable {T C : Type} [Fintype T] [Fintype C]

/-- The inner product of two families. -/
def pairing (A D : Family T C) : ℝ := ∑ t, (unif (C → ZMod 2)).ex fun b => A t b * D t b

theorem abs_pairing_sub_le {A : Family T C} (bounded : ∀ t b, |A t b| ≤ 1) (D ψ : Family T C) :
    |pairing A D - pairing A ψ| ≤ familyNorm (D - ψ) := by
  rw [pairing, pairing, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => Law.abs_ex_sub_le _ fun b => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (bounded t b)

/-- By Parseval's identity, only those coefficients of `A` matter at which `ψ` has a coefficient. -/
theorem abs_pairing_le {A ψ : Family T C} {θ : ℝ} (nonneg : 0 ≤ θ)
    (small : ∀ t ξ, coeffAt (ψ t) ξ ≠ 0 → |coeffAt (A t) ξ| ≤ θ) :
    |pairing A ψ| ≤ 2 ^ Fintype.card C * θ * familyNorm ψ := by
  classical
  rw [familyNorm, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  have term (ξ : C → ZMod 2) : |coeffAt (A t) ξ * coeffAt (ψ t) ξ| ≤ θ * (unif (C → ZMod 2)).ex fun b => |ψ t b| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (abs_coeffAt_le (ψ t) ξ) nonneg)
    by_cases zero : coeffAt (ψ t) ξ = 0
    · simp [zero]
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (small t ξ zero) (abs_nonneg _)
  rw [← plancherel_coeffAt]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ξ _ => term ξ)).trans_eq ?_
  simp [mul_assoc]

/-- A bounded guess that does better than the error `ε` has a large Fourier coefficient of high degree. -/
theorem NeedsDegree.exists_large_coefficient {A D : Family T C} {ε d δ : ℝ} (degree : NeedsDegree D ε d)
    (norm : familyNorm D ≤ 1) (lt_one : ε < 1) (pos : 0 < δ) (bounded : ∀ t b, |A t b| ≤ 1) (good : ε + δ ≤ |pairing A D|) :
    ∃ t ξ, d ≤ hammingNorm ξ ∧ δ / 2 ^ (Fintype.card C + 1) ≤ |coeffAt (A t) ξ| := by
  obtain ⟨ψ, close, high⟩ := degree
  by_contra none
  have small := abs_pairing_le (A := A) (ψ := ψ) (θ := δ / 2 ^ (Fintype.card C + 1)) (by positivity) fun t ξ nonzero =>
    (not_le.1 fun large => none ⟨t, ξ, not_lt.1 (mt (high t ξ) nonzero), large⟩).le
  rw [show (2 : ℝ) ^ Fintype.card C * (δ / 2 ^ (Fintype.card C + 1)) = δ / 2 by rw [pow_succ]; field_simp] at small
  have near := (abs_sub_abs_le_abs_sub _ _).trans (abs_pairing_sub_le bounded D ψ)
  have lt_two : familyNorm ψ < 2 := by linarith [familyNorm_le_add D ψ]
  linarith [mul_lt_mul_of_pos_left lt_two (half_pos pos)]

variable {X Ω : Type} [Finite X] [Nonempty X] [Finite Ω] [Nonempty Ω]
  (F : X → C → ZMod 2) (τ : (C → ZMod 2) → Ω → T) (κ : (C → ZMod 2) → Ω → ZMod 2) (E : X → (C → ZMod 2) → T → ℝ)

/-- Eve's correlation with the key, when the protocol runs on the table `o + F x` and she sees `x`, `o` and the messages. -/
def keyCorrelation : ℝ :=
  (unif X).ex fun x => (unif (C → ZMod 2)).ex fun o => (unif Ω).ex fun ω => E x o (τ (o + F x) ω) * bitSign (κ (o + F x) ω)

/-- The paper's `A`: Eve's guess, averaged over all public strings that give the table `b`. -/
def averaged : Family T C := fun t b => (unif X).ex fun x => E x (b - F x) t

theorem keyCorrelation_eq_pairing : keyCorrelation F τ κ E = pairing (averaged F E) (keyBias τ κ) :=
  calc keyCorrelation F τ κ E
      = (unif X).ex fun x => (unif (C → ZMod 2)).ex fun b => ∑ t, E x (b - F x) t * keyBias τ κ t b := by
        refine Law.ex_congr _ fun x => .trans ?_ (ex_unif_comp (law_add_right (F x)) _)
        simp only [sum_mul_keyBias, add_sub_cancel_right]
    _ = pairing (averaged F E) (keyBias τ κ) := by
        rw [Law.ex_comm]
        simp only [pairing, averaged, Law.ex_sum, Law.ex_mul_const]

omit [Fintype T] in
/-- Equation (12.2): a Fourier coefficient of the averaged guess is a correlation of Eve with a parity of `F x`. -/
theorem coeffAt_averaged (t : T) (ξ : C → ZMod 2) : coeffAt (averaged F E t) ξ =
    (unif (C → ZMod 2)).ex fun o => ((unif X).ex fun x => E x o t * bitSign (ξ ⬝ᵥ F x)) * bitSign (ξ ⬝ᵥ o) := by
  simp only [coeffAt, averaged, ← Law.ex_mul_const]
  rw [Law.ex_comm, Law.ex_comm (unif (C → ZMod 2))]
  refine Law.ex_congr _ fun x => (ex_unif_comp (law_add_right (F x)) _).symm.trans (Law.ex_congr _ fun o => ?_)
  rw [add_sub_cancel_right, dotProduct_add, bitSign_add]
  ring

variable {F τ κ E}

/-- **Eve has no shortcut.** If the key needs degree `d` and she guesses it, then with the offsets and the messages fixed she
guesses a parity of `d` outputs of `F`. -/
theorem exists_correlated_parity {ε d δ : ℝ} (degree : NeedsDegree (keyBias τ κ) ε d) (lt_one : ε < 1) (pos : 0 < δ)
    (bounded : ∀ x o t, |E x o t| ≤ 1) (guesses : ε + δ ≤ |keyCorrelation F τ κ E|) :
    ∃ o t ξ, d ≤ hammingNorm ξ ∧ δ / 2 ^ (Fintype.card C + 1) ≤ |(unif X).ex fun x => E x o t * bitSign (ξ ⬝ᵥ F x)| := by
  rw [keyCorrelation_eq_pairing] at guesses
  obtain ⟨t, ξ, high, large⟩ := degree.exists_large_coefficient (A := averaged F E) (familyNorm_keyBias_le τ κ)
    lt_one pos (fun t b => Law.abs_ex_le_const _ fun x => bounded x _ t) guesses
  rw [coeffAt_averaged] at large
  obtain ⟨o, best⟩ := (unif (C → ZMod 2)).exists_ex_le fun o => |(unif X).ex fun x => E x o t * bitSign (ξ ⬝ᵥ F x)|
  refine ⟨o, t, ξ, high, large.trans ((Law.abs_ex_le _ _).trans ?_)⟩
  simpa only [abs_mul_bitSign] using best

end UnconditionalEncryption
