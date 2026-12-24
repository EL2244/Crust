import DeterminantPCP.Tests.Interpolation

/-!
# A function of one variable that obeys most rules is a polynomial

Step 4 of Lemma 7.2. Fix all the offsets but the first. The rules then show that the function agrees with one polynomial
at most points. At any other point, some rule reads only values where the two agree, so they agree there as well.
-/

noncomputable section

namespace DeterminantPCP

open Finset Function

variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y] {d : ℕ} {φ P : F → Y} {ε : ℝ}

/-- The offsets `t` are distinct and nonzero, and predict `φ` correctly at every point. -/
def PredictedBy (φ : F → Y) (t : Fin (d + 1) → F) : Prop := IsOffsets t ∧ ∀ τ, ∑ i, lagrangeCoeff t i • φ (τ + t i) = φ τ

/-- A polynomial that agrees with `φ` at all but one of the points of a rule agrees with it at the last one. -/
theorem PredictedBy.agree {t : Fin (d + 1) → F} (ht : PredictedBy φ t) (hP : P ∈ polynomials F Y d) (zero : P 0 = φ 0)
    (rest : ∀ i ≠ 0, P (t i) = φ (t i)) : φ (t 0) = P (t 0) := by
  have same := (ht.2 0).trans (zero.symm.trans (sum_lagrangeCoeff_smul hP ht.1.1 0).symm)
  simp only [Fin.sum_univ_succ, zero_add, rest _ (Fin.succ_ne_zero _), add_left_inj] at same
  exact smul_right_injective Y (ht.1.lagrangeCoeff_ne_zero 0) same

variable [Fintype F]

theorem exists_close_polynomial (most : (unif (Fin (d + 1) → F)).pr (¬ PredictedBy φ ·) ≤ ε) (hε : ε < 1) :
    ∃ P ∈ polynomials F Y d, (unif F).pr (fun τ => φ τ ≠ P τ) ≤ ε := by
  rw [unif_fun, Law.pr_pi_update _ 0] at most
  obtain ⟨t, ht⟩ := ((unif F).iid (Fin (d + 1))).exists_le_ex fun t => (unif F).pr fun a => ¬ PredictedBy φ (update t 0 a)
  replace ht := ht.trans most
  have nodes : Injective (update t 0 0) := fun i j same => by
    obtain ⟨a, -, ha⟩ := Law.exists_not_of_pr_lt_one _ (ht.trans_lt hε)
    obtain ⟨⟨distinct, nonzero⟩, -⟩ := not_not.1 ha
    have distinct := @distinct i j
    have hi := nonzero i
    have hj := nonzero j
    by_cases i = 0 <;> by_cases j = 0 <;> simp_all [update_apply]
  obtain ⟨P, hP, fits⟩ := exists_interpolant nodes φ
  refine ⟨P, hP, ht.trans' (Law.pr_mono _ fun a => mt fun predicted => ?_)⟩
  simpa using predicted.agree hP (by simpa using fits 0) fun i hi => by simpa [update_apply, hi] using fits i

theorem mem_polynomials_of_predictedBy (most : (unif (Fin (d + 1) → F)).pr (¬ PredictedBy φ ·) ≤ ε) (hε : (d + 2) * ε < 1) :
    φ ∈ polynomials F Y d := by
  have nonneg : 0 ≤ ε := (Law.pr_nonneg _ _).trans most
  obtain ⟨P, hP, close⟩ := exists_close_polynomial most (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) nonneg])
  suffices φ = P from this ▸ hP
  funext τ
  have each (i : Fin (d + 1)) : (unif (Fin (d + 1) → F)).pr (fun t => φ (τ + t i) ≠ P (τ + t i)) ≤ ε := by
    rwa [unif_fun, Law.pr_pi_apply (fun _ => unif F) i fun a => φ (τ + a) ≠ P (τ + a),
      pr_unif_comp (law_add_left τ) fun a => φ a ≠ P a]
  obtain ⟨t, -, ht⟩ := Law.exists_not_of_pr_lt_one _ <|
    ((Law.pr_or_le _ _ _).trans (add_le_add most (Law.pr_exists_le_card_mul_const _ each))).trans_lt
      (by rw [Fintype.card_fin, Nat.cast_succ]; linarith)
  simp only [not_or, not_exists, ne_eq, not_not] at ht
  rw [← ht.1.2 τ, ← sum_lagrangeCoeff_smul hP ht.1.1.1 τ]
  simp only [ht.2]

end DeterminantPCP
