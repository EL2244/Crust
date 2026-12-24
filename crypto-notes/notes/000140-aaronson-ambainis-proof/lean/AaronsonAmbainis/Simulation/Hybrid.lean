import AaronsonAmbainis.Basics.QuantumQueries
import AaronsonAmbainis.Basics.Redrawing

/-!
# The hybrid argument

Lemma 7.4. Single coordinates move an acceptance probability by only `O(T)` in total, on average, and this remains true
when the inputs are reweighted.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset Matrix Shared.Quantum
open scoped Kronecker

variable {Ω : ProductSpace} {O : QuantumAccess Ω} {W : Type} [Fintype W] {α β : ℝ} {i : Ω.Coord} {x x' : Ω}

/-- The probability that the query register of `ψ` points at coordinate `i`. -/
def magnitude (ψ : Ket (O.Query × W)) (i : Ω.Coord) : ℝ := outcomeProb ψ fun r => r.1.1 = i

theorem sum_magnitude {ψ : Ket (O.Query × W)} (h : IsState ψ) : ∑ i, magnitude ψ i = 1 :=
  (sum_outcomeProb ψ fun r => r.1.1).trans h

/-- Queries to inputs that differ only at `i` differ only where the query register points at `i`, on both sides. -/
theorem one_query [DecidableEq W] (near : ∀ j ≠ i, x j = x' j) (χ ψ : Ket (O.Query × W)) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    α * β * ‖braket χ (O.oracle x ⊗ₖ (1 : Op W) *ᵥ ψ - O.oracle x' ⊗ₖ (1 : Op W) *ᵥ ψ)‖ ≤
      α ^ 2 * magnitude χ i + β ^ 2 * magnitude ψ i := by
  simp only [magnitude, outcomeProb_eq_normSq, ← norm₂_sq]
  set P : Op (O.Query × W) := proj fun r => r.1.1 = i
  have localized : O.oracle x ⊗ₖ (1 : Op W) *ᵥ ψ - O.oracle x' ⊗ₖ (1 : Op W) *ᵥ ψ =
      P *ᵥ (O.oracle x ⊗ₖ (1 : Op W) *ᵥ P *ᵥ ψ - O.oracle x' ⊗ₖ (1 : Op W) *ᵥ P *ᵥ ψ) := by
    funext r
    simp only [P, proj_mulVec, Pi.sub_apply, O.oracle_mulVec]
    split_ifs with h
    exacts [rfl, by rw [near _ h, sub_self]]
  have unitary (x : Ω) (φ) := ((O.oracle_isUnitary x).kronecker (isUnitary_one (ι := W))).norm₂_mulVec φ
  have size := norm₂_sub_le (O.oracle x ⊗ₖ (1 : Op W) *ᵥ P *ᵥ ψ) (O.oracle x' ⊗ₖ (1 : Op W) *ᵥ P *ᵥ ψ)
  rw [unitary, unitary] at size
  rw [localized, braket_mulVec_right, show Pᴴ = P from conjTranspose_proj _]
  have bound := (norm_braket_le (P *ᵥ χ) _).trans (mul_le_mul_of_nonneg_left size (norm₂_nonneg _))
  linarith [mul_le_mul_of_nonneg_left bound (mul_nonneg hα hβ), sq_nonneg (α * ‖P *ᵥ χ‖₂ - β * ‖P *ᵥ ψ‖₂)]

variable (A : QueryAlgorithm O.Query Bool)

/-- Replace the queries one at a time. The error is bounded by the query magnitudes of the run on `x'`, and by those of
the state `χ` run backwards on `x`, which add up to `back`. -/
theorem all_queries (x : Ω) (t : ℕ) {χ : Ket (O.Query × A.Work)} (hχ : IsState χ) :
    ∃ back : Ω.Coord → ℝ, ∑ i, back i = t ∧ ∀ {i : Ω.Coord} {x' : Ω} {α β : ℝ}, (∀ j ≠ i, x j = x' j) → 0 ≤ α → 0 ≤ β →
      α * β * ‖braket χ (A.state (O.oracle x) t - A.state (O.oracle x') t)‖ ≤
        α ^ 2 * back i + β ^ 2 * ∑ s ∈ range t, magnitude (A.state (O.oracle x') s) i := by
  induction t generalizing χ with
  | zero => exact ⟨0, by simp, fun _ _ _ => by simp [A.state_zero]⟩
  | succ t ih =>
    have undone := (A.step_isUnitary t).conjTranspose.isState_mulVec hχ
    obtain ⟨back, total, earlier⟩ := ih (((O.oracle_isUnitary x).kronecker isUnitary_one).conjTranspose.isState_mulVec undone)
    refine ⟨fun i => back i + magnitude ((A.step t)ᴴ *ᵥ χ) i, by simp [sum_add_distrib, total, sum_magnitude undone], ?_⟩
    intro i x' α β near hα hβ
    have earlier := earlier near hα hβ
    have last := one_query near ((A.step t)ᴴ *ᵥ χ) (A.state (O.oracle x') t) hα hβ
    simp only [← braket_mulVec_right, braket_sub_right, ← A.state_succ] at earlier last ⊢
    rw [sum_range_succ, ← sub_add_sub_cancel _
      (braket χ (A.step t *ᵥ O.oracle x ⊗ₖ (1 : Op A.Work) *ᵥ A.state (O.oracle x') t))]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hα hβ)).trans (by linarith)

open Classical in
/-- The reflection `2 Π - id`, where `Π` projects on the outcomes in `E`. -/
def reflect {R : Type} (E : R → Prop) (ψ : Ket R) : Ket R := fun r => if E r then ψ r else -ψ r

theorem isState_reflect {R : Type} [Fintype R] (E : R → Prop) {ψ : Ket R} (h : IsState ψ) : IsState (reflect E ψ) :=
  (sum_congr rfl fun r _ => by by_cases e : E r <;> simp [reflect, e]).trans h

/-- A change of probability is made of one change on the right of `⟨ψ|2 Π - id|ψ⟩` and one on the left. -/
theorem outcomeProb_change_le {R : Type} [Fintype R] (E : R → Prop) {ψ ψ' : Ket R} (h : IsState ψ) (h' : IsState ψ') :
    2 * |outcomeProb ψ E - outcomeProb ψ' E| ≤ ‖braket (reflect E ψ) (ψ - ψ')‖ + ‖braket (reflect E ψ') (ψ' - ψ)‖ := by
  have identity : 2 * (outcomeProb ψ E - outcomeProb ψ' E) =
      (braket (reflect E ψ) (ψ - ψ') - braket (reflect E ψ') (ψ' - ψ)).re + (normSq ψ - normSq ψ') := by
    simp only [outcomeProb, braket_def, normSq, ← sum_sub_distrib, Complex.re_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    by_cases e : E r <;> simp [reflect, e, Complex.sq_norm, Complex.normSq_apply] <;> ring
  rw [h.normSq_eq, h'.normSq_eq, sub_self, add_zero] at identity
  rw [← abs_two, ← abs_mul, identity]
  exact (Complex.abs_re_le_norm _).trans (norm_sub_le _ _)

/-- The changes that single coordinates cause add up to at most `s`, however the inputs are reweighted by `G`. -/
def SpectralSensitivityAtMost (f : Ω → ℝ) (s : ℝ) : Prop :=
  ∀ G : Ω → ℝ, (∀ x, 0 ≤ G x) → ∑ i, exRedraw i (fun x x' => G x * G x' * |f x - f x'|) ≤ s * Ω.law.ex (G · ^ 2)

theorem SpectralSensitivityAtMost.sum_meanChange_le {f : Ω → ℝ} {s : ℝ} (h : SpectralSensitivityAtMost f s) :
    ∑ i, meanChange f i ≤ s := by
  simpa [meanChange_eq] using h (fun _ => 1) fun _ => zero_le_one

/-- **Lemma 7.4.** -/
theorem spectral_sensitivity_acceptance {T : ℕ} (hT : A.queries ≤ T) :
    SpectralSensitivityAtMost (fun x => A.acceptance (O.oracle x)) (2 * T) := by
  intro G hG
  have state (x : Ω) := A.state_isState (O.oracle_isUnitary x)
  choose back total bound using fun x =>
    all_queries A x A.queries (isState_reflect (fun r => A.output r = true) (state x A.queries))
  let look (x : Ω) (i) := (back x i + ∑ s ∈ range A.queries, magnitude (A.state (O.oracle x) s) i) / 2
  have sum_look (x) : ∑ i, look x i = A.queries := by
    simp only [look, ← sum_div, sum_add_distrib, total]
    rw [sum_comm]
    simp [sum_magnitude (state x _)]
  have edge {i} {x x' : Ω} (near : ∀ j ≠ i, x' j = x j) :
      G x * G x' * |A.acceptance (O.oracle x) - A.acceptance (O.oracle x')| ≤ G x ^ 2 * look x i + G x' ^ 2 * look x' i := by
    have change := outcomeProb_change_le (fun r => A.output r = true) (state x A.queries) (state x' A.queries)
    simp only [look, QueryAlgorithm.acceptance, QueryAlgorithm.prob]
    linarith [mul_le_mul_of_nonneg_left change (mul_nonneg (hG x) (hG x')),
      bound x (fun j hj => (near j hj).symm) (hG x) (hG x'), bound x' near (hG x') (hG x)]
  calc _ ≤ ∑ i, exRedraw i fun x x' => G x ^ 2 * look x i + G x' ^ 2 * look x' i :=
        sum_le_sum fun i _ => exRedraw_mono i fun x v => edge fun j hj => Function.update_of_ne hj _ _
    _ = ∑ i, 2 * Ω.law.ex fun x => G x ^ 2 * look x i :=
        sum_congr rfl fun i _ => by rw [exRedraw_add, exRedraw_left, exRedraw_right, two_mul]
    _ = 2 * A.queries * Ω.law.ex (G · ^ 2) := by
        simp only [← mul_sum, ← Law.ex_sum, sum_look, Law.ex_mul_const]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (Law.ex_nonneg _ _ fun _ => sq_nonneg _)

end AaronsonAmbainis
