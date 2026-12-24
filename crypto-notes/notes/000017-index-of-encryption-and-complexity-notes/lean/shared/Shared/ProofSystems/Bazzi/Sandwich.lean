import Shared.Probability.Fourier.Degree
import Shared.ProofSystems.Bazzi.Concentration
/-!
# Bounded independence fools narrow CNFs

Razborov's proof. Write the CNF as 1 minus a sum, with one term for each clause that could be the last false one, and
approximate the rest of each term. The result is a polynomial `p` that is close to the CNF and is exactly 1 on its solutions.
So `p²` lies above the CNF and has almost the same mean, and the mean of `p²` is the same under bounded independence.
-/
noncomputable section
namespace ProofSystems.Bazzi
open Finset Cube
variable {V : Type}

theorem indicator_nil : indicator (CNF.Holds ([] : CNF V)) = fun _ => 1 :=
  funext fun _ => ite_eq_left fun _ h => by cases h

/-- Adding a clause removes the solutions at which it is false. -/
theorem indicator_cons (C : Clause V) (Φ : CNF V) :
    indicator (CNF.Holds (C :: Φ)) = fun x => indicator Φ.Holds x - indicator (¬C.Holds ·) x * indicator Φ.Holds x := by
  funext x
  have : CNF.Holds (C :: Φ) x ↔ C.Holds x ∧ Φ.Holds x := List.forall_mem_cons
  by_cases h₁ : C.Holds x <;> by_cases h₂ : Φ.Holds x <;> simp [indicator, this, h₁, h₂]

variable [DecidableEq V] [Fintype V]

theorem degree_fails {C : Clause V} {w : ℕ} (h : C.vars.card ≤ w) : DegreeLE (indicator (¬C.Holds ·)) w :=
  degreeLE_of_dependsOn (fun x y e => by by_cases hy : C.Holds y <;> simp [indicator, holds_congr e, hy]) h

/-- An approximation that is exact on the solutions. -/
theorem exists_oneSided {Φ : CNF V} {w : ℕ} (pos : 0 < w) (hw : ∀ C ∈ Φ, C.vars.card ≤ w) (t : ℕ) :
    ∃ p : (V → Bool) → ℝ, DegreeLE p (w + 12 * w * t) ∧ (∀ x, Φ.Holds x → p x = 1) ∧
      ((unif (V → Bool)).ex fun x => (p x - indicator Φ.Holds x) ^ 2) ≤ (Φ.length : ℝ) ^ 2 * (2 / 2 ^ t) := by
  induction Φ with
  | nil => exact ⟨fun _ => 1, degreeLE_const _ _, fun _ _ => rfl, by simp [indicator_nil]⟩
  | cons C Φ ih =>
    obtain ⟨hC, hΦ⟩ := List.forall_mem_cons.1 hw
    obtain ⟨p, degree, exact, close⟩ := ih hΦ
    obtain ⟨a, degree', close'⟩ := exists_approximation (Φ := Φ) pos hΦ t
    refine ⟨fun x => p x - indicator (¬Clause.Holds C ·) x * a x, degree.sub ((degree_fails hC).mul degree'), fun x hx => ?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ := List.forall_mem_cons.1 hx
      simp [indicator, h₁, exact x h₂]
    -- The error is the old one, `u`, plus a new one, `v`, and the triangle inequality applies.
    let U := unif (V → Bool)
    let u (x) := p x - indicator (CNF.Holds Φ) x
    let v (x) := -(indicator (¬Clause.Holds C ·) x * (a x - indicator (CNF.Holds Φ) x))
    have hv : (U.ex fun x => v x ^ 2) ≤ 2 / 2 ^ t := le_trans (U.ex_mono fun x => by
      simp only [v, neg_sq, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (indicator_nonneg _ _) (indicator_le_one _ _))) close'
    have hu : (U.ex fun x => u x ^ 2) ≤ (Φ.length : ℝ) ^ 2 * (2 / 2 ^ t) := close
    have huv : (U.ex fun x => u x * v x) ≤ Φ.length * (2 / 2 ^ t) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((U.ex_mul_sq_le u v).trans ?_)
      exact (mul_le_mul hu hv (U.ex_nonneg _ fun _ => sq_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    calc _ = U.ex fun x => u x ^ 2 + 2 * (u x * v x) + v x ^ 2 := U.ex_congr fun x => by simp only [indicator_cons, u, v]; ring
      _ ≤ _ := by
        rw [U.ex_add, U.ex_add, U.ex_const_mul, List.length_cons]
        push_cast
        linarith

variable {μ : Law (V → Bool)} {w t k : ℕ}

/-- The upper bound, with a weight `g` of low degree, which will be 1 or the indicator of a false clause. -/
theorem ex_mul_indicator_le (hμ : μ.KWiseUniform k) (hk : 3 * w + 24 * w * t ≤ k) (pos : 0 < w) {Φ : CNF V}
    (hw : ∀ C ∈ Φ, C.vars.card ≤ w) {g : (V → Bool) → ℝ} (hg : DegreeLE g w) (g₀ : ∀ x, 0 ≤ g x) (g₁ : ∀ x, g x ≤ 1) :
    (μ.ex fun x => g x * indicator Φ.Holds x) ≤
      ((unif (V → Bool)).ex fun x => g x * indicator Φ.Holds x) + (Φ.length : ℝ) ^ 2 * (2 / 2 ^ t) := by
  obtain ⟨p, degree, exact, close⟩ := exists_oneSided pos hw t
  have square (x) : p x * p x = indicator Φ.Holds x + (p x - indicator Φ.Holds x) ^ 2 := by
    by_cases h : Φ.Holds x
    · simp [indicator, h, exact x h]
    · simp [indicator, h, sq]
  calc _ ≤ μ.ex fun x => g x * (p x * p x) :=
        μ.ex_mono fun x => mul_le_mul_of_nonneg_left (square x ▸ le_add_of_nonneg_right (sq_nonneg _)) (g₀ x)
    _ = (unif (V → Bool)).ex fun x => g x * (p x * p x) := hμ.ex_eq_of_degreeLE ((hg.mul (degree.mul degree)).mono (by linarith))
    _ ≤ (unif (V → Bool)).ex fun x => g x * indicator Φ.Holds x + (p x - indicator Φ.Holds x) ^ 2 :=
        Law.ex_mono _ fun x => by
          rw [square]
          linarith [mul_le_of_le_one_left (sq_nonneg (p x - indicator Φ.Holds x)) (g₁ x)]
    _ ≤ _ := by rw [Law.ex_add]; linarith

/-- Bazzi's theorem for CNFs with at most `w` variables in a clause. -/
theorem fools_narrow (hμ : μ.KWiseUniform k) (hk : 3 * w + 24 * w * t ≤ k) (pos : 0 < w) {Φ : CNF V}
    (hw : ∀ C ∈ Φ, C.vars.card ≤ w) :
    |μ.pr Φ.Holds - (unif (V → Bool)).pr Φ.Holds| ≤ (Φ.length : ℝ) ^ 3 * (2 / 2 ^ t) := by
  have hη : (0 : ℝ) ≤ 2 / 2 ^ t := by positivity
  change |μ.ex (indicator Φ.Holds) - (unif (V → Bool)).ex (indicator Φ.Holds)| ≤ _
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · have upper := ex_mul_indicator_le hμ hk pos hw (degreeLE_const 1 w) (fun _ => zero_le_one) fun _ => le_rfl
    simp only [one_mul] at upper
    have : Φ.length ^ 2 ≤ Φ.length ^ 3 := by
      rcases Φ.length.eq_zero_or_pos with h | h
      · simp [h]
      · exact Nat.pow_le_pow_right h (by norm_num)
    have : (Φ.length : ℝ) ^ 2 ≤ (Φ.length : ℝ) ^ 3 := by exact_mod_cast this
    exact (sub_le_iff_le_add'.2 upper).trans (mul_le_mul_of_nonneg_right this hη)
  -- For the lower bound, apply the upper bound to the solutions that each clause removes.
  induction Φ with
  | nil => simp [indicator_nil]
  | cons C Φ ih =>
    obtain ⟨hC, hΦ⟩ := List.forall_mem_cons.1 hw
    have removed := ex_mul_indicator_le hμ hk pos (Φ := Φ) hΦ (degree_fails hC) (indicator_nonneg _) (indicator_le_one _)
    have : (0 : ℝ) ≤ (2 * (Φ.length : ℝ) ^ 2 + 3 * Φ.length + 1) * (2 / 2 ^ t) := by positivity
    rw [indicator_cons, Law.ex_sub, Law.ex_sub, List.length_cons]
    push_cast
    linarith [ih hΦ]

end ProofSystems.Bazzi
