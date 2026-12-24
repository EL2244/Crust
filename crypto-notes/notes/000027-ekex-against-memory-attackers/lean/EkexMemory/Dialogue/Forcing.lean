import EkexMemory.Definitions.Dialogue
import Shared.Probability.Basic

/-!
# Forced errors imitate accumulated ones

If both parties copy, Alice's errors accumulate on top of a uniform constant, which raises the degree of her polynomial by one.
She draws the degree from a geometric law whose ratio makes up for this exactly. So the errors of an open dialogue have the
same law however it came to be open.
-/

noncomputable section
namespace EkexMemory.Dialogue
open Finset
variable {F : Type} [Field F]

/-- The partial sums of `e`, starting from `c`. -/
def accumulate (c : F) (e : ℕ → F) (k : ℕ) : F := c + ∑ i ∈ range k, e i

@[simp] theorem accumulate_zero (c : F) (e : ℕ → F) : accumulate c e 0 = c := by simp [accumulate]

theorem accumulate_succ (c : F) (e : ℕ → F) (k : ℕ) : accumulate c e (k + 1) = accumulate c e k + e k := by
  simp only [accumulate, sum_range_succ, add_assoc]

/-- Pascal's rule. -/
theorem newton_cons (c : F) (u : List F) : newton (c :: u) = accumulate c (newton u) := by
  funext k
  induction k with
  | zero => simp [newton, sum_range_succ']
  | succ k ih =>
    rw [accumulate_succ, ← ih]
    simp [newton, sum_range_succ', Nat.choose_succ_succ', mul_add, sum_add_distrib]
    ring

theorem newton_singleton (c : F) : newton [c] = fun _ => c := by
  funext k
  simp [newton]

variable [Fintype F] (ϱ : ℝ)

theorem ex_coefficients_succ (n : ℕ) (ψ : (ℕ → F) → ℝ) :
    ((coefficients ϱ (n + 1)).ex fun u => ψ (newton u)) = (coin ϱ).ex fun more =>
      if more then (coefficients ϱ n).ex fun u => (unif F).ex fun c => ψ (accumulate c (newton u))
      else ((unif F).cond (· ≠ 0)).ex fun c => ψ fun _ => c := by
  refine Law.ex_congr (coin ϱ) fun more => ?_
  cases more
  · simp [newton_singleton]
  · simpa [newton_cons] using Law.ex_comm _ _ _

/-- The law of the errors is invariant under a shift of time. -/
theorem ex_coefficients_shift (n : ℕ) (ψ : (ℕ → F) → ℝ) :
    ((coefficients ϱ n).ex fun u => ψ fun k => newton u (k + 1)) = (coefficients ϱ n).ex fun u => ψ (newton u) := by
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih =>
    have shift (e : ℕ → F) : ((unif F).ex fun c => ψ fun k => accumulate c e (k + 1)) =
        (unif F).ex fun c => ψ (accumulate c fun k => e (k + 1)) := by
      rw [← ex_unif_comp (law_add_right (e 0)) fun c => ψ (accumulate c _)]
      refine Law.ex_congr _ fun c => congrArg ψ (funext fun k => ?_)
      simp only [accumulate, sum_range_succ']
      ring
    rw [ex_coefficients_succ ϱ n ψ, ex_coefficients_succ ϱ n fun e => ψ fun k => e (k + 1)]
    simp only [shift]
    rw [ih fun e => (unif F).ex fun c => ψ (accumulate c e)]

/-- The first `n` errors depend only on the first `n` coefficients. -/
theorem ex_coefficients_stable {n : ℕ} {ψ : (ℕ → F) → ℝ} (h : DependsOn ψ (Set.Iio n)) :
    ((coefficients ϱ (n + 1)).ex fun u => ψ (newton u)) = (coefficients ϱ n).ex fun u => ψ (newton u) := by
  induction n generalizing ψ with
  | zero => simp only [fun u => h (x := newton u) (y := 0) (by simp), Law.ex_const]
  | succ n ih =>
    rw [ex_coefficients_succ ϱ (n + 1) ψ, ex_coefficients_succ ϱ n ψ, ih (ψ := fun e => (unif F).ex fun c => ψ (accumulate c e))]
    exact fun e e' same => Law.ex_congr _ fun c => h fun k lt => congrArg (c + ·) (sum_congr rfl fun i hi => same i (by grind))

/-- **An open dialogue has the same errors whether or not both parties copied.** On the left are the two ways in which a dialogue
opens if both copy: it is forced, or the first error is not zero. -/
theorem forced_add_accident {T : ℕ} {ψ : (ℕ → F) → ℝ} (h : DependsOn ψ (Set.Iio (T / 2 + 3))) {γ q : ℝ} (γ0 : 0 ≤ γ)
    (γ1 : γ ≤ 1) (hq : q = 1 / Fintype.card F) :
    γ * ((forcingErrors T γ).ex fun e => (unif F).ex fun c => ψ (accumulate c fun k => e (k + 1))) +
      (1 - γ) * (1 - q) * (((unif F).cond (· ≠ 0)).ex fun c => ψ fun _ => c) = (1 - q * (1 - γ)) * (forcingErrors T γ).ex ψ := by
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : q < 1 := hq ▸ (div_lt_one (Nat.cast_pos.2 Fintype.card_pos)).2 (by exact_mod_cast Fintype.one_lt_card)
  have pos : 0 < γ + (1 - γ) * (1 - q) := by nlinarith
  simp only [forcingErrors, ← hq, Law.ex_map]
  rw [ex_coefficients_shift _ _ fun e => (unif F).ex fun c => ψ (accumulate c e), ← ex_coefficients_stable _ h,
    ex_coefficients_succ _ (T / 2 + 3) ψ, ex_coin (by positivity) ((div_le_one pos).2 (by nlinarith)), ite_eq_left rfl,
    ite_eq_right Bool.false_ne_true, show 1 - q * (1 - γ) = γ + (1 - γ) * (1 - q) by ring, mul_add, ← mul_assoc, ← mul_assoc,
    mul_sub _ 1 (γ / _), mul_div_cancel₀ _ pos.ne']
  ring

end EkexMemory.Dialogue
