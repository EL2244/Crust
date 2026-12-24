import RefutingSat.Dense.Walks.Operators

/-!
# What the endpoints of a long walk remember (Lemma 10.10(b), "Nearly invariant functions")

Fix the last state of a walk, and consider the likelihood of reaching it as a function of the first. The entropy of the
first state can grow by at most `Λ` in all, so a typical further move adds very little. This says that the square root
of the likelihood is nearly invariant under the moves. And if some other word hardly changes this square root, then the
endpoints do not show whether the walk began with that word.

The number of moves is random, which saves us from picking a good one.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity Finset Real

/-- The convexity of `x log x`, with the Hellinger distance as the gain. -/
theorem mul_log_ex_add_le {α : Type} (μ : Law α) {g : α → ℝ} (nonneg : ∀ a, 0 ≤ g a) :
    μ.ex g * log (μ.ex g) + (μ.ex fun a => (√(g a) - √(μ.ex g)) ^ 2) ≤ μ.ex fun a => g a * log (g a) := by
  have tangent (a) (mem : a ∈ μ.support) :
      g a * log (μ.ex g) + (g a - μ.ex g) + (√(g a) - √(μ.ex g)) ^ 2 ≤ g a * log (g a) := by
    have square := sq_sqrt (μ.ex_nonneg g nonneg)
    rcases (nonneg a).eq_or_lt with zero | pos
    · rw [← zero, sqrt_zero]
      linarith
    · have mean : 0 < μ.ex g := (mul_pos (Law.mass_pos mem) pos).trans_le (μ.mass_mul_le_ex nonneg a)
      have := log_le_sub_one_of_pos (div_pos (sqrt_pos.2 mean) (sqrt_pos.2 pos))
      rw [log_div (sqrt_pos.2 mean).ne' (sqrt_pos.2 pos).ne', log_sqrt mean.le, log_sqrt pos.le] at this
      have cancel : g a * (√(μ.ex g) / √(g a)) = √(g a) * √(μ.ex g) := by
        rw [← mul_div_assoc, div_eq_iff (sqrt_pos.2 pos).ne', mul_right_comm, mul_self_sqrt pos.le]
      linarith [mul_le_mul_of_nonneg_left this pos.le, sq_sqrt pos.le]
  simpa only [Law.ex_add, Law.ex_sub, Law.ex_mul_const, Law.ex_const, sub_self, add_zero]
    using μ.ex_mono_support tangent

variable {V I : Type} [Fintype V] [Nonempty V] [Fintype I] {H : System V I}

/-- How far a density is from uniform, in nats. -/
def information (g : (I → V) → ℝ) : ℝ := (unif _).ex fun S => g S * log (g S)

/-- The mean of a function of the first and the last state of a walk with random letters. -/
def score (H : System V I) (μ : Law (Equation V)) (guess : (I → V) → (I → V) → ℝ) : ℝ :=
  (unif _).ex fun S => (kernel H μ S).ex (guess S)

open Classical in
/-- The likelihood of ending at `T` after starting at `S`, relative to the uniform law. -/
def likelihood (H : System V I) (μ : Law (Equation V)) (T : I → V) : (I → V) → ℝ :=
  smooth H μ fun S => if S = T then (Fintype.card V ^ Fintype.card I : ℕ) else 0

omit [Nonempty V] in
theorem likelihood_nonneg (μ : Law (Equation V)) (T S : I → V) : 0 ≤ likelihood H μ T S :=
  Law.ex_nonneg _ _ fun _ => by split_ifs <;> positivity

open Classical in
theorem ex_point (φ : (I → V) → ℝ) (T : I → V) :
    ((unif _).ex fun S => (if S = T then (Fintype.card V ^ Fintype.card I : ℕ) else 0 : ℝ) * φ S) = φ T := by
  rw [ex_unif, ← Fintype.card_fun, Fintype.sum_eq_single T fun S ne => by rw [ite_eq_right ne, zero_mul], ite_eq_left rfl,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

theorem ex_kernel_eq (μ : Law (Equation V)) (S : I → V) (φ : (I → V) → ℝ) :
    (kernel H μ S).ex φ = (unif _).ex fun T => likelihood H μ T S * φ T := by
  simp only [likelihood, smooth, ← Law.ex_mul_const]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun U => (ex_point φ U).symm.trans (Law.ex_congr _ fun T => ?_)
  by_cases same : T = U
  · rw [same]
  · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]

namespace Reversible
variable (h : Reversible H) (move : Law (Equation V))
include h

theorem ex_likelihood (μ : Law (Equation V)) (T : I → V) : (unif _).ex (likelihood H μ T) = 1 :=
  (h.ex_kernel _ μ).trans (by simpa only [mul_one] using ex_point (fun _ => 1) T)

/-- A move that changes the square root of a density loses information. -/
theorem energy_sqrt_le {g : (I → V) → ℝ} (nonneg : ∀ S, 0 ≤ g S) :
    energy H move (fun S => √(g S)) ≤ 2 * (information g - information (smooth H (lazy move) g)) := by
  have each (S) : smooth H (lazy move) g S * log (smooth H (lazy move) g S) +
      ((kernel H move S).ex fun T => (√(g S) - √(g T)) ^ 2) / 4 ≤
      (kernel H (lazy move) S).ex fun T => g T * log (g T) := by
    refine le_trans (add_le_add le_rfl ?_) (mul_log_ex_add_le _ nonneg)
    generalize √((kernel H (lazy move) S).ex g) = m
    have spread := (kernel H move S).ex_mono fun T =>
      show (√(g S) - √(g T)) ^ 2 ≤ 2 * ((√(g S) - m) ^ 2 + (√(g T) - m) ^ 2) by
        linarith [sq_nonneg (√(g S) + √(g T) - 2 * m)]
    have stays (φ) : (kernel H (lazy move) S).ex φ = (φ S + (kernel H move S).ex φ) / 2 := ex_mix nothing move _
    rw [Law.ex_const_mul, Law.ex_add, Law.ex_const] at spread
    rw [stays]
    linarith
  have := (unif (I → V)).ex_mono each
  rw [Law.ex_add, Law.ex_div_const, h.ex_kernel, h.ex_sub_sq fun S => √(g S)] at this
  rw [information, information]
  linarith

/-- All the moves of a walk together lose at most `Λ` nats. -/
theorem sum_energy_le {Λ : ℕ} (few : Fintype.card V ^ Fintype.card I ≤ 2 ^ Λ) (T : I → V) (K : ℕ) :
    ∑ j ∈ range K, energy H move (fun S => √(likelihood H (times (lazy move) j) T S)) ≤ 2 * Λ := by
  let g (j : ℕ) := likelihood H (times (lazy move) j) T
  have nonneg (j) : ∀ S, 0 ≤ g j S := likelihood_nonneg _ T
  have start : information (g 0) ≤ Λ :=
    calc _ = log (Fintype.card V ^ Fintype.card I : ℕ) := (ex_point _ T).trans (congrArg log (ite_eq_left rfl))
      _ ≤ log (2 ^ Λ) := log_le_log (by positivity) (by exact_mod_cast few)
      _ ≤ Λ := (log_pow 2 Λ).trans_le (mul_le_of_le_one_right Λ.cast_nonneg (by linarith [log_two_lt_d9]))
  have finish : 0 ≤ information (g K) := by
    have convex := mul_log_ex_add_le (unif _) (nonneg K)
    rw [h.ex_likelihood, log_one, mul_zero, zero_add] at convex
    exact (Law.ex_nonneg _ _ fun _ => sq_nonneg _).trans convex
  calc _ ≤ ∑ j ∈ range K, 2 * (information (g j) - information (g (j + 1))) := sum_le_sum fun j _ => by
        rw [show g (j + 1) = smooth H (lazy move) (g j) from smooth_add H _ _ _]
        exact h.energy_sqrt_le move (nonneg j)
    _ ≤ _ := by rw [← mul_sum, sum_range_sub' fun j => information (g j)]; linarith

/-- The endpoints do not show a first word that hardly changes the square roots of the likelihoods. -/
theorem score_sub_le (first rest : Law (Equation V)) {guess : (I → V) → (I → V) → ℝ} (le : ∀ S T, |guess S T| ≤ 1) :
    score H rest guess - score H (add first rest) guess ≤
      1 / 4 + 8 * (unif _).ex fun T => energy H first fun S => √(likelihood H rest T S) := by
  simp only [score, ex_kernel_eq]
  rw [Law.ex_comm, Law.ex_comm _ _ fun S T => likelihood H (add first rest) T S * guess S T, ← Law.ex_sub,
    ← Law.ex_const_mul, ← (unif (I → V)).ex_const (1 / 4), ← Law.ex_add]
  refine Law.ex_mono _ fun T => ?_
  have mean := h.ex_likelihood rest T
  have nonneg := likelihood_nonneg (H := H) rest T
  rw [show likelihood H (add first rest) T = smooth H first (likelihood H rest T) from smooth_add H _ _ _]
  generalize likelihood H rest T = g at *
  have each (S U) : g S * guess S T - g U * guess S T ≤ (g S + g U) / 8 + 4 * (√(g S) - √(g U)) ^ 2 := by
    rw [← sub_mul]
    refine ((le_abs_self _).trans (abs_mul _ _).le).trans ((mul_le_of_le_one_right (abs_nonneg _) (le S T)).trans ?_)
    have := sq_sqrt (nonneg S)
    have := sq_sqrt (nonneg U)
    have := sq_nonneg (√(g S) - √(g U))
    exact abs_le.2 ⟨by linarith [sq_nonneg (9 * √(g S) - 7 * √(g U))],
      by linarith [sq_nonneg (7 * √(g S) - 9 * √(g U))]⟩
  have := (unif (I → V)).ex_mono fun S => (kernel H first S).ex_mono (each S)
  simp only [Law.ex_sub, Law.ex_add, Law.ex_div_const, Law.ex_const, Law.ex_mul_const, Law.ex_const_mul, h.ex_kernel,
    h.ex_sub_sq fun S => √(g S), mean] at this
  simp only [smooth]
  linarith

/-- **Forgetting.** There are random unit functions, nearly invariant under the moves, that detect everything which the
endpoints of a walk of up to `K` moves can show about its beginning. -/
theorem exists_invariant_functions {Λ : ℕ} (few : Fintype.card V ^ Fintype.card I ≤ 2 ^ Λ) (K : ℕ) :
    ∃ F : Law ((I → V) → ℝ), (F.ex fun f => dot f f) = 1 ∧ F.ex (energy H move) ≤ 2 * Λ / (K + 1) ∧
      ∀ first guess, (∀ S T, |guess S T| ≤ 1) →
        score H (upTo K (lazy move)) guess - score H (add first (upTo K (lazy move))) guess ≤
          1 / 4 + 8 * F.ex (energy H first) := by
  refine ⟨(unif (Fin (K + 1))).bind fun j => (unif _).map fun T S => √(likelihood H (times (lazy move) j) T S),
    ?_, ?_, fun first guess le => ?_⟩
  · simp only [Law.ex_bind, Law.ex_map, dot, mul_self_sqrt (likelihood_nonneg _ _ _), h.ex_likelihood, Law.ex_const]
  · simp only [Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm]
    refine Law.ex_le_const _ fun T => ?_
    have := h.sum_energy_le move few T (K + 1)
    rw [← Fin.sum_univ_eq_sum_range] at this
    rw [ex_unif, Fintype.card_fin, Nat.cast_succ]
    exact div_le_div_of_nonneg_right this (by positivity)
  · have := (unif (Fin (K + 1))).ex_mono fun j => h.score_sub_le first (times (lazy move) j) le
    have average (μ : Fin (K + 1) → Law (Equation V)) :
      score H ((unif _).bind μ) guess = (unif _).ex fun j => score H (μ j) guess := Law.ex_comm _ (unif (Fin (K + 1))) _
    rw [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul] at this
    rwa [add_upTo, upTo, average, average]

end Reversible

end RefutingSat.Dense.Walks
