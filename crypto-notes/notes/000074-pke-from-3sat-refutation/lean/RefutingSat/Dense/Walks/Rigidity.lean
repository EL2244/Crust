import RefutingSat.Dense.Walks.LinearityTest
import RefutingSat.Dense.Walks.Assignments

/-!
# What the moves leave unchanged, a random letter leaves unchanged (Lemma 10.10(b))

A *check* is a random equation that only assignments of low weight can pass with the right side 0. A *move* is a
linearity test or a check. Suppose that the moves hardly change a function. By the linearity test it splits into pieces
on which each letter acts as a sign. The signs of a piece pass the checks, so they are nearly all `+1`.

The paper singles out typical pieces by Markov's inequality. We keep all inequalities linear, and add them up.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity Finset

variable {V I : Type} [Fintype V] [Nonempty V] [Fintype I] {H : System V I} {Λ : ℕ}

/-- Short equations with evenly spread letters, which detect every assignment that is not nearly zero. -/
structure AreChecks (Λ : ℕ) (checks : Law (Equation V)) : Prop where
  short : ∀ e ∈ checks.support, e.1.length ≤ Λ
  spread (g : V → ℝ) (M : ℝ) : (∀ a, 0 ≤ g a) → (∀ a, g a ≤ M) → load g checks ≤ Λ * ((unif V).ex g + tiny Λ 40 * M)
  detects (z : V → F2) : weight z ≤ 18 * tiny Λ 3 + Λ ^ 4 * checks.pr (total z ·.1 ≠ 0)

/-- A long random word. Putting an equation between it and its reverse applies the equation to each piece separately. -/
def splitter (Λ : ℕ) : Law (Equation V) := upTo (Λ ^ 10) (lazy letter)

/-- A random move. -/
def move (Λ : ℕ) (checks : Law (Equation V)) : Law (Equation V) :=
  mix (linearityTest (Λ ^ 10 + 1)) (around (splitter Λ) checks)

/-- By the parallelogram law, the mean of a quadratic form after a random word is its sum over the pieces. -/
theorem sum_le_splitDefect {Q : ((I → V) → ℝ) → ℝ} {c : ℝ}
    (quadratic : ∀ f g, Q ((1 / 2 : ℝ) • (f + (1 : ℝ) • g)) + Q ((1 / 2 : ℝ) • (f + (-1 : ℝ) • g)) = (Q f + Q g) / 2)
    (le : ∀ f, Q f ≤ c * (unif V).ex (defect H f)) (R : ℕ) (f : (I → V) → ℝ) :
    ∑ j ∈ range R, ((times (lazy letter) j).ex fun u => Q (act H u.1 f)) ≤
      c * (unif (Fin R → V)).ex (splitDefect H · f) := by
  induction R generalizing f with
  | zero => simp [splitDefect]
  | succ R ih =>
    have first (j) : ((times (lazy letter) (j + 1)).ex fun u => Q (act H u.1 f)) = (unif V).ex fun a =>
        ((times (lazy letter) j).ex fun u => Q (act H u.1 (half H a 0 f))) +
          (times (lazy letter) j).ex fun u => Q (act H u.1 (half H a 1 f)) := by
      rw [times_succ']
      generalize times (lazy (letter (V := V))) j = μ
      simp only [← Law.ex_add, half, act_smul, act_add, bitSign_zero, bitSign_one, quadratic]
      rw [Law.ex_comm, add, Law.ex_bind]
      refine μ.ex_congr fun u => ?_
      simp only [Law.ex_map, lazy, ex_mix, nothing, letter, Law.ex_pure, act_append, act_nil, Law.ex_div_const,
        Law.ex_add, Law.ex_const]
    have rest := (unif V).ex_mono fun a => add_le_add (ih (half H a 0 f)) (ih (half H a 1 f))
    rw [sum_range_succ', ex_cons]
    simp only [first, ← (unif V).ex_sum, sum_add_distrib]
    refine (add_le_add rest (le f)).trans (le_of_eq ?_)
    simp only [splitDefect, Fin.cons_zero, Fin.tail_cons, Law.ex_add, Law.ex_const, Law.ex_const_mul]
    ring

namespace Reversible
variable (h : Reversible H) {checks : Law (Equation V)}
include h

theorem energy_around (ν μ : Law (Equation V)) (f : (I → V) → ℝ) :
    energy H (around ν μ) f =
      dot f f - (ν.ex fun u => dot (act H u.1 f) (act H u.1 f)) + ν.ex fun u => energy H μ (act H u.1 f) := by
  simp only [energy, around, Law.ex_bind, Law.ex_map, Law.ex_sub, Law.ex_const, act_append, h.dot_act (List.reverse _),
    List.reverse_reverse]
  ring

/-- One piece. If its defects are small and the checks hardly change it, then its signs have low weight. -/
theorem energy_letter_le (large : Large Λ) (good : AreChecks Λ checks) (f : (I → V) → ℝ) :
    energy H letter f ≤ 37 * tiny Λ 3 * dot f f + 2 * Λ ^ 6 * ((unif V).ex (defect H f) + energy H checks f) := by
  have letters : energy H letter f ≤ (unif V).ex (defect H f) + 2 * dot f f * weight (signs H f) := by
    rw [energy, letter, Law.ex_map, weight, Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_add]
    refine Law.ex_mono _ fun a => ?_
    split_ifs with odd
    · linarith [h.defect_nonneg f a, (abs_le.1 (h.abs_dot_act_le [a] f)).1]
    · rw [defect_eq, not_not.1 odd, bitSign_zero]
      linarith
  have passes : dot f f * checks.pr (total (signs H f) ·.1 ≠ 0) ≤
      energy H checks f + Λ / 2 * load (defect H f) checks := by
    rw [energy, load, Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add]
    refine Law.ex_mono_support _ fun e mem => ?_
    have nonneg := total_nonneg (h.defect_nonneg f) e.1
    split_ifs with odd
    · linarith [h.odd_word e.1 f odd, mul_le_mul_of_nonneg_right (Nat.cast_le.2 (good.short e mem)) nonneg]
    · linarith [h.dot_act_le e.1 f, mul_nonneg large.pos.le nonneg]
  have spread := good.spread _ _ (h.defect_nonneg f) (defect_le_dot H f)
  have one : (1 : ℝ) ≤ Λ := by linarith [large.cast]
  have rounding : Λ ^ 6 * tiny Λ 40 ≤ tiny Λ 3 := by
    linarith [large.pow_mul_tiny 6 34 40, large.gap 3 34, large.tiny_pos 34]
  linarith [mul_le_mul_of_nonneg_left (good.detects (signs H f)) (dot_self_nonneg f),
    mul_le_mul_of_nonneg_left passes (pow_pos large.pos 4).le,
    mul_le_mul_of_nonneg_left spread (pow_pos large.pos 5).le,
    mul_le_mul_of_nonneg_left rounding (dot_self_nonneg f),
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 6) one) ((unif V).ex_nonneg _ (h.defect_nonneg f)),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (show 4 ≤ 6 by omega)) (h.energy_nonneg f checks)]

/-- **Rigidity.** A random letter changes a function little more than a random move does. -/
theorem rigidity (large : Large Λ) (few : Fintype.card V ^ Fintype.card I ≤ 2 ^ Λ) (good : AreChecks Λ checks)
    (f : (I → V) → ℝ) :
    energy H (around (splitter Λ) letter) f ≤ 45 * tiny Λ 3 * dot f f + 8 * Λ ^ 6 * energy H (move Λ checks) f := by
  have pos := large.pos
  have pieces := sum_le_splitDefect (H := H) (c := 2 * Λ ^ 6)
    (Q := fun f => energy H letter f - 37 * tiny Λ 3 * dot f f - 2 * Λ ^ 6 * energy H checks f)
    (fun f g => by
      simp only [energy, act_smul, act_add, smul_dot, dot_smul, add_dot, dot_add, Law.ex_sub, Law.ex_add,
        Law.ex_const_mul, Law.ex_const]
      ring)
    (fun f => by linarith [h.energy_letter_le large good f]) (Λ ^ 10 + 1) f
  have defects : (unif (Fin (Λ ^ 10 + 1) → V)).ex (splitDefect H · f) ≤
      (4 * tiny Λ 9 * dot f f + 2 * energy H (linearityTest (Λ ^ 10 + 1)) f) * ((Λ ^ 10 : ℕ) + 1) := by
    refine (h.ex_splitDefect_le few f).trans ?_
    have : 2 * ((Λ : ℝ) + 3) ≤ 4 * tiny Λ 9 * (Λ ^ 10 + 1) := by
      have : (Λ : ℝ) ^ 10 * tiny Λ 9 = Λ := by rw [tiny]; field_simp
      linarith [large.cast, large.tiny_pos 9]
    push_cast
    linarith [mul_le_mul_of_nonneg_left this (dot_self_nonneg f)]
  replace pieces := pieces.trans (mul_le_mul_of_nonneg_left defects (by positivity))
  rw [← mul_assoc, ← div_le_iff₀ (by positivity), ← ex_upTo, ← splitter] at pieces
  simp only [Law.ex_sub, Law.ex_const_mul] at pieces
  have loss := sub_nonneg.2 ((splitter Λ).ex_le_const fun u => h.contracts u.1 f)
  have mixed : energy H (move Λ checks) f =
    (energy H (linearityTest (Λ ^ 10 + 1)) f + energy H (around (splitter Λ) checks) f) / 2 := ex_mix _ _ _
  have one : (1 : ℝ) ≤ Λ ^ 6 := one_le_pow₀ (by linarith [large.cast])
  have spare := mul_nonneg (pow_pos pos 6).le (h.energy_nonneg f (around (splitter Λ) checks))
  rw [mixed]
  simp only [h.energy_around] at spare ⊢
  linarith [mul_le_mul_of_nonneg_left one loss, mul_nonneg (large.tiny_pos 3).le loss,
    mul_le_mul_of_nonneg_left (large.pow_mul_tiny 6 3 9).le (dot_self_nonneg f)]

end Reversible

end RefutingSat.Dense.Walks
