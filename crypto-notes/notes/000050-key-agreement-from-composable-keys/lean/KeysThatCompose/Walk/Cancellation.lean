import KeysThatCompose.Walk.Strategies

/-!
# The guesses cancel (Section 2.2)

Bob's guess is right a little more often than it is wrong, because Read is right and the other strategies ignore
Alice's bit. Yet to Eve it is a fair coin. Count a run with a plus sign if Bob guesses 1 and with a minus sign if he
guesses 0. If a relay looks like a step down when Alice's bit is 1, and like a stop when it is 0, then the sum
telescopes, and all that remains is the difference between the two values of Alice's bit at the top.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Finset Walk

/-- The probability that the test `T` says 1 on a sample from `ν`. -/
def Walk.saysOne {V : Type} (T : V → Law F2) (ν : Law V) : ℝ := (ν.bind T).pr (· = 1)

namespace Staircase
variable {P K A Q R : Type} (St : Staircase P K A Q R) {m : ℕ}

/-- **Bob has a lead.** -/
theorem disagreement_run : disagreement (St.run m) = 1 / 2 - (1 - St.misread m) / (2 * (4 * m + 1)) := by
  have weighted : 2 * (4 * m + 1) * disagreement (St.run m) = St.misread m + 4 * m := by
    rw [disagreement, Law.pr_eq, ex_run]
    simp only [misread, Law.pr_eq, F2.sum_univ, Law.ex_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  have positive : (4 * m + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

/-- The sum over the strategies, for each value of Alice's bit. Here `stop j` and `relay j` are any numbers. -/
theorem telescope (stop : ℕ → ℝ) (relay : Fin m → ℝ) (a : F2) :
    ∑ j : Fin m, (stop j + stop (j + 1) + 2 * (1 - relay j)) =
      2 * m + (if a = 1 then stop 0 - stop m else stop m - stop 0) + 2 * ∑ j : Fin m, (stop (j + a.val) - relay j) := by
  have steps : ∑ j : Fin m, stop (j + 1) - ∑ j : Fin m, stop j = stop m - stop 0 := by
    rw [← sum_sub_distrib, Fin.sum_univ_eq_sum_range fun j => stop (j + 1) - stop j, sum_range_sub]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases F2.eq_zero_or_one a with rfl | rfl
  · simp only [zero_ne_one, ite_false, ZMod.val_zero, add_zero]
    linarith
  · simp only [ite_true, show (1 : F2).val = 1 from rfl]
    linarith

/-- **The guesses cancel below the top.** Eve's advantage against Bob's guess comes only from seeing Alice's bit at the
top, from noticing a relay, and from the errors of Read. -/
theorem cancellation (T : (Fin (m + 1) → Q × R) → Law F2) :
    2 * (4 * m + 1) * edge (St.run m) T ≤ saysOne T (St.stop m 0 1) - saysOne T (St.stop m 0 0) +
      2 * ∑ a : F2, ∑ j : Fin m, (saysOne T (St.stop m (j + a.val) a) - saysOne T (St.relayed j a)) + St.misread m := by
  have one (ν : Law (Fin (m + 1) → Q × R)) : (ν.ex fun t => (T t).pr (· = 1)) = saysOne T ν := rfl
  have zero (ν : Law (Fin (m + 1) → Q × R)) : (ν.ex fun t => (T t).pr (· = 0)) = 1 - saysOne T ν :=
    pr_bit_eq_zero (ν.bind T) fun b => b
  -- Apart from its errors, Read is Stop `m` with the guess `a`.
  have read (a : F2) : ((St.coins m m a).ex fun ω => (T (St.asPlanned ω)).pr (· = St.reading ω)) ≤
      ((St.stop m m a).ex fun t => (T t).pr (· = a)) + (St.coins m m a).pr (St.reading · ≠ a) := by
    rw [stop_eq, Law.ex_map, Law.pr_eq (St.coins m m a), ← Law.ex_add]
    refine Law.ex_mono _ fun ω => ?_
    split_ifs with wrong
    · linarith [(T (St.asPlanned ω)).pr_le_one (· = St.reading ω), (T (St.asPlanned ω)).pr_nonneg (· = a)]
    · rw [not_not.1 wrong, add_zero]
  have read₀ := read 0
  have read₁ := read 1
  have sum₀ := telescope (fun j => saysOne T (St.stop m j 0)) (fun j => saysOne T (St.relayed j 0)) 0
  have sum₁ := telescope (fun j => saysOne T (St.stop m j 1)) (fun j => saysOne T (St.relayed j 1)) 1
  rw [ite_eq_right zero_ne_one] at sum₀
  rw [ite_eq_left rfl] at sum₁
  rw [edge, mul_sub, ex_run]
  simp only [misread, F2.sum_univ, one, zero] at read₀ read₁ ⊢
  linarith

end Staircase
end KeysThatCompose
