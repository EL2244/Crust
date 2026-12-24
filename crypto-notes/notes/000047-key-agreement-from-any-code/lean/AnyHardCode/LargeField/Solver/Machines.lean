import AnyHardCode.Definitions
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Basic
import Shared.Probability.MarkovChain

/-! # Machines that call an eavesdropper

The memory of a `Solver` is a bit string. It is more convenient to design one with a state of any type. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity

/-- In each step a machine draws a transcript for Eve, and a new state for each of her two answers. -/
structure Machine (S : Type) : Type where
  start : S
  step : S → Law ((F2 → S) × List Word)

namespace Machine
variable {S O : Type} (M : Machine S) (E : Eve)

/-- The state after one step. -/
def next (s : S) : Law S := (M.step s).bind fun r => (E r.2).map r.1

/-- The state after `N` steps. -/
def run (N : ℕ) : Law S := (Law.pure M.start).steps (M.next E) N

theorem run_succ (N : ℕ) : M.run E (N + 1) = (M.run E N).bind (M.next E) := rfl

/-! ## Guessing on the side -/

variable (first : O) (guess : Law O) (good : O → Prop)

open Classical in
/-- A machine that also makes one guess in each step, until it has made a good one. -/
def withGuesses : Machine (S × O) where
  start := (M.start, first)
  step s := (M.step s.1).bind fun r => guess.map fun o => (fun b => (r.1 b, if good s.2 then s.2 else o), r.2)

/-- The guesses do not disturb the machine. -/
theorem run_withGuesses (N : ℕ) : ((M.withGuesses first guess good).run E N).map Prod.fst = M.run E N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [run_succ, run_succ, ← ih, Law.bind_map, Law.map_bind]
    exact Law.bind_congr _ fun s => by simp [next, withGuesses]

/-- Enough guesses include a good one. -/
theorem pr_no_good_guess (N : ℕ) :
    (((M.withGuesses first guess good).run E N).pr fun s => ¬good s.2) ≤ (1 + N * guess.pr good)⁻¹ := by
  classical
  refine le_trans ?_ (Real.one_sub_pow_le_inv (guess.pr_nonneg good) (guess.pr_le_one good) N)
  have step (s : S × O) : (((M.withGuesses first guess good).next E s).pr fun s => ¬good s.2) =
      (if ¬good s.2 then 1 else 0) * (1 - guess.pr good) := by
    rw [← Law.pr_not]
    simp only [next, withGuesses, Law.pr_bind, Law.pr_map, Law.ex_bind, Law.ex_map]
    by_cases h : good s.2
    · simp [h]
    · simp only [h, ite_false, not_false_eq_true, ite_true, one_mul]
      exact Eq.trans (Law.ex_congr _ fun r => guess.ex_congr fun o => (E r.2).ex_const _) (Law.ex_const _ _)
  induction N with
  | zero => exact (Law.pr_le_one _ _).trans (pow_zero _).ge
  | succ N ih =>
    rw [run_succ, Law.pr_bind, Law.ex_congr _ step, Law.ex_mul_const, ← Law.pr_eq, pow_succ]
    exact mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (guess.pr_le_one good))

end Machine
end AnyHardCode.LargeField
