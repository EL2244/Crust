import QuantumLubyRackoff.Xor
import Shared.Probability.Basic

/-! # No period in the ideal world

Simon's test must also reject a random permutation. For that, the function `g` that the attacker builds from it has to be far
from having any period `s`. We bound the second moment of the agreement between `g` and its shift by `s`, which involves four
values of `g`. It is enough that each value can be drawn afresh while any other is likely to stay. -/

noncomputable section
namespace QuantumLubyRackoff.Simon
open Function
variable {Ω J V Z : Type} [Finite Ω] [Nonempty Ω] [Finite J] [Nonempty J] {g : Ω → V → Z} {p : ℝ}

/-- A random switch `e j` of the sample makes the value at `x` unpredictable, and probably keeps any other given value. -/
structure Redraws (e : J → Ω → Ω) (g : Ω → V → Z) (x : V) (p : ℝ) : Prop where
  involutive : ∀ j, Involutive (e j)
  fresh : ∀ ω v, ((unif J).pr fun j => g (e j ω) x = v) ≤ p
  keeps : ∀ y ≠ x, ((unif Ω).pr fun ω => p < (unif J).pr fun j => g (e j ω) y ≠ g ω y) ≤ p ^ 2

/-- A collision at `x` is unlikely even if there is one elsewhere. -/
theorem Redraws.collision_le {e : J → Ω → Ω} {x x' y y' : V} (h : Redraws e g x p) (small : p ≤ 1 / 4)
    (hx' : x' ≠ x) (hy : y ≠ x) (hy' : y' ≠ x) :
    ((unif Ω).pr fun ω => g ω x = g ω x' ∧ g ω y = g ω y') ≤ 4 * p * ((unif Ω).pr fun ω => g ω y = g ω y') + 4 * p ^ 2 := by
  classical
  let one (ω : Ω) := g ω y = g ω y'
  let both (ω : Ω) := g ω x = g ω x' ∧ one ω
  let moves (y : V) (ω : Ω) := (unif J).pr fun j => g (e j ω) y ≠ g ω y
  have nonneg : 0 ≤ p := ‹Nonempty Ω›.elim fun ω => (Law.pr_nonneg _ _).trans (h.fresh ω (g ω x))
  -- Count the switches between samples with both collisions and samples with the second, from either end.
  have count : ((unif Ω).ex fun ω => (unif J).pr fun j => both ω ∧ one (e j ω)) =
      (unif Ω).ex fun ω => (unif J).pr fun j => both (e j ω) ∧ one ω := by
    rw [← Law.pr_prod _ _ fun z => both z.1 ∧ one (e z.2 z.1), ← Law.pr_prod _ _ fun z => both (e z.2 z.1) ∧ one z.1,
      Law.pr_prod', Law.pr_prod']
    refine Law.ex_congr _ fun j => ?_
    rw [← pr_unif_equiv (h.involutive j).toPerm]
    exact Law.pr_congr _ fun ω => by simp [h.involutive j ω]
  have many (ω : Ω) : (if both ω then 1 else 0) ≤ 2 * ((unif J).pr fun j => both ω ∧ one (e j ω)) +
      (if p < moves y ω then 1 else 0) + (if p < moves y' ω then 1 else 0) := by
    have := (unif J).pr_nonneg fun j => both ω ∧ one (e j ω)
    by_cases hω : both ω
    · have lost : ((unif J).pr fun j => ¬(both ω ∧ one (e j ω))) ≤ moves y ω + moves y' ω :=
        Law.pr_le_add _ fun j => by grind
      rw [Law.pr_not] at lost
      split_ifs <;> linarith
    · split_ifs <;> linarith
  have few (ω : Ω) : ((unif J).pr fun j => both (e j ω) ∧ one ω) ≤
      2 * p * (if one ω then 1 else 0) + (if p < moves x' ω then 1 else 0) := by
    by_cases hω : one ω
    · have := (unif J).pr_le_one fun j => both (e j ω) ∧ one ω
      have : ((unif J).pr fun j => both (e j ω) ∧ one ω) ≤ ((unif J).pr fun j => g (e j ω) x = g ω x') + moves x' ω :=
        Law.pr_le_add _ fun j => by grind
      split_ifs <;> linarith [h.fresh ω (g ω x')]
    · rw [Law.pr_eq_zero _ fun _ h => hω h.2]
      positivity
  have many := (unif Ω).ex_mono many
  have few := (unif Ω).ex_mono few
  rw [Law.ex_add, Law.ex_add, Law.ex_const_mul, ← Law.pr_eq, ← Law.pr_eq, ← Law.pr_eq] at many
  rw [Law.ex_add, Law.ex_const_mul, ← Law.pr_eq, ← Law.pr_eq] at few
  have : (unif Ω).pr (p < moves y ·) ≤ p ^ 2 := h.keeps y hy
  have : (unif Ω).pr (p < moves y' ·) ≤ p ^ 2 := h.keeps y' hy'
  have : (unif Ω).pr (p < moves x' ·) ≤ p ^ 2 := h.keeps x' hx'
  show (unif Ω).pr both ≤ 4 * p * (unif Ω).pr one + 4 * p ^ 2
  linarith

variable [AddCommGroup V]

def HasPeriod (g : V → Z) : Prop := ∃ s ≠ 0, Periodic g s

variable [Fintype V]

/-- The fraction of the inputs at which `s` behaves as a period. -/
def agreement (g : V → Z) (s : V) : ℝ := (unif V).pr fun x => g x = g (x + s)

theorem ex_agreement_sq_le (h : ∀ x, ∃ e : J → Ω → Ω, Redraws e g x p) (small : p ≤ 1 / 4)
    (large : 1 / Fintype.card V ≤ p) {s : V} (hs : s ≠ 0) : ((unif Ω).ex fun ω => agreement (g ω) s ^ 2) ≤ 34 * p ^ 2 := by
  classical
  have nonneg : 0 ≤ p := le_trans (by positivity) large
  have moved (x : V) : x + s ≠ x := by simpa using hs
  choose e h using h
  have one (y : V) : ((unif Ω).pr fun ω => g ω y = g ω (y + s)) ≤ 5 * p := by
    have := (h y).collision_le small (moved y) (moved y) (moved y)
    simp only [and_true, Law.pr_true] at this
    nlinarith
  have both (y x : V) : ((unif Ω).pr fun ω => g ω x = g ω (x + s) ∧ g ω y = g ω (y + s)) ≤
      24 * p ^ 2 + 5 * p * if x = y ∨ x = y + s then 1 else 0 := by
    split_ifs with near
    · exact (Law.pr_mono _ fun _ h => h.2).trans ((one y).trans (by nlinarith))
    · refine ((h x).collision_le small (moved x) (by grind) (by grind)).trans ?_
      nlinarith [one y]
  calc ((unif Ω).ex fun ω => agreement (g ω) s ^ 2)
      = (unif Ω).ex fun ω => (unif V).ex fun y => (unif V).ex fun x =>
          if g ω x = g ω (x + s) ∧ g ω y = g ω (y + s) then 1 else 0 := Law.ex_congr _ fun ω => by
        rw [sq, agreement, ← Law.pr_prod_and, Law.pr_eq, Law.ex_prod']
    _ ≤ 34 * p ^ 2 := by
        rw [Law.ex_comm]
        refine Law.ex_le_const _ fun y => ?_
        rw [Law.ex_comm]
        simp only [← Law.pr_eq]
        refine (Law.ex_mono _ (both y)).trans ?_
        have near := (unif V).pr_or_le (· = y) (· = y + s)
        rw [pr_unif_eq, pr_unif_eq] at near
        rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
        nlinarith

end QuantumLubyRackoff.Simon
