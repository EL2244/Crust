import Shared.Complexity.Math.F2
import Shared.Probability.Basic

/-!
# Votes and majorities, when some variables are unreliable

A *ballot* is a rule that computes a bit from a few variables. It *forces* a bit if that bit is the result whatever the
unreliable variables say. This file bounds how often a vote, or a majority of three votes, is wrong or undecided. The point
is that a majority is undecided only if one vote is undecided *and* another is not right.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity

/-- Variables, indexed by `L`, and a rule that is applied to their values. -/
abbrev Ballot (V L : Type) : Type := (L → V) × ((L → F2) → F2)

namespace Ballot
variable {V L : Type}

/-- The ballot that reads the variable `a`. -/
def read (a : V) : Ballot V Unit := (fun _ => a, fun w => w ())

/-- The vote of an equation with the right side `y`, given ballots for its other two variables. -/
def vote (y : F2) (β : Ballot V L × Ballot V L) : Ballot V (L ⊕ L) :=
  (Sum.elim β.1.1 β.2.1, fun w => y + β.1.2 (w ∘ .inl) + β.2.2 (w ∘ .inr))

def majorityBit (a b c : F2) : F2 := a * b + a * c + b * c

/-- The ballot whose result is the majority of three results. -/
def majority (β : Ballot V L × Ballot V L × Ballot V L) : Ballot V (L ⊕ L ⊕ L) :=
  (Sum.elim β.1.1 (Sum.elim β.2.1.1 β.2.2.1),
    fun w => majorityBit (β.1.2 (w ∘ .inl)) (β.2.1.2 (w ∘ .inr ∘ .inl)) (β.2.2.2 (w ∘ .inr ∘ .inr)))

variable (reliable : V → Prop) (x : V → F2)

/-- The result is `b` as long as the reliable variables have their values in `x`. -/
def Forces (β : Ballot V L) (b : F2) : Prop := ∀ w, (∀ l, reliable (β.1 l) → w l = x (β.1 l)) → β.2 w = b

/-- The probability that a random ballot does not force `b`. -/
def wrong (μ : Law (Ballot V L)) (b : F2) : ℝ := μ.pr fun β => ¬Forces reliable x β b

/-- The probability that it forces nothing. -/
def undecided (μ : Law (Ballot V L)) : ℝ := μ.pr fun β => ¬∃ b, Forces reliable x β b

variable {reliable x} {β γ δ : Ballot V L} {a b c : F2}

theorem Forces.vote (hβ : Forces reliable x β b) (hγ : Forces reliable x γ c) (y : F2) :
    Forces reliable x (vote y (β, γ)) (y + b + c) := fun w h =>
  congrArg₂ (y + · + ·) (hβ _ fun l => h (.inl l)) (hγ _ fun l => h (.inr l))

theorem Forces.majority (hβ : Forces reliable x β a) (hγ : Forces reliable x γ b) (hδ : Forces reliable x δ c) :
    Forces reliable x (majority (β, γ, δ)) (majorityBit a b c) := fun w h => by
  rw [← hβ (w ∘ .inl) fun l => h (.inl l), ← hγ (w ∘ .inr ∘ .inl) fun l => h (.inr (.inl l)),
    ← hδ (w ∘ .inr ∘ .inr) fun l => h (.inr (.inr l))]
  rfl

/-- Two votes for `b` win, whatever the third says. -/
theorem forces_majority_of_two (two : Forces reliable x β b ∧ Forces reliable x γ b ∨
    Forces reliable x β b ∧ Forces reliable x δ b ∨ Forces reliable x γ b ∧ Forces reliable x δ b) :
    Forces reliable x (majority (β, γ, δ)) b := fun w h =>
  have win : ∀ p q r b : F2, p = b ∧ q = b ∨ p = b ∧ r = b ∨ q = b ∧ r = b → majorityBit p q r = b := by decide
  have first (f : Forces reliable x β b) := f (w ∘ .inl) fun l => h (.inl l)
  have second (f : Forces reliable x γ b) := f (w ∘ .inr ∘ .inl) fun l => h (.inr (.inl l))
  have third (f : Forces reliable x δ b) := f (w ∘ .inr ∘ .inr) fun l => h (.inr (.inr l))
  win _ _ _ _ (two.imp (.imp first second) (.imp (.imp first third) (.imp second third)))

variable (reliable x) (μ ν : Law (Ballot V L))

theorem pr_prod_le_add {α : Type} (μ ν : Law α) {E : α × α → Prop} {F G : α → Prop} (h : ∀ p, E p → F p.1 ∨ G p.2) :
    (μ.prod ν).pr E ≤ μ.pr F + ν.pr G := by
  refine (Law.pr_le_add _ h).trans_eq ?_
  rw [← Law.pr_map _ Prod.fst F, ← Law.pr_map _ Prod.snd G, Law.prod_map_fst, Law.prod_map_snd]

theorem wrong_vote (y b c : F2) :
    wrong reliable x ((μ.prod ν).map (vote y)) (y + b + c) ≤ wrong reliable x μ b + wrong reliable x ν c :=
  pr_prod_le_add μ ν fun _ h => not_and_or.1 fun f => h (f.1.vote f.2 y)

theorem undecided_vote (y : F2) :
    undecided reliable x ((μ.prod ν).map (vote y)) ≤ undecided reliable x μ + undecided reliable x ν :=
  pr_prod_le_add μ ν fun _ h => not_and_or.1 fun ⟨⟨_, f⟩, _, g⟩ => h ⟨_, f.vote g y⟩

theorem wrong_majority (b : F2) : wrong reliable x ((μ.prod (μ.prod μ)).map majority) b ≤ 2 * wrong reliable x μ b := by
  rw [wrong, Law.pr_map, Law.pr_prod, two_mul]
  exact μ.ex_le_const fun _ => pr_prod_le_add μ μ fun _ h => not_and_or.1 fun f =>
    h (forces_majority_of_two (.inr (.inr f)))

/-- A majority is undecided only if one vote is undecided and another is not right. -/
theorem undecided_majority (b : F2) :
    undecided reliable x ((μ.prod (μ.prod μ)).map majority) ≤ 6 * (undecided reliable x μ * wrong reliable x μ b) := by
  classical
  let u (β : Ballot V L) : ℝ := if ¬∃ b, Forces reliable x β b then 1 else 0
  let w (β : Ballot V L) : ℝ := if ¬Forces reliable x β b then 1 else 0
  have kinds (β) : Forces reliable x β b ∧ u β = 0 ∧ w β = 0 ∨ (∃ c, Forces reliable x β c) ∧ u β = 0 ∧ w β = 1 ∨
      u β = 1 ∧ w β = 1 := by
    by_cases right : Forces reliable x β b
    · exact .inl ⟨right, ite_eq_right (not_not.2 ⟨b, right⟩), ite_eq_right (not_not.2 right)⟩
    by_cases decided : ∃ c, Forces reliable x β c
    exacts [.inr (.inl ⟨decided, ite_eq_right (not_not.2 decided), ite_eq_left right⟩), .inr (.inr ⟨ite_eq_left decided, ite_eq_left right⟩)]
  have u_nonneg (β) : 0 ≤ u β := ite_nonneg zero_le_one le_rfl
  have w_nonneg (β) : 0 ≤ w β := ite_nonneg zero_le_one le_rfl
  have term (β γ δ) : 0 ≤ u β * (w γ + w δ) := mul_nonneg (u_nonneg β) (add_nonneg (w_nonneg γ) (w_nonneg δ))
  rw [undecided, Law.pr_map]
  refine (Law.pr_le_ex _ (φ := fun p => u p.1 * (w p.2.1 + w p.2.2) + u p.2.1 * (w p.1 + w p.2.2) +
    u p.2.2 * (w p.1 + w p.2.1)) (fun _ => add_nonneg (add_nonneg (term ..) (term ..)) (term ..)) ?_).trans_eq ?_
  · rintro ⟨β, γ, δ⟩ none
    rcases kinds β with ⟨f, u₁, w₁⟩ | ⟨⟨_, f⟩, u₁, w₁⟩ | ⟨u₁, w₁⟩ <;>
    rcases kinds γ with ⟨g, u₂, w₂⟩ | ⟨⟨_, g⟩, u₂, w₂⟩ | ⟨u₂, w₂⟩ <;>
    rcases kinds δ with ⟨h, u₃, w₃⟩ | ⟨⟨_, h⟩, u₃, w₃⟩ | ⟨u₃, w₃⟩ <;>
    first
      | norm_num [u₁, u₂, u₃, w₁, w₂, w₃]; done
      | exact absurd ⟨_, Forces.majority ‹_› ‹_› ‹_›⟩ none
      | exact absurd ⟨b, forces_majority_of_two (by simp only [*, and_self, true_or, or_true])⟩ none
  · rw [show undecided reliable x μ = μ.ex u from μ.pr_eq _, show wrong reliable x μ b = μ.ex w from μ.pr_eq _]
    simp only [Law.ex_prod, Law.ex_add, Law.ex_const_mul, Law.ex_mul_const, Law.ex_const]
    ring

end Ballot
end RefutingSat.Dense
