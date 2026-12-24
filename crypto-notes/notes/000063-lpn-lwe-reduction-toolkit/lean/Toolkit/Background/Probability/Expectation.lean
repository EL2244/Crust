import Toolkit.Definitions.Problems
import Shared.Probability.Basic
/-!
A few rules for expectations, beside those of the shared library. Most equalities of distributions are proved with
`Law.ext'`, which compares their expectations.
-/
namespace Law
variable {α β γ : Type}

/-! ## Experiments in `do` notation -/

theorem ex_pure' (x : α) (f : α → ℝ) : (pure x : Law α).ex f = f x := rfl

theorem ex_bind' (μ : Law α) (g : α → Law β) (f : β → ℝ) : (μ >>= g).ex f = μ.ex fun x => (g x).ex f := rfl

theorem pr_bind' (μ : Law α) (g : α → Law β) (E : β → Prop) : (μ >>= g).pr E = μ.ex fun x => (g x).pr E := rfl

attribute [simp] pr_pure

/-! ## Other rules -/

theorem ex_reverse (a : Law α) (b : Law β) (c : Law γ) (f : α → β → γ → ℝ) :
    (a.ex fun x => b.ex fun y => c.ex fun z => f x y z) = c.ex fun z => b.ex fun y => a.ex fun x => f x y z := by
  rw [ex_comm, ex_comm c]; exact b.ex_congr fun y => ex_comm _ _ _

theorem abs_ex_sub_le_one {μ : Law α} {ν : Law β} {f : α → ℝ} {g : β → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) : |μ.ex f - ν.ex g| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (μ.const_le_ex fun x => (hf x).1) (μ.ex_le_const fun x => (hf x).2)
    (ν.const_le_ex fun x => (hg x).1) (ν.ex_le_const fun x => (hg x).2)

end Law
