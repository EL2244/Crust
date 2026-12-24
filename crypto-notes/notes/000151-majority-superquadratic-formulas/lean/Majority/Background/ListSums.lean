import Shared.Probability.Basic

/-!
# Sums over a list

A notation for them, with linearity of expectation and the union bound.
-/

namespace Majority

/-- The sum of a real expression over a list. -/
scoped macro "∑ₗ " a:ident " ∈ " l:term ", " e:term:67 : term => `(List.sum (α := ℝ) (List.map (fun $a => ($e : ℝ)) $l))

variable {α Ω : Type} {l : List α}

theorem ex_listSum (μ : Law Ω) (φ : α → Ω → ℝ) : (μ.ex fun ω => ∑ₗ a ∈ l, φ a ω) = ∑ₗ a ∈ l, μ.ex (φ a) := by
  induction l <;> simp [*, Law.ex_add]

/-- The union bound. -/
theorem pr_exists_le_listSum (μ : Law Ω) (E : α → Ω → Prop) : (μ.pr fun ω => ∃ a ∈ l, E a ω) ≤ ∑ₗ a ∈ l, μ.pr (E a) := by
  induction l with
  | nil => simp
  | cons a l ih => exact (μ.pr_le_add fun ω h => by simpa using h).trans (add_le_add le_rfl ih)

end Majority
