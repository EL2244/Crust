import Mathlib

/-!
# The variance of one box

A box with `l` possible misfits and the coefficient `b` for its color contributes `(l² + (l + 2|b|)²) / 4` to a variance. We
bound this, for each of the finitely many shapes of a box, by its links, gates and inputs. An early box pays with the flow
along its late links, which sums to zero.

A box has `i` links in, `o` links out, `a` inputs and so `a + i - 1` gates. An `x` is 1 if the box is late for some time, and a
`k` is the number of its outgoing links that are late. The coefficients were fitted numerically, and the kernel goes through all
the shapes.
-/

namespace ConcreteGap.BoxShape

/-- The bulk of the box. -/
def bulk (i a : ℕ) : ℕ := 3 * a + 20 * (a - if i = 2 then 2 else 4)

/-- The number of links that it lacks. -/
def defect (i o a : ℕ) : ℕ := if a + i = 0 then 0 else 3 - i - o

/-- The most misfits on its late links. -/
def misfits (i x k : ℕ) : ℕ := min (x * i + k) (if i = 2 then 1 else 2)

/-- The coefficient of its color. The three times are the start and the end of the interval, and the end of the next. -/
def weight (i a x x' x'' k : ℕ) : ℚ :=
  (k - x' * i) / 2 - 0.38 * x'' * (a + 0.07 * bulk i a) - 0.667 * (x - x') * (a + i - 1 : ℕ)

/-- Its contribution to a variance. -/
def variance (l b : ℚ) : ℚ := (l ^ 2 + (l + 2 * |b|) ^ 2) / 4

-- Deciding a statement with a dozen bounded quantifiers takes a large instance.
set_option synthInstance.maxSize 10000000

/-- The square of the number of gates. -/
theorem gates_sq_le : ∀ i ≤ 2, ∀ a ≤ 20, (a + i - 1) ^ 2 ≤ a + i - 1 + bulk i a := by decide +kernel

/-- For one stage. -/
theorem variance_stage_le : ∀ i ≤ 2, ∀ o ≤ 3 - i, ∀ x ≤ 1, ∀ x' ≤ x, ∀ x'' ≤ x', ∀ k ≤ o, x' * o ≤ k →
    ∀ a ≤ 20, (a + i = 0 → o = 0) →
      variance (misfits i x' k) (weight i a x x' x'' k) ≤
        2.5 * (k - x' * i) + 1.875 * x' * i + 0.445 * (x - x') * ((a + i - 1 : ℕ) + bulk i a) +
          8.3 * x'' * (a + 0.07 * bulk i a) + 6 * defect i o a := by
  decide +kernel

/-- For a pair of stages. Their colors are opposite, so the coefficients nearly cancel after both intervals. -/
theorem variance_pair_le : ∀ i ≤ 2, ∀ o ≤ 3 - i, ∀ x₃ ≤ 1, ∀ x₂ ≤ x₃, ∀ x₁ ≤ x₂, ∀ x₀ ≤ x₁,
    ∀ k₂ ≤ o, x₂ * o ≤ k₂ → ∀ k₁ ≤ k₂, x₁ * o ≤ k₁ → ∀ a ≤ 20, (a + i = 0 → o = 0) →
      variance (15 / 16 * misfits i x₁ k₁ + misfits i x₂ k₂) (15 / 16 * weight i a x₂ x₁ x₀ k₁ - weight i a x₃ x₂ x₁ k₂) ≤
        2.67 * (k₁ - x₁ * i) + 2.5 * (k₂ - x₂ * i) + 2 * x₁ * i + 1.575 * x₂ * i + 0.445 * (x₃ - x₂) * (a + i - 1 : ℕ) +
          1.08 * (x₃ - x₁) * bulk i a + 8.3 * x₁ * (a + 0.07 * bulk i a) + 6 * defect i o a := by
  decide +kernel

end ConcreteGap.BoxShape
