import DegreeFalls.SecondExample.Condition

/-!
# Cases of regularity

The union bound of Section 11.2 is organised in cases. A case asks for one property `Reg(k, a; l, b)` after every guess
of a given size.
-/

namespace DegreeFalls.MinRank

/-- The demand for `Reg(k, a; l, b)` whenever a first guess fixes at most `w` variables on each side, and together with
a later guess, which gives the marks, it fixes at most `x` variables on the first side and `y` on the second. -/
structure Case where
  (w x y k a l b : ℕ)

/-- How many of the `size` variables on one side stay unmarked, if first `w` and in all `x` are fixed. If the parameter
`k` of that side is `0`, then its marks can be ignored. -/
def unmarked (size w x k : ℕ) : ℕ := if k = 0 then size - w else size - max w x

/-- The number of ways to choose the variables of that side which are fixed first, and then the marked ones. -/
def numChoices (size w x k : ℕ) : ℕ := size.choose (min size w) * (size - w).choose (size - w - unmarked size w x k)

/-- The number of choices for a case, times the factor `R` of Proposition 10.3. Matching on the case lets the kernel
reuse the factors that several cases share. -/
def Case.weight (K r : ℕ) : Case → ℕ
  | ⟨w, x, y, k, a, l, b⟩ => numChoices K w x k * numChoices r w y l * minorsSize (K - w) (r - w) k a l b

end DegreeFalls.MinRank
