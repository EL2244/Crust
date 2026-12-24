import Shared.Algebra.Groups.Defs

/-!
# Words and braids: definitions

As in Mathlib's `FreeGroup`, a word in the generators `α` is a `List (α × Bool)`, in which `(x, true)` stands for `x` and
`(x, false)` for `x⁻¹`.
-/

/-- The value of a word when each generator `x` is replaced by `f x`. It equals `FreeGroup.lift f (FreeGroup.mk w)`, by `rfl`. -/
def FreeGroup.evalWord {α G : Type*} [Group G] (f : α → G) (w : List (α × Bool)) : G :=
  (w.map fun l => cond l.2 (f l.1) (f l.1)⁻¹).prod

open FreeGroup (of) in
/-- Artin's relators on `n` strands: `σᵢ σⱼ σᵢ = σⱼ σᵢ σⱼ` for neighbours, and `σᵢ σⱼ = σⱼ σᵢ` for the other pairs. -/
def BraidGroup.relators (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | ∃ i j : Fin (n - 1), i.val + 1 = j.val ∧ r = of i * of j * of i * (of j * of i * of j)⁻¹} ∪
  {r | ∃ i j : Fin (n - 1), i.val + 1 < j.val ∧ r = of i * of j * (of j * of i)⁻¹}

/-- The braid group on `n` strands. -/
abbrev BraidGroup (n : ℕ) : Type := PresentedGroup (BraidGroup.relators n)

/-- The Artin generator that crosses the strands `i` and `i + 1`, with strands numbered from `0`. -/
abbrev BraidGroup.σ {n : ℕ} (i : Fin (n - 1)) : BraidGroup n := PresentedGroup.of i
