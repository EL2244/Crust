import HyperbolicNonsofic.CoverCount.LowerBound
import HyperbolicNonsofic.CoverCount.UpperBound
import HyperbolicNonsofic.Statements

/-!
# Section 6: the dimension count on a cover

Take a finite cover of the 1-skeleton of `X`, with `N` lifts of boundaries of triangles, and toggle some of its edges.
`CoverCount.Lines` defines a code on the lifts. By Euler's formula its dimension is nearly `N / 8`, unless many lifts
fail to close (`CoverCount.LowerBound`). But it is little more than `N / 16`, unless many lamps are left on
(`CoverCount.UpperBound`). So there are many errors of one kind or the other.
-/

namespace HyperbolicNonsofic

open Equiv Finset LinearCode

variable {I : Finset K} {J : Type} [Fintype J] [DecidableEq J]

/-- The two bounds on the dimension of the code, put together. -/
theorem many_errors (hI : IsHalf I) (p : Edge → Perm J) (β : Edge → J → ZMod 2) :
    119 * Fintype.card (G × J) ≤ 1024 * (#(openLifts p) + #(lampsOn I p β)) := by
  have squeeze := calc (ρ 0 + ρ 1 + ρ 2 - 1 / 2) * Fintype.card (G × J) - #(openLifts p)
    _ ≤ 2 * dim (code p) := code_is_large p
    _ ≤ Fintype.card (G × J) / 8 + #(lampsOn I p β) := code_is_small hI p β
  rw [show ρ 0 + ρ 1 + ρ 2 = 3 / 4 - 9 / 1024 by simp [ρ]; norm_num] at squeeze
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  linarith

/-! ## The same, with the errors spelled out -/

variable {p : Edge → Perm J} {β : Edge → J → ZMod 2} {g : G} {j : J}

theorem mem_openLifts : (g, j) ∈ openLifts p ↔ p (edge g 2) (p (edge g 1) (p (edge g 0) j)) ≠ j :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem mem_lampsOn : (g, j) ∈ lampsOn I p β ↔
    β (edge g 0) j + β (edge g 1) (p (edge g 0) j) + β (edge g 2) (p (edge g 1) (p (edge g 0) j)) ≠ φ I g := by
  simp [lampsOn, toggles, entry, Fin.sum_univ_three]

theorem card_lifts_eq_sum (s : Finset (G × J)) : #s = ∑ g, #{j | (g, j) ∈ s} := by
  simp only [card_filter, ← Fintype.sum_prod_type fun ω => if ω ∈ s then 1 else 0]
  simp

/-- **Theorem 6.1.** -/
theorem dimension_count : DimensionCount := fun I hI J _ _ p β => by
  simpa only [card_lifts_eq_sum, mem_openLifts, mem_lampsOn, Fintype.card_prod] using many_errors hI p β

end HyperbolicNonsofic
