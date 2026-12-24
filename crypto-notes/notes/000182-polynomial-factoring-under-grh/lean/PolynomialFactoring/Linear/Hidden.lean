import PolynomialFactoring.Rank.Fix

/-! # A hidden addition

What Sections 12 and 13 find in a stuck coloring, and Section 14 shows to be impossible. -/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

/-- The abelian group `V` is a sort with about `n` elements, and its addition is invariant. -/
class Hides {Ω : Type} [Fintype Ω] (M : Coloring Ω) (V : Type) [Coding Ω V] [AddCommGroup V] : Prop where
  [short : M.Short 300 V]
  add : M.InvariantMap () fun p : V × V => p.1 + p.2
  rank_le : ∀ v : V, M.rank v ≤ 1
  exists_rank_eq : ∃ v : V, M.rank v = 1

attribute [instance] Hides.short

end PolynomialFactoring.Coloring
