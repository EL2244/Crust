import ThreeXors.ThinTables.Windows.DimensionBound

/-! # Tables and thin codes

Sections 4.1, 12.8 and 18.1 of the paper.

A table (`Table X`) is a function from the points of the cube on the coordinates X to F₂, and tables are added and
multiplied point by point. `Bl W` is the space of the tables that are blind to the window W: they do not depend on its
coordinates. Two facts drive the whole construction. A large window gives a code of small dimension, which can be
compressed. And a product is blind to the intersection of the windows of its factors, so products stay compressible as
long as windows overlap.

What the paper calls merging is the product rule applied to cross terms. It has no statement of its own here; the proof
applies it where it is needed, in `IndependentFactors/CopyAndOpen`.

The folder has three parts. `Tables` has blind tables, public sets, and the sampling of thin tables from short strings.
`Windows` has the set systems, and shows that random labels and columns on the tree make their sets overlap (Theorem
18.14(c)). `RunningTime` shows that the algorithms can draw such a system and compute with it (Section 29.3). -/
open scoped Classical

namespace ThinTables
open Pke Pke.Keys Finset
variable {X : Type} [Fintype X] [DecidableEq X]

/-- The space Bl(W) has dimension Z / 2^|W|, where Z = 2^|X| is the length of a table (Lemma 12.45(a)). -/
theorem dimension (W : Finset X) : Module.finrank F2 (Bl W) * 2 ^ #W = 2 ^ Fintype.card X :=
  finrank_Bl W

omit [Fintype X] in
/-- **The product rule.** Lemma 12.45(a) states an equality, and the proof needs only this inclusion. -/
theorem product_rule (W W' : Finset X) : Bl W * Bl W' ≤ Bl (W ∩ W') :=
  Bl_mul_le

/-- **Thin codes are small** (Lemma 18.4(d)). The public family of sets is a set system σ, and a literal (`Lit`) names
one of its sets. Some pairs of literals conflict, and their sets are disjoint by design. `σ.Meets κ w` says that the
sets of any κ literals without a conflict have w coordinates in common, in each of the three zones. The code U_κ, which
is `σ.space κ`, is the sum of the spaces Bl(W) over these intersections W. Its dimension is at most their number times
Z / 2^w. -/
theorem thin_spaces_are_small {Node : Type} [Fintype Node] {C : Codes} (σ : System Node C X) {κ w : ℕ}
    (overlap : σ.Meets κ w) :
    Module.finrank F2 (σ.space κ) * 2 ^ w ≤ 3 * (Fintype.card (Lit Node C) + 1) ^ κ * 2 ^ Fintype.card X :=
  overlap.finrank_space_le

end ThinTables
