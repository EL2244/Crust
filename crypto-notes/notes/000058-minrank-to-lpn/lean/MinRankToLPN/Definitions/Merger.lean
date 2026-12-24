import Mathlib
import Shared.Complexity.Definitions.Bits

/-!
# The merging identity (the objects of Proposition 11.1)

No hardness assumption enters here. A sequence of pads is spread over the positions. Each pad encrypts cross terms, which are
products of factors of *earlier* pads. The cross terms and the noise of all the pads add up to only `H` products.

A pad has a cell for each tuple of `g` column indices in `B` and each slice index in `S`. It has one further slice, `none`, that is free
of noise: the entries there are the tiny cross terms that become unknowns.

The printed proposition also describes the graph of the cross terms, which we leave out. All nodes of one type share a pad, and what a
cell encrypts may be any multilinear form in earlier factors and in the constants. The leaves are the slice `none`, whose size stands
for the bound in (Leaves), and `covers` does the work of (Injection). There is one root, so we need no bound on ancestors. In place of
(Sparsity) the merged noise is written out as `H` products, with no claim of independence between positions.
-/

noncomputable section
namespace MinRankToLPN
open Complexity Filter

/-- The entries of the `u`-th factors are named by a pad, one of its products, a column index and a slice index. The further entry
`none` is a constant that is added to every merged factor, to make it uniform. -/
abbrev Entry (pads r : ℕ) (B S : Type) : Type := Option (Fin pads × Fin r × B × S)

/-- The noise of the `j`-th pad, when the factors have the entries `α`. -/
def padNoise {R B S : Type} [CommRing R] {g pads r : ℕ} (α : Fin g → Entry pads r B S → R) (j : Fin pads)
    (c : (Fin g → B) × Option S) : R :=
  c.2.elim 0 fun ℓ => ∑ ι, ∏ u, α u (some (j, ι, c.1 u, ℓ))

/-- A way to merge the noise of pads with `r` products of `g` factors into `H` products, on `D` positions. -/
structure Merger (g r : ℕ) (B S : Type) [Fintype B] [Fintype S] (D pads H : ℕ) where
  /-- Which cells of the `j`-th pad are added at a position. -/
  spread : Fin pads → Matrix (Fin D) ((Fin g → B) × Option S) F2
  /-- What the `j`-th pad encrypts in a cell: a multilinear form in the factors, given by its coefficients. -/
  cross : Fin pads → (Fin g → B) × Option S → (Fin g → Entry pads r B S) → F2
  /-- Which entries are summed in the `u`-th factor of the `h`-th merged product, at a position. -/
  merged : Fin H → Fin g → Fin D → Fin pads × Fin r × B × S → F2
  /-- Every vector is a sum of spread tables. -/
  covers : ∃ t : Fin pads → Matrix ((Fin g → B) × Option S) (Fin D) F2, ∑ j, spread j * t j = 1
  /-- The property (Order): a cross term takes its factors from earlier pads. -/
  earlier : ∀ j c w, cross j c w ≠ 0 → ∀ u e, w u = some e → e.1 < j
  /-- The property (Identity): the noise of the pads and the cross terms add up to `H` products. -/
  identity : ∀ (R : Type) [CommRing R] [Algebra F2 R] (α : Fin g → Entry pads r B S → R) (ω : Fin D),
    ∑ j, ∑ c, spread j ω c • (padNoise α j c + ∑ w, cross j c w • ∏ u, α u (w u)) =
      ∑ h, ∏ u, (α u none + ∑ e, merged h u ω e • α u (some e))

/-- For all large powers of two `q`, pads with `q ^ e` products and `q ^ a` column indices can be merged into `H` products on
`q ^ (a * b)` positions. A slice has `q ^ (a * g)` cells. -/
def CanMerge (g e a b H : ℕ) : Prop :=
  ∃ pads F : ℕ, ∀ᶠ q : ℕ in atTop, (∃ n, q = 2 ^ n) →
    Nonempty (Merger g (q ^ e) (Fin (q ^ a)) (Fin (q ^ F)) (q ^ (a * b)) pads H)

end MinRankToLPN
