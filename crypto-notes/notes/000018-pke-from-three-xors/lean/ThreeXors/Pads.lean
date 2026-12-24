import ThreeXors.ThinTables
import ThreeXors.Pads.Tree.LookupsGivePads
import ThreeXors.Pads.FewerFactors.ManyFactorsToFew
import ThreeXors.Pads.Splitting.SplittingAtTwoScales
import ThreeXors.Pads.Tree.DecompositionGivesPads
import ThreeXors.Pads.TwoPartDecomposition.BilinearMapFromDerivatives
import ThreeXors.Pads.TwoPartDecomposition.HalvingTheDegree
import ThreeXors.Pads.TwoPartDecomposition.IsolatingOneProduct
import ThreeXors.Pads.TwoPartDecomposition.LookupsOnMovingWindows
import ThreeXors.Pads.TwoPartDecomposition.ManyLookups
import ThreeXors.Pads.TwoPartDecomposition.MapsForLongStrings
import ThreeXors.Pads.TwoPartDecomposition.MergingManyPointers
import ThreeXors.Pads.TwoPartDecomposition.RectangularBilinearMaps
import ThreeXors.Pads.TwoPartDecomposition.RefereeForLongStrings
import ThreeXors.Pads.TwoPartDecomposition.TilesMeetingDenseSets

/-! # Pads

A pad is a pseudorandom table of the form (thin table) + Σ Pᵢ Qᵢ, where Pᵢ and Qᵢ are blind to opposite sides of a cut,
inside a large set of coordinates (Section 4.2 and Definition 18.10). This file turns a pseudorandom lookup matrix into
pads for every choice of the cuts, as in Sections 17 and 18. Nothing further is assumed: pseudorandom tables are
rewritten by exact identities.

The matrix is first written as the sum of two parts, the referee's and the players', which are sums of products at two
different scales. The products in the players' part have many factors, and their number is reduced. Each part is then
turned into a few products at any cuts, plus leftovers, and repeating this along a tree makes the leftovers thin.

The letters are the paper's. There are T blocks of f bits, and τ is the overhead. A table has n = 2^(E j) z coordinates,
and x is the exponent of the number of lookups. The level L means size 2^L and advantage 2^-L. A and B are the
logarithms of the numbers of terms in the two parts, and g² bounds the reduced number of factors. -/

open scoped Classical

set_option synthInstance.maxSize 4096
namespace Pads
open Filter Finset Pke Pke.Keys Pke.Halving Pke.LookupMatrices

/-! ## Many products become a few, at any cuts -/

/-- **Splitting** (Theorem 18.17, used twice as in Proposition 18.25). Give a node of the tree six segments with enough
columns. Then there are windows that move with the point, at two scales, with the following property. Every table that
is a short sum of products of factors blind to these windows (`TwoForm`) equals a constant number of products P Q, at
cuts of our choice, plus leftovers that are each blind to many columns. The numerical conditions are listed in
`Pads/TwoPartDecomposition/DecompositionAndItsSteps`. -/
theorem splitting : SplitsAtAnyCut :=
  nodeSt

/-! ## Lookup matrices have two parts

Each of T players sees K pointers of f bits and all blocks of the row but one. A referee sees all the blocks, but in
place of the pointers only a short digest (Section 4.3). -/

/-- **One lookup** (a form of Proposition 17.16). With a digest of f τ bits, any single lookup is a sum of functions
known to the referee and functions known to individual players, with coefficients from short fixed lists (`FMerge`). For
large w the factor τ is below every fixed power of the permitted number of lookups.

Read from the inside out, the proof has short exposing maps (`stepSt`, `maskSt`, `rectSt`; Lemma 17.7), their extension
to long strings by sample sets (`tileSt`, `longSt`; Lemmas 17.9 and 17.10), the maps for the referee and the players
(`refSt`; Corollary 17.12), and one digest for many pointers (`mergeSt`). -/
theorem one_lookup : ∀ᶠ w in atTop, ∃ T τ f₀, 0 < T ∧ T ≤ 2 ^ 2 ^ (6 * w + 1) ∧ τ ≤ 2 ^ (23 * w * 2 ^ (22 * w)) ∧
    ∀ K ≤ 2 ^ 2 ^ (23 * w), ∀ f ≥ f₀,
      FMerge K f T (f * τ) (2 ^ (f / 2 ^ 2 ^ (23 * w))) (2 ^ (f / 2 ^ 2 ^ (23 * w))) :=
  mergeSt (refSt (rectSt (maskSt stepSt)) (longSt tileSt))

/-- **The two-part decomposition** (a form of Lemma 17.18). A function of K < 2^Q lookups is a polynomial of degree at
most K in the players' parts, and each round halves this degree. The result is a sum of 2^A terms whose first factor
does not depend on the lookup table and whose second ignores the pointers, and of 2^B products in which each factor
ignores one block. -/
theorem two_part_decomposition : ∀ K f T m a b Q A B, 0 < T → K < 2 ^ Q → FMerge K f T m (2 ^ a) (2 ^ b) →
    (Q + 1) * m + (Q + 1) * K * (a + Q + 1) ≤ A → Q + (Q + 1) * K * (a + Q + 1) + K * (b + T + 3) ≤ B →
    TwoPartDecomposition K f (Option (Fin (Q + 1) × Fin T)) A B :=
  gameSt startSt halveSt roundsSt

/-- **Fewer factors** (a form of Proposition 18.20). A second halving argument replaces products of fewer than 2^Q
factors by products of O(Q³) factors (`Players`). Their number 2^terms depends only on the number of factors. -/
theorem fewer_factors : ∀ (Many : Type) [Fintype Many] (Q : ℕ), Fintype.card Many < 2 ^ Q →
    ∃ (Few : Type) (_ : Fintype Few) (_ : Nonempty Few) (terms : ℕ),
      Fintype.card Few ≤ 32 * (Q + 1) ^ 3 ∧ Players Many Few (2 ^ (256 * (Q + 1) ^ 3)) terms :=
  playersSt startSt halveSt roundsSt

/-! ## Making the leftovers thin -/

/-- **The tree** (a form of Theorem 18.27). Each inner node splits a fresh pseudorandom table. Its leftovers are hidden
by the tables of its children or, at the bottom, by the uniform thin table. So a lookup matrix whose entries have a
two-part decomposition gives pads on n coordinates (`HasPads`), with a loss of a factor 2^n in the advantage. -/
theorem pads_from_decomposition : ∀ (Many Few : Type) [Fintype Many] [Nonempty Many] [Fintype Few] [Nonempty Few]
    (n g u cost terms τ K b La e B L L' : ℕ), Players Many Few cost terms →
    2 ≤ g → Fintype.card Few ≤ g ^ 2 → cost ≤ g ^ g → τ + 1 ≤ g ^ g →
    B + e + terms ≤ u → Fintype.card Many ≤ u → b + 1 ≤ u → La + e ≤ u →
    (∀ f, b + 1 ≤ f → f ≤ 2 * n → TwoPartDecomposition K f Many (f * τ) B) →
    HasLookupMatrix n K b La e L' → n + L ≤ L' → HasPads n g u L :=
  padSt splitting glueSt

/-- **A lookup matrix gives pads** (a form of Lemma 29.13). The constants depend on each other in a cycle: the paper's U
is ω^E with ω = 2^j, the number K of lookups is a power of it, and ω must exceed the overhead g^g of turning K lookups
into products. The cycle closes because this overhead is eventually below any fixed power of K. -/
theorem lookup_matrix_gives_pads : ∀ E x j₀ : ℕ, ∃ j ≥ j₀, ∃ g, 2 ≤ g ∧ g ^ g ≤ 2 ^ j ∧
    ∃ z₀, ∀ z ≥ z₀, ∀ K ≤ 2 ^ (x * (E * j + 3)), ∀ L L',
      HasLookupMatrix (2 ^ (E * j) * z) K z z z L' → 2 ^ (E * j) * z + L ≤ L' →
      HasPads (2 ^ (E * j) * z) g (2 ^ j * z) L :=
  lookups_give_pads one_lookup two_part_decomposition fewer_factors pads_from_decomposition

end Pads
