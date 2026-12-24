import AverageThreeSum.Graphs.Blocks
import AverageThreeSum.Graphs.Products
import MerklePuzzles.Graphs.CliqueHypergraph
import MerklePuzzles.Vectors.Projections

/-!
# Counting the candidates by thin matrix products (Section 3)

A block consists of the triangles `(x, y, z)` on one edge `(x, y)`, with `z` in a short interval. Products of a tall and
a wide matrix count the candidates of all the blocks with this interval. The number of products is about the number of
values that a weight takes, so it falls in proportion to the number of copies.

Here `x` and `y` range over `T`, which has `N ^ t` elements, and an interval `U` has `N ^ u` elements.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Matrix

variable [Scale] [Model] {T U : ℕ → Type} {c e t u : ℝ}
  [∀ N, Stored (T N)] [∀ N, Numbered (T N)] [Index T] [∀ N, Nonempty (T N)] [Count T t]
  [∀ N, Stored (U N)] [∀ N, Numbered (U N)] [Index U] [∀ N, Nonempty (U N)] [∀ N, Fintype (U N)] [Count U u]
  {q κ : ℕ → ℕ} [∀ N, Fact (q N).Prime] [Param q] [Small q]

/-- With weights in the field, `q²` products count the triangles of weight zero on every edge. There is one for each
pair of weights on the other two sides. -/
theorem Thin.fast_scalarTriangles (thin : Thin t u) (lt : 2 * t < e) :
    Fast e fun N (Y : Sides (T N) (U N) (ZMod (q N))) x y =>
      (Finset.univ.filter fun z => triangleWeight Y x y z = 0).card := by
  have := Count.nonneg T
  have := thin.le this
  have indicators : Fast e fun N (Y : Sides (T N) (U N) (ZMod (q N))) (v : ZMod (q N) × ZMod (q N)) =>
    (fun x z => decide (Y.1 x z = v.1), fun z y => decide (Y.2.1 z y = v.2)) := Fast.of_local
  have products := indicators.each (thin.fast_product lt)
  refine (products.step fun N Y product x y => ∑ v, product (v, -(v + Y.2.2 x y)) x y).of_eq fun N Y => ?_
  funext x y
  rw [Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single (Y.1 x z) fun v other => by simp [other.symm]]
  refine if_congr ?_ rfl rfl
  simp only [decide_eq_true_eq, true_and, triangleWeight, eq_neg_iff_add_eq_zero]
  exact Eq.congr_left (by ring)

variable [Param κ] [Small κ] [values : Grows (fun N => q N ^ κ N) c]

/-- With vectors as weights, we count the triangles for each of the `N ^ c` scalar projections `μ`. The total determines
the number of zeros. -/
theorem Thin.fast_vectorTriangles (thin : Thin t u) (lt : 2 * t < e) :
    Fast (c + e) fun N (Y : Sides (T N) (U N) (Fin (κ N) → ZMod (q N))) x y =>
      ∑ z, if triangleWeight Y x y z = 0 then 1 else (0 : ℕ) := by
  have := Count.nonneg T
  have := thin.le this
  have := values.nonneg
  have projections :
      Fast (c + e) fun N (Y : Sides (T N) (U N) (Fin (κ N) → ZMod (q N))) (μ : Fin (κ N) → ZMod (q N)) =>
        (fun x z => μ ⬝ᵥ Y.1 x z, fun z y => μ ⬝ᵥ Y.2.1 z y, fun x y => μ ⬝ᵥ Y.2.2 x y) := Fast.of_local
  have zeros := (projections.each (thin.fast_scalarTriangles lt)).step
    fun N _ zeros (edge : T N × T N) (μ : Fin (κ N) → ZMod (q N)) => zeros μ edge.1 edge.2
  refine ((zeros.each Fast.total).step fun N _ total (x y : T N) =>
    (q N * total (x, y) / count (Fin (κ N) → ZMod (q N)) - count (U N)) / (q N - 1)).of_eq fun N Y => ?_
  funext x y
  rw [← Finset.card_filter, card_zeros, ZMod.card, card_eq_count, card_eq_count]
  simp only [triangleWeight, dotProduct_add]
  congr!

variable {A S : ℕ → Type} {g i ι a : ℝ} [∀ N, Stored (A N)] [∀ N, Numbered (A N)] [Index A] [Count A g]
  [∀ N, Stored (S N)] [∀ N, Numbered (S N)] [Index S] [Count S i]
  {k : ℕ} [Fact (2 ≤ k)] {groups : ∀ N, T N × T N × S N → U N → Fin k → A N}

/-- A graph with the groups `A` of `n` vertices in each part, and for each clique of a piece a linear map that shortens
its weights from `d` coordinates to `κ`. -/
abbrev Shortened (k : ℕ) (A : Type) (n q d κ : ℕ) : Type :=
  Weighted k (A × ZMod n) (Fin d → ZMod q) × ((Fin k → ZMod n) → Matrix (Fin κ) (Fin d) (ZMod q))

/-- **The count for cliques.** The triangles are counted once for each of the `N ^ (k ι)` cliques of a piece and each of
the `N ^ i` intervals. -/
theorem Thin.fast_candidates (thin : Thin t u) (blocking : ∀ N, IsBlocking (groups N)) (known : Local groups)
    (n d : ℕ → ℕ) [Param n] [∀ N, NeZero (n N)] [size : Grows n ι] [Param d] [Small d]
    (reading : 2 * (g + ι) ≤ a) (lt : k * ι + i + c + 2 * t < a) :
    Fast a fun N (p : Shortened k (A N) (n N) (q N) (d N) (κ N)) (block : (T N × T N × S N) × (Fin k → ZMod (n N))) =>
      ∑ z, if p.2 block.2 *ᵥ weightOf p.1 (cliqueIn (groups N) block z) = 0 then 1 else (0 : ℕ) := by
  have := Count.nonneg T
  have := thin.le this
  have := Count.nonneg S
  have := values.nonneg
  have : 0 ≤ k * ι := mul_nonneg k.cast_nonneg size.nonneg
  have sides : Fast a fun N (p : Shortened k (A N) (n N) (q N) (d N) (κ N)) (row : (Fin k → ZMod (n N)) × S N) =>
      sidesOf (number.symm ⟨0, count_pos (T N)⟩) (number.symm ⟨0, count_pos (U N)⟩) fun x y z =>
        weightOf (fun t g g' => p.2 row.1 *ᵥ p.1 t (g, row.1 t.val.1) (g', row.1 t.val.2)) (groups N (x, y, row.2) z) :=
    Fast.of_local (by unfold sidesOf weightOf; locality)
  have counts := sides.each (thin.fast_vectorTriangles (e := a - (k * ι + i + c)) (by linarith))
  refine (counts.step fun N _ counts (block : (T N × T N × S N) × (Fin k → ZMod (n N))) =>
    counts (block.2, block.1.2.2) block.1.1 block.1.2.1).of_eq fun N p => funext fun block => ?_
  refine Finset.sum_congr rfl fun z _ => if_congr (Eq.congr_left ?_) rfl rfl
  exact ((blocking N).triangleWeight_eq ..).trans (mulVec_sum ..).symm

end AverageThreeSum
