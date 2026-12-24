import MerklePuzzles.Graphs.CliqueHypergraph
import MerklePuzzles.Graphs.MatrixProduct
import MerklePuzzles.Vectors.Projections

/-!
# Counting the candidates by matrix multiplication (Proposition 12.7)

Every part of the graph is cut into `a` groups of `b` vertices, and a piece takes one group from each part. We merge the
`k` parts into three thirds, so that a piece is a triangle `((u, v), z)`. No edge meets all three thirds. Hence, for a
fixed clique `j` of the pieces, any linear function of its weight is a sum over the three sides of the triangle, and
matrix products count the `z` that make it zero.

The paper lets `k` grow and allows rectangular products, for the sake of other applications. Its theorems need neither.
-/

noncomputable section
namespace MerklePuzzles
open Matrix

/-! ## Pieces as triangles -/

section
variable {k h a b : ℕ} (thirds : Fin k ≃ Fin 3 × Fin h) {T V : Type}

/-- A choice of one group in each of `h` parts. -/
abbrev Third (h a : ℕ) : Type := Fin h → Fin a

/-- The group that a piece takes from the part `p`. -/
def groupOf (g : (Third h a × Third h a) × Third h a) (p : Fin k) : Fin a :=
  if (thirds p).1 = 0 then g.1.1 (thirds p).2 else if (thirds p).1 = 1 then g.1.2 (thirds p).2 else g.2 (thirds p).2

/-- Weights in `V` on the edges of a graph with `k` parts, each of `a` groups of `b` vertices. -/
abbrev GroupedGraph (k a b : ℕ) (V : Type) : Type := Pair k → Fin a × ZMod b → Fin a × ZMod b → V

/-- The table of the weights in the piece `g`. -/
def graphPiece (x : GroupedGraph k a b V) (g : (Third h a × Third h a) × Third h a) :
    Table (Pair k) (ZMod b × ZMod b) V :=
  fun (t, u, v) => x t (groupOf thirds g t.val.1, u) (groupOf thirds g t.val.2, v)

/-- Weights in `V` on the three sides of the triangles with corners in `T`. -/
abbrev Sides (T V : Type) : Type := (T → T → V) × (T → T → V) × (T → T → V)

/-- The weight of a triangle. -/
def aroundTriangle [Add V] (Y : Sides T V) (u v z : T) : V := Y.1 u z + Y.2.1 z v + Y.2.2 u v

/-- If `f` is a sum of three functions of two arguments each, then these are three such functions. -/
def sides [Zero T] [AddCommGroup V] (f : (T × T) × T → V) : Sides T V :=
  (fun u z => f ((u, 0), z),
    fun z v => f ((0, v), z) - f ((0, 0), z),
    fun u v => f ((u, v), 0) - f ((u, 0), 0) - f ((0, v), 0) + f ((0, 0), 0))

/-- **A sum over the edges of a clique is a sum over the sides of a triangle.** -/
theorem aroundTriangle_sides [NeZero a] [AddCommGroup V] (φ : Pair k → Fin a → Fin a → V) (u v z : Third h a) :
    aroundTriangle (sides fun g => ∑ t, φ t (groupOf thirds g t.val.1) (groupOf thirds g t.val.2)) u v z =
      ∑ t, φ t (groupOf thirds ((u, v), z) t.val.1) (groupOf thirds ((u, v), z) t.val.2) := by
  simp only [aroundTriangle, sides, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [groupOf]
  split_ifs <;> abel

include thirds in
/-- The inequalities which show that the tables, of size `(a b) ^ 2`, and the matrices, of size `a ^ (2 h)`, are no
larger than the cost `b ^ (2 k) a ^ (w h)` of the count. -/
theorem clique_exponents [Fact (2 ≤ k)] {α β w : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (two : 2 ≤ w) :
    2 * β ≤ k * β ∧ α ≤ h * α ∧ 2 * (h * α) ≤ w * (h * α) :=
  ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast (Fact.out : 2 ≤ k)) hβ,
    le_mul_of_one_le_left hα (by exact_mod_cast (thirds (default : Pair k).val.1).2.pos),
    mul_le_mul_of_nonneg_right two (mul_nonneg h.cast_nonneg hα)⟩

end

/-! ## The cost -/

variable [Scale] [Model] {w t α β : ℝ} (q : ℕ → ℕ) [∀ N, Fact (q N).Prime] [Param q] [Small q]

/-- With weights in a small field, `q ^ 2` matrix products count the triangles of weight zero through each edge. -/
theorem Fast.zeroTriangles (T : ℕ → Type) [∀ N, Stored (T N)] [∀ N, Numbered (T N)] [Index T] [∀ N, Nonempty (T N)]
    [∀ N, Fintype (T N)] [Count T t] (two : 2 ≤ w) (above : Shared.matMulExponent ℚ < w) :
    Fast (w * t) fun N (Y : Sides (T N) (ZMod (q N))) u v =>
      (Finset.univ.filter fun z => aroundTriangle Y u v z = 0).card := by
  have := Count.nonneg T
  have : 2 * t ≤ w * t := by gcongr
  -- For each pair of weights, count the paths `u, z, v` that have them.
  have indicators : Fast (w * t) fun N (Y : Sides (T N) (ZMod (q N))) (c : ZMod (q N) × ZMod (q N)) =>
    (fun u z => decide (Y.1 u z = c.1), fun z v => decide (Y.2.1 z v = c.2)) := Fast.of_local
  have paths := indicators.each (Fast.matrixProduct (T := T) two above)
  -- Add up the pairs that cancel the weight of the third side.
  refine (paths.step fun N Y paths u v => ∑ c, paths (c, -(c + Y.2.2 u v)) u v).of_eq fun N Y => ?_
  funext u v
  rw [Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single (Y.1 u z) fun c ne => by simp [ne.symm]]
  refine if_congr ?_ rfl rfl
  simp only [decide_eq_true_eq, true_and, aroundTriangle, eq_neg_iff_add_eq_zero]
  rw [add_left_comm, add_assoc]

variable {k h : ℕ} (thirds : Fin k ≃ Fin 3 × Fin h)

theorem local_thirds : Local fun _ (p : Fin k) => thirds p :=
  Local.cases (fun p _ _ => thirds p) (fun _ => .const _) .id

variable [Fact (2 ≤ k)] (a b κ d₀ : ℕ → ℕ) [Param a] [∀ N, NeZero (a N)] [groups : Grows a α]
  [Param b] [∀ N, NeZero (b N)] [vertices : Grows b β] [Param κ] [Small κ] [Param d₀] [Small d₀]
  [Grows (fun N => q N ^ κ N) (k * β)]

/-- **The count for cliques.** It takes a few matrix products for each of the `b ^ k` cliques `j` of a piece and each of
the about `b ^ k` linear functions `μ` of its fingerprint. -/
theorem Fast.cliqueCandidates (two : 2 ≤ w) (above : Shared.matMulExponent ℚ < w) :
    Fast (2 * (k * β) + w * (h * α)) fun N
      (p : GroupedGraph k (a N) (b N) (Fin (d₀ N) → ZMod (q N)) ×
        ((Fin k → ZMod (b N)) → Matrix (Fin (κ N)) (Fin (d₀ N)) (ZMod (q N))))
      (block : (Third h (a N) × Third h (a N)) × (Fin k → ZMod (b N))) =>
      ∑ z, if p.2 block.2 *ᵥ (Hypergraph.clique k (b N)).sum (graphPiece thirds p.1 (block.1, z)) block.2 = 0
        then 1 else (0 : ℕ) := by
  have := local_thirds thirds
  have := (Hypergraph.isLocal_clique k b).place
  have := groups.nonneg
  have := vertices.nonneg
  obtain ⟨_, _, _⟩ := clique_exponents thirds groups.nonneg vertices.nonneg two
  have := Index.param (J := fun N => Third h (a N))
  have := Index.param (J := fun N => Fin (κ N) → ZMod (q N))
  -- Each pair `(j, μ)` gives a graph with weights in the field. Count its triangles of weight zero.
  have triangles : Fast (2 * (k * β) + w * (h * α)) fun N
      (p : GroupedGraph k (a N) (b N) (Fin (d₀ N) → ZMod (q N)) ×
        ((Fin k → ZMod (b N)) → Matrix (Fin (κ N)) (Fin (d₀ N)) (ZMod (q N))))
      (c : (Fin k → ZMod (b N)) × (Fin (κ N) → ZMod (q N))) =>
      sides fun g : (Third h (a N) × Third h (a N)) × Third h (a N) =>
        c.2 ⬝ᵥ p.2 c.1 *ᵥ (Hypergraph.clique k (b N)).sum (graphPiece thirds p.1 g) c.1 := Fast.of_local
  have zeros := triangles.each (Fast.zeroTriangles q (fun N => Third h (a N)) two above)
  -- The total over all `μ` determines the number of fingerprints that are zero (`card_zeros`).
  have totals := (zeros.step fun N _ zeros (block : (Third h (a N) × Third h (a N)) × (Fin k → ZMod (b N)))
    (μ : Fin (κ N) → ZMod (q N)) => zeros (block.2, μ) block.1.1 block.1.2).each Fast.total
  have counts := totals.step fun N _ total block =>
    (q N * total block / count (Fin (κ N) → ZMod (q N)) - count (Third h (a N))) / (q N - 1)
  refine counts.of_eq fun N p => funext fun ⟨(u, v), j⟩ => ?_
  have linear (μ z) :=
    aroundTriangle_sides thirds (fun t g g' => μ ⬝ᵥ p.2 j *ᵥ p.1 t (g, j t.val.1) (g', j t.val.2)) u v z
  simp only [← dotProduct_sum, ← mulVec_sum] at linear
  rw [← Finset.card_filter, card_zeros, ZMod.card, card_eq_count, card_eq_count]
  simp only [Hypergraph.sum, graphPiece, Hypergraph.clique, linear]
  rfl

end MerklePuzzles
