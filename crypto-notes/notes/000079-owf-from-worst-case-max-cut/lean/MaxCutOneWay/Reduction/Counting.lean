import MaxCutOneWay.Function.Hypergraph
import MerklePuzzles.Graphs.CliqueCount

/-!
# Counting modulo the masks (Section 3.3)

Each part of the graph has `a b` vertices. A piece fixes the first coordinate in every part and leaves the second one
free. Keep one clique `j` of the free coordinates while the piece varies. Since all pieces have the same masks, being a
candidate is then one linear condition on the weight. We merge the `k` parts into three thirds, so that a piece is a
triangle `((u, v), z)`. No edge meets all three thirds, so Williams's algorithm counts the candidates by matrix
multiplication.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Matrix

section
variable {k h a b : ℕ} (thirds : Fin k ≃ Fin 3 × Fin h) {V : Type}

/-- Weights in `V` on the edges of a graph with `k` parts of `a b` vertices. -/
abbrev WholeGraph (k a b : ℕ) (V : Type) : Type := Fin (k.choose 2) → Fin a × Fin b → Fin a × Fin b → V

/-- The table of the weights in the piece `g`. -/
def piece (x : WholeGraph k a b V) (g : (Third h a × Third h a) × Third h a) : Labels k b V :=
  fun e => x e.1 (groupOf thirds g (nthPair e.1).1, e.2.1) (groupOf thirds g (nthPair e.1).2, e.2.2)

theorem groupOf_surjective : Function.Surjective (groupOf (a := a) thirds) := fun g => by
  let third (t : Fin 3) : Third h a := fun i => g (thirds.symm (t, i))
  refine ⟨((third 0, third 1), third 2), funext fun p => ?_⟩
  obtain ⟨⟨t, i⟩, rfl⟩ := thirds.symm.surjective p
  fin_cases t <;> simp [groupOf, third]

/-- A sum over the edges of a clique is a sum over the three sides of a triangle. -/
theorem sum_eq_aroundTriangle [NeZero a] [AddCommGroup V] (φ : Fin (k.choose 2) → Fin a → Fin a → V)
    (u v z : Third h a) :
    aroundTriangle (sides fun g => ∑ t, φ t (groupOf thirds g (nthPair t).1) (groupOf thirds g (nthPair t).2)) u v z =
      ∑ t, φ t (groupOf thirds ((u, v), z) (nthPair t).1) (groupOf thirds ((u, v), z) (nthPair t).2) := by
  simp only [aroundTriangle, sides, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [groupOf]
  split_ifs <;> abel

end

variable [Scale] [Model] {k h a b q l d₀ : ℕ → ℕ} [Param h]

/-- The parts are divided into thirds by a division with remainder. -/
theorem exists_thirds (parts : ∀ N, k N = 3 * h N) :
    ∃ thirds : ∀ N, Fin (k N) ≃ Fin 3 × Fin (h N), Local fun N (p : Fin (k N)) => thirds N p :=
  ⟨fun N => (finCongr (parts N)).trans finProdFinEquiv.symm,
    ((Local.id.fin_val.div (.param h)).pair (Local.id.fin_val.mod (.param h))).recode fun _ _ => rfl⟩

variable [Param k] [Small k] [Param a] [Param b] {thirds : ∀ N, Fin (k N) ≃ Fin 3 × Fin (h N)}
  (splits : Local fun N (p : Fin (k N)) => thirds N p)
include splits

theorem local_piece {V : ℕ → Type} [∀ N, Stored (V N)] : Local fun N
    (p : WholeGraph (k N) (a N) (b N) (V N) × (Third (h N) (a N) × Third (h N) (a N)) × Third (h N) (a N)) =>
    piece (thirds N) p.1 p.2 := by
  unfold piece
  locality

variable [∀ N, Fact (2 ≤ k N)] [∀ N, NeZero (a N)] [∀ N, NeZero (b N)] [∀ N, Fact (q N).Prime]
  [Small h] [Param q] [Small q] [Param l] [Small l] [Param d₀] [Small d₀] {α β w : ℝ}
  [Count (fun N => Third (h N) (a N)) α] [Count (fun N => Clique (k N) (b N)) β] [Grows (fun N => q N ^ l N) β]

/-- **The count.** It takes a few matrix products for each of the `b ^ k` cliques `j` and each of the about `b ^ k`
linear functions `μ` of the shortened weight. -/
theorem count_candidates (two : 2 ≤ w) (above : Shared.matMulExponent ℚ < w)
    (input : Sized (fun N => WholeGraph (k N) (a N) (b N) (Fin (d₀ N) → ZMod (q N))) (2 * β + w * α)) :
    Fast (2 * β + w * α) fun N
      (p : WholeGraph (k N) (a N) (b N) (Fin (d₀ N) → ZMod (q N)) ×
        (Clique (k N) (b N) → Matrix (Fin (l N)) (Fin (d₀ N)) (ZMod (q N))))
      (block : (Third (h N) (a N) × Third (h N) (a N)) × Clique (k N) (b N)) =>
      ∑ z, if p.2 block.2 *ᵥ (cliques (k N) (b N)).sum (piece (thirds N) p.1 (block.1, z)) block.2 = 0
        then 1 else (0 : ℕ) := by
  have := local_piece (a := a) (b := b) splits (V := fun N => Fin (d₀ N) → ZMod (q N))
  have := Count.nonneg fun N => Third (h N) (a N)
  have := Count.nonneg fun N => Clique (k N) (b N)
  have : 2 * α ≤ w * α := by gcongr
  have : Index fun N => Third (h N) (a N) := inferInstance
  have : Index fun N => Clique (k N) (b N) := inferInstance
  have : Index fun N => Fin (l N) → ZMod (q N) := inferInstance
  have := Index.param (J := fun N => Third (h N) (a N))
  have := Index.param (J := fun N => Fin (l N) → ZMod (q N))
  -- Each pair `(j, μ)` gives a graph with weights in the field. Count its triangles of weight zero.
  have triangles : Fast (2 * β + w * α) fun N
      (p : WholeGraph (k N) (a N) (b N) (Fin (d₀ N) → ZMod (q N)) ×
        (Clique (k N) (b N) → Matrix (Fin (l N)) (Fin (d₀ N)) (ZMod (q N))))
      (c : Clique (k N) (b N) × (Fin (l N) → ZMod (q N))) =>
      sides fun g : (Third (h N) (a N) × Third (h N) (a N)) × Third (h N) (a N) =>
        c.2 ⬝ᵥ p.2 c.1 *ᵥ (cliques (k N) (b N)).sum (piece (thirds N) p.1 g) c.1 := Fast.of_local
  have zeros := triangles.each (Fast.zeroTriangles q (fun N => Third (h N) (a N)) two above)
  -- The total over all `μ` determines the number of shortened weights that are zero (`card_zeros`).
  have totals := (zeros.step fun N _ zeros (block : (Third (h N) (a N) × Third (h N) (a N)) × Clique (k N) (b N))
    (μ : Fin (l N) → ZMod (q N)) => zeros (block.2, μ) block.1.1 block.1.2).each Fast.total
  have counts := totals.step fun N _ total block =>
    (q N * total block / count (Fin (l N) → ZMod (q N)) - count (Third (h N) (a N))) / (q N - 1)
  refine counts.of_eq fun N p => funext fun ⟨(u, v), j⟩ => ?_
  have linear (μ z) := sum_eq_aroundTriangle (thirds N)
    (fun t g g' => μ ⬝ᵥ p.2 j *ᵥ p.1 t (g, j (nthPair t).1) (g', j (nthPair t).2)) u v z
  simp only [← dotProduct_sum, ← mulVec_sum] at linear
  rw [← Finset.card_filter, card_zeros, ZMod.card, card_eq_count, card_eq_count]
  simp only [Hypergraph.sum, piece, cliques, linear]
  congr!

end MaxCutOneWay
