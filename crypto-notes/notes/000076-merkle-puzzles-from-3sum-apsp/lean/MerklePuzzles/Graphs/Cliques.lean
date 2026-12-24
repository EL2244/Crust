import MerklePuzzles.Graphs.CliqueCount
import MerklePuzzles.Graphs.Questions
import MerklePuzzles.Method.Subtract
import MerklePuzzles.Vectors.FromIntegers

/-!
# Cliques of weight zero (Proposition 12.7 and Corollary 12.8)

A graph with `k = 3 h` parts is cut into `a ^ k` pieces with parts of `b` vertices. Counting costs
`b ^ (2 k) a ^ (w h)`, for any `w` above `ω`, and listing costs `a ^ k` times the cost of the listing function. These
are the two terms of Lemma 12.9. Below, `a`, `b` and the listing function have the exponents `α`, `β` and `L`.

Integer weights are first turned into vectors, and each part is filled up to `a b` vertices with copies.
-/

noncomputable section
namespace MerklePuzzles

theorem pairSum_eq_sum {k : ℕ} (f : Fin k → Fin k → ℤ) : pairSum f = ∑ t : Pair k, f t.val.1 t.val.2 := by
  rw [pairSum, ← Fintype.sum_prod_type', ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-! ## The cliques of a graph, block by block -/

section
variable {k h a b n W : ℕ} [NeZero b] (thirds : Fin k ≃ Fin 3 × Fin h)

/-- The vertex of which a member of a group is a copy. -/
def original (pos : 0 < n) (u : Fin a × ZMod b) : Fin n := ⟨number u % n, Nat.mod_lt _ pos⟩

/-- One copy of a vertex. -/
def copyOf (cover : n ≤ a * b) (u : Fin n) : Fin a × ZMod b := number.symm ⟨u, u.2.trans_le cover⟩

theorem original_copyOf (pos : 0 < n) (cover : n ≤ a * b) (u : Fin n) : original pos (copyOf cover u) = u := by
  simp [original, copyOf, Nat.mod_eq_of_lt]

/-- A block fixes a clique, except for its groups in the last third. This says that they can be chosen to give
weight zero. -/
def BlockHasClique (x : Weights k n W) (block : (Third h a × Third h a) × (Fin k → ZMod b)) : Prop :=
  ∃ pos z, cliqueWeight x (fun p => original pos (groupOf thirds (block.1, z) p, block.2 p)) = 0

/-- Every clique has a copy in some block. -/
theorem exists_blockHasClique (cover : n ≤ a * b) [Fact (2 ≤ k)] (x : Weights k n W) :
    (∃ block, BlockHasClique (a := a) (b := b) thirds x block) ↔ ∃ v, cliqueWeight x v = 0 := by
  refine ⟨fun ⟨_, _, _, zero⟩ => ⟨_, zero⟩, fun ⟨v, zero⟩ => ?_⟩
  let third (t : Fin 3) : Third h a := fun i => (copyOf cover (v (thirds.symm (t, i)))).1
  have groups (p : Fin k) : groupOf thirds ((third 0, third 1), third 2) p = (copyOf cover (v p)).1 := by
    obtain ⟨⟨t, i⟩, rfl⟩ := thirds.symm.surjective p
    fin_cases t <;> simp [groupOf, third]
  refine ⟨((third 0, third 1), fun p => (copyOf cover (v p)).2), (v (default : Pair k).val.1).pos, third 2, ?_⟩
  simpa only [groups, Prod.mk.eta, original_copyOf] using zero

end

/-! ## The algorithms -/

variable [Scale] [Model] {k h : ℕ} [Fact (2 ≤ k)] {a b κ : ℕ → ℕ} {α β w L e : ℝ} {good : Filter ℕ} [Param a] [Param b]
  [∀ N, NeZero (a N)] [∀ N, NeZero (b N)] [groups : Grows a α] [vertices : Grows b β] [Param κ] [Small κ]

open Classical in
/-- **Counting and listing tell which blocks have a clique of weight zero.** -/
theorem Lists.cliqueBlocks (lists : Lists (fun N => .clique k (b N)) (fieldSize (Fintype.card (Pair k))) κ good L)
    (fingerprints : Grows (fun N => fieldSize (Fintype.card (Pair k)) N ^ κ N) (k * β)) (thirds : Fin k ≃ Fin 3 × Fin h)
    (n W : ℕ → ℕ) [Param n] [Param W] (cover : ∀ N, n N ≤ a N * b N) (two : 2 ≤ w) (above : Shared.matMulExponent ℚ < w)
    (counting : 2 * (k * β) + w * (h * α) ≤ e) (listing : 3 * (h * α) + L ≤ e) :
    Computes good e fun N (x : Weights k (n N) (W N)) block =>
      Decidable.decide (BlockHasClique (a := a N) (b := b N) thirds x block) := by
  have := local_thirds thirds
  have := groups.nonneg
  have := vertices.nonneg
  obtain ⟨_, _, _⟩ := clique_exponents thirds groups.nonneg vertices.nonneg two
  have : Grows n (α + β) := Grows.mul.of_le cover
  obtain ⟨m, d₀, code, _, _, _, _, _, codes⟩ := exists_vector_codes (Fintype.card (Pair k)) Fintype.card_pos W
  -- Proposition 12.7: for weights that are vectors, this is the method itself.
  have vectors := lists.decide (a := e) (B := fun N => Third h (a N) × Third h (a N)) (G := fun N => Third h (a N))
    (fun N (x : GroupedGraph k (a N) (b N) (Fin (d₀ N) → ZMod (fieldSize (Fintype.card (Pair k)) N))) g =>
      graphPiece thirds x g)
    (by locality) ((Fast.cliqueCandidates _ thirds a b κ d₀ two above).mono counting) (by exponents)
  -- Corollary 12.8: use it once for each pattern `c` of carries.
  have coded : Fast e fun N (x : Weights k (n N) (W N)) (c : Fin (m N)) (t : Pair k) (u v : Fin (a N) × ZMod (b N)) =>
      if pos : 0 < n N then code N (c, x t.val.1 t.val.2 (original pos u) (original pos v)) else 0 := Fast.of_local
  refine ((Computes.each coded vectors).step
    fun N _ answers block => Decidable.decide (0 < n N ∧ ∃ c, answers c block)).of_eq fun N x => funext fun block => ?_
  by_cases pos : 0 < n N
  swap
  · simp [BlockHasClique, pos]
  simp only [decide_eq_decide, decide_eq_true_eq, BlockHasClique, pos, true_and, exists_true_left, dite_true]
  rw [exists_comm]
  refine exists_congr fun z => ?_
  rw [cliqueWeight, pairSum_eq_sum]
  exact (codes N _ rfl fun _ => (x ..).2).symm

/-- **Corollary 12.8: is there a clique of weight zero?** -/
theorem Lists.zeroWeightClique (lists : Lists (fun N => .clique k (b N)) (fieldSize (Fintype.card (Pair k))) κ good L)
    (fingerprints : Grows (fun N => fieldSize (Fintype.card (Pair k)) N ^ κ N) (k * β)) (parts : k = 3 * h)
    (n : ℕ → ℕ) [Param n] (cover : ∀ N, n N ≤ a N * b N) (two : 2 ≤ w) (above : Shared.matMulExponent ℚ < w)
    (counting : 2 * (k * β) + w * (h * α) ≤ e) (listing : 3 * (h * α) + L ≤ e) : FindsCliques k n good e := by
  intro W _
  let thirds : Fin k ≃ Fin 3 × Fin h := (finCongr parts).trans finProdFinEquiv.symm
  have blocks := lists.cliqueBlocks fingerprints thirds n W cover two above counting listing
  have : 0 ≤ k * β := mul_nonneg k.cast_nonneg vertices.nonneg
  have : 0 ≤ h * α := mul_nonneg h.cast_nonneg groups.nonneg
  have : 2 * (h * α) ≤ w * (h * α) := by gcongr
  -- Count the blocks that have such a clique.
  have total := (Fast.total.mono (b := e)).computes.comp (blocks.step fun _ _ answers block => (answers block).toNat)
  refine (total.step fun _ _ total => Decidable.decide (total ≠ 0)).of_eq fun N x => ?_
  rw [decide_eq_decide, ← exists_blockHasClique thirds (cover N), Ne, Finset.sum_eq_zero_iff]
  simp

/-- **Corollary 12.8: which edges lie in a triangle of weight zero?** -/
theorem Lists.allEdgesTriangle (lists : Lists (fun N => .clique 3 (b N)) (fieldSize (Fintype.card (Pair 3))) κ good L)
    (fingerprints : Grows (fun N => fieldSize (Fintype.card (Pair 3)) N ^ κ N) (3 * β))
    (n : ℕ → ℕ) [Param n] (cover : ∀ N, n N ≤ a N * b N) (two : 2 ≤ w) (above : Shared.matMulExponent ℚ < w)
    (counting : 6 * β + w * α ≤ e) (listing : 3 * α + L ≤ e) : FindsTriangles n good e := by
  intro W _
  let thirds : Fin 3 ≃ Fin 3 × Fin 1 := (Equiv.prodUnique _ _).symm
  have blocks := lists.cliqueBlocks (e := e) fingerprints.mono thirds n W cover two above (by push_cast; linarith)
    (by push_cast; linarith)
  have := groups.nonneg
  have := vertices.nonneg
  have : 2 * α ≤ w * α := by gcongr
  have : Grows n (α + β) := Grows.mul.of_le cover
  -- An edge `p` lies in `b` blocks, one for each place `z` of the third vertex in its group.
  have byEdge : Fast e fun N (answers : (Third 1 (a N) × Third 1 (a N)) × (Fin 3 → ZMod (b N)) → Bool)
      (p : Fin (n N) × Fin (n N)) (z : ZMod (b N)) =>
      (answers ((fun _ => (copyOf (cover N) p.1).1, fun _ => (copyOf (cover N) p.2).1),
        fun t => if t = 0 then (copyOf (cover N) p.1).2 else if t = 1 then (copyOf (cover N) p.2).2 else z)).toNat :=
    Fast.of_local
  have anyBlock := (byEdge.each Fast.total).step fun _ _ total u v => Decidable.decide (total (u, v) ≠ 0)
  refine (anyBlock.computes.comp blocks).of_eq fun N x => ?_
  funext u v
  have triangle (pos : 0 < n N) (g : Third 1 (a N)) (z : ZMod (b N)) :
      (fun t => original pos (groupOf thirds ((fun _ => (copyOf (cover N) u).1, fun _ => (copyOf (cover N) v).1), g) t,
        if t = 0 then (copyOf (cover N) u).2 else if t = 1 then (copyOf (cover N) v).2 else z)) =
      ![u, v, original pos (g 0, z)] := funext fun t => by
    fin_cases t
    exacts [original_copyOf pos (cover N) u, original_copyOf pos (cover N) v, rfl]
  rw [decide_eq_decide, Ne, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, Bool.toNat_eq_zero, decide_eq_false_iff_not, not_forall, not_not,
    BlockHasClique, triangle]
  exact ⟨fun ⟨_, _, _, zero⟩ => ⟨_, zero⟩, fun ⟨z, zero⟩ =>
    ⟨(copyOf (cover N) z).2, z.pos, fun _ => (copyOf (cover N) z).1, by rwa [Prod.mk.eta, original_copyOf]⟩⟩

end MerklePuzzles
