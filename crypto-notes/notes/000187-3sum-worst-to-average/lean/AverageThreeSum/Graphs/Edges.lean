import AverageThreeSum.Graphs.Blocks
import AverageThreeSum.Models.Implements
import MerklePuzzles.Graphs.Paths.Squaring
import MerklePuzzles.Vectors.FromIntegers

/-!
# The worst-case problems for graphs

They all reduce to one task: with vectors as weights, find the edges between the first two parts that lie in a clique of
weight zero. Integers become vectors of digits, once for each pattern of carries. The step from triangles to shortest
paths is Lemma 12.10 of the companion note 000076.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter

/-- The worst-case problems that Section 7 reduces to random `k`-cliques. -/
inductive IsGraphProblem : ℕ → (ℕ → Problem) → Prop
  | zeroWeightClique (k c : ℕ) : IsGraphProblem k (zeroWeightClique k c)
  | allEdgesTriangle (c : ℕ) : IsGraphProblem 3 (allEdgesTriangle c)
  | shortestPaths (c : ℕ) : IsGraphProblem 3 (shortestPaths c)

theorem inZeroClique_three {X V : Type} [AddCommGroup V] (w : Weighted 3 X V) (u v : X) :
    InZeroClique w (u, v) ↔ ∃ z, weightOf w ![u, v, z] = 0 := by
  refine ⟨fun ⟨j, edge, zero⟩ => ⟨j 2, ?_⟩, fun ⟨_, zero⟩ => ⟨_, rfl, zero⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj edge
  convert zero using 2
  funext p
  fin_cases p <;> rfl

/-- The companion note has a matrix for every ordered pair of parts, and uses only the increasing pairs. -/
theorem integerWeight_eq {k n W : ℕ} (w : Weights k n W) (j : Fin k → Fin n) :
    integerWeight W k n (fun t => w t.val.1 t.val.2) j = MerklePuzzles.cliqueWeight w j := by
  symm
  rw [MerklePuzzles.cliqueWeight, pairSum, ← Fintype.sum_prod_type', ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- It defines walks in the same way. -/
theorem walk_iff {W N : ℕ} {G : WeightedDigraph W N} {u v : Fin N} {d : ℤ} :
    Walk G u v d ↔ MerklePuzzles.Walk G u v d := by
  constructor <;> intro walk <;> induction walk with
  | nil => exact .nil
  | step _ edge start => exact start.step edge

variable [Scale] [Model] {good : Set ℕ} {k : ℕ} [two : Fact (2 ≤ k)] {q : ℕ → ℕ} {a b c τ : ℝ}

/-- For each key, whether some entry with this key is true. -/
theorem fast_exists_with_key {I K : ℕ → Type} [∀ N, Stored (I N)] [∀ N, Numbered (I N)] [Index I] [Count I b]
    [∀ N, Stored (K N)] [∀ N, Numbered (K N)] [Index K] [Count K c] (key : ∀ N, I N → K N) (known : Local key)
    (le : max b c ≤ a := by exponents) : Fast a fun N (p : I N → Prop) (e : K N) => ∃ i, key N i = e ∧ p i := by
  classical
  have (N : ℕ) : Fintype (I N) := Fintype.ofEquiv _ number.symm
  have := Count.nonneg I
  have totals := Fast.tally (a := a) (key := fun N (_ : I N → Prop) i => number (key N i))
    (value := fun _ p i => if p i then 1 else 0) (query := fun N _ (e : K N) => number e)
    Fast.of_local Fast.of_local (Fast.of_local (.table Local.id.snd.toNumber))
  exact (totals.step fun _ _ total e => total e ≠ 0).of_eq fun N p => funext fun e => by simp

attribute [local instance] Grows.length

variable (good k q) in
/-- If the weights are vectors over the field with `q` elements, then the edges that lie in a `k`-clique of weight zero
are found at the cost `N ^ (a + o(1))`. -/
def SolvesCliques (a : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) [Param d] [Small d],
    Computes (atLarge good) a fun N (w : Weighted k (Fin N) (Fin (d N) → ZMod (q N))) => InZeroClique w

/-- Without a solver, test all the cliques. -/
theorem solvesCliques_exhaustive [∀ N, Fact (q N).Prime] [Param q] : SolvesCliques .univ k q k := fun d _ _ => by
  have : (2 : ℝ) ≤ k := by exact_mod_cast two.out
  have edges := fast_exists_with_key (a := k) (fun N (j : Fin k → Fin N) => firstEdge j) (by unfold firstEdge; locality)
  exact (edges.call (fun N (w : Weighted k (Fin N) (Fin (d N) → ZMod (q N))) j => weightOf w j = 0)
    (by unfold weightOf; locality)).computes

variable (k) in
/-- The field is large enough for a digit of a sum over the edges of a clique. -/
abbrev cliqueField : ℕ → ℕ := fieldSize (Fintype.card (Pair k))

namespace SolvesCliques

theorem integers (h : SolvesCliques good k (cliqueField k) a) (reading : 2 ≤ a) (W : ℕ → ℕ) [Param W] :
    Computes (atLarge good) a fun N (w : Weighted k (Fin N) (Bounded (W N))) =>
      InZeroClique fun t u v => (w t u v : ℤ) := by
  obtain ⟨m, d, code, _, _, _, _, _, spec⟩ := exists_vector_codes (Fintype.card (Pair k)) Fintype.card_pos W
  have digits : Fast a fun N (w : Weighted k (Fin N) (Bounded (W N))) carries t u v => code N (carries, w t u v) :=
    Fast.of_local
  refine ((Computes.each digits (h d)).step fun N _ yes (e : Fin N × Fin N) => ∃ carries, yes carries e).of_eq
    fun N w => funext fun e => propext ?_
  refine exists_comm.trans (exists_congr fun j => exists_and_left.trans (and_congr_right' ?_))
  exact (spec N (fun t : Pair k => (w t (j t.val.1) (j t.val.2) : ℤ)) rfl fun _ => (w ..).2).symm

theorem someClique (h : SolvesCliques good k (cliqueField k) a) (reading : 2 ≤ a) (W : ℕ → ℕ) [Param W] :
    Computes (atLarge good) a fun N w => ∃ j, integerWeight (W N) k N w j = 0 :=
  ((fast_exists (a := a) fun N => Fin N × Fin N).computes.comp (h.integers reading W)).of_eq fun _ _ =>
    propext ⟨fun ⟨_, j, _, zero⟩ => ⟨j, zero⟩, fun ⟨j, zero⟩ => ⟨_, j, rfl, zero⟩⟩

theorem allEdges (h : SolvesCliques good 3 (cliqueField 3) a) (reading : 2 ≤ a) (W : ℕ → ℕ) [Param W] :
    Computes (atLarge good) a fun N w (u v : Fin N) => decide (∃ z, integerWeight (W N) 3 N w ![u, v, z] = 0) := by
  classical
  exact ((h.integers reading W).step fun N _ yes (u v : Fin N) => decide (yes (u, v))).of_eq fun _ _ =>
    funext fun u => funext fun v => decide_eq_decide.2 (inZeroClique_three _ u v)

theorem findsTriangles (h : SolvesCliques good 3 (cliqueField 3) a) (reading : 2 ≤ a) :
    FindsTriangles (fun N => N) (atLarge good) a := fun W _ => by
  have edges : Fast a fun N (w : Weights 3 N (W N)) (t : Pair 3) => w t.val.1 t.val.2 := Fast.of_local
  exact ((h.allEdges reading W).comp edges.computes).of_eq fun N w => by simp only [integerWeight_eq]

/-- This one task solves all the worst-case problems. -/
theorem reliably (h : SolvesCliques good k (cliqueField k) a) {Q : ℕ → Problem} (problem : IsGraphProblem k Q)
    (cost : Cost) [Implements cost] (reading : 2 ≤ a) (lt : a < τ) : Reliably good cost Q τ := by
  cases problem with
  | zeroWeightClique k c => exact cost.decides (h.someClique reading fun N => N ^ c) lt
  | allEdgesTriangle c => exact cost.reliably (h.allEdges reading fun N => N ^ c) (fun _ _ _ _ => decide_eq_true_iff) lt
  | shortestPaths c =>
    obtain ⟨distance, computes, correct⟩ := (h.findsTriangles reading).distances reading c
    refine cost.reliably computes (fun N G cycles u v => ?_) lt
    have := correct N G (fun u d walk => cycles u d (walk_iff.2 walk)) u v
    generalize distance N G u v = answer at this
    cases answer <;> simpa only [walk_iff] using this

end SolvesCliques
end AverageThreeSum
