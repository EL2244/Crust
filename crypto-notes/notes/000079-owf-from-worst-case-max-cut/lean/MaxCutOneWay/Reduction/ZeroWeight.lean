import MaxCutOneWay.Reduction.Carries
import MaxCutOneWay.Reduction.Comparison
import MaxCutOneWay.Reduction.Counting
import MerklePuzzles.Definitions.Problems

/-!
# Is there a clique of weight zero?

With a way to list false positives, we answer this first for weights that are vectors, and then for integers.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter

theorem cliqueWeight_eq {k n W : ℕ} (w : Weights k n W) (v : Fin k → Fin n) :
    cliqueWeight w v = ∑ t, (w (nthPair t).1 (nthPair t).2 (v (nthPair t).1) (v (nthPair t).2)).val :=
  ((sum_nthPair fun p => (w p.1 p.2 (v p.1) (v p.2)).val).trans (Fintype.sum_prod_type _)).symm

variable [Scale] [Model] {k h a b q r l : ℕ → ℕ} {good : Filter ℕ} {e : ℝ} [Param k] [Small k] [Param a] [Param b]
  [Param q] [∀ N, Fact (q N).Prime]

variable (k a b q good e) in
/-- Zero-Weight `k`-Clique is solved when the weights are vectors over the field with `q` elements. -/
def DecidesVectors : Prop := ∀ (d : ℕ → ℕ) [Param d] [Small d],
  Computes good e fun N (x : WholeGraph (k N) (a N) (b N) (Fin (d N) → ZMod (q N))) =>
    decide (∃ v : Fin (k N) → Fin (a N) × Fin (b N), ∑ t, x t (v (nthPair t).1) (v (nthPair t).2) = 0)

/-- **Vectors.** The cost is the larger of the two terms in (5.1), for counting and for listing. -/
theorem HasListing.decidesVectors [∀ N, Fact (2 ≤ k N)] [∀ N, NeZero (a N)] [∀ N, NeZero (b N)] [∀ N, NeZero (l N)]
    [Param h] [Small h] [Small q] [Param r] [Small r] [Param l] [Small l] {δ α β w L : ℝ}
    (lists : HasListing k b q r l good L) (parts : ∀ N, k N = 3 * h N) (vertices : Grows b δ)
    (pieces : Grows (fun N => a N ^ h N) α) (secrets : Grows (fun N => b N ^ k N) β)
    (values : Grows (fun N => q N ^ l N) β) (long : ∀ N, 16 * a N ^ h N ≤ q N ^ (r N + l N))
    (two : 2 ≤ w) (above : Shared.matMulExponent ℚ < w) (tables : 2 * δ ≤ L)
    (counting : 2 * β + w * α ≤ e) (listing : 3 * α + L ≤ e) : DecidesVectors k a b q good e := by
  intro d _ _
  obtain ⟨thirds, splits⟩ := exists_thirds parts
  have : Count (fun N => Third (h N) (a N)) α := ⟨pieces⟩
  have : Count (fun N => Clique (k N) (b N)) β := ⟨secrets⟩
  have := pieces.nonneg
  have := secrets.nonneg
  have : 2 * α ≤ w * α := by gcongr
  -- Reading the graph costs less than the count.
  have input : Sized (fun N => WholeGraph (k N) (a N) (b N) (Fin (d N) → ZMod (q N))) (2 * β + w * α) := by
    have many (N : ℕ) : 2 ≤ k N := Fact.out
    have : Grows a α := pieces.of_le fun N => Nat.le_self_pow (by have := many N; have := parts N; omega) _
    have : Grows b β := secrets.of_le fun N => Nat.le_self_pow (by have := many N; omega) _
    exact .infer
  -- A block consists of one clique in all the pieces that agree on two of their three thirds.
  have blocks := lists.decideBlocks (e := e) (B := fun N => Third (h N) (a N) × Third (h N) (a N))
    (G := fun N => Third (h N) (a N))
    (fun N (x : WholeGraph (k N) (a N) (b N) (Fin (d N) → ZMod (q N))) g => piece (thirds N) x g)
    (.table (local_piece splits)) ((count_candidates splits two above input).mono counting) (input.mono counting)
    tables (by linarith) (by linarith) long
  -- Every clique of the graph lies in some block.
  refine computes_any blocks fun N x => ?_
  simp only [decide_eq_true_eq]
  refine ⟨fun ⟨v, zero⟩ => ?_, fun ⟨block, z, zero⟩ => ⟨fun p => (groupOf (thirds N) (block.1, z) p, block.2 p), zero⟩⟩
  obtain ⟨g, groups⟩ := groupOf_surjective (thirds N) fun p => (v p).1
  exact ⟨(g.1, fun p => (v p).2), g.2, by simpa only [Hypergraph.sum, piece, cliques, Prod.mk.eta, groups] using zero⟩

/-- **Integers.** We try every guess of the carries. -/
theorem DecidesVectors.integers (vectors : DecidesVectors k a b q good e) (B n W : ℕ → ℕ) [Param B] [Small B] [Param W]
    {ν θ ξ : ℝ} [Grows W ξ] (vertices : Grows n ν) (size : ∀ N, a N * b N = n N) (input : 2 * ν ≤ e)
    (three : ∀ N, 3 ≤ k N) (base : ∀ N, 2 ≤ B N) (field : ∀ N, (k N).choose 2 * B N ≤ q N)
    (carries : 0 < θ ∧ ∀ᶠ N in atTop, ((k N).choose 2 : ℝ) ≤ (B N : ℝ) ^ θ) :
    Computes good (θ * ξ + e) fun N (x : Weights (k N) (n N) (W N)) => decide (∃ v, cliqueWeight x v = 0) := by
  obtain ⟨d, _, _, enough, _⟩ := exists_digits (fun N => (k N).choose 2) B W base carries.1 carries.2
  have := vertices.nonneg
  have := Count.nonneg fun N => Fin (d N) → Fin ((k N).choose 2)
  have : Param n := .of_eq _ size
  have : Count (fun N => Fin (a N) × Fin (b N)) ν := ⟨vertices.of_le fun N => (size N).le⟩
  have : Index fun N => Fin (d N) → Fin ((k N).choose 2) := inferInstance
  -- Split each vertex into a fixed and a free coordinate, and write down a graph of vectors for each guess.
  obtain ⟨vertex, _⟩ : ∃ vertex : ∀ N, Fin (a N) × Fin (b N) ≃ Fin (n N),
      Local fun N (u : Fin (a N) × Fin (b N)) => vertex N u :=
    ⟨fun N => finProdFinEquiv.trans (finCongr (size N)),
      (Local.id (X := fun N => Fin (a N) × Fin (b N))).toNumber.recode fun _ _ => rfl⟩
  have := local_digitVector (K := fun N => (k N).choose 2) (B := B) (q := q) (W := W) (d := d)
  have guesses : Fast (θ * ξ + e) fun N (x : Weights (k N) (n N) (W N)) (c : Fin (d N) → Fin ((k N).choose 2))
      (t : Fin ((k N).choose 2)) (u v : Fin (a N) × Fin (b N)) =>
      digitVector (B N) (q N) c t (x (nthPair t).1 (nthPair t).2 (vertex N u) (vertex N v)) := Fast.of_local
  -- A clique has the weight zero exactly if it does in one of these graphs.
  refine computes_any (Computes.each guesses (vectors d)) fun N x => ?_
  have terms : 2 ≤ (k N).choose 2 := le_trans (by decide) (Nat.choose_le_choose 2 (three N))
  simp only [decide_eq_true_eq]
  rw [exists_comm, (Equiv.arrowCongr (.refl (Fin (k N))) (vertex N)).surjective.exists]
  refine exists_congr fun v => ?_
  rw [cliqueWeight_eq]
  exact sum_eq_zero_iff_digitVector terms (two_pos.trans_le (base N)) (field N) (enough N) _

end MaxCutOneWay
