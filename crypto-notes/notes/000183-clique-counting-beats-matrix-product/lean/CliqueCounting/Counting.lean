import CliqueCounting.Algorithm
import CliqueCounting.Model.WordRAM
import CliqueCounting.Statements

/-! # From the clique sum to the cliques of a graph -/

namespace CliqueCounting

open Complexity.WordRAM Finset

/-- A set of `k` elements can be listed in `k!` orders. -/
private theorem card_orders {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {s : Finset V} (size : #s = k) :
    #{a : Fin k → V | image a univ = s} = k.factorial := by
  have same : Fintype.card (Fin k) = Fintype.card s := by simp [size]
  refine Eq.trans (card_bij (s := univ) (fun (σ : Fin k ≃ s) _ i => (σ i).1) (fun σ _ => ?_) ?_ fun a mem => ?_).symm
    ((Fintype.card_equiv (Fintype.equivOfCardEq same)).trans (by simp))
  · simp [Finset.ext_iff, σ.exists_congr_left]
  · exact fun σ _ σ' _ eq => Equiv.ext fun i => Subtype.ext (congrFun eq i)
  · obtain rfl := (mem_filter.1 mem).2
    exact ⟨.ofBijective (fun i => ⟨a i, by simp⟩) ((Fintype.bijective_iff_surjective_and_card _).2
      ⟨fun ⟨v, mem⟩ => by simpa using mem, same⟩), mem_univ _, rfl⟩

/-- The clique sum counts the tuples that list a clique, and every clique is listed in `k!` orders. -/
theorem cliqueSum_counts : CliqueSumCounts := by
  intro k n G _
  have lists (a : Fin k → Fin n) : (∀ i j, i < j → G.Adj (a i) (a j)) ↔ G.IsNClique k (image a univ) := by
    refine ⟨fun adj => ?_, fun clique i j lt => ?_⟩
    · let f : (⊤ : SimpleGraph (Fin k)) →g G := ⟨a, fun ne => (Ne.lt_or_gt ne).elim (adj _ _) fun gt => (adj _ _ gt).symm⟩
      simpa only [Fintype.card_fin, map_eq_image] using! SimpleGraph.isNClique_map_copy_top ⟨f, f.injective_of_top_hom⟩
    · have injective : Set.InjOn a (univ : Finset (Fin k)) := injOn_of_card_image_eq (by simp [clique.card_eq])
      exact clique.isClique (by simp) (by simp) (injective.ne (mem_univ i) (mem_univ j) lt.ne)
  calc cliqueSum (fun p : VertexPair k n => G.adjMatrix ℤ p.1.2 p.2.2)
      = #{a : Fin k → Fin n | image a univ ∈ G.cliqueFinset k} := by
        simp [cliqueSum, prod_boole, lists]
    _ = _ := by
        rw [← sum_card_fiberwise_eq_card_filter, sum_const_nat fun s mem => card_orders (G.mem_cliqueFinset_iff.1 mem).card_eq]
        simp [mul_comm]

open scoped Classical

variable {α β : ℝ} {k : ℕ} (h : (onGraphs α).Sums k) (hα : 2 ≤ α)
include h hα

/-- Take the adjacency matrix as the weights, and divide the clique sum by `k!`. -/
theorem Model.Sums.nearlyInTime : NearlyInTime (fun _ G => #(G.cliqueFinset k)) α := by
  have sum := h (fun _ p G => G.adjMatrix ℤ p.1.2 p.2.2) ((has_adjMatrix hα).entry Lookup.self.fst.snd Lookup.self.snd.snd)
  refine ((Model.wordRAM_has.1 sum).fast.natAbs.divNat (.const k.factorial)).congr fun ⟨n, G⟩ => ?_
  have counts := cliqueSum_counts k n G
  simp only [cliqueSum, Finset.sum_apply, Finset.prod_apply] at counts ⊢
  rw [counts, ← Nat.cast_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ k.factorial_pos]

theorem Model.Sums.countsCliques (lt : α < β) : CountsCliques k β := (h.nearlyInTime hα).inTime hα lt

theorem Model.Sums.detectsCliques (lt : α < β) : DetectsCliques k β :=
  NearlyInTime.inTime (Fast.ite ((FastDec.eq (h.nearlyInTime hα) (.const 0)).congr (by simp)) (.const 0) (.const 1)) hα lt

end CliqueCounting
