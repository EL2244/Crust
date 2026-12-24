import MonotoneMatching.Consequences.Components
import MonotoneMatching.Graph.Bipartite
import MonotoneMatching.LogSpace.Machines
import MonotoneMatching.LogSpace.Reingold

/-!
# Corollary 5.2(b): the function of the span program is in logarithmic space

For each vertex, count the left and the right vertices that are connected to it, and compare the two numbers modulo the
characteristic of the field. Connectivity is decided by Reingold's theorem.
-/

namespace MonotoneMatching

/-- A bipartite graph on the numbers below `2 n`. The left vertex `u` is `u`, and the right vertex `w` is `n + w`. -/
def onNumbers (n : ℕ) (Adj : ℕ → ℕ → Prop) : SimpleGraph ℕ := .fromRel fun a b => a < n ∧ ∃ w < n, b = n + w ∧ Adj a w

/-- The number of a vertex in that graph. -/
def vertexNumber {n : ℕ} : Fin n ⊕ Fin n ↪ ℕ := finSumFinEquiv.toEmbedding.trans Fin.valEmbedding

theorem onNumbers_eq_map (n : ℕ) (Adj : ℕ → ℕ → Prop) :
    onNumbers n Adj = (toSimpleGraph {p : Fin n × Fin n | Adj p.1 p.2}).map vertexNumber := by
  ext a b
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (⟨left, w, right, rfl, adj⟩ | ⟨left, w, right, rfl, adj⟩)
    · exact ⟨.inl ⟨a, left⟩, .inr ⟨w, right⟩, adj_inl_inr.2 adj, rfl, rfl⟩
    · exact ⟨.inr ⟨w, right⟩, .inl ⟨b, left⟩, adj_inr_inl.2 adj, rfl, rfl⟩
  · rintro ⟨u | u, w | w, adj, rfl, rfl⟩ <;> simp only [adj_inl_inr, adj_inr_inl, not_adj_inl_inl, not_adj_inr_inr] at adj
    exacts [.inl ⟨u.2, w, w.2, rfl, adj⟩, .inr ⟨w.2, u, u.2, rfl, adj⟩]

theorem reachable_map_iff {V W : Type} (f : V ↪ W) {G : SimpleGraph V} {a b : V} :
    (G.map f).Reachable (f a) (f b) ↔ G.Reachable a b := by
  refine ⟨fun connected => ?_, .map (SimpleGraph.Embedding.map f G).toHom⟩
  refine f.injective.mem_set_image.1 (connected.imp (P := (· ∈ f '' {c | G.Reachable a c})) ?_ ⟨a, .rfl, rfl⟩)
  rintro _ _ ⟨-, c, d, adj, rfl, rfl⟩ reached
  exact ⟨d, (f.injective.mem_set_image.1 reached).trans adj.reachable, rfl⟩

theorem ncard_fin_eq_count (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : {u : Fin n | p u}.ncard = Nat.count p n := by
  rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Fin.val_injective]
  congr 1
  ext i
  simp [Fin.exists_iff, and_comm]

/-- The function is computed in logarithmic space on any graph whose adjacency is. -/
theorem LogPred.spansOnes (F : Type) [Field F] {k : ℕ} {n : Env → ℕ} (Adj : Env → ℕ → ℕ → Prop) (hn : LogFun k n)
    (hAdj : LogPred₂ k Adj) : LogPred k fun e => SpansOnes F {p : Fin (n e) × Fin (n e) | Adj e p.1 p.2} := by
  classical
  have connectivity : LogPred₂ k fun e => (onNumbers (n e) (Adj e)).Reachable := fun k' a b le ha hb => by
    refine .reachable ?_ ((hn.add hn).mono le) ?_ ha hb
    · simp only [LogPred₂, onNumbers, SimpleGraph.fromRel, ne_eq]
      logspace
    · rintro e u v ⟨-, ⟨_, w, _, _, -⟩ | ⟨_, -⟩⟩ <;> omega
  refine .congr (p := fun e => ¬∃ a < n e + n e, ¬Nat.count ((onNumbers (n e) (Adj e)).Reachable a) (n e) % ringChar F =
    Nat.count (fun w => (onNumbers (n e) (Adj e)).Reachable a (n e + w)) (n e) % ringChar F) (by logspace) fun e => ?_
  have vertices (p : ℕ → Prop) : (∀ a < n e + n e, p a) ↔ ∀ a : Fin (n e) ⊕ Fin (n e), p (vertexNumber a) := by
    rw [← Fin.forall_iff (p := fun a => p a), Fin.forall_fin_add, Sum.forall]
    rfl
  simp only [not_exists, not_and, not_not, vertices, spansOnes_iff, ← reachable_map_iff vertexNumber, ← onNumbers_eq_map,
    ← ncard_fin_eq_count]
  exact forall_congr' fun a => CharP.natCast_eq_natCast F (ringChar F)

/-- The graph with `n` vertices on each side that is read from a string, row by row. -/
def readGraph (x : List Bool) (n : ℕ) : BipartiteGraph (Fin n) := {p | x[n * p.1.val + p.2.val]? = some true}

theorem adjacencyBits_readGraph {x : List Bool} {n : ℕ} (square : n * n = x.length) : adjacencyBits (readGraph x n) = x := by
  rw [adjacencyBits_eq (Adj := fun u w => x[n * u + w]? = some true) fun _ _ => .rfl]
  exact List.ext_getElem (by simpa) fun i _ lt => by simp [Nat.div_add_mod, lt]

theorem readGraph_adjacencyBits {n : ℕ} (X : BipartiteGraph (Fin n)) :
    (adjacencyBits X).length = n * n ∧ readGraph (adjacencyBits X) n = X := by
  rw [adjacencyBits_eq (Adj := fun u w => ∃ hu hw, (⟨u, hu⟩, ⟨w, hw⟩) ∈ X) (by simp)]
  refine ⟨by simp, Set.ext fun ⟨u, w⟩ => ?_⟩
  have inside : n * u + w < n * n := (Nat.add_lt_add_left w.2 _).trans_le (Nat.mul_le_mul_left n (Nat.succ_le_of_lt u.2))
  simp [readGraph, inside, Nat.mul_add_div u.pos, Nat.div_eq_of_lt w.2, Nat.mod_eq_of_lt w.2]

/-- **Corollary 5.2(b)**, for all bipartite graphs. -/
theorem spansOnes_mem_logSpace (F : Type) [Field F] : graphLanguage (fun _ => SpansOnes F) ∈ Complexity.LOGSPACE := by
  have square : LogPred 0 fun e => e.input.length.sqrt * e.input.length.sqrt = e.input.length := by logspace
  have spans : LogPred 0 fun e => SpansOnes F (readGraph e.input e.input.length.sqrt) :=
    .spansOnes F (fun e u w => e.input[e.input.length.sqrt * u + w]? = some true) (by logspace) (by logspace)
  refine LogPred.mem_logSpace ((square.and spans).congr fun e => ⟨?_, fun ⟨square, spans⟩ => ?_⟩)
  · rintro ⟨n, X, eq, spans⟩
    obtain ⟨length, read⟩ := readGraph_adjacencyBits X
    rw [eq, length, Nat.sqrt_eq, read]
    exact ⟨rfl, spans⟩
  · exact ⟨_, _, (adjacencyBits_readGraph square).symm, spans⟩

/-- **Reingold's theorem, for Turing machines.** Read the matrix `X` as an undirected graph on `n` vertices, in which `u` and `w`
are adjacent if `(u, w)` or `(w, u)` is in `X`. Whether its first and its last vertex are connected is decided in logarithmic
space. -/
theorem connectivity_mem_logSpace : graphLanguage (fun n X => ∃ s t : Fin n, s.val = 0 ∧ t.val + 1 = n ∧
    (SimpleGraph.fromRel fun u w => (u, w) ∈ X).Reachable s t) ∈ Complexity.LOGSPACE := by
  let G (x : List Bool) (n : ℕ) : SimpleGraph ℕ := .fromRel fun a b => a < n ∧ b < n ∧ x[n * a + b]? = some true
  have same (x n) : G x n = (SimpleGraph.fromRel fun u w => (u, w) ∈ readGraph x n).map Fin.valEmbedding := by
    ext a b
    simp only [G, SimpleGraph.fromRel_adj, SimpleGraph.map_adj]
    constructor
    · rintro ⟨ne, ⟨ha, hb, bit⟩ | ⟨hb, ha, bit⟩⟩
      exacts [⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨fun eq => ne (Fin.mk.inj eq), .inl bit⟩, rfl, rfl⟩,
        ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨fun eq => ne (Fin.mk.inj eq), .inr bit⟩, rfl, rfl⟩]
    · rintro ⟨u, w, ⟨ne, bit⟩, rfl, rfl⟩
      exact ⟨fun eq => ne (Fin.ext eq), bit.imp (⟨u.2, w.2, ·⟩) (⟨w.2, u.2, ·⟩)⟩
  have ends (x n) : (∃ s t : Fin n, s.val = 0 ∧ t.val + 1 = n ∧
      (SimpleGraph.fromRel fun u w => (u, w) ∈ readGraph x n).Reachable s t) ↔ 0 < n ∧ (G x n).Reachable 0 (n - 1) := by
    rw [same]
    constructor
    · rintro ⟨s, t, hs, ht, connected⟩
      rw [← hs, ← Nat.eq_sub_of_add_eq ht]
      exact ⟨hs ▸ s.pos, (reachable_map_iff Fin.valEmbedding).2 connected⟩
    · rintro ⟨pos, connected⟩
      exact ⟨⟨0, pos⟩, ⟨n - 1, by omega⟩, rfl, by dsimp only; omega, (reachable_map_iff Fin.valEmbedding).1 connected⟩
  have square : LogPred 0 fun e => e.input.length.sqrt * e.input.length.sqrt = e.input.length := by logspace
  have connected : LogPred 0 fun e => (G e.input e.input.length.sqrt).Reachable 0 (e.input.length.sqrt - 1) := by
    refine .reachable (n := fun e => e.input.length.sqrt) ?_ (by logspace) ?_ (by logspace) (by logspace)
    · simp only [LogPred₂, G, SimpleGraph.fromRel, ne_eq]
      logspace
    · rintro e u v ⟨-, ⟨-, lt, -⟩ | ⟨lt, -⟩⟩ <;> exact lt
  refine LogPred.mem_logSpace ((square.and ((LogPred.lt (.const 0) LogFun.length.sqrt).and connected)).congr fun e =>
    ⟨?_, fun ⟨square, path⟩ => ?_⟩)
  · rintro ⟨n, X, eq, path⟩
    obtain ⟨length, read⟩ := readGraph_adjacencyBits X
    rw [eq, length, Nat.sqrt_eq, ← ends, read]
    exact ⟨rfl, path⟩
  · exact ⟨_, _, (adjacencyBits_readGraph square).symm, (ends _ _).2 path⟩

end MonotoneMatching
