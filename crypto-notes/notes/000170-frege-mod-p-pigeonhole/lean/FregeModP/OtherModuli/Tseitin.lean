import FregeModP.LowerBounds.Locality
import FregeModP.OtherModuli.Flows
import Shared.ProofSystems.Tseitin.Basic
/-!
# A bijection would give a flow with the prescribed charges (Section 12.2)

Each row of the board has a source on the corresponding row of the grid, and each column has a sink. A cell of the
matching sends a unit of flow from its source to its sink, along that row and that column of the grid. So the flow at
a vertex of the graph depends on at most one row and one column of the board.
-/
noncomputable section
namespace FregeModP
open ProofSystems Finset Classical
variable {V E : Type} [Fintype E] {q m n N : ℕ} {G : Multigraph V E}

/-- A grid minor gives each vertex `v` of the board a set `H v` of vertices of the graph, with a `terminal` in it. Every
row is joined to every column within their two sets, and no vertex lies in more than two sets. -/
theorem lines_of_grid (minor : IsMinor (grid N) G.toSimpleGraph) (hm : m ≤ N) (hn : n ≤ N) :
    ∃ (H : Vertex m n → Set V) (terminal : Vertex m n → V), (∀ v, terminal v ∈ H v) ∧ (∀ z, #{v | z ∈ H v} ≤ 2) ∧
      ∀ e : Cell m n, Joined q G (H (.inl e.1) ∪ H (.inr e.2)) (terminal (.inl e.1)) (terminal (.inr e.2)) := by
  obtain ⟨branch, connected, disjoint, adjacent⟩ := minor
  have point (a) : branch a := (connected a).nonempty.some
  let index : Vertex m n → Fin N := Sum.elim (Fin.castLE hm) (Fin.castLE hn)
  let H : Vertex m n → Set V :=
    Sum.elim (fun i => {z | ∃ j, z ∈ branch (i.castLE hm, j)}) fun j => {z | ∃ i, z ∈ branch (i, j.castLE hn)}
  refine ⟨H, fun v => point (index v, index v), ?_, fun z => ?_, fun (i, j) => ?_⟩
  · rintro (i | j) <;> exact ⟨_, (point _).2⟩
  · have same {a b} (ha : z ∈ branch a) (hb : z ∈ branch b) : a = b :=
      by_contra fun ne => Set.disjoint_left.1 (disjoint a b ne) ha hb
    refine card_le_card_of_injOn (t := univ) Sum.isLeft (fun _ _ => mem_univ _) ?_
    simp only [coe_filter, mem_univ, true_and]
    rintro (i | j) ⟨_, h⟩ (i' | j') ⟨_, h'⟩ side <;> have := same h h' <;> simp_all
  · have crossing := (point (i.castLE hm, j.castLE hn)).2
    have line := SimpleGraph.pathGraph_preconnected N
    exact .trans
      (.of_branches (branch := fun k => branch (i.castLE hm, k)) line (fun _ => connected _)
        (fun k k' next => adjacent _ _ (SimpleGraph.boxProd_adj_right.2 next))
        (fun k _ h => .inl ⟨k, h⟩) (point _).2 crossing)
      (.of_branches (branch := fun k => branch (k, j.castLE hn)) line (fun _ => connected _)
        (fun k k' next => adjacent _ _ (SimpleGraph.boxProd_adj_left.2 next))
        (fun k _ h => .inr ⟨k, h⟩) crossing (point _).2)

/-- The flows `y μ` meet the charges locally: for each vertex of the graph, two vertices of the board determine the flow
on its edges, and if they are matched then its outflow is right. -/
def MeetsLocally (G : Multigraph V E) (charge : V → ZMod q) (y : Matching m n → E → ZMod q) : Prop :=
  ∀ z, ∃ W, #W ≤ 2 ∧ (∀ e, z ∈ G.ends e → Determines W (y · e)) ∧
    ∀ μ, (∀ v ∈ W, Covers μ v) → outflow G (y μ) z = charge z

/-- A sum over the cells of a matching is a sum over the vertices of one side, if those that matter are matched. -/
theorem sum_matched {ι : Type} [Fintype ι] (μ : Matching m n) (side : ι → Vertex m n) (π : Cell m n → ι)
    (mem : ∀ e i, e ∈ cellsAt (side i) ↔ π e = i) (f : ι → ZMod q) (covered : ∀ i, f i ≠ 0 → Covers μ (side i)) :
    ∑ e ∈ μ.1, f (π e) = ∑ i, f i := by
  rw [← sum_image fun e he e' he' eq => μ.2.eq_of_cellsAt he he' ((mem e _).2 eq) ((mem e' _).2 rfl)]
  refine sum_subset (subset_univ _) fun i _ unmatched => by_contra fun ne => unmatched ?_
  obtain ⟨e, he, hi⟩ := covered i ne
  exact mem_image.2 ⟨e, he, (mem e i).1 hi⟩

/-- **The flow of a matching (12.1).** The surplus of the board makes up for the sum of the charges. -/
theorem exists_meetsLocally [Fintype V] (connected : G.toSimpleGraph.Connected)
    (minor : IsMinor (grid N) G.toSimpleGraph) (hm : m ≤ N) (hn : n ≤ N) {charge : V → ZMod q}
    (surplus : (m - n : ZMod q) = ∑ z, charge z) : ∃ y : Matching m n → E → ZMod q, MeetsLocally G charge y := by
  obtain ⟨H, terminal, terminal_mem, two, joined⟩ := lines_of_grid (q := q) minor hm hn
  choose route ends within using joined
  let δ (v : Vertex m n) : V → ZMod q := Pi.single (terminal v) 1
  obtain ⟨y₀, base⟩ := exists_flow (G := G) (b := charge - ∑ i, δ (.inl i) + ∑ j, δ (.inr j)) connected <| by
    simp [sum_add_distrib, sum_comm (γ := V), δ, ← surplus]
  refine ⟨fun μ => y₀ + ∑ c ∈ μ.1, route c, fun z => ⟨_, two z, fun e incident μ ν same => ?_, fun μ covered => ?_⟩⟩
  -- Only the cells in a line through z send flow over an edge at z.
  · simp only [Pi.add_apply, Finset.sum_apply]
    rw [← sum_filter_ne_zero μ.1, ← sum_filter_ne_zero ν.1]
    congr 2
    refine Finset.ext fun c => ?_
    simp only [mem_filter]
    refine and_congr_left fun ne => ?_
    rcases not_not.1 fun h => ne (within c z h e incident) with h | h <;> exact same _ (by simpa using h) c (by simp)
  · have covered (v) (ne : δ v z ≠ 0) : Covers μ v := by
      obtain rfl : z = terminal v := by_contra fun h => ne (Pi.single_eq_of_ne h _)
      exact covered v (by simpa using terminal_mem v)
    have rows := sum_matched μ .inl Prod.fst (by simp) (fun i => δ (.inl i) z) fun i => covered _
    have columns := sum_matched μ .inr Prod.snd (by simp) (fun j => δ (.inr j) z) fun j => covered _
    change boundary q G _ z = _
    simp only [map_add, map_sum, base, ends, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, sum_sub_distrib]
    linear_combination rows - columns

variable {charge : V → ZMod q} {y : Matching m n → E → ZMod q}

/-- Any CNF that states the charges vertex by vertex is then locally true. The variable `a` belongs to the edge
`edge a`, and has the value `code a f` when that edge carries the flow `f`. -/
theorem MeetsLocally.locallyTrue (h : MeetsLocally G charge y) {X : Type} {Φ : CNF X} (edge : X → E)
    (code : X → ZMod q → Bool) (states : ∀ C ∈ Φ, ∃ z, (∀ l ∈ C, z ∈ G.ends (edge l.1)) ∧
      ∀ y, outflow G y z = charge z → C.Holds fun a => code a (y (edge a))) :
    LocallyTrue 2 (fun μ a => code a (y μ (edge a))) Φ := by
  intro C hC
  obtain ⟨z, incident, holds⟩ := states C hC
  obtain ⟨W, two, determined, meets⟩ := h z
  exact ⟨W, two, fun l hl μ ν same => congrArg (code l.1) (determined _ (incident l hl) μ ν same),
    fun μ covered => holds _ (meets μ covered)⟩

/-- The usual Tseitin formula states the charges of a flow modulo 2. -/
theorem parity_clauses [Fintype V] [DecidableEq E] {charge : V → ZMod 2} {C : Clause E}
    (hC : C ∈ Tseitin.formula G charge) :
    ∃ z, (∀ l ∈ C, z ∈ G.ends l.1) ∧ ∀ y, outflow G y z = charge z → C.Holds fun e => y e = 1 := by
  obtain ⟨z, -, hC⟩ := List.mem_flatMap.1 hC
  obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hC
  refine ⟨z, List.forall_mem_map.2 fun e he => ?_, fun y flow => Tseitin.holds_clausesAt.2 ?_ _ hC⟩
  · have : G.tail e = z ↔ G.head e ≠ z := by simpa [Multigraph.cut] using he
    exact Sym2.mem_iff.2 (by grind)
  · have both : ∀ (a : ZMod 2) (tail head : Bool), (if (tail ↔ ¬head) ∧ a = 1 then 1 else 0) =
        (if tail then a else 0) - if head then a else 0 := by decide
    rw [Tseitin.HoldsAt, ← flow, outflow, Multigraph.cut, filter_filter, natCast_card_filter, sum_filter, sum_filter,
      ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by simpa using both (y e) (G.tail e = z) (G.head e = z)

end FregeModP
