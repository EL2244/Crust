import Shared.Algebra.Graphs.Forests
import Shared.Algebra.Graphs.Multigraph

/-! # Cycles, forests and components of multigraphs

A multigraph is a forest exactly when it is simple and its simple graph is a forest, so the counts carry over. -/

noncomputable section

open Finset

/-- A cycle as a cyclic sequence of distinct vertices. -/
theorem SimpleGraph.exists_isCycle_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) :
    (∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = k) ↔ ∃ v : ZMod k ↪ V, ∀ i, G.Adj (v i) (v (i + 1)) := by
  have : NeZero k := ⟨by omega⟩
  have : Fact (1 < k) := ⟨by omega⟩
  constructor
  · rintro ⟨u, p, hp, hl⟩
    have mem (i : ZMod k) : i.val + 1 ∈ {j | 1 ≤ j ∧ j ≤ p.length} := ⟨by omega, hl.symm ▸ i.val_lt⟩
    refine ⟨⟨fun i => p.getVert (i.val + 1), fun i j e =>
      ZMod.val_injective _ (Nat.succ_injective (hp.getVert_injOn (mem i) (mem j) e))⟩, fun i => ?_⟩
    show G.Adj (p.getVert (i.val + 1)) (p.getVert ((i + 1).val + 1))
    rw [ZMod.val_add, ZMod.val_one]
    obtain lt | eq := Nat.lt_or_eq_of_le (show i.val + 1 ≤ k from i.val_lt)
    · rw [Nat.mod_eq_of_lt lt]; exact p.adj_getVert_succ (by omega)
    · rw [eq, Nat.mod_self, ← hl]; simpa using p.adj_getVert_succ (i := 0) (by omega)
  · rintro ⟨v, hv⟩
    have walk (m : ℕ) : ∀ a b : ZMod k, b = a + m →
        ∃ p : G.Walk (v a) (v b), p.length = m ∧ ∀ i ≤ m, p.getVert i = v (a + i) := by
      induction m with
      | zero =>
        intro a b h
        obtain rfl : b = a := by simpa using h
        exact ⟨.nil, by simp⟩
      | succ m ih =>
        intro a b h
        obtain ⟨p, hl, hp⟩ := ih (a + 1) b (by rw [h]; push_cast; ring)
        refine ⟨.cons (hv a) p, by simp [hl], ?_⟩
        rintro (_ | i) hi
        · simp
        · rw [Walk.getVert_cons_succ, hp i (by omega)]; congr 1; push_cast; ring
    obtain ⟨p, hl, hp⟩ := walk k 0 0 (by simp)
    refine ⟨_, p, Walk.isCycle_iff_isPath_tail_and_le_length.2
      ⟨(Walk.IsPath.getVert_injOn_iff _).1 fun i hi j hj e => ?_, by omega⟩, hl⟩
    replace hi : i < k := by have : i ≤ p.tail.length := hi; rw [Walk.length_tail] at this; omega
    replace hj : j < k := by have : j ≤ p.tail.length := hj; rw [Walk.length_tail] at this; omega
    rw [Walk.getVert_tail, Walk.getVert_tail, hp _ hi, hp _ hj] at e
    have : (i : ZMod k) = j := by simpa using e
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg ZMod.val this

namespace Multigraph
variable {V E : Type*} {G : Multigraph V E} {k : ℕ}

theorem hasCycleOfLength_one_iff : G.HasCycleOfLength 1 ↔ ∃ e, G.tail e = G.head e := by
  refine ⟨fun ⟨_, v, e, h⟩ => ⟨e 0, ?_⟩, fun ⟨e, h⟩ => ⟨one_pos, ⟨fun _ => G.head e, fun _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ => e, fun _ _ _ => Subsingleton.elim _ _⟩, fun _ => G.ends_eq_iff.2 (.inl ⟨h, rfl⟩)⟩⟩
  have := G.ends_eq_iff.1 (h 0)
  rw [Subsingleton.elim (0 + 1 : ZMod 1) 0] at this
  obtain h | h := this <;> exact h.1.trans h.2.symm

theorem hasCycleOfLength_two_iff :
    G.HasCycleOfLength 2 ↔ ∃ e f, e ≠ f ∧ G.tail e ≠ G.head e ∧ G.ends e = G.ends f := by
  constructor
  · rintro ⟨_, v, e, h⟩
    refine ⟨e 0, e 1, e.injective.ne (by decide), ?_, (h 0).trans (Sym2.eq_swap.trans (h 1).symm)⟩
    obtain h | h := G.ends_eq_iff.1 (h 0) <;> rw [h.1, h.2] <;> exact v.injective.ne (by decide)
  · rintro ⟨e, f, ne, loop, h⟩
    have two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    refine ⟨two_pos, ⟨fun i => if i = 0 then G.tail e else G.head e, fun i j => ?_⟩,
      ⟨fun i => if i = 0 then e else f, fun i j => ?_⟩, fun i => ?_⟩ <;> obtain rfl | rfl := two i
    iterate 4 obtain rfl | rfl := two j <;> simp [loop, loop.symm, ne, ne.symm]
    exacts [rfl, h.symm.trans Sym2.eq_swap]

theorem hasCycleOfLength_iff (hk : 3 ≤ k) :
    G.HasCycleOfLength k ↔ ∃ u, ∃ p : G.toSimpleGraph.Walk u u, p.IsCycle ∧ p.length = k := by
  have ne (m : ℕ) (h₀ : 0 < m) (h : m < k) : (m : ZMod k) ≠ 0 := fun e =>
    Nat.not_dvd_of_pos_of_lt h₀ h ((ZMod.natCast_eq_zero_iff _ _).1 e)
  rw [SimpleGraph.exists_isCycle_iff hk]
  refine ⟨fun ⟨_, v, e, h⟩ => ⟨v, fun i => ⟨⟨e i, h i⟩, v.injective.ne (by simpa using ne 1 one_pos (by omega))⟩⟩, fun ⟨v, h⟩ => ?_⟩
  choose e he using fun i => (G.toSimpleGraph_adj.1 (h i)).1
  refine ⟨by omega, v, ⟨e, fun i j eq => ?_⟩, he⟩
  obtain ⟨a, -⟩ | ⟨a, b⟩ := Sym2.eq_iff.1 ((he i).symm.trans (eq ▸ he j))
  · exact v.injective a
  · exact (ne 2 two_pos hk (by push_cast; linear_combination v.injective b - v.injective a)).elim

theorem isSimple_iff : G.IsSimple ↔ ¬G.HasCycleOfLength 1 ∧ ¬G.HasCycleOfLength 2 := by
  rw [hasCycleOfLength_one_iff, hasCycleOfLength_two_iff, not_exists]
  exact and_congr_right fun loopless => ⟨fun inj ⟨_, _, ne, _, h⟩ => ne (inj h),
    fun no e f h => by_contra fun ne => no ⟨e, f, ne, loopless e, h⟩⟩

theorem isAcyclic_iff : G.IsAcyclic ↔ G.IsSimple ∧ G.toSimpleGraph.IsAcyclic := by
  rw [isSimple_iff]
  refine ⟨fun h => ⟨⟨h 1, h 2⟩, fun u p c => h _ ((hasCycleOfLength_iff c.three_le_length).2 ⟨u, p, c, rfl⟩)⟩, fun ⟨⟨h₁, h₂⟩, h⟩ k c => ?_⟩
  obtain rfl | rfl | hk : k = 1 ∨ k = 2 ∨ 3 ≤ k := by have := c.1; omega
  exacts [h₁ c, h₂ c, let ⟨_, p, c, _⟩ := (hasCycleOfLength_iff hk).1 c; h p c]

theorem HasCycleOfLength.of_restrict {F : Set E} (h : (G.restrict F).HasCycleOfLength k) : G.HasCycleOfLength k :=
  let ⟨hk, v, e, h⟩ := h
  ⟨hk, v, e.trans (.subtype _), h⟩

variable [Fintype V] [Fintype E]

theorem edgeFinset_toSimpleGraph_subset [DecidableEq V] : G.toSimpleGraph.edgeFinset ⊆ univ.image G.ends := fun z => by
  induction z; simpa using fun e h _ => ⟨e, h⟩

theorem isSimple_iff_card_le : G.IsSimple ↔ Fintype.card E ≤ #G.toSimpleGraph.edgeFinset := by
  classical
  have mem (e) : G.ends e ∈ G.toSimpleGraph.edgeFinset ↔ G.tail e ≠ G.head e := by
    rw [SimpleGraph.mem_edgeFinset, ends, SimpleGraph.mem_edgeSet]
    exact and_iff_right ⟨e, rfl⟩
  refine ⟨fun h => card_le_card_of_injOn G.ends (fun e _ => (mem e).2 (h.1 e)) h.2.injOn, fun h => ?_⟩
  have eq := eq_of_subset_of_card_le G.edgeFinset_toSimpleGraph_subset (card_image_le.trans h)
  rw [eq] at h mem
  exact ⟨fun e => (mem e).1 (by simp), fun e f => injOn_of_card_image_eq (le_antisymm card_image_le h) (by simp) (by simp)⟩

theorem card_edgeFinset_toSimpleGraph_le (G : Multigraph V E) : #G.toSimpleGraph.edgeFinset ≤ Fintype.card E := by
  classical
  exact (card_le_card G.edgeFinset_toSimpleGraph_subset).trans card_image_le

/-- The numbers of edges and of components add up to at least the number of vertices. -/
theorem card_le_card_add (G : Multigraph V E) :
    Fintype.card V ≤ Fintype.card E + Nat.card G.toSimpleGraph.ConnectedComponent :=
  G.toSimpleGraph.card_le_card_edgeFinset_add.trans (Nat.add_le_add_right G.card_edgeFinset_toSimpleGraph_le _)

/-- Equality holds exactly for forests. -/
theorem isAcyclic_iff_card : G.IsAcyclic ↔ Fintype.card E + Nat.card G.toSimpleGraph.ConnectedComponent = Fintype.card V := by
  rw [isAcyclic_iff, isSimple_iff_card_le, SimpleGraph.isAcyclic_iff_card_le]
  have := G.card_edgeFinset_toSimpleGraph_le
  have := G.toSimpleGraph.card_le_card_edgeFinset_add
  omega

/-- A multigraph with as many edges as vertices has a cycle. -/
theorem exists_hasCycleOfLength [Nonempty V] (G : Multigraph V E) (h : Fintype.card V ≤ Fintype.card E) :
    ∃ k, G.HasCycleOfLength k := by
  by_contra! no
  obtain ⟨simple, forest⟩ := isAcyclic_iff.1 no
  have := isSimple_iff_card_le.1 simple
  have := forest.card_edgeFinset_lt
  omega

/-- Every finite multigraph has a spanning forest. -/
theorem exists_spanningForest (G : Multigraph V E) : ∃ F : Finset E, (G.restrict F).IsAcyclic ∧
    #F + Nat.card G.toSimpleGraph.ConnectedComponent = Fintype.card V ∧
    ∀ u v, (G.restrict F).toSimpleGraph.Reachable u v ↔ G.toSimpleGraph.Reachable u v := by
  classical
  obtain ⟨T, le, forest, hr⟩ := G.toSimpleGraph.exists_isAcyclic_reachable_eq_le
  replace hr (u v) : T.Reachable u v ↔ G.toSimpleGraph.Reachable u v := by rw [hr]
  have lift (z : T.edgeFinset) : ∃ e, G.ends e = z := by
    simpa using G.edgeFinset_toSimpleGraph_subset (SimpleGraph.edgeFinset_mono le z.2)
  choose g hg using lift
  have card : #(univ.image g) = #T.edgeFinset := by
    rw [card_image_of_injective _ fun a b e => Subtype.ext (by rw [← hg, e, hg]), card_univ, Fintype.card_coe]
  have eq : (G.restrict (univ.image g : Finset E)).toSimpleGraph = T := by
    ext u v
    refine ⟨fun ⟨⟨⟨e, he⟩, h⟩, _⟩ => ?_, fun h => ⟨⟨⟨g ⟨s(u, v), by simpa⟩, mem_image_of_mem _ (mem_univ _)⟩, hg _⟩, h.ne⟩⟩
    obtain ⟨z, -, rfl⟩ := mem_image.1 he
    have : z.1 = s(u, v) := (hg z).symm.trans h
    exact T.mem_edgeSet.1 (this ▸ SimpleGraph.mem_edgeFinset.1 z.2)
  refine ⟨univ.image g, isAcyclic_iff_card.2 ?_, ?_, by rw [eq]; exact hr⟩
  · rw [eq, ← forest.card_edgeFinset_add, ← card]
    exact congrArg (· + _) (Fintype.card_of_subtype _ fun _ => Iff.rfl)
  · rw [card, ← SimpleGraph.card_connectedComponent_congr hr, forest.card_edgeFinset_add]

end Multigraph
