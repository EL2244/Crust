import SubgroupMembership.Main

/-!
# The definitions mean what they should

Examples on both sides of the definitions, beside the two theorems at the end of `Statements.lean`.
-/

namespace SubgroupMembership

open Function SimpleGraph

/-! ## Graphs -/

/-- A graph is chordal exactly if every cycle of length at least four has a chord, in Mathlib's sense. -/
theorem isChordal_iff {V : Type} (Γ : SimpleGraph V) :
    IsChordal Γ ↔ ∀ v (c : Γ.Walk v v), c.IsCycle → 4 ≤ c.length → ∃ e, c.IsChord e := by
  have edges {W : Type} {Δ : SimpleGraph W} {v x y} (c : Δ.Walk v v) :
      s(x, y) ∈ c.edges ↔ ∃ i, s(c.getVert i, c.getVert (i + 1)) = s(x, y) ∧ i < c.length := by
    rw [← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet, Walk.toSubgraph_adj_iff]
  refine ⟨fun chordal v c cycle long => by_contra fun none => chordal _ long ?_, fun chords n long ⟨f⟩ => ?_⟩
  · have inj {i j} (hi : i < c.length) (hj : j < c.length) (h : c.getVert i = c.getVert j) : i = j :=
      cycle.getVert_injOn' (Nat.le_sub_one_of_lt hi) (Nat.le_sub_one_of_lt hj) h
    have last : c.getVert c.length = c.getVert 0 := by simp
    refine Chordal.isIndContained_of_near long c.getVert fun i j lt hj => ⟨?_, ?_⟩
    · rintro (eq | adj)
      · exact absurd (inj (by omega) hj eq) lt.ne
      obtain ⟨k, eq, hk⟩ := (edges c).1 (Walk.IsChordless.mem_edges (fun e h => none ⟨e, h⟩)
        (c.getVert_mem_support i) (c.getVert_mem_support j) adj)
      obtain wrap | inside := Nat.eq_or_lt_of_le hk
      · rw [show k + 1 = c.length from wrap, last] at eq
        obtain ⟨h, h'⟩ | ⟨h, h'⟩ := Sym2.eq_iff.1 eq
        all_goals have := inj hk (by omega) h; have := inj (by omega) (by omega) h'; omega
      · obtain ⟨h, h'⟩ | ⟨h, h'⟩ := Sym2.eq_iff.1 eq
        all_goals have := inj hk (by omega) h; have := inj inside (by omega) h'; omega
    · rintro (rfl | ⟨rfl, wrap⟩)
      · exact .inr (c.adj_getVert_succ (by omega))
      · exact .inr (last ▸ wrap ▸ (c.adj_getVert_succ hj).symm)
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨e, chord⟩ := chords _ ((cycleGraph.cycle n).map f.toHom) (cycleGraph.isCycle_cycle.map f.injective)
      (by simpa [cycleGraph.length_cycle] using long)
    induction e using Sym2.ind
    simp only [Walk.isChord_sym2Mk, Walk.support_map, Walk.edges_map, List.mem_map] at chord
    obtain ⟨adj, new, ⟨x, -, rfl⟩, y, -, rfl⟩ := chord
    refine new ⟨s(x, y), (edges _).2 ?_, rfl⟩
    have vert {m} (h : m ≤ n + 3) : ((cycleGraph.cycle n).getVert m).val = if m = 0 then 0 else n + 3 - m := by
      rw [cycleGraph.getVert_cycle h]
      split_ifs with zero
      · simp [zero]
      · exact Nat.mod_eq_of_lt (by omega)
    simp only [Sym2.eq_iff, Fin.ext_iff, cycleGraph.length_cycle]
    obtain ⟨-, h | h | h | h⟩ := cycle_adj.1 (f.map_adj_iff.1 adj)
    on_goal 1 => refine ⟨n + 3 - y, ?_, by omega⟩
    on_goal 2 => refine ⟨n + 3 - x, ?_, by omega⟩
    on_goal 3 => refine ⟨0, ?_, by omega⟩
    on_goal 4 => refine ⟨0, ?_, by omega⟩
    all_goals rw [vert (by omega), vert (by omega)]; grind

/-- Complete graphs are chordal. -/
theorem isChordal_top (V : Type) : IsChordal (⊤ : SimpleGraph V) := fun n long ⟨f⟩ => by
  have far : ¬(cycleGraph n).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by rw [cycle_adj]; dsimp only; omega
  exact far (f.map_adj_iff.1 (f.injective.ne (by simp)))

/-- So are paths: the last vertex of an induced cycle would have only one neighbour. -/
theorem isChordal_pathGraph (m : ℕ) : IsChordal (pathGraph m) := fun n long ⟨f⟩ => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' long
  obtain ⟨i, last⟩ := Finite.exists_max fun i => (f i).val
  have next := pathGraph_adj.1 (f.map_adj_iff.2 (show (cycleGraph (n + 4)).Adj i (i + 1) by simp [cycleGraph_adj]))
  have previous := pathGraph_adj.1 (f.map_adj_iff.2 (show (cycleGraph (n + 4)).Adj i (i - 1) by simp [cycleGraph_adj]))
  have := last (i + 1)
  have := last (i - 1)
  have : i + 1 = i - 1 := f.injective (Fin.ext (by omega))
  rw [eq_sub_iff_add_eq, add_assoc, add_eq_left] at this
  exact absurd (congrArg Fin.val this) (by simp [Fin.val_add, Nat.mod_eq_of_lt])

/-- Cycles of length at least four are not chordal. -/
theorem not_isChordal_cycleGraph {n : ℕ} (long : 4 ≤ n) : ¬IsChordal (cycleGraph n) := fun h => h n long .rfl

/-! ## Membership problems -/

/-- Membership in the whole group is decidable. -/
theorem not_hasUndecidableMembership_univ (G : Type) [Group G] : ¬HasUndecidableMembership (Set.univ : Set G) :=
  fun ⟨_, _, hard⟩ => hard ⟨fun _ => isTrue trivial, .const true⟩

/-- The hypothesis of `DistortionNotComputable` can be met. -/
theorem exists_undecidable_closure :
    ∃ (k : ℕ) (z : Fin k → E), HasUndecidableMembership (Subgroup.closure (Set.range z) : Set E) := by
  obtain ⟨_, ⟨T, rfl⟩, hard⟩ := one_relator_undecidable
  refine ⟨T.card, fun i => T.equivFin.symm i, ?_⟩
  rwa [show (fun i => (T.equivFin.symm i : E)) = Subtype.val ∘ T.equivFin.symm from rfl,
    T.equivFin.symm.surjective.range_comp, Subtype.range_coe_subtype]

/-! ## Braids and the Collatz map -/

/-- The generators of `B₃` do not commute. -/
theorem braids_not_commute : ¬Commute (BraidGroup.σ (n := 3) (0 : Fin 2)) (BraidGroup.σ (1 : Fin 2)) :=
  fun h : Commute ThreeStrands.σ₁ ThreeStrands.σ₂ => by
    have := h.map ThreeStrands.onPlane
    rw [ThreeStrands.onPlane_σ₁, ThreeStrands.onPlane_σ₂] at this
    exact absurd this.eq (by decide)

open Pentagon in
/-- The number 27 leads to 1, and 0 does not. -/
theorem collatz_examples : a 1 ^ 27 * a 4 * (a 1 ^ 27)⁻¹ ∈ collatzSubgroup ∧ a 4 ∉ collatzSubgroup :=
  ⟨(collatz_as_membership 27).2 ⟨70, by decide +kernel⟩, fun h =>
    let ⟨k, hk⟩ := (collatz_as_membership 0).1 (by simpa using h)
    absurd ((iterate_fixed rfl k).symm.trans hk) (by decide)⟩

/-! ## Gadgets -/

/-- A gadget takes a value to at most one value at each exit. -/
theorem Gadget.Takes.unique {I O : Type} {g : Gadget I O} {i o} {k l l' : ℕ} (h : g.Takes i k o l)
    (h' : g.Takes i k o l') : l = l' := by
  obtain ⟨x, y, hx, hy, path⟩ := Network.Passes.reaches h
  obtain ⟨x', y', hx', hy', path'⟩ := Network.Passes.reaches h'
  obtain rfl : x = x' := by
    have same := hx.trans hx'.symm
    simp only [Network.inValue, Prod.mk.injEq] at same
    obtain ⟨⟨line, port⟩, value⟩ := same
    refine Prod.ext line ?_
    rw [← Int.emod_add_mul_ediv x.2 (g.ins x.1), port, value, line, Int.emod_add_mul_ediv]
  have stops {z : g.Point} {m : ℤ} (hz : g.outValue z = (g.exit o, m)) {w} (path : g.Reaches z w) : z = w := by
    obtain eq | ⟨_, step, _⟩ := path.cases_head
    exacts [eq, (g.exit_free o _ ((congrArg Prod.fst hz) ▸ step.1)).elim]
  have : y = y' := (Relation.ReflTransGen.total_of_right_unique (fun _ _ _ s s' => (s.unique s').1 rfl) path path').elim
    (stops hy) fun back => (stops hy' back).symm
  exact Int.natCast_inj.1 (congrArg Prod.snd (hy.symm.trans (this ▸ hy')))

end SubgroupMembership
