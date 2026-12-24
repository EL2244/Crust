import MatchingSDP.Matching.Partners
import MatchingSDP.Polytopes.Faces

/-!
# From tours to perfect matchings

Yannakakis's reduction. Each vertex `v` has two cities, `a v` and `b v`. A tour that joins the two cities of every
vertex has one edge to spare at `a v`, so its edges among the cities `a v` form a matching. Every perfect matching
occurs.

The paper strings any further cities along the paths from `a v` to `b v`. Here they are left free, and a second face
makes the matching perfect.
-/

namespace MatchingSDP

open Function SimpleGraph

variable {n : ℕ}

/-- The edges of the tour that visits the cities in the order `σ`. -/
def tour (σ : ZMod n ≃ Fin n) : Set (Sym2 (Fin n)) := Set.range fun i => s(σ i, σ (i + 1))

theorem edgeSet_eq_tour [NeZero n] {σ : ZMod n ≃ Fin n} {v : Fin n} {p : (completeGraph (Fin n)).Walk v v}
    (length : p.length = n) (follows : ∀ i ≤ n, p.getVert i = σ i) : p.edgeSet = tour σ := by
  have step {i : ℕ} (lt : i < n) : s(p.getVert i, p.getVert (i + 1)) = s(σ i, σ (i + 1)) := by
    rw [follows i lt.le, follows (i + 1) lt, Nat.cast_succ]
  refine Set.ext (Sym2.ind fun a b => p.mk_mem_edges_iff_exists.trans ?_)
  rw [length]
  exact ⟨fun ⟨i, lt, eq⟩ => ⟨i, (step lt).symm.trans eq⟩,
    fun ⟨i, eq⟩ => ⟨i.val, i.val_lt, by rwa [step i.val_lt, ZMod.natCast_zmod_val]⟩⟩

/-- A closed route of `n` steps that leaves every city follows a cyclic order. -/
theorem exists_order [NeZero n] {p : ℕ → Fin n} (returns : p n = p 0) (visits : ∀ v, ∃ i < n, p i = v) :
    ∃ σ : ZMod n ≃ Fin n, ∀ i ≤ n, p i = σ i := by
  have bijective : Bijective fun i : ZMod n => p i.val := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun v => ?_, by simp⟩
    obtain ⟨i, lt, rfl⟩ := visits v
    exact ⟨i, congrArg p (ZMod.val_cast_of_lt lt)⟩
  refine ⟨.ofBijective _ bijective, fun i hi => ?_⟩
  obtain rfl | lt := hi.eq_or_lt
  · simp [returns]
  · exact congrArg p (ZMod.val_cast_of_lt lt).symm

/-- The Hamiltonian cycles of the complete graph are the tours. -/
theorem travelingSalesmanPolytope_eq (hn : 3 ≤ n) :
    travelingSalesmanPolytope n = polytope {T | ∃ σ, T = tour σ} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine congrArg polytope (Set.ext fun T => ⟨?_, ?_⟩)
  · rintro ⟨v, p, cycle, rfl⟩
    have length : p.length = m + 3 := by simpa using cycle.length_eq
    have returns : p.getVert (m + 3) = p.getVert 0 := by rw [p.getVert_of_length_le length.le, p.getVert_zero]
    refine (exists_order returns fun w => ?_).imp fun σ => edgeSet_eq_tour length
    obtain ⟨i, rfl, le⟩ := Walk.mem_support_iff_exists_getVert.1 (cycle.mem_support w)
    obtain rfl | lt := (le.trans_eq length).eq_or_lt
    exacts [⟨0, by omega, returns.symm⟩, ⟨i, lt, rfl⟩]
  · rintro ⟨σ, rfl⟩
    -- The cycle of `cycleGraph` counts downwards.
    let e : Fin (m + 3) ≃ Fin (m + 3) := (Equiv.neg (ZMod (m + 3))).trans σ
    let p := (cycleGraph.cycle m).map (⟨e, fun adj => e.injective.ne adj.ne⟩ : _ →g completeGraph _)
    have length : p.length = m + 3 := (Walk.length_map ..).trans cycleGraph.length_cycle
    refine ⟨_, p, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.2
      ⟨cycleGraph.isCycle_cycle.map e.injective, by simpa⟩, (edgeSet_eq_tour length fun i le => ?_).symm⟩
    rw [Walk.getVert_map, cycleGraph.getVert_cycle le]
    exact congrArg σ (show -((m + 3 - i : ℕ) : ZMod (m + 3)) = i by rw [Nat.cast_sub le, ZMod.natCast_self]; ring)

/-- A city has only two neighbors in a tour. -/
theorem exists_neighbors_in_tour (σ : ZMod n ≃ Fin n) (c : Fin n) :
    ∃ next previous, ∀ w, s(c, w) ∈ tour σ → w = next ∨ w = previous := by
  refine ⟨σ (σ.symm c + 1), σ (σ.symm c - 1), fun w ⟨i, hi⟩ => ?_⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hi <;> simp

/-- Disjoint paths lie on a common tour, which takes them one after the other and then visits the other cities. -/
theorem exists_tour_through [NeZero n] {J : Type} [Fintype J] {k : ℕ} (path : J × Fin (k + 1) → Fin n)
    (disjoint : Injective path) : ∃ σ, ∀ j (t : Fin k), s(path (j, t.castSucc), path (j, t.succ)) ∈ tour σ := by
  let position := ((Fintype.equivFin J).prodCongr (.refl (Fin (k + 1)))).trans finProdFinEquiv
  have fits (p) : (position p : ℕ) < n :=
    (position p).2.trans_le (by simpa using Fintype.card_le_of_injective path disjoint)
  have distinct : Injective fun p => ((position p : ℕ) : ZMod n) := fun p q h => position.injective <| Fin.ext <| by
    simpa only [ZMod.val_cast_of_lt (fits _)] using congrArg ZMod.val h
  let e : ZMod n ≃ Fin n := Fintype.equivFinOfCardEq (ZMod.card n)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair _ path (e.injective.comp distinct) disjoint
  refine ⟨e.trans π, fun j t => ⟨(position (j, t.castSucc) : ℕ), ?_⟩⟩
  have next : (position (j, t.succ) : ℕ) = position (j, t.castSucc) + 1 := Nat.add_right_comm ..
  simp [← hπ, next]

variable {l r : ℕ} {a b : Fin l → Fin n}

/-- If a tour joins the two cities of every vertex, then its edges among the cities `a v` form a matching. -/
theorem isMatching_of_tour (ha : Injective a) (apart : ∀ u v, a u ≠ b v) {σ : ZMod n ≃ Fin n}
    (joins : ∀ v, s(a v, b v) ∈ tour σ) : (completeGraph (Fin l)).IsMatching (Sym2.map a ⁻¹' tour σ) := by
  refine isMatching_iff.2 ⟨?_, fun e he f hf v ve vf => ?_⟩
  · -- A tour with a loop would have only one city.
    refine Sym2.ind fun u v ⟨i, hi⟩ => (mem_edgeSet _).2 ?_
    rintro rfl
    have loop : σ (i + 1) = σ i := by grind [Sym2.map_mk, Sym2.eq_iff]
    have : Subsingleton (ZMod n) := subsingleton_of_zero_eq_one (Eq.symm (by simpa using loop))
    exact apart u u (σ.symm.injective (Subsingleton.elim ..))
  · obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 ve
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 vf
    obtain ⟨next, previous, only⟩ := exists_neighbors_in_tour σ (a v)
    have := only (a u) he
    have := only (a w) hf
    have := only (b v) (joins v)
    rw [ha (show a u = a w by grind)]

/-- Every perfect matching arises so: its edge `uv` becomes the path `b u, a u, a v, b v`. -/
theorem exists_tour_of_pairing [NeZero n] (ha : Injective a) (hb : Injective b) (apart : ∀ u v, a u ≠ b v)
    {m : Fin l → Fin l} (hm : IsPairing (completeGraph (Fin l)) m) :
    ∃ σ, (∀ v, s(a v, b v) ∈ tour σ) ∧ Sym2.map a ⁻¹' tour σ = pairs m := by
  obtain ⟨σ, hσ⟩ := exists_tour_through (J := {v // v < m v}) (fun (v, t) => ![b v, a v, a (m v), b (m v)] t) <| by
    rintro ⟨⟨u, hu⟩, s⟩ ⟨⟨v, hv⟩, t⟩
    have := hm.involutive
    fin_cases s <;> fin_cases t <;> simp [ha.eq_iff, hb.eq_iff, apart, fun u v => (apart u v).symm] <;> grind
  have edges (v) : s(a v, b v) ∈ tour σ ∧ s(a v, a (m v)) ∈ tour σ := by
    obtain lt | gt := lt_or_gt_of_ne (hm.adj v).ne
    · exact ⟨Sym2.eq_swap ▸ hσ ⟨v, lt⟩ 0, hσ ⟨v, lt⟩ 1⟩
    · have path := hσ ⟨m v, by rwa [hm.involutive]⟩
      exact ⟨by simpa [hm.involutive] using path 2, Sym2.eq_swap ▸ by simpa [hm.involutive] using path 1⟩
  have matching := isMatching_iff.1 (isMatching_of_tour ha apart fun v => (edges v).1)
  refine ⟨σ, fun v => (edges v).1, Set.ext (Sym2.ind fun u v => Iff.trans ?_ hm.mem_pairs.symm)⟩
  exact ⟨fun h => Sym2.congr_right.1 (matching.2 s(u, m u) (edges u).2 _ h u (by simp) (by simp)),
    fun h => h ▸ (edges u).2⟩

/-- A face of `TSPₙ` projects onto `PM(K_l)` if `2l ≤ n`. -/
theorem HasFormulation.perfectMatching_of_tours (h : HasFormulation (travelingSalesmanPolytope n) r) (hn : 3 ≤ n)
    (fits : 2 * l ≤ n) : HasFormulation (perfectMatchingPolytope (completeGraph (Fin l))) r := by
  have : NeZero n := ⟨by omega⟩
  rw [travelingSalesmanPolytope_eq hn] at h
  obtain ⟨a, b, ha, hb, apart⟩ : ∃ a b : Fin l → Fin n, Injective a ∧ Injective b ∧ ∀ u v, a u ≠ b v :=
    ⟨fun v => ⟨v, by omega⟩, fun v => ⟨l + v, by omega⟩, by grind [Injective], by grind [Injective], by grind⟩
  have face := h.face (fun v => .proj s(a v, b v)) 1 fun T _ v => incidence_le_one T _
  simp only [LinearMap.proj_apply, incidence, Set.indicator_eq_one_iff_mem] at face
  refine (face.project (Sym2.map a)).perfectMatching_face ?_ fun M hM => ?_
  · rintro _ ⟨_, ⟨⟨σ, rfl⟩, joins⟩, rfl⟩
    exact isMatching_of_tour ha apart joins
  · obtain ⟨m, hm, rfl⟩ := exists_pairing hM
    obtain ⟨σ, joins, eq⟩ := exists_tour_of_pairing ha hb apart hm
    exact ⟨tour σ, ⟨⟨σ, rfl⟩, joins⟩, eq⟩

end MatchingSDP
