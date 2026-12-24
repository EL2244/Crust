import MappingClasses.Closed.Singular.Stabilization
import MappingClasses.Closed.Singular.Spun
import MappingClasses.Closed.Singular.Powers
import MappingClasses.Closed.Words.Median
import MappingClasses.Closed.Words.Homotopy

/-!
# Listing the principal lifts

This takes the place of Proposition 8.12. Apply the given lift `g` to the corners of a tile `j` times and `j + 1` times,
and find the two medians. If a push `P` takes the second back to the first, then `P * g` is a lift of the same class
under which the median stands still for one step. We list these lifts for all orbits of tiles and all small `j`.

Any other lift gives the same medians up to pushes, and under a principal lift the median does stand still
(`Stabilization`). So the list contains every principal lift, up to conjugation by a push. Unlike the paper's list, it
may contain lifts that fix no singular point. They do no harm, since we test the final answers.
-/

noncomputable section

namespace MappingClasses.Singular

open Complexity Equiv Triangulation

/-- The push that takes the base point to the median of the `j`-th image of a tile, or more exactly to the first vertex
of the triangle from which that median was spun. The corners of the tile are given as arcs. -/
def place (T : Triangulation) (g : Lift) (tile : Chord × Chord × Chord) (j : ℕ) : Lift :=
  let image (a : Chord) : Chord := ((T.power g j).1 a.1, (T.power g j).1 a.2)
  canFind_place.run (T, baseEdge, image tile.1, image tile.2.1, image tile.2.2)

/-- The guesses for a lift of the class of `g` under which a median stands still. `place` promises nothing when the
image of a corner is a corner, so we check that `P` is a push. -/
def candidates (T : Triangulation) (g : Lift) : List Lift :=
  (((canFind_tiles.run (T, baseEdge)).flatMap fun tile => (List.range (18 * (T.size + 1) + 2)).map fun j =>
    place T g tile j * (place T g tile (j + 1))⁻¹).filter fun P =>
      open Classical in decide (IsLift T T P.1) && canFind_mem_pi.run (T, P)).map (· * g)

@[polytime] theorem polyTime_candidates : PolyTime fun a : Triangulation × Lift => candidates a.1 a.2 := by polytime

variable {T : Triangulation} [closed : T.IsClosed] {f φ : Lift} {p : Perm T.Circle} {k : ℕ}

/-- Every candidate is a lift of the right class. -/
theorem isLift_of_mem_candidates (hf : IsLift T T f.1) (h : φ ∈ candidates T (f ^ k)) :
    IsLift T T φ.1 ∧ ∃ p ∈ T.pi, T.act φ.1 = p * T.act f.1 ^ k := by
  obtain ⟨P, mem, rfl⟩ := List.mem_map.1 h
  obtain ⟨hP, push⟩ := Bool.and_eq_true_iff.1 (List.mem_filter.1 mem).2
  simp only [decide_eq_true_eq] at hP
  exact ⟨hP.mul (hf.pow k), _, (canFind_mem_pi.spec (T, P) ⟨closed, hP⟩).1 push, act_pow hf k ▸ act_mul hP (hf.pow k)⟩

/-- `place` finds the median, provided that none of the three images is a corner of the tiling. -/
private theorem place_spec {g : Lift} {u v w : Chord} {a b c : T.Circle} {j : ℕ} (hg : IsLift T T g.1)
    (arcs : ∀ e ∈ [u, v, w], T.IsArc e ∧ (T.act g.1 ^ j) (T.point e) ∉ (T.point baseEdge).walls)
    (ccw : Ccw (T.point u) (T.point v) (T.point w)) (site : T.TileAt baseEdge p a b c)
    (median : IsMedian (spun T baseEdge) ((T.act g.1 ^ j) (T.point u)) ((T.act g.1 ^ j) (T.point v))
      ((T.act g.1 ^ j) (T.point w)) a b c) :
    IsLift T T (place T g (u, v, w) j).1 ∧ T.act (place T g (u, v, w) j).1 = p := by
  have t := isTiling_spun (T := T) farey_baseEdge
  have lift := hg.pow j
  let image (e : Chord) : Chord := ((g.1 ^ j) e.1, (g.1 ^ j) e.2)
  have point {e : Chord} (he : T.IsArc e) : T.point (image e) = (T.act g.1 ^ j) (T.point e) :=
    (act_point lift he).symm.trans (by rw [act_pow hg])
  have strict {x y a b c : T.Circle} (hx : x ∉ (T.point baseEdge).walls) (tile : spun T baseEdge a b c)
      (on : OnArc x y a) : Ccw x a y :=
    on.resolve_left fun eq => hx (eq ▸ mem_walls_of_corner farey_baseEdge ⟨_, _, tile⟩)
  simp only [List.forall_mem_cons] at arcs
  obtain ⟨hu, hv, hw, -⟩ := arcs
  have spec := canFind_place.spec (T, baseEdge, image u, image v, image w)
  rw [show canFind_place.run (T, baseEdge, image u, image v, image w) = place T g (u, v, w) j by
    rw [place, hg.power_eq]; rfl] at spec
  simp only [List.forall_mem_cons, point hu.1, point hv.1, point hw.1] at spec
  exact spec ⟨closed, farey_baseEdge, ⟨⟨hu.1.map lift, hu.2⟩, ⟨hv.1.map lift, hv.2⟩, ⟨hw.1.map lift, hw.2⟩, nofun⟩,
    (preservesOrder_of_mem_mod (act_mem_mod hg)).pow j ccw⟩ _ _ _ _ site (strict hu.2 median.tile median.fst)
    (strict hv.2 (t.rotate median.tile) median.snd) (strict hw.2 (t.rotate (t.rotate median.tile)) median.trd)

/-- **Every principal lift of `f ^ k` is listed,** up to conjugation by a push, unless the curve about which we have
spun has a finite orbit. -/
theorem exists_mem_candidates (hf : IsLift T T f.1) (infinite : ¬ T.ClosedFiniteOrbit f.1 (T.point baseEdge))
    (pos : 0 < k) (hp : p ∈ T.pi) (principal : IsPrincipal (p * T.act f.1 ^ k)) :
    ∃ φ ∈ candidates T (f ^ k), ∃ q ∈ T.pi, T.act φ.1 = q * (p * T.act f.1 ^ k) * q⁻¹ := by
  have t := isTiling_spun (T := T) farey_baseEdge
  have hg := pow_mem (act_mem_mod hf) k
  have hψ := mul_mem (pi_le_mod hp) hg
  have powers := exists_pi_mul_pow hg hp
  generalize p * T.act f.1 ^ k = ψ at principal hψ powers ⊢
  -- No lift of a positive power takes a corner to a corner.
  have leaves {x : T.Circle} (corner : Corner (spun T baseEdge) x) {δ : Perm T.Circle} (hδ : δ ∈ T.pi) {j : ℕ}
      (h : 0 < j) : δ ((ψ ^ j) x) ∉ (T.point baseEdge).walls := fun mem => by
    obtain ⟨q, hq, eq⟩ := powers j
    rw [eq, ← pow_mul] at mem
    exact infinite (closedFiniteOrbit_of_apply_mem_walls hf (Nat.mul_pos pos h) (mul_mem hδ hq)
      (mem_walls_of_corner farey_baseEdge corner) mem)
  -- So the median of some tile settles. We have listed the translate of that tile by some `q`.
  obtain ⟨j, hj, x, y, z, a, b, c, tile, median, median'⟩ := principal.exists_settles t (preservesOrder_of_mem_mod hψ)
    (fun z corner fixed => leaves corner (one_mem _) Nat.one_pos
      (by rw [pow_one, fixed]; exact mem_walls_of_corner farey_baseEdge corner))
    fun γ hγ n => conj_mem_pi (zpow_mem hψ n) hγ
  rw [Finset.mem_Ioc] at hj
  obtain ⟨⟨u, v, w⟩, listed, q, hq, ⟨hu, hv, hw⟩, eu, ev, ew⟩ :=
    canFind_tiles.spec (T, baseEdge) ⟨closed, farey_baseEdge⟩ _ x y z tile.choose_spec
  dsimp only at eu ev ew
  obtain ⟨p₀, site⟩ := median.tile
  -- The images that we compute differ from those under the principal lift by the pushes `δ j`.
  let δ (j : ℕ) := (T.act f.1 ^ k) ^ j * q * (ψ ^ j)⁻¹
  have hδ (j : ℕ) : δ j ∈ T.pi := by
    obtain ⟨r, hr, eq⟩ := powers j
    simpa [δ, eq, mul_assoc] using mul_mem (conj_mem_pi (pow_mem hg j) hq) (inv_mem hr)
  have image (j : ℕ) (x : T.Circle) : (T.act (f ^ k).1 ^ j) (q x) = δ j ((ψ ^ j) x) := by simp [act_pow hf, δ]
  have placed {j : ℕ} (h : 0 < j) (median : IsMedian (spun T baseEdge) ((ψ ^ j) x) ((ψ ^ j) y) ((ψ ^ j) z) a b c) :
      IsLift T T (place T (f ^ k) (u, v, w) j).1 ∧ T.act (place T (f ^ k) (u, v, w) j).1 = δ j * p₀ := by
    refine place_spec (g := f ^ k) (hf.pow k) ?_ ?_ (site.map (isArc_of_farey farey_baseEdge) (hδ j)) ?_ <;>
      simp only [List.forall_mem_cons, eu, ev, ew, image]
    · exact ⟨⟨hu, leaves ⟨_, _, tile⟩ (hδ j) h⟩, ⟨hv, leaves ⟨_, _, t.rotate tile⟩ (hδ j) h⟩,
        ⟨hw, leaves ⟨_, _, t.rotate (t.rotate tile)⟩ (hδ j) h⟩, nofun⟩
    · exact t.ccw (t.map hq tile)
    · exact t.map_median (hδ j) median
  -- Hence the candidate for this tile and this `j` is the conjugate of the principal lift by `δ j`.
  obtain ⟨lift, eq⟩ := placed hj.1 median
  obtain ⟨lift', eq'⟩ := placed j.succ_pos median'
  have hP := lift.mul lift'.inv
  have act : T.act ((place T (f ^ k) (u, v, w) j).1 * (place T (f ^ k) (u, v, w) (j + 1)).1⁻¹) =
      δ j * (δ (j + 1))⁻¹ := by
    simp [act_mul lift lift'.inv, act_inv lift', eq, eq', mul_assoc]
  refine ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, listed,
    List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hj.2))⟩, ?_⟩), δ j, hδ j, (act_mul hP (hf.pow k)).trans ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hP, (canFind_mem_pi.spec (T, _) ⟨closed, hP⟩).2 (act.symm ▸ mul_mem (hδ j) (inv_mem (hδ _)) :)⟩
  · rw [act, act_pow hf]
    simp [δ, pow_succ', mul_assoc]

end MappingClasses.Singular
