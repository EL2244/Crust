import MappingClasses.Frames.Segments
import MappingClasses.Frames.Order
import MappingClasses.Compute.Cusps
import MappingClasses.Cover.Deck

/-!
# Completing an arc system to a triangulation

We compute the edges of the combed triangulation (`comb`). An edge of the old one may have exponentially many segments,
but each that gives a new arc is parallel to one whose walls part in the next triangle. These few segments are found by
binary search.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Combing

variable {T : Triangulation} {A : Set Chord} {γ : Perm Cusp} {u v w : Chord} {x y z : Cusp}

/-! ## The walls of an arc system -/

open Classical in
/-- The preferred end of a lift of an arc. Any rule that chooses one of the two directions of each arc will do, and we
compare the standard lifts that `tidyArc` gives them. -/
def home (T : Triangulation) (w : Chord) : Cusp :=
  let a := T.tidyArc w
  let b := T.tidyArc (w.2, w.1)
  if a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2 then w.1 else w.2

@[polytime] theorem polyTime_home : PolyTime fun p : Triangulation × Chord => home p.1 p.2 := by polytime

theorem home_smul (hγ : γ ∈ T.deck) (w : Chord) : home T (γ • w) = γ (home T w) := by
  have h₁ := (T.sameArc_smul hγ w).tidyArc_eq
  have h₂ := (T.sameArc_smul hγ (w.2, w.1)).tidyArc_eq
  simp only [smul_chord] at h₁ h₂
  simp only [home, smul_chord, ← h₁, ← h₂, apply_ite γ]

theorem home_swap (h : T.IsArc w) : home T (w.2, w.1) = home T w := by
  have ne : T.tidyArc w ≠ T.tidyArc (w.2, w.1) := fun eq =>
    T.not_sameArc_swap h.ne (h.sameArc_tidyArc.trans (eq ▸ h.swap.sameArc_tidyArc.symm))
  rw [Ne, Prod.ext_iff] at ne
  simp only [home]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | exact False.elim (by by_picture [ne, h₁, h₂])

/-- The lifts of an arc system, as walls. -/
def wallsOf (h : T.IsArcSystem A) : Walls where
  set := {w | w.1 = w.2 ∨ w ∈ T.arcs A}
  home := home T
  self_mem _ := .inl rfl
  swap_mem hw := hw.imp Eq.symm Triangulation.swap_mem_arcs
  not_linked hu hw linked :=
    h.lifted.not_linked (hu.resolve_left linked.ne_left) (hw.resolve_left linked.ne_right) linked
  finite x y := (h.lifted.finite_linked x y).subset fun _ hw => ⟨hw.1.resolve_left hw.2.ne_right, hw.2⟩
  hasEnd_home w := by
    simp only [home, HasEnd]
    split <;> simp
  home_swap := by
    rintro ⟨p, q⟩ (⟨⟨⟩⟩ | hw)
    exacts [rfl, home_swap (h.lifted.isArcSystem.isArc hw)]

theorem Walls.Segment.smul {h : T.IsArcSystem A} (segment : (wallsOf h).Segment x y u v) (hγ : γ ∈ T.deck) :
    (wallsOf h).Segment (γ x) (γ y) (γ • u) (γ • v) := by
  have order := T.preservesOrder_of_mem hγ
  have mem {γ : Perm Cusp} (hγ : γ ∈ T.deck) {w : Chord} (hw : w ∈ (wallsOf h).set) : γ • w ∈ (wallsOf h).set :=
    Or.imp (congrArg γ) (T.sameArc_smul hγ w).mem_arcs hw
  refine ⟨⟨mem hγ segment.left, mem hγ segment.right, (separate_smul order).2 segment.separate, fun w hw' hu hv => ?_⟩,
    segment.farey.map (T.deck_le_modular hγ), (hides_smul order).2 segment.start, (hides_smul order).2 segment.finish⟩
  obtain ⟨w, hw, rfl⟩ : ∃ w' ∈ (wallsOf h).set, γ • w' = w := ⟨_, mem (inv_mem hγ) hw', smul_inv_smul γ w⟩
  exact (segment.empty w hw ((within_smul order).1 hu) ((within_smul order).1 hv)).imp (congrArg (γ • ·))
    (congrArg (γ • ·))

/-! ## The algorithm -/

/-- The `k`-th wall on the way along the edge `E`: first its initial cusp, then the strands, and then its final cusp. -/
def stop (T : Triangulation) (A : List Chord) (E : Chord) (k : ℕ) : Chord :=
  if k = 0 then (E.1, E.1)
  else if k ≤ (canFind_ncard_strands.run (T, A, E)).val then canFind_strand.run (T, A, E, ⟨k - 1⟩) else (E.2, E.2)

@[ptime] theorem ptime_stop {α : Type} {e : α → Tree} {T : α → Triangulation} {A : α → List Chord} {E : α → Chord}
    {k : α → ℕ} (hT : PTime e T) (hA : PTime e A) (hE : PTime e E) (hk : BTime e k) :
    PTime e fun a => stop (T a) (A a) (E a) (k a) := by
  unfold stop
  polytime

/-- Some slid segments of an edge. They begin at the last wall that does not hide the third corner of the triangle on
its left, or at most `T.size` walls earlier. -/
def slidSegments (T : Triangulation) (A : List Chord) (E : Chord) : List Chord :=
  let n := (canFind_ncard_strands.run (T, A, E)).val
  let last := bisect (fun k => k ≤ n ∧ ¬ Hides ((stop T A E k).2, (stop T A E k).1) (apex E.1 E.2)) (n + 1)
  (List.range (T.size + 1)).map fun j =>
    (home T ((stop T A E (last - j)).2, (stop T A E (last - j)).1), home T (stop T A E (last - j + 1)))

open Classical in
/-- The edges of the combed triangulation. -/
def comb (T : Triangulation) (A : List Chord) : List Chord :=
  A ++ (T.edges.flatMap (slidSegments T A)).filter fun c => c.1 ≠ c.2

@[polytime] theorem polyTime_comb : PolyTime fun p : Triangulation × List Chord => comb p.1 p.2 := by polytime

section
variable {A : List Chord} {E c : Chord} (h : T.IsArcSystem {a | a ∈ A})

theorem enumerates_stop (edge : Farey E.1 E.2) :
    (wallsOf h).Enumerates E.1 E.2 (canFind_ncard_strands.run (T, A, E)).val (stop T A E) := by
  have count := canFind_ncard_strands.spec (T, A, E) ⟨h, edge⟩
  dsimp only at count
  rw [← h.length_crossed] at count
  have eq {k : ℕ} (lt : k < (T.crossed {a | a ∈ A} E.1 E.2).length) :
      stop T A E (k + 1) = (T.crossed {a | a ∈ A} E.1 E.2)[k] := by
    obtain ⟨mem, rank⟩ := canFind_strand.spec (T, A, E, ⟨k⟩) ⟨h, edge, h.length_crossed .. ▸ lt⟩
    have := h.getElem?_crossed mem
    rw [rank, List.getElem?_eq_getElem lt] at this
    rw [stop, ite_eq_right (by omega), ite_eq_left (by omega)]
    exact (Option.some.inj this).symm
  have mem {k : ℕ} (lt : k < (T.crossed {a | a ∈ A} E.1 E.2).length) :=
    h.mem_crossed.1 (eq lt ▸ List.getElem_mem lt : stop T A E (k + 1) ∈ _)
  refine ⟨edge, rfl, by simp [stop], fun k lt => .inr (mem (count ▸ lt)).1, fun k lt => (mem (count ▸ lt)).2,
    fun j lt i ij => ?_, fun w hw across => ?_⟩
  · rw [eq (k := i) (by omega), eq (k := j) (by omega)]
    exact List.pairwise_iff_getElem.1 (h.pairwise_crossed E.1 E.2) i j _ _ ij
  · obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem (h.mem_crossed.2 ⟨hw.resolve_left (by by_picture [across]), across⟩)
    exact ⟨k, count ▸ lt, eq lt⟩

theorem slid_of_mem (edge : Farey E.1 E.2) (mem : c ∈ slidSegments T A E) : (wallsOf h).Slid c := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 mem
  refine ⟨_, _, _, _, (enumerates_stop h edge).segment ((Nat.sub_le ..).trans ?_), rfl⟩
  refine Nat.le_of_lt_succ (bisect_spec ⟨Nat.zero_le _, ?_⟩ fun h => by omega).1
  rw [(enumerates_stop h edge).first]
  by_picture [edge.triangle.ccw]

/-- Two lifts of an oriented arc cannot end in the same corner of the same triangle. -/
theorem eq_of_sameArc (triangle : FareyTriangle x y z) (hu : Ccw x u.1 y) (hv : Ccw x v.1 y) (uz : u.2 = z)
    (vz : v.2 = z) (same : T.SameArc u v) : u = v := by
  obtain ⟨γ, hγ, start, finish⟩ := same
  rw [uz, vz] at finish
  have image := finish ▸ triangle.map (T.deck_le_modular hγ)
  have inside := start ▸ T.preservesOrder_of_mem hγ hu
  obtain rfl : γ = 1 := T.eq_one_of_mem_deck hγ triangle.ccw.ne₁₃ (by
    by_picture [triangle.ccw, hv, triangle.farey.not_linked image.rotate.farey,
      triangle.farey.not_linked image.rotate.rotate.farey, image.ccw, inside,
      image.farey.not_linked triangle.rotate.rotate.farey]) finish
  exact Prod.ext start (uz.trans vz.symm)

/-- Every slid segment that is not a wall is on the list, up to a deck transformation. -/
theorem exists_mem_of_slid (slid : (wallsOf h).Slid c) (new : c ∉ (wallsOf h).set) :
    ∃ γ ∈ T.deck, γ • c ∈ T.edges.flatMap (slidSegments T A) := by
  obtain ⟨x, y, u, v, segment, rfl⟩ := slid
  -- Follow the two walls until they part, and move the edge at which they do so to one of the chosen lifts.
  obtain ⟨x, y, segment, before, after⟩ :=
    segment.exists_last (segment.not_hasEnd new) (segment.symm.not_hasEnd (mt (wallsOf h).swap_mem new))
  obtain ⟨E, mem, lies⟩ : ∃ E ∈ T.edges, T.Over E.1 E.2 (T.under x y) :=
    ⟨_, List.mem_map_of_mem (List.mem_range.2 (T.under x y).2), T.over_edge _⟩
  obtain ⟨γ, hγ, hx, hy⟩ := (T.over_under segment.farey).exists_deck lies
  have image : γ • ((wallsOf h).home u, (wallsOf h).home v) = (home T (γ • u), home T (γ • v)) := by
    rw [home_smul hγ, home_smul hγ]
    rfl
  rw [← hides_smul (T.preservesOrder_of_mem hγ), ← modular.apex_apply (T.deck_le_modular hγ) segment.farey, hx, hy]
    at before after
  have list := enumerates_stop h lies.farey
  have triangle := lies.farey.triangle
  obtain ⟨k, hk, hu, hv⟩ := list.exists_index (hx ▸ hy ▸ segment.smul hγ) fun old =>
    new <| (show γ • _ ∈ (wallsOf h).set from image ▸ old).imp (γ.injective ·) (T.sameArc_smul hγ _).symm.mem_arcs
  refine ⟨γ, hγ, List.mem_flatMap.2 ⟨E, mem, ?_⟩⟩
  rw [image, slidSegments]
  generalize (canFind_ncard_strands.run (T, A, E)).val = n at *
  obtain ⟨-, good, bad⟩ := bisect_spec (N := n + 1)
    (p := fun k => k ≤ n ∧ ¬ Hides ((stop T A E k).2, (stop T A E k).1) (apex E.1 E.2))
    ⟨n.zero_le, by rw [list.first]; by_picture [triangle.ccw]⟩ fun h => by omega
  generalize bisect _ _ = last at *
  obtain ⟨le, ends⟩ := list.ends_at triangle.ccw good bad hk (hu ▸ before) (hv ▸ after)
  -- The walls from there to the one that the search finds all end in one corner. They lie over different oriented arcs,
  -- so there are few of them.
  have few : last - k ≤ T.size := not_lt.1 fun many => by
    have across (i : ℕ) (le : i ≤ T.size) := list.across (k + i) (by omega)
    obtain ⟨i, j, ij, hj, same⟩ := h.lifted.isArcSystem.exists_sameArc (fun i => stop T A E (k + i + 1))
      fun i le => (list.mem _ (by omega)).resolve_left (by by_picture [across i le])
    exact (list.separate (i := k + i + 1) (j := k + j + 1) (by omega) (by omega)).2 <| Prod.ext_iff.1 <|
      eq_of_sameArc triangle (across i (by omega)).1 (across j hj).1 (ends _ (by omega) (by omega))
        (ends _ (by omega) (by omega)) same
  exact List.mem_map.2 ⟨last - k, List.mem_range.2 (by omega), by rw [Nat.sub_sub_self le, hu, hv]⟩

include h

/-- The combed system consists of the given arcs and the slid segments. -/
theorem mem_arcs_comb : c ∈ T.arcs {a | a ∈ comb T A} ↔ c ∈ T.arcs {a | a ∈ A} ∨ c.1 ≠ c.2 ∧ (wallsOf h).Slid c := by
  have move {c c' : Chord} (same : T.SameArc c c') : (wallsOf h).Slid c → (wallsOf h).Slid c' := by
    obtain ⟨γ, hγ, rfl⟩ := T.sameArc_iff.1 same
    rintro ⟨x, y, u, v, segment, rfl⟩
    exact ⟨_, _, _, _, segment.smul hγ, Prod.ext (home_smul hγ u).symm (home_smul hγ v).symm⟩
  constructor
  · rintro ⟨a, mem, same⟩
    refine (List.mem_append.1 mem).imp (fun mem => ⟨a, mem, same⟩) fun mem => ?_
    simp only [List.mem_filter, List.mem_flatMap, Triangulation.edges, List.mem_map, List.mem_range,
      decide_eq_true_eq] at mem
    obtain ⟨⟨_, ⟨i, lt, rfl⟩, mem⟩, ne⟩ := mem
    have slid := slid_of_mem h (T.over_edge ⟨i, lt⟩).farey mem
    refine same.elim (fun same => ⟨same.ne ne, move same slid⟩) fun same => ⟨same.ne (Ne.symm ne), move same ?_⟩
    obtain ⟨x, y, u, v, segment, rfl⟩ := slid
    exact ⟨y, x, v, u, segment.symm, rfl⟩
  · intro mem
    by_cases old : c ∈ T.arcs {a | a ∈ A}
    · exact Triangulation.arcs_mono (fun _ => List.mem_append_left _) old
    obtain ⟨ne, slid⟩ := mem.resolve_left old
    obtain ⟨γ, hγ, mem⟩ := exists_mem_of_slid h slid (not_or.2 ⟨ne, old⟩)
    have same := T.sameArc_smul hγ c
    exact ⟨γ • c, List.mem_append_right _ (List.mem_filter.2 ⟨mem, decide_eq_true (same.ne ne)⟩), .inl same.symm⟩

/-- The combed system is an arc system. -/
theorem isArcSystem_comb : T.IsArcSystem {a | a ∈ comb T A} := by
  refine ⟨fun a ha => ((mem_arcs_comb h).1 (T.subset_arcs ha)).elim (h.lifted.ne ·) And.left,
    fun a ha => T.forall_apart_iff.2 fun b hb => ?_⟩
  obtain ha | ⟨-, ha⟩ := (mem_arcs_comb h).1 (T.subset_arcs ha) <;> obtain hb | ⟨-, hb⟩ := (mem_arcs_comb h).1 hb
  exacts [h.lifted.not_linked ha hb, mt Linked.symm (hb.avoids a (.inr ha)), ha.avoids b (.inr hb), ha.not_linked hb]

/-- The combed system is maximal. -/
theorem mem_arcs_comb_of_misses (ne : x ≠ y) (misses : Misses (T.arcs {a | a ∈ comb T A}) x y) :
    (x, y) ∈ T.arcs {a | a ∈ comb T A} :=
  (mem_arcs_comb h).2 <| or_iff_not_imp_left.2 fun new => ⟨ne, Walls.slid_of_avoids
    (fun _ hw linked => misses ((mem_arcs_comb h).2 (.inl (hw.resolve_left linked.ne_right))) linked)
    (not_or.2 ⟨ne, new⟩) fun _ slid linked => misses ((mem_arcs_comb h).2 (.inr ⟨linked.ne_right, slid⟩)) linked⟩

end

end Combing

end MappingClasses
