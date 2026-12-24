import MappingClasses.Tracing.Arcs

/-!
# The strands of an arc system on an edge

Exponentially many lifts of the arcs of a system may cross an edge, but they can be counted, and any one of them can be
found from its number. We compute the coordinates of the system, and follow the strand at that position to its ends.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- The lifts of the arcs in `A` that cross the chord from `x` to `y`, oriented so that they have `x` on their left. -/
def Triangulation.strands (T : Triangulation) (A : Set Chord) (x y : Cusp) : Set Chord :=
  {c | (∃ a ∈ A, T.SameArc a c ∨ T.SameArc a.swap c) ∧ Ccw x c.1 y ∧ Ccw y c.2 x}

/-- Of two strands that have `x` on their left, `c` is the one nearer to `x`. -/
def NearerStrand (x : Cusp) (c d : Chord) : Prop := Ccw x c.1 d.1 ∨ Ccw d.2 c.2 x

namespace Triangulation

open Strand

variable {T : Triangulation} {A : Set Chord} {L : List Chord} {c d : Chord} {x y : Cusp}

/-- The normal coordinates of an arc system, which is given by a list that may have repetitions. -/
def arcSystemCode (T : Triangulation) (L : List Chord) : SystemCode :=
  T.addCodes (L.map fun a => List.ofFn fun e => ⟨T.crossings a.1 a.2 e⟩)

theorem IsArcSystem.arcSystemCode_eq (h : T.IsArcSystem {a | a ∈ L}) :
    T.arcSystemCode L = T.strandCode (T.arcSides {a | a ∈ L}) := by
  have system {a} (ha : a ∈ L) := (h.isArc ha).isArcSystem
  have family (a) (ha : a ∈ L) := (system ha).isSideFamily (Set.finite_singleton a)
  rw [arcSystemCode, List.map_congr_left (g := fun a => T.strandCode (T.arcSides {a})) fun a ha => by
    simp only [strandCode, crossings_eq_ncard_across (h.ne a ha) (T.over_liftEdge _)]]
  refine (addCodes_eq _ L family ?_ fun a ha b hb eq x y edge s hs => ?_).trans (congrArg _ (Set.ext fun s => ?_))
  -- Two arcs with a common strand are the same.
  · rintro a ha b hb _ ⟨c, hc, rfl⟩ ⟨d, hd, eq⟩
    obtain rfl := eq_of_ofChord_eq ((system hb).lifted.ne hd) eq
    refine Set.image_mono ((system hb).lifted.arcs_subset (Set.singleton_subset_iff.2 ?_))
    obtain ⟨_, rfl, same | same⟩ := hc
    exacts [same.symm.mem_arcs hd, swap_mem_arcs (same.symm.mem_arcs hd)]
  -- Two arcs with the same coordinates have the same strands on an edge, since these are found from the coordinates.
  · have lt : position (T.arcSides {a}) s x y < (across (T.arcSides {a}) x y).ncard := by
      have := (family a ha).position_add_position_neg hs
      omega
    obtain ⟨-, mem, same⟩ := (system ha).strandEnds_spec (Set.finite_singleton a) edge lt rfl
    rw [← (family a ha).edgeLoad_eq edge, eq, (family b hb).edgeLoad_eq edge] at lt
    rw [← (family a ha).position_injOn x y mem hs same, eq]
    exact ((system hb).strandEnds_spec (Set.finite_singleton b) edge lt rfl).2.1.1
  · exact ⟨fun ⟨a, ha, c, ⟨_, rfl, same⟩, eq⟩ => ⟨c, ⟨_, ha, same⟩, eq⟩,
      fun ⟨c, ⟨a, ha, same⟩, eq⟩ => ⟨a, ha, c, ⟨a, rfl, same⟩, eq⟩⟩

theorem mem_strands_iff_across : c ∈ T.strands A x y ↔ c ∈ T.arcs A ∧ Strand.ofChord c ∈ across (T.arcSides A) x y :=
  and_congr_right fun hc => (by by_picture [] : Ccw x c.1 y ∧ Ccw y c.2 x ↔ Ccw c.1 c.2 x ∧ Ccw c.2 c.1 y).trans
    (ofChord_mem_across hc).symm

private theorem ncard_strands_sep {p : Chord → Prop} {q : (Cusp → ℤ) → Prop}
    (h : ∀ c ∈ T.strands A x y, p c ↔ q (Strand.ofChord c)) :
    {c ∈ T.strands A x y | p c}.ncard = {s ∈ across (T.arcSides A) x y | q s}.ncard := by
  refine Set.ncard_congr (fun c _ => Strand.ofChord c)
    (fun c hc => ⟨(mem_strands_iff_across.1 hc.1).2, (h c hc.1).1 hc.2⟩)
    (fun c _ hc _ => eq_of_ofChord_eq (by by_picture [hc.1.2])) fun s ⟨hs, holds⟩ => ?_
  obtain ⟨c, hc, rfl⟩ := hs.1
  have mem := mem_strands_iff_across.2 ⟨hc, hs⟩
  exact ⟨c, ⟨mem, (h c mem).2 holds⟩, rfl⟩

private theorem IsArcSystem.nearerStrand_iff_lt (h : T.IsArcSystem A) (hc : c ∈ T.strands A x y)
    (hd : d ∈ T.strands A x y) : NearerStrand x c d ↔ Strand.ofChord c < Strand.ofChord d := by
  have apart := h.lifted.not_linked (x := c.1) (y := c.2) (u := d.1) (v := d.2) hc.1 hd.1
  have ne := h.lifted.ne (x := c.1) (y := c.2) hc.1
  refine ⟨fun nearer => (ofChord_le ne (by by_picture [hc.2, hd.2, apart, nearer])).lt_of_ne fun eq => ?_,
    fun lt => by_contra fun farther => lt.not_ge (ofChord_le (h.lifted.ne hd.1) (by by_picture [hc.2, hd.2, farther]))⟩
  obtain rfl := eq_of_ofChord_eq ne eq
  by_picture [nearer]

end Triangulation

open Triangulation

theorem Triangulation.ncard_strands_eq_across (T : Triangulation) (A : Set Chord) (x y : Cusp) :
    (T.strands A x y).ncard = (Strand.across (T.arcSides A) x y).ncard := by
  simpa using ncard_strands_sep (T := T) (A := A) (x := x) (y := y) (p := fun _ => True) (q := fun _ => True)
    fun _ _ => .rfl

/-- One can find the `k`-th strand of an arc system on an edge, counting from `0` at the beginning of the edge. -/
theorem canFind_strand : CanFind
    (fun ((T, A, E, k) : Triangulation × List Chord × Chord × Binary ℕ) =>
      T.IsArcSystem {a | a ∈ A} ∧ Farey E.1 E.2 ∧ k.val < (T.strands {a | a ∈ A} E.1 E.2).ncard)
    fun (T, A, E, k) (c : Chord) => c ∈ T.strands {a | a ∈ A} E.1 E.2 ∧
      {d ∈ T.strands {a | a ∈ A} E.1 E.2 | NearerStrand E.1 d c}.ncard = k.val := by
  refine ⟨fun (T, A, E, k) => T.strandEnds (T.arcSystemCode A) E k.val,
    by polytime, fun (T, A, (x, y), k) ⟨h, edge, lt⟩ => ?_⟩
  dsimp only at edge lt ⊢
  rw [h.arcSystemCode_eq]
  generalize eq : T.strandEnds _ _ _ = c
  obtain ⟨hc, hs, position⟩ := h.strandEnds_spec A.finite_toSet edge (lt.trans_eq (ncard_strands_eq_across ..)) eq
  have mem := mem_strands_iff_across.2 ⟨hc, hs⟩
  refine ⟨mem, Eq.trans ?_ position⟩
  exact ncard_strands_sep (q := (· < Strand.ofChord c)) fun _ hd => h.nearerStrand_iff_lt hd mem

/-- The strands can be counted. -/
theorem canFind_ncard_strands : CanFind
    (fun ((T, A, E) : Triangulation × List Chord × Chord) => T.IsArcSystem {a | a ∈ A} ∧ Farey E.1 E.2)
    fun (T, A, E) (n : Binary ℕ) => n.val = (T.strands {a | a ∈ A} E.1 E.2).ncard := by
  refine ⟨fun (T, A, E) => ⟨T.edgeLoad (T.arcSystemCode A) (T.under E.1 E.2)⟩,
    by polytime, fun (T, A, E) ⟨h, edge⟩ => ?_⟩
  dsimp only
  rw [h.arcSystemCode_eq, (h.isSideFamily A.finite_toSet).edgeLoad_eq edge, ncard_strands_eq_across]

end MappingClasses
