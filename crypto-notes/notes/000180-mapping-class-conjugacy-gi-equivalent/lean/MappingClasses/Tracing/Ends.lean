import MappingClasses.Tracing.Follow
import MappingClasses.Tracing.Sides

/-!
# Finding a simple arc from its numbers of crossings

A strand of an arc cannot close up, so following it in both directions leads to its two ends. The numbers of crossings
do not tell the direction of the arc, nor which edge it is if it crosses nothing. So they give a short list of
candidates, one of which is the arc.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

open Strand

variable (T : Triangulation) (code : SystemCode)

/-- The two ends of the `k`-th strand on the edge `E`. -/
def strandEnds (E : Chord) (k : ℕ) : Chord :=
  let behind := T.follow code (E.2, E.1) (T.edgeLoad code (T.under E.1 E.2) - 1 - k)
  let ahead := T.follow code E k
  (apex behind.1 behind.2, apex ahead.1 ahead.2)

/-- Each edge, and the first strand on it in both directions. -/
def arcCandidates : List Chord := T.edges.flatMap fun E =>
  E :: if T.edgeLoad code (T.under E.1 E.2) = 0 then [] else [T.strandEnds code E 0, (T.strandEnds code E 0).swap]

section
variable {A : Type} {e : A → Tree} {T : A → Triangulation} {code : A → SystemCode}

@[ptime] theorem ptime_strandEnds {E : A → Chord} {k : A → ℕ} (hT : PTime e T) (hc : PTime e code) (hE : PTime e E)
    (hk : BTime e k) : PTime e fun a => (T a).strandEnds (code a) (E a) (k a) := by
  unfold strandEnds
  polytime

@[ptime] theorem ptime_arcCandidates (hT : PTime e T) (hc : PTime e code) :
    PTime e fun a => (T a).arcCandidates (code a) := by
  unfold arcCandidates
  polytime
end

variable {T} {A : Set Chord} {a c : Chord} {x y : Cusp}

/-- Following the strand of an arc leads to the edge that faces its end. -/
theorem IsArcSystem.apex_follow (h : T.IsArcSystem A) (finite : A.Finite) (edge : Farey x y)
    (hs : Strand.ofChord c ∈ across (T.arcSides A) x y) {E : Chord}
    (eq : T.follow (T.strandCode (T.arcSides A)) (x, y) (position (T.arcSides A) (Strand.ofChord c) x y) = E) :
    apex E.1 E.2 = c.2 := by
  have left := ofChord_eq_one.1 hs.2.1
  obtain ⟨last, beyond, stops | ⟨γ, hγ, keeps, ne, -⟩⟩ := (h.isSideFamily finite).follow_spec edge hs eq
  · by_picture [left, ofChord_eq_neg_one.1 hs.2.2, ofChord_eq_zero.1 stops, beyond, last.triangle.ccw]
  · have fixed : c = γ • c := eq_of_ofChord_eq left.ne₁₂ (funext fun z => by
      simpa using congrFun (keeps.trans (ofChord_comp (preservesOrder_of_mem hγ)).symm) (γ⁻¹ z))
    exact (ne (eq_one_of_mem_deck hγ left.ne₁₂ (congrArg Prod.fst fixed.symm) (congrArg Prod.snd fixed.symm))).elim

/-- The two cusps that are found are the ends of the `k`-th strand. -/
theorem IsArcSystem.strandEnds_spec (h : T.IsArcSystem A) (finite : A.Finite) (edge : Farey x y) {k : ℕ}
    (lt : k < (across (T.arcSides A) x y).ncard) (eq : T.strandEnds (T.strandCode (T.arcSides A)) (x, y) k = c) :
    c ∈ T.arcs A ∧ Strand.ofChord c ∈ across (T.arcSides A) x y ∧
      position (T.arcSides A) (Strand.ofChord c) x y = k := by
  have family := h.isSideFamily finite
  obtain ⟨_, hs, rfl⟩ := family.exists_position_eq lt
  obtain ⟨d, hd, rfl⟩ := hs.1
  suffices d = c from this ▸ ⟨hd, hs, rfl⟩
  refine (Prod.ext ?_ (h.apex_follow finite edge hs rfl)).symm.trans eq
  refine h.apex_follow (c := d.swap) finite edge.symm (by rwa [ofChord_swap, family.neg_mem_across]) (congrArg _ ?_)
  have := family.position_add_position_neg hs
  rw [ofChord_swap, family.edgeLoad_eq edge]
  omega

/-- All the candidates are simple arcs, and one of them is the given one. -/
theorem IsArc.arcCandidates_spec (h : T.IsArc a) {code : SystemCode}
    (eq : code = List.ofFn fun e => ⟨T.crossings a.1 a.2 e⟩) :
    (∀ c ∈ T.arcCandidates code, T.IsArc c) ∧ ∃ c ∈ T.arcCandidates code, T.SameArc a c := by
  obtain rfl : code = T.strandCode (T.arcSides {a}) := by
    simp only [eq, strandCode, crossings_eq_ncard_across h.ne (T.over_liftEdge _)]
  have family := h.isArcSystem.isSideFamily (Set.finite_singleton a)
  have edges {E : Chord} : E ∈ T.edges ↔ ∃ e : Fin T.size, T.edge e = E := by simp [edges, Fin.exists_iff]
  have first (e : Fin T.size)
      (ne : T.edgeLoad (T.strandCode (T.arcSides {a})) (T.under (T.edge e).1 (T.edge e).2) ≠ 0) :
      T.strandEnds (T.strandCode (T.arcSides {a})) (T.edge e) 0 ∈ T.arcs {a} :=
    (h.isArcSystem.strandEnds_spec (Set.finite_singleton a) (T.over_edge e).farey
      (family.edgeLoad_eq (T.over_edge e).farey ▸ Nat.pos_of_ne_zero ne) rfl).1
  simp only [arcCandidates, List.mem_flatMap, edges, exists_exists_eq_and]
  constructor
  · rintro c ⟨e, mem⟩
    obtain rfl | mem := List.mem_cons.1 mem
    · exact isArc_of_farey (T.over_edge e).farey
    split_ifs at mem with zero
    · cases mem
    have arc := h.isArcSystem.lifted.isArcSystem.isArc (first e zero)
    obtain rfl | mem := List.mem_cons.1 mem
    exacts [arc, List.mem_singleton.1 mem ▸ arc.swap]
  by_cases edge : Farey a.1 a.2
  · exact ⟨_, ⟨_, List.mem_cons_self⟩, (T.over_under edge).exists_deck (T.over_edge _)⟩
  obtain ⟨e, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := .univ) (f := T.crossings a.1 a.2)
    (by simp [sum_crossings, weight_eq_zero_iff, h.ne, edge])
  rw [crossings_eq_ncard_across h.ne (T.over_edge e), ← family.edgeLoad_eq (T.over_edge e).farey] at ne
  obtain ⟨_, rfl, same | same⟩ := first e ne
  exacts [⟨_, ⟨e, by simp [ne]⟩, same⟩, ⟨_, ⟨e, by simp [ne]⟩, same.swap⟩]

end Triangulation

end MappingClasses
