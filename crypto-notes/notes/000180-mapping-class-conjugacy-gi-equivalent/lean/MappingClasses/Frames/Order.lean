import MappingClasses.Tracing.Strands
import MappingClasses.Arcs.Systems

/-!
# The crossings of a chord, in order

The lifts of an arc system do not cross each other, so a chord meets them in a definite order. This file defines their
list. It can be exponentially long, and `Frames.Crossings` computes its length and any one of its entries.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

/-- The lifts of the arcs in `A` that one crosses on the way from `x` to `y`, in order, each oriented from right to
left. -/
def crossed (T : Triangulation) (A : Set Chord) (x y : Cusp) : List Chord :=
  Classical.epsilon fun L : List Chord => (∀ w, w ∈ L ↔ w ∈ T.strands A x y) ∧ L.Pairwise (NearerStrand x)

variable {T : Triangulation} {A : Set Chord} {x y : Cusp} {u v w : Chord}

theorem mem_strands_iff_mem_arcs : w ∈ T.strands A x y ↔ w ∈ T.arcs A ∧ Ccw x w.1 y ∧ Ccw y w.2 x := Iff.rfl

private theorem nearer_asymm (h : T.IsArcSystem A) (hv : v ∈ T.strands A x y) (hw : w ∈ T.strands A x y)
    (nearer : NearerStrand x v w) : ¬ NearerStrand x w v := by
  by_picture [hv.2, hw.2, h.lifted.not_linked (x := v.1) (y := v.2) (u := w.1) (v := w.2) hv.1 hw.1, nearer]

private theorem exists_sorted (h : T.IsArcSystem A) (x y : Cusp) :
    ∃ L : List Chord, (∀ w, w ∈ L ↔ w ∈ T.strands A x y) ∧ L.Pairwise (NearerStrand x) := by
  classical
  have finite : (T.strands A x y).Finite := (h.lifted.finite_linked x y).subset fun w hw => ⟨hw.1, .inl hw.2⟩
  have := finite.fintype
  let le (v w : T.strands A x y) : Bool := ¬ NearerStrand x w v
  have sorted := List.pairwise_mergeSort (le := le) (fun u v w uv vw => by
      simp only [le, decide_eq_true_eq, NearerStrand, not_or] at uv vw ⊢
      exact ⟨by by_picture [v.2.2.1, uv.1, vw.1], by by_picture [v.2.2.2, uv.2, vw.2]⟩)
    (fun v w => by simpa [le, imp_iff_not_or] using nearer_asymm h w.2 v.2) Finset.univ.toList
  have distinct := (List.mergeSort_perm _ le).nodup_iff.2 Finset.univ.nodup_toList
  refine ⟨(Finset.univ.toList.mergeSort le).map Subtype.val, by simp, List.pairwise_map.2 ?_⟩
  refine (sorted.and distinct).imp fun {v w} ⟨vw, ne⟩ => ?_
  simp only [le, decide_eq_true_eq, Ne, Subtype.ext_iff, Prod.ext_iff] at vw ne
  by_picture [v.2.2, w.2.2, vw, ne]

/-- The list contains exactly the lifts that are crossed. -/
theorem IsArcSystem.mem_crossed (h : T.IsArcSystem A) :
    w ∈ T.crossed A x y ↔ w ∈ T.arcs A ∧ Ccw x w.1 y ∧ Ccw y w.2 x :=
  (Classical.epsilon_spec (exists_sorted h x y)).1 w

/-- It is sorted by the distance from `x`. -/
theorem IsArcSystem.pairwise_crossed (h : T.IsArcSystem A) (x y : Cusp) : (T.crossed A x y).Pairwise (NearerStrand x) :=
  (Classical.epsilon_spec (exists_sorted h x y)).2

private theorem nodup_of_pairwise {L : List Chord} (h : L.Pairwise (NearerStrand x)) : L.Nodup :=
  h.imp <| by rintro v _ nearer rfl; by_picture [nearer]

theorem IsArcSystem.nodup_crossed (h : T.IsArcSystem A) (x y : Cusp) : (T.crossed A x y).Nodup :=
  nodup_of_pairwise (h.pairwise_crossed x y)

/-- These two properties determine the list. -/
theorem IsArcSystem.crossed_eq (h : T.IsArcSystem A) {L : List Chord} (mem : ∀ w, w ∈ L ↔ w ∈ T.strands A x y)
    (sorted : L.Pairwise (NearerStrand x)) : T.crossed A x y = L :=
  List.Perm.eq_of_pairwise (fun v w hv hw vw wv => (nearer_asymm h (h.mem_crossed.1 hv) ((mem w).1 hw) vw wv).elim)
    (h.pairwise_crossed x y) sorted <| (List.perm_ext_iff_of_nodup (h.nodup_crossed x y) (nodup_of_pairwise sorted)).2
      fun w => h.mem_crossed.trans (mem w).symm

private theorem ncard_mem {L : List Chord} (h : L.Nodup) : {w | w ∈ L}.ncard = L.length := by
  rw [← List.toFinset_card_of_nodup h, ← Set.ncard_coe_finset, List.coe_toFinset]

theorem IsArcSystem.length_crossed (h : T.IsArcSystem A) (x y : Cusp) :
    (T.crossed A x y).length = (T.strands A x y).ncard :=
  (ncard_mem (h.nodup_crossed x y)).symm.trans (congrArg _ (Set.ext fun _ => h.mem_crossed))

/-- The place of a strand in the list is the number of strands that are nearer. -/
theorem IsArcSystem.getElem?_crossed (h : T.IsArcSystem A) (hw : w ∈ T.strands A x y) :
    (T.crossed A x y)[{v ∈ T.strands A x y | NearerStrand x v w}.ncard]? = some w := by
  obtain ⟨L, L', eq⟩ := List.append_of_mem (h.mem_crossed.2 hw)
  have mem (v : Chord) : v ∈ T.strands A x y ↔ v ∈ L ∨ v = w ∨ v ∈ L' := by
    rw [← List.mem_cons, ← List.mem_append, ← eq]
    exact h.mem_crossed.symm
  obtain ⟨-, after, before⟩ := List.pairwise_append.1 (eq ▸ h.pairwise_crossed x y)
  have nearer : {v ∈ T.strands A x y | NearerStrand x v w} = {v | v ∈ L} := by
    refine Set.ext fun v =>
      ⟨fun ⟨hv, nearer⟩ => ((mem v).1 hv).resolve_right fun later => nearer_asymm h hv hw nearer ?_,
        fun hv => ⟨(mem v).2 (.inl hv), before v hv w List.mem_cons_self⟩⟩
    obtain rfl | later := later
    exacts [nearer, List.rel_of_pairwise_cons after later]
  rw [nearer, ncard_mem (List.nodup_append.1 (eq ▸ h.nodup_crossed x y)).1, eq]
  simp

/-- The list begins with the first crossing. -/
theorem IsArcSystem.head_crossed (h : T.IsArcSystem A) {b c : Cusp} (first : IsFirstCrossed (T.arcs A) x y b c) :
    (T.crossed A x y)[0]? = some (b, c) := by
  have none : {v ∈ T.strands A x y | NearerStrand x v (b, c)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun (p, q) ⟨hv, nearer⟩ => by
      by_picture [first.right, first.left, hv.2, nearer, first.misses_right hv.1, first.misses_left hv.1]
  simpa [none] using h.getElem?_crossed (w := (b, c)) ⟨first.mem, first.right, first.left⟩

end Triangulation

end MappingClasses
