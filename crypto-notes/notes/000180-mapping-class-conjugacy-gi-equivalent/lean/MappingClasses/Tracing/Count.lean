import MappingClasses.Tracing.Follow
import MappingClasses.Compute.Sequences
import MappingClasses.Arcs.Crossings

/-!
# Computing normal coordinates

The crossings of an arc with an edge are counted among the letters of its compressed cutting sequence. A system of arcs
or curves is given by a list that may have repetitions. Members with the same coordinates have the same strands on every
edge, so the coordinates of the system are the sum of the distinct vectors.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

variable {T : Triangulation} {a b : Cusp} {E : Chord}

open Classical in
/-- Each edge that the arc crosses is counted in the direction in which it lies over `e`. -/
theorem crossings_eq_ncard_edgesCrossed (e : Fin T.size) :
    T.crossings a b e = {E ∈ edgesCrossed a b | T.under E.1 E.2 = e ∨ T.under E.2 E.1 = e}.ncard := by
  refine Set.ncard_congr (fun E _ => if Ccw E.1 E.2 b then E else (E.2, E.1)) (fun E ⟨lies, linked⟩ => ?_)
    (fun E F hE hF eq => ?_) fun E ⟨⟨edge, behind, ahead⟩, under⟩ => ?_
  · split_ifs with left
    · exact ⟨⟨lies.farey, by by_picture [linked, left]⟩, .inl lies.under_eq⟩
    · exact ⟨⟨lies.farey.symm, by dsimp only; by_picture [linked, left]⟩, .inr lies.under_eq⟩
  · split_ifs at eq
    · exact eq
    · exact (T.rev_ne e (hF.1.rev.unique (eq ▸ hE.1 :))).elim
    · exact (T.rev_ne e (hE.1.rev.unique (eq ▸ hF.1 :))).elim
    · exact Prod.swap_injective eq
  have linked : Linked a b E.1 E.2 ∧ ¬ Ccw E.2 E.1 b := by by_picture [behind, ahead]
  obtain rfl | rfl := under
  exacts [⟨E, ⟨T.over_under edge, linked.1⟩, ite_eq_left ahead⟩,
    ⟨(E.2, E.1), ⟨T.over_under edge.symm, linked.1.swap_right⟩, ite_eq_right linked.2⟩]

theorem crossings_eq_countP (e : Fin T.size) :
    T.crossings a b e = (T.cuttingSequence a b).countP fun d => d = e.val ∨ d = (T.rev e).val := by
  have same {k} (lt : k < weight a b) : T.under (crossedEdge a b k).2 (crossedEdge a b k).1 = e ↔
      T.under (crossedEdge a b k).1 (crossedEdge a b k).2 = T.rev e := by
    rw [under_rev (crossedEdge_mem lt).1, ← T.rev.injective.eq_iff, T.rev_rev]
  rw [crossings_eq_ncard_edgesCrossed, Word.countP, toList_cuttingSequence, List.countP_map,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← Set.ncard_coe_finset]
  refine (Set.ncard_congr (fun k _ => crossedEdge a b k) (fun k hk => ?_) (fun k l hk hl eq => ?_) ?_).symm
  · simp [Fin.val_inj] at hk
    exact ⟨crossedEdge_mem hk.1, hk.2.imp_right (same hk.1).2⟩
  · simp at hk hl
    exact eq_of_crossedEdge_eq hk.1 hl.1 eq
  · rintro _ ⟨mem, under⟩
    obtain ⟨k, lt, rfl⟩ := mem_edgesCrossed_iff_crossedEdge.1 mem
    exact ⟨k, by simpa [Fin.val_inj, lt, same lt] using under, rfl⟩

section
variable {A : Type} {e : A → Tree} {T : A → Triangulation}

/-- The crossings of any arc with an edge can be counted, in binary. -/
@[ptime] theorem btime_crossings {a b : A → Cusp} {d : ∀ i, Fin (T i).size} (hT : PTime e T) (ha : PTime e a)
    (hb : PTime e b) (hd : PTime e d) : BTime e fun i => (T i).crossings (a i) (b i) (d i) := by
  simp only [crossings_eq_countP]
  polytime

/-- The sum of the distinct vectors in a list. -/
def addCodes (T : Triangulation) (L : List SystemCode) : SystemCode :=
  List.ofFn fun e => ⟨∑ c ∈ L.toFinset, T.edgeLoad c e⟩

@[ptime] theorem ptime_addCodes {L : A → List SystemCode} (hT : PTime e T) (hL : PTime e L) :
    PTime e fun a => (T a).addCodes (L a) := by
  unfold addCodes
  polytime
end

open Strand in
/-- This gives the coordinates of a union of families, if any two are equal or disjoint and each is determined by its
coordinates. -/
theorem addCodes_eq {β : Type} (F : β → Set (Cusp → ℤ)) (L : List β) (family : ∀ b ∈ L, T.IsSideFamily (F b))
    (meet : ∀ b ∈ L, ∀ c ∈ L, ∀ s ∈ F b, s ∈ F c → F b ⊆ F c)
    (determined : ∀ b ∈ L, ∀ c ∈ L, T.strandCode (F b) = T.strandCode (F c) → ∀ x y, Farey x y →
      across (F b) x y ⊆ F c) :
    T.addCodes (L.map fun b => T.strandCode (F b)) = T.strandCode {s | ∃ b ∈ L, s ∈ F b} := by
  refine congrArg List.ofFn (funext fun e => congrArg Binary.mk ?_)
  have load (b : β) : T.edgeLoad (T.strandCode (F b)) e = (across (F b) (T.liftEdge e).1 (T.liftEdge e).2).ncard := by
    simp [edgeLoad, strandCode]
  have edge := (T.over_liftEdge e).farey
  generalize (T.liftEdge e).1 = x, (T.liftEdge e).2 = y at load edge
  -- Sort the strands on the edge by the coordinates of their family.
  let part (c : SystemCode) := {s | ∃ b ∈ L, T.strandCode (F b) = c ∧ s ∈ across (F b) x y}
  have part_eq {b} (hb : b ∈ L) : part (T.strandCode (F b)) = across (F b) x y := Set.ext fun s =>
    ⟨fun ⟨c, hc, eq, hs⟩ => ⟨determined c hc b hb eq x y edge hs, hs.2⟩, fun hs => ⟨b, hb, rfl, hs⟩⟩
  have count : ∀ c ∈ (L.map fun b => T.strandCode (F b)).toFinset,
      (part c).Finite ∧ T.edgeLoad c e = (part c).ncard := by
    simp only [List.mem_toFinset, List.forall_mem_map]
    exact fun b hb => part_eq hb ▸ ⟨(family b hb).finite x y, load b⟩
  rw [Finset.sum_congr rfl fun c hc => (count c hc).2, ← finsum_mem_coe_finset,
    ← (Finset.finite_toSet _).ncard_biUnion fun c hc => (count c hc).1]
  · exact congrArg _ (Set.ext fun s => by simp only [part, across]; aesop)
  · refine fun _ _ _ _ ne => Set.disjoint_left.2 ?_
    rintro s ⟨b, hb, rfl, hs, -⟩ ⟨c, hc, rfl, hs', -⟩
    exact ne (congrArg _ ((meet b hb c hc s hs hs').antisymm (meet c hc b hb s hs' hs)))

end Triangulation

end MappingClasses
