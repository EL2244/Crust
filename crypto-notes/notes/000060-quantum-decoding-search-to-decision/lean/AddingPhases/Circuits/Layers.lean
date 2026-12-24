import AddingPhases.Definitions.Circuits

/-!
# Scheduling gates in layers

Depths add in sequence, do not add on disjoint qubits, and do not change when a circuit is run backwards.
-/

namespace AddingPhases
open Function

variable {N N' ι κ : Type} {kind : N → OracleKind} {kind' : N' → OracleKind} {C D : List (Gate kind ι)} {d e : ℕ}

/-- The two gates share a qubit. -/
def Gate.Overlaps (g h : Gate kind ι) : Prop := (g.qubits ∩ h.qubits).Nonempty

theorem Gate.Overlaps.symm {g h : Gate kind ι} : g.Overlaps h → h.Overlaps g := fun ⟨q, hg, hh⟩ => ⟨q, hh, hg⟩

/-- A schedule, as the list of the gates with their starting times. -/
theorem fitsInLayers_iff : FitsInLayers C d ↔ ∃ S : List (Gate kind ι × ℕ), S.map Prod.fst = C ∧
    (∀ p ∈ S, p.2 + p.1.layers ≤ d) ∧ S.Pairwise fun p q => p.1.Overlaps q.1 → p.2 + p.1.layers ≤ q.2 := by
  constructor
  · rintro ⟨start, ends, h⟩
    exact ⟨List.ofFn fun i => (C.get i, start i), by simp [comp_def], List.forall_mem_ofFn_iff.2 ends, List.pairwise_ofFn.2 h⟩
  · rintro ⟨S, rfl, ends, h⟩
    have bound (i : Fin (S.map Prod.fst).length) : i.val < S.length := i.2.trans_eq (List.length_map _)
    have get (i : Fin (S.map Prod.fst).length) : (S.map Prod.fst).get i = (S[i.val]'(bound i)).1 := List.getElem_map ..
    refine ⟨fun i => (S[i.val]'(bound i)).2, fun i => ?_, fun i j hij => ?_⟩
    · rw [get]; exact ends _ (List.getElem_mem _)
    · rw [get, get]; exact List.pairwise_iff_getElem.1 h i j (bound i) (bound j) hij

namespace FitsInLayers

theorem nil : FitsInLayers ([] : List (Gate kind ι)) d := fitsInLayers_iff.2 ⟨[], by simp⟩

theorem single (g : Gate kind ι) : FitsInLayers [g] g.layers := fitsInLayers_iff.2 ⟨[(g, 0)], by simp⟩

theorem mono (h : FitsInLayers C d) (le : d ≤ e) : FitsInLayers C e :=
  h.imp fun _ h => ⟨fun i => (h.1 i).trans le, h.2⟩

theorem map (h : FitsInLayers C d) {f : Gate kind ι → Gate kind' κ} (layers : ∀ g, (f g).layers = g.layers)
    (overlaps : ∀ g g', (f g).Overlaps (f g') → g.Overlaps g') : FitsInLayers (C.map f) d := by
  obtain ⟨S, rfl, ends, h⟩ := fitsInLayers_iff.1 h
  refine fitsInLayers_iff.2 ⟨S.map fun p => (f p.1, p.2), by simp, List.forall_mem_map.2 ?_, List.pairwise_map.2 ?_⟩
  · simpa only [layers] using ends
  · exact h.imp fun hpq overlap => by simpa only [layers] using hpq (overlaps _ _ overlap)

theorem reverse (h : FitsInLayers C d) : FitsInLayers C.reverse d := by
  obtain ⟨S, rfl, ends, h⟩ := fitsInLayers_iff.1 h
  refine fitsInLayers_iff.2 ⟨S.reverse.map fun p => (p.1, d - (p.2 + p.1.layers)), by simp [comp_def],
    List.forall_mem_map.2 fun p hp => ?_, List.pairwise_map.2 (List.pairwise_reverse.2 (h.imp_of_mem ?_))⟩
  · have := ends p (List.mem_reverse.1 hp)
    dsimp only; omega
  · intro p q _ hq hpq overlap
    have := hpq overlap.symm
    have := ends q hq
    dsimp only; omega

theorem append (hC : FitsInLayers C d) (hD : FitsInLayers D e) : FitsInLayers (C ++ D) (d + e) := by
  obtain ⟨S, rfl, endsS, hS⟩ := fitsInLayers_iff.1 hC
  obtain ⟨T, rfl, endsT, hT⟩ := fitsInLayers_iff.1 hD
  refine fitsInLayers_iff.2 ⟨S ++ T.map fun p => (p.1, d + p.2), by simp [comp_def],
    List.forall_mem_append.2 ⟨fun p hp => (endsS p hp).trans (Nat.le_add_right ..), List.forall_mem_map.2 fun p hp => ?_⟩,
    List.pairwise_append.2 ⟨hS, List.pairwise_map.2 (hT.imp fun h overlap => ?_),
      fun p hp => List.forall_mem_map.2 fun q _ _ => (endsS p hp).trans (Nat.le_add_right ..)⟩⟩
  · have := endsT p hp
    dsimp only; omega
  · have := h overlap
    dsimp only; omega

theorem append_of_disjoint (hC : FitsInLayers C d) (hD : FitsInLayers D d) (h : ∀ g ∈ C, ∀ g' ∈ D, ¬g.Overlaps g') :
    FitsInLayers (C ++ D) d := by
  obtain ⟨S, rfl, endsS, hS⟩ := fitsInLayers_iff.1 hC
  obtain ⟨T, rfl, endsT, hT⟩ := fitsInLayers_iff.1 hD
  exact fitsInLayers_iff.2 ⟨S ++ T, List.map_append, List.forall_mem_append.2 ⟨endsS, endsT⟩, List.pairwise_append.2
    ⟨hS, hT, fun p hp q hq overlap => (h _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq) overlap).elim⟩⟩

end FitsInLayers
end AddingPhases
