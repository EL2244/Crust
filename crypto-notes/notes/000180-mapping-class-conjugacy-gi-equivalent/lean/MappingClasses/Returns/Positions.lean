import MappingClasses.Returns.Spirals
import MappingClasses.Returns.Lowest
import MappingClasses.Compute.Sequences

/-!
# The position of a strand on an edge

A simple arc crosses an edge in many parallel strands, and the *position* of a strand is its number along the edge. A
strand keeps its distance from the left end of the edges that it crosses while it turns left, and from the right end
while it turns right. So its position is a running sum over the cutting sequence (`layers_sub_layers`).

If the transversal `s` is an edge, its crossings with `r` are the occurrences of two letters in that sequence, one for
each direction. Thus questions about closest returns become questions about a compressed word.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T : Triangulation} {a b p r s y : Cusp} {i j k : ℕ} {u v : Perm Cusp}

/-- Two edges that are crossed one after the other are sides of a triangle. -/
private theorem exists_turn (h : k + 1 < weight p r) :
    ∃ t, crossedEdge p r (k + 1) = turnEdge (crossedEdge p r k) t := by
  obtain ⟨ne, long⟩ := not_or.1 (mt (weight_eq_zero_iff (a := p) (b := r)).2 (by omega))
  have lt : k < (chordTurns p r).toList.length := by rw [weight_eq_length_chordTurns ne long] at h; omega
  exact ⟨(chordTurns p r).toList[k], by rw [crossedEdge_add ne, List.drop_eq_getElem_cons lt]; rfl⟩

/-- A chord from `p` that crosses one of the edges has crossed all the earlier ones. -/
theorem ccw_crossedEdge_of_le (le : i ≤ j) (hj : j < weight p r)
    (h : Ccw (crossedEdge p r j).1 (crossedEdge p r j).2 y) :
    Ccw (crossedEdge p r i).1 (crossedEdge p r i).2 y := by
  have ne : p ≠ r := fun e => by rw [weight_eq_zero_iff.2 (.inl e)] at hj; omega
  by_picture [h, beyond_crossedEdge ne le]

/-- The chord from `p` to this cusp follows `r` across its `k`-th edge, and ends in the next triangle. -/
def turnoff (p r : Cusp) (k : ℕ) : Cusp := apex (crossedEdge p r k).1 (crossedEdge p r k).2

theorem ccw_turnoff (hi : i < weight p r) (hk : k < weight p r) :
    Ccw (crossedEdge p r i).1 (crossedEdge p r i).2 (turnoff p r k) ↔ i ≤ k := by
  refine ⟨fun h => le_of_not_gt fun lt => ?_, fun le => ccw_crossedEdge_of_le le hk (crossedEdge_mem hk).1.triangle.ccw⟩
  have next := ccw_crossedEdge_of_le (i := k + 1) lt hi h
  obtain ⟨_ | _, e⟩ := exists_turn (lt_of_le_of_lt lt hi) <;> rw [e] at next
  exacts [next.ne₁₃ rfl, next.ne₂₃ rfl]

namespace Triangulation

theorem cuttingSequence_eq_some {x : ℕ} : (T.cuttingSequence p r).toList[k]? = some x ↔
    k < weight p r ∧ (T.under (crossedEdge p r k).1 (crossedEdge p r k).2).val = x := by
  by_cases h : k < weight p r <;> simp [toList_cuttingSequence, h]

/-- Equal factors of a cutting sequence differ by a deck transformation. -/
theorem exists_deck_of_factors_eq {n : ℕ} (hi : i + n < weight p r)
    (same : ∀ k ≤ n, (T.cuttingSequence p r).toList[j + k]? = (T.cuttingSequence p r).toList[i + k]?) :
    ∃ x ∈ T.deck,
      crossedEdge p r j = x • crossedEdge p r i ∧ crossedEdge p r (j + n) = x • crossedEdge p r (i + n) := by
  obtain ⟨hj, eq⟩ := cuttingSequence_eq_some.1 ((same n le_rfl).trans (cuttingSequence_eq_some.2 ⟨hi, rfl⟩))
  replace eq := Fin.ext eq
  induction n with
  | zero =>
    obtain ⟨x, hx, h₁, h₂⟩ :=
      (T.over_under (crossedEdge_mem hi).1).exists_deck (eq ▸ T.over_under (crossedEdge_mem hj).1)
    exact ⟨x, hx, Prod.ext h₁.symm h₂.symm, Prod.ext h₁.symm h₂.symm⟩
  | succ n ih =>
    have hi' : i + n < weight p r := by omega
    obtain ⟨hj', eq'⟩ := cuttingSequence_eq_some.1 ((same n n.le_succ).trans (cuttingSequence_eq_some.2 ⟨hi', rfl⟩))
    obtain ⟨x, hx, start, stop⟩ := ih hi' (fun k hk => same k (by omega)) hj' (Fin.ext eq')
    obtain ⟨t, ht⟩ := exists_turn (k := i + n) hi
    obtain ⟨t', ht'⟩ := exists_turn (k := j + n) hj
    refine ⟨x, hx, start, ?_⟩
    rw [← add_assoc, ← add_assoc, ht, ht'] at eq ⊢
    rw [under_turnEdge_eq _ (crossedEdge_mem hi').1, under_turnEdge_eq _ (crossedEdge_mem hj').1, Fin.ext eq'] at eq
    obtain rfl : t' = t := by
      have := T.rev.injective eq
      cases t <;> cases t'
      exacts [rfl, absurd this (T.next_ne _), absurd this.symm (T.next_ne _), rfl]
    rw [stop]
    exact walkEdge_map (deck_le_modular hx) (crossedEdge_mem hi').1 [t']

/-! ## Positions -/

variable (T) in
/-- The share of the letter `x` in the change of position of the arc from `p` to `r`. -/
def drift (p r : Cusp) (x : ℕ) : ℤ :=
  if h : x < T.size then T.crossings p r (T.next ⟨x, h⟩) - T.crossings p r (T.next (T.next (T.rev ⟨x, h⟩))) else 0

theorem IsArc.layers_add_layers_crossedEdge (hr : T.IsArc (p, r)) {E : Chord} (h : E ∈ edgesCrossed p r) :
    T.layers E.1 p r + T.layers E.2 p r = T.crossings p r (T.under E.1 E.2) + 1 := by
  rw [crossings_eq_arcInter (T.over_under h.1), arcInter_comm, hr.layers_add_layers (by by_picture [h.2])]

/-- On two lifts of one edge, the positions of the strand differ by the sum of the drifts of the letters between
them. -/
theorem IsArc.layers_sub_layers (hr : T.IsArc (p, r)) (hi : i < weight p r) (hj : j < weight p r)
    (same : T.under (crossedEdge p r i).1 (crossedEdge p r i).2 = T.under (crossedEdge p r j).1 (crossedEdge p r j).2) :
    (T.layers (crossedEdge p r i).1 p r : ℤ) - T.layers (crossedEdge p r j).1 p r =
      (T.cuttingSequence p r).height (T.drift p r) i - (T.cuttingSequence p r).height (T.drift p r) j := by
  let position (E : Chord) : ℤ := T.layers E.1 p r + T.crossings p r (T.next (T.next (T.rev (T.under E.1 E.2))))
  have step {E t} (h : E ∈ edgesCrossed p r) (h' : turnEdge E t ∈ edgesCrossed p r) :
      position (turnEdge E t) = position E + T.drift p r (T.under E.1 E.2) := by
    have old := hr.layers_add_layers_crossedEdge h
    have new := hr.layers_add_layers_crossedEdge h'
    have rev (e) : T.crossings p r (T.rev e) = T.crossings p r e := by
      rw [crossings_eq_arcInter (T.over_liftEdge e), crossings_eq_arcInter (T.over_liftEdge e).rev]
      exact arcInter_swap_right (b := T.liftEdge e)
    simp only [position, drift, dite_eq_left (Fin.is_lt _), Fin.eta, under_turnEdge_eq _ h.1, afterTurn, rev,
      T.rev_rev] at new ⊢
    cases t <;> simp only [turnEdge, ite_true, Bool.false_eq_true, ite_false, T.next_next_next] at new ⊢ <;> omega
  have all (k) (hk : k < weight p r) :
      position (crossedEdge p r k) = position (crossedEdge p r 0) + (T.cuttingSequence p r).height (T.drift p r) k := by
    induction k with
    | zero => simp [Word.height, Word.sum]
    | succ k ih =>
      have hk' : k < weight p r := by omega
      obtain ⟨t, ht⟩ := exists_turn hk
      rw [Word.height_succ (cuttingSequence_eq_some.2 ⟨hk', rfl⟩), ht,
        step (crossedEdge_mem hk') (ht ▸ crossedEdge_mem hk), ih hk', add_assoc]
  have h₁ := all i hi
  have h₂ := all j hj
  simp only [position, same] at h₁ h₂
  omega

end Triangulation

/-! ## Crossings with an edge -/

/-- The crossing `u` of `r` with the edge `s` takes place at the `k`-th edge that `r` crosses. -/
structure MeetsAt (p r s : Cusp) (u : Perm Cusp) (k : ℕ) : Prop where
  lt : k < weight p r
  eq : crossedEdge p r k = (u p, u s) ∨ crossedEdge p r k = (u s, u p)

open Triangulation

theorem exists_meetsAt (edge : Farey p s) (hu : u ∈ T.meets p r s) : ∃ k, MeetsAt p r s u k := by
  have edge := edge.map (deck_le_modular hu.1)
  obtain h | h : (u p, u s) ∈ edgesCrossed p r ∨ (u s, u p) ∈ edgesCrossed p r :=
    Or.imp (⟨edge, ·⟩) (⟨edge.symm, ·⟩) (by dsimp only; by_picture [hu.2])
  all_goals obtain ⟨k, lt, e⟩ := mem_edgesCrossed_iff_crossedEdge.1 h
  exacts [⟨k, lt, .inl e⟩, ⟨k, lt, .inr e⟩]

theorem MeetsAt.mem_meets (h : MeetsAt p r s u k) (hu : u ∈ T.deck) :
    u ∈ T.meets p y s ↔ Ccw (crossedEdge p r k).1 (crossedEdge p r k).2 y := by
  have start := (crossedEdge_mem h.lt).2.1
  rw [Triangulation.mem_meets, and_iff_right hu]
  obtain e | e := h.eq <;> simp only [e] at start ⊢ <;> by_picture [start]

theorem MeetsAt.mem_meets_turnoff (h : MeetsAt p r s u i) (hu : u ∈ T.deck) (hk : k < weight p r) :
    u ∈ T.meets p (turnoff p r k) s ↔ i ≤ k :=
  (h.mem_meets hu).trans (ccw_turnoff h.lt hk)

/-- The crossings come in the order of their places in the cutting sequence. -/
theorem MeetsAt.before_iff (h : MeetsAt p r s u i) (h' : MeetsAt p r s v j) (hu : u ∈ T.deck) (hv : v ∈ T.deck) :
    Before p s u v ↔ i ≤ j := by
  refine ⟨fun before => ?_, fun le => ?_⟩
  · exact (h.mem_meets_turnoff hu h'.lt).1 (before.mem_meets hu ((h'.mem_meets_turnoff hv h'.lt).2 le_rfl))
  have start := (crossedEdge_mem h.lt).2
  have beyond := beyond_crossedEdge (a := p) (b := r) (by by_picture [start]) le
  obtain e | e := h.eq <;> obtain e' | e' := h'.eq <;> simp only [e, e'] at start beyond <;>
    by_picture [start.1, beyond]

/-- The segment of `r` between two crossings, closed up along the edge, is shorter than `r`. -/
theorem MeetsAt.weight_lt (h : MeetsAt p r s u i) (h' : MeetsAt p r s v j) : weight (u p) (v p) < weight p r := by
  have first := crossedEdge_mem h.lt
  have second := crossedEdge_mem h'.lt
  refine lt_of_le_of_lt ?_ (edgeDist_lt_weight first second)
  obtain e | e := h.eq <;> obtain e' | e' := h'.eq <;> rw [e] at first ⊢ <;> rw [e'] at second ⊢
  · exact weight_le_edgeDist first.1 second.1
  · exact (weight_le_edgeDist (F := (v p, v s)) first.1 second.1.symm).trans (edgeDist_swap_right ..).ge
  · exact (weight_le_edgeDist (E := (u p, u s)) first.1.symm second.1).trans (edgeDist_swap_left ..).ge
  · rw [← edgeDist_swap_left, ← edgeDist_swap_right]
    exact weight_le_edgeDist (E := (u p, u s)) (F := (v p, v s)) first.1.symm second.1.symm

/-- Another occurrence of a factor of the cutting sequence is another passage along the same route. -/
theorem MeetsAt.exists_copy (h : MeetsAt p r s u i) (h' : MeetsAt p r s v j) (hu : u ∈ T.deck) (hv : v ∈ T.deck)
    (le : i ≤ j) {i' : ℕ} (early : i' < i)
    (same : ∀ k ≤ j - i, (T.cuttingSequence p r).toList[i' + k]? = (T.cuttingSequence p r).toList[i + k]?) :
    ∃ c d, T.IsRectangle p r s u v c d ∧ MeetsAt p r s c i' ∧ MeetsAt p r s d (i' + (j - i)) := by
  obtain ⟨x, hx, start, stop⟩ := exists_deck_of_factors_eq (by have := h'.lt; omega) same
  rw [Nat.add_sub_of_le le] at stop
  have copy : MeetsAt p r s (x * u) i' :=
    ⟨early.trans h.lt, h.eq.imp (fun e => by rw [start, e]; rfl) fun e => by rw [start, e]; rfl⟩
  have copy' : MeetsAt p r s (x * v) (i' + (j - i)) :=
    ⟨by have := h'.lt; omega, h'.eq.imp (fun e => by rw [stop, e]; rfl) fun e => by rw [stop, e]; rfl⟩
  have mem {w k} (h : MeetsAt p r s w k) (hw : w ∈ T.deck) : w ∈ T.meets p r s :=
    (h.mem_meets hw).2 (crossedEdge_mem h.lt).2.2
  exact ⟨_, _, ⟨mem h hu, mem h' hv, mem copy (mul_mem hx hu), mem copy' (mul_mem hx hv), by simp [mul_assoc]⟩,
    copy, copy'⟩

end MappingClasses
