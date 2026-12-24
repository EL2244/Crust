import MappingClasses.Cutting.Gaps
import MappingClasses.Tracing.Exchange

/-!
# The strips between central regions

From each side of a central region, a strip runs between two parallel strands until it reaches the next central region.
In the piece, the central regions become triangles and the strips become the edges between them. A strip can be
exponentially long. We trace it as the itinerary of an interval exchange, whose points are the gaps between the strands.
-/

noncomputable section

namespace MappingClasses.Cutting

open Complexity Equiv Triangulation

section
variable (T : Triangulation) (code : SystemCode)

/-- The gaps on the edge `e` from which a strip takes the turn `t`. -/
def band (e : Fin T.size) (t : Bool) : Band Bool :=
  if t then ⟨e, 0, T.afterTurn e t, 0, cornerWeight T code e, t⟩
  else ⟨e, cornerWeight T code e + 1, T.afterTurn e t, cornerWeight T code (T.next (T.next e)) + 1,
    cornerWeight T code (T.next e), t⟩

/-- The interval exchange on the gaps. -/
def bands : List (Band Bool) := (List.finRange T.size).flatMap fun e => [band T code e false, band T code e true]

/-- The turns of the strip that leaves the central region on the left of `e` through `e`. -/
def strip (e : Fin T.size) : Word Bool :=
  canFind_itinerary.run (bands T code, (T.rev e).val, ⟨cornerWeight T code (T.next e)⟩)

/-- The edge at the other end of the strip that begins at `e`. -/
def partner (e : Fin T.size) : Fin T.size := (strip T code e).foldl T.afterTurn (T.rev e)

/-- The same in the universal cover. -/
def partnerEdge (E : Chord) : Chord := walkWord (E.2, E.1) (strip T code (T.under E.1 E.2))

end

section
variable {A : Type} {e : A → Tree} {T : A → Triangulation} {code : A → SystemCode} {i : ∀ a, Fin (T a).size}

@[ptime] theorem ptime_strip (hT : PTime e T) (hcode : PTime e code) (hi : PTime e i) :
    PTime e fun a => strip (T a) (code a) (i a) := by
  polytime

@[ptime] theorem ptime_partner (hT : PTime e T) (hcode : PTime e code) (hi : PTime e i) :
    PTime e fun a => partner (T a) (code a) (i a) := by
  polytime

end

variable {T Y : Triangulation} {code : SystemCode} {R : Set (Perm Cusp)} {c : Cusp → Cusp} {E : Chord} {e : Fin T.size}
  {t : Bool} {x y : ℕ × ℕ}

theorem mem_bands {b : Band Bool} : b ∈ bands T code ↔ ∃ e t, b = band T code e t := by
  simp [bands]

theorem letter_band : (band T code e t).letter = t := by cases t <;> rfl

theorem takes_iff : (band T code e t).Takes x y ↔ x.1 = e ∧ y.1 = T.afterTurn e t ∧
    let k := cornerWeight T code
    if t then x.2 < k e ∧ y.2 = x.2
    else k e < x.2 ∧ x.2 ≤ k e + k (T.next e) ∧ y.2 + k e = x.2 + k (T.next (T.next e)) := by
  cases t <;> simp only [Band.Takes, band, Prod.ext_iff, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨fun ⟨_, _⟩ => by omega, fun _ => ⟨x.2 - (cornerWeight T code e + 1), by omega⟩⟩
  · exact ⟨fun ⟨_, _⟩ => by omega, fun _ => ⟨x.2, by omega⟩⟩

/-- A strip arrives on the left or on the right of the central region, according to the turn that it has taken. -/
theorem arrives (takes : (band T code e t).Takes x y) {d : Fin T.size} (hd : y.1 = T.rev d) :
    if t then e = T.next d ∧ y.2 < cornerWeight T code (T.next d)
    else T.next e = d ∧ cornerWeight T code (T.next d) < y.2 := by
  obtain ⟨-, target, position⟩ := takes_iff.1 takes
  obtain rfl := T.rev.injective (Fin.ext (hd.symm.trans target))
  cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true, T.next_next_next, true_and] at position ⊢ <;> omega

/-- Strips neither branch nor merge. -/
theorem isExchange_bands : IsExchange (bands T code) := by
  intro b hb b' hb' x y x' y' takes takes'
  obtain ⟨e, t, rfl⟩ := mem_bands.1 hb
  obtain ⟨e', t', rfl⟩ := mem_bands.1 hb'
  have s := takes_iff.1 takes
  have s' := takes_iff.1 takes'
  suffices x = x' ∨ y = y' → e = e' ∧ t = t' by
    by_cases same : e = e' ∧ t = t'
    · obtain ⟨rfl, rfl⟩ := same
      cases t <;> simp only [Prod.ext_iff, Bool.false_eq_true, ite_false, ite_true] at s s' ⊢ <;> omega
    · tauto
  rintro (rfl | rfl)
  · obtain rfl := Fin.ext (s.1.symm.trans s'.1)
    cases t <;> cases t' <;> simp at s s' ⊢ <;> omega
  · have a := arrives takes s.2.1
    have a' := arrives takes' s.2.1
    cases t <;> cases t' <;> simp [T.next_next_next] at a a' ⊢ <;> omega

/-- Nothing leads into the gap at which a strip begins. -/
theorem not_takes_start {b : Band Bool} (hb : b ∈ bands T code) :
    ¬ b.Takes x (T.rev e, cornerWeight T code (T.next e)) := fun takes => by
  obtain ⟨d, t, rfl⟩ := mem_bands.1 hb
  simpa using arrives takes rfl

/-- So a strip does not close up, but ends at a gap from which no band leaves. -/
theorem strip_spec (code : SystemCode) (e : Fin T.size) : ∃ y,
    Travels (bands T code) (T.rev e, cornerWeight T code (T.next e)) (strip T code e).toList y ∧
      ∀ b ∈ bands T code, ∀ z, ¬ b.Takes y z := by
  obtain ⟨y, travels, stop⟩ :=
    canFind_itinerary.spec (bands T code, (T.rev e).val, ⟨cornerWeight T code (T.next e)⟩) isExchange_bands
  refine ⟨y, travels, stop.resolve_left fun ⟨back, ne⟩ => ?_⟩
  clear stop
  generalize Word.toList _ = w at travels ne
  cases travels with
  | nil => exact ne rfl
  | snoc _ _ hb takes => exact not_takes_start hb (back ▸ takes)

/-- A strip passes through each gap at most once. -/
theorem length_strip_le {N : ℕ} (light : ∀ e, cornerWeight T code e ≤ N) (e : Fin T.size) :
    (strip T code e).toList.length ≤ T.size * (2 * N + 1) := by
  obtain ⟨y, travels, -⟩ := strip_spec code e
  generalize Word.toList _ = w at travels
  suffices ∃ S ⊆ Finset.range T.size ×ˢ Finset.range (2 * N + 1), S.card = w.length ∧ y ∉ S ∧
      ∀ b ∈ bands T code, ∀ x, ∀ z ∈ insert y S, b.Takes x z → x ∈ S by
    obtain ⟨S, sub, card, -⟩ := this
    simpa [card] using Finset.card_le_card sub
  induction travels with
  | nil =>
    exact ⟨∅, by simp, rfl, by simp,
      fun b hb x z hz takes => (not_takes_start hb ((by simpa using hz : z = _) ▸ takes)).elim⟩
  | @snoc w y z b _ _ hb takes ih =>
    obtain ⟨S, sub, card, new, closed⟩ := ih
    refine ⟨insert y S, Finset.insert_subset ?_ sub, by simp [new, card], fun old => new (closed b hb y z old takes),
      fun b' hb' x z' hz' takes' => ?_⟩
    · obtain ⟨d, t, rfl⟩ := mem_bands.1 hb
      have s := takes_iff.1 takes
      have := light d; have := light (T.next d); have := d.2
      cases t <;> simp at s ⊢ <;> omega
    · obtain rfl | old := Finset.mem_insert.1 hz'
      · exact Finset.mem_insert.2 (.inl ((isExchange_bands b' hb' b hb _ _ _ _ takes' takes).2 rfl))
      · exact Finset.mem_insert_of_mem (closed b' hb' x z' old takes')

theorem under_walkEdge (T : Triangulation) (hE : Farey E.1 E.2) (u : List Bool) :
    T.under (walkEdge E u).1 (walkEdge E u).2 = u.foldl T.afterTurn (T.under E.1 E.2) := by
  induction u generalizing E with
  | nil => rfl
  | cons t u ih => rw [walkEdge_cons, ih (farey_turnEdge hE t), T.under_turnEdge_eq hE, List.foldl_cons]

theorem partnerEdge_eq (hE : Farey E.1 E.2) :
    partnerEdge T code E = walkEdge (E.2, E.1) (strip T code (T.under E.1 E.2)).toList := walkWord_eq hE.symm _

theorem under_partnerEdge (hE : Farey E.1 E.2) :
    T.under (partnerEdge T code E).1 (partnerEdge T code E).2 = partner T code (T.under E.1 E.2) := by
  rw [partnerEdge_eq hE, under_walkEdge T hE.symm, under_rev hE]
  rfl

/-- The strip leads to the next central region, and collapses to one edge of the piece. -/
theorem Central.partner (h : T.IsPiece R Y c) (hE : Central c E) :
    Central c (partnerEdge T (T.systemCode R) E) ∧ (partnerEdge T (T.systemCode R) E).map c c = (c E.2, c E.1) := by
  obtain ⟨y, travels, stop⟩ := strip_spec (T.systemCode R) (T.under E.1 E.2)
  rw [partnerEdge_eq hE.farey]
  generalize Word.toList _ = w at travels
  have farey := farey_walkEdge (E := (E.2, E.1)) hE.farey.symm
  have ne {F : Chord} (image : F.map c c = (c E.2, c E.1)) : c F.1 ≠ c F.2 := fun eq =>
    hE.ccw.ne₁₂ (by rw [Prod.ext_iff] at image; exact image.2.symm.trans (eq.symm.trans image.1))
  -- All along the itinerary, the current gap is the one in which the region meets the current edge.
  have follows : ∀ F, F = walkEdge (E.2, E.1) w →
      y = ((T.under F.1 F.2).val, depth R c F.1) ∧ F.map c c = (c E.2, c E.1) := by
    clear stop
    induction travels with
    | nil =>
      rintro _ rfl
      obtain ⟨sum, left, right, -⟩ := depth_cases h (T.over_under hE.farey) hE.ccw.ne₁₂
      have := mt left.2 hE.ccw.ne₁₃.symm
      have := mt right.2 hE.ccw.ne₂₃.symm
      exact ⟨Prod.ext (congrArg Fin.val (under_rev hE.farey).symm) (show _ = depth R c E.2 by omega), rfl⟩
    | @snoc w y z b _ _ hb takes ih =>
      obtain ⟨d, t, rfl⟩ := mem_bands.1 hb
      rw [walkEdge_append, letter_band, walkEdge_cons, walkEdge_nil]
      specialize farey w
      generalize walkEdge _ w = F at *
      rintro _ rfl
      obtain ⟨rfl, image⟩ := ih F rfl
      obtain ⟨source, target, position⟩ := takes_iff.1 takes
      obtain rfl := Fin.ext source
      obtain ⟨-, left, right, third⟩ := depth_cases h (T.over_under farey) (ne image)
      rw [← image, T.under_turnEdge_eq farey]
      cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] at position
      · exact ⟨Prod.ext target (show _ = depth R c (apex F.1 F.2) by omega), Prod.ext (left.2 position.1) rfl⟩
      · exact ⟨Prod.ext target position.2, Prod.ext rfl (right.2 position.1)⟩
  specialize farey w
  generalize walkEdge _ w = F at *
  obtain ⟨rfl, image⟩ := follows F rfl
  obtain ⟨sum, left, right, third⟩ := depth_cases h (T.over_under farey) (ne image)
  -- At its end the region can turn neither left nor right, so it contains the centre.
  have blocked (t : Bool) (q : ℕ) := mt takes_iff.2
    (stop _ (mem_bands.2 ⟨T.under F.1 F.2, t, rfl⟩) (T.afterTurn (T.under F.1 F.2) t, q))
  refine ⟨⟨farey, h.ccw_of_ne farey.triangle.ccw (ne image) (fun eq => ?_) fun eq => ?_⟩, image⟩
  · exact blocked true _ ⟨rfl, rfl, right.1 eq.symm, rfl⟩
  · exact blocked false _ ⟨rfl, rfl, left.1 eq, Nat.le.intro sum, third (left.1 eq).le⟩

end MappingClasses.Cutting
