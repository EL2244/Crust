import MappingClasses.Cutting.Gaps
import MappingClasses.Cutting.Sieve

/-!
# Computing the collapse map

To find the image of a cusp, we walk towards it from an edge that meets the region, for as long as we can stay in the
region. The strips collapse to edges, so the image of the walk consists of the turns that it takes in central regions.

The walk is a compressed word of left and right turns. We translate each turn into the gate that the region must pass in
order to take it, and leave the rest to `Sieve`.
-/

noncomputable section

namespace MappingClasses.Cutting

open Complexity Equiv Triangulation

section
variable (T : Triangulation) (code : SystemCode)

/-- The gate through which a path takes the turn `t` after it has crossed the edge `e`. -/
def gate (e : Fin T.size) (t : Bool) : Gate :=
  if t then ⟨true, 0, cornerWeight T code e, 0⟩
  else ⟨false, cornerWeight T code e, cornerWeight T code e + cornerWeight T code (T.next e),
    cornerWeight T code (T.next (T.next e)) - cornerWeight T code e⟩

/-- The gates of a walk that begins by crossing the edge `e`. -/
def gates (e : Fin T.size) (u : List Bool) : List Gate := transduce T.afterTurn (fun e t => [gate T code e t]) e u

/-- The image of the third corner of the triangle on the left of an edge. The edge collapses to `G`, and the region
meets it at the distance `offCentre` from the central position. -/
def collapseApex (offCentre : ℤ) (G : Chord) : Cusp :=
  if 0 < offCentre then G.1 else if offCentre < 0 then G.2 else apex G.1 G.2

/-- The image of a cusp `b` on the left of the edge `E`, if the region meets `E` at the position `p`, and `E` collapses
to `G`. -/
def collapseBeyond (E : Chord) (p : Binary ℤ) (G : Chord) (b : Cusp) : Cusp :=
  let u := turnWord E b
  let w := u.transduce T.afterTurn (fun e t => ⟨[gate T code e t]⟩) (T.under E.1 E.2)
  let sifted := Gate.canFind_sieve.run (p, w)
  let last := walkWord E (u.take sifted.1.val)
  let image := walkWord G sifted.2
  let offCentre := p.val + (w.take sifted.1.val).sum Gate.shift - cornerWeight T code (T.under last.1 last.2)
  collapseApex offCentre image

theorem take_gates (e : Fin T.size) (u : List Bool) (k : ℕ) :
    (gates T code e u).take k = gates T code e (u.take k) := by
  induction u generalizing e k <;> cases k <;> simp_all [gates, transduce]

theorem length_gates (e : Fin T.size) (u : List Bool) : (gates T code e u).length = u.length := by
  induction u generalizing e <;> simp_all [gates, transduce]

end

section
variable {A : Type} {e : A → Tree} {T : A → Triangulation} {code : A → SystemCode} {E G : A → Chord}

@[ptime] theorem ptime_gate {i : ∀ a, Fin (T a).size} {t : A → Bool} (hT : PTime e T) (hcode : PTime e code)
    (hi : PTime e i) (ht : PTime e t) : PTime e fun a => gate (T a) (code a) (i a) (t a) := by
  polytime

@[ptime] theorem ptime_collapseApex {k : A → ℤ} (hk : BTime e k) (hG : PTime e G) :
    PTime e fun a => collapseApex (k a) (G a) := by
  polytime

@[ptime] theorem ptime_collapseBeyond {p : A → Binary ℤ} {b : A → Cusp} (hT : PTime e T) (hcode : PTime e code)
    (hE : PTime e E) (hp : PTime e p) (hG : PTime e G) (hb : PTime e b) :
    PTime e fun a => collapseBeyond (T a) (code a) (E a) (p a) (G a) (b a) := by
  polytime

end

variable {T Y : Triangulation} {R : Set (Perm Cusp)} {c : Cusp → Cusp} {b : Cusp} {E : Chord} (h : T.IsPiece R Y c)
  (tight : IsTight c)
include h tight

/-- A turn stays in the region if its gate can be passed, and it is a turn of the piece if it touches the centre. -/
theorem gate_spec (hE : Farey E.1 E.2) (ne : c E.1 ≠ c E.2) (t : Bool) {g : Gate} {p : ℤ}
    (hg : g = gate T (T.systemCode R) (T.under E.1 E.2) t) (hp : p = depth R c E.1) :
    (g.low ≤ p ∧ p ≤ g.high ↔ c (turnEdge E t).1 ≠ c (turnEdge E t).2) ∧
      (g.low ≤ p ∧ p ≤ g.high → p + g.shift = depth R c (turnEdge E t).1 ∧
        walkEdge (E.map c c) (if p = g.centre then [g.turn] else []) = (turnEdge E t).map c c) := by
  obtain ⟨x, y⟩ := E
  obtain ⟨sum, left, right, third⟩ := depth_cases h (T.over_under hE) ne
  dsimp only at *
  have central (eq : depth R c x = cornerWeight T (T.systemCode R) (T.under x y)) : apex (c x) (c y) = c (apex x y) :=
    (tight.fareyTriangle hE.triangle (h.ccw_of_ne hE.triangle.ccw ne (Ne.symm (mt right.1 (by omega)))
      (mt left.1 (by omega)))).apex_eq
  subst hg hp
  cases t <;> simp only [gate, Gate.centre, turnEdge, Bool.false_eq_true, ite_false, ite_true]
  · refine ⟨by rw [Ne, right]; omega, fun _ => ⟨by omega, ?_⟩⟩
    split
    exacts [Prod.ext (central (by omega)) rfl, Prod.ext (left.2 (by omega)).symm rfl]
  · refine ⟨by rw [ne_comm, Ne, left]; omega, fun _ => ⟨by omega, ?_⟩⟩
    split
    exacts [Prod.ext rfl (central (by omega)), Prod.ext rfl (right.2 (by omega)).symm]

/-- A walk that passes all its gates stays in the region, and collapses to the walk that is left by the sieve. -/
theorem gates_spec (hE : Farey E.1 E.2) (ne : c E.1 ≠ c E.2) (u : List Bool) {w : List Gate} {p : ℤ}
    (hw : w = gates T (T.systemCode R) (T.under E.1 E.2) u) (hp : p = depth R c E.1) (passes : Gate.Passes p w) :
    c (walkEdge E u).1 ≠ c (walkEdge E u).2 ∧ p + Gate.drift w = depth R c (walkEdge E u).1 ∧
      walkEdge (E.map c c) (Gate.sieve p w) = (walkEdge E u).map c c ∧
      ∀ t, c (turnEdge (walkEdge E u) t).1 ≠ c (turnEdge (walkEdge E u) t).2 →
        Gate.Passes p (gates T (T.systemCode R) (T.under E.1 E.2) (u ++ [t])) := by
  induction u generalizing E p w with
  | nil =>
    subst hw
    exact ⟨ne, (add_zero p).trans hp, rfl, fun t stays =>
      ((gate_spec h tight hE ne t rfl hp).1.2 stays).imp_right (⟨·, trivial⟩)⟩
  | cons t u ih =>
    subst hw
    obtain ⟨low, high, rest⟩ := passes
    obtain ⟨stays, moves⟩ := gate_spec h tight hE ne t rfl hp
    obtain ⟨position, image⟩ := moves ⟨low, high⟩
    obtain ⟨ne', position', image', further⟩ := ih (farey_turnEdge hE t) (stays.1 ⟨low, high⟩)
      (by rw [T.under_turnEdge_eq hE]; rfl) position rest
    rw [T.under_turnEdge_eq hE] at further
    exact ⟨ne', (add_assoc ..).symm.trans position', walkEdge_append.trans (image ▸ image'),
      fun t stays => ⟨low, high, further t stays⟩⟩

omit tight in
/-- Everything beyond a collapsed edge is collapsed with it. -/
theorem collapse_eq_of_turnEdge (hE : Farey E.1 E.2) (ne : c E.1 ≠ c E.2) {t : Bool}
    (eq : c (turnEdge E t).1 = c (turnEdge E t).2) (beyond : Ccw (turnEdge E t).1 (turnEdge E t).2 b) :
    c b = c (apex E.1 E.2) := by
  have o := hE.triangle.ccw
  cases t <;> simp only [turnEdge] at eq beyond
  · exact (collapse_eq_of_linked h (y := E.1) (by by_picture [o, beyond]) eq ne.symm).trans eq.symm
  · exact (collapse_eq_of_linked h (y := E.2) (by by_picture [o, beyond]) eq.symm ne).trans eq

/-- **Sifting the walk computes the collapse map.** -/
theorem collapseBeyond_eq (hE : Farey E.1 E.2) (ne : c E.1 ≠ c E.2) (left : Ccw E.1 E.2 b) :
    collapseBeyond T (T.systemCode R) E ⟨depth R c E.1⟩ (E.map c c) b = c b := by
  unfold collapseBeyond
  extract_lets u w sifted last image offCentre
  obtain ⟨passes, stops, sieve⟩ : Gate.Passes _ (w.toList.take sifted.1.val) ∧
    (sifted.1.val < w.toList.length → ¬ Gate.Passes _ (w.toList.take (sifted.1.val + 1))) ∧ sifted.2.toList = _ :=
    Gate.canFind_sieve.spec (⟨depth R c E.1⟩, w) trivial
  obtain ⟨ne', position, collapsed, further⟩ := gates_spec h tight hE ne _ (take_gates ..) rfl passes
  have hlast : walkEdge E (u.toList.take sifted.1.val) = last := (walkWord_eq hE (u.take _)).symm
  have farey : Farey last.1 last.2 := hlast ▸ farey_walkEdge hE _
  rw [hlast] at ne' position collapsed further
  -- The walk ends in the triangle after the last edge, or leaves the region there.
  have stop : c b = c (apex last.1 last.2) := by
    rw [← walkApex_turnWord hE left, ← List.take_append_drop sifted.1.val u.toList, walkApex, walkEdge_append, hlast]
    obtain le | lt := le_or_gt u.toList.length sifted.1.val
    · rw [List.drop_of_length_le le, walkEdge_nil]
    rw [List.drop_eq_getElem_cons lt]
    refine collapse_eq_of_turnEdge h farey ne' (by_contra fun stays => ?_) (ccw_walkApex (farey_turnEdge farey _) _)
    have := further _ stays
    rw [List.take_append_getElem, ← take_gates] at this
    exact stops (lt.trans_eq (length_gates ..).symm) this
  obtain ⟨-, left, right, -⟩ := depth_cases h (T.over_under farey) ne'
  have off : offCentre = depth R c last.1 - cornerWeight T (T.systemCode R) (T.under last.1 last.2) :=
    congrArg (· - _) position
  rw [stop, show image = last.map c c from (walkWord_eq (tight hE ne) _).trans (sieve ▸ collapsed), collapseApex]
  split_ifs
  · exact (left.2 (by omega)).symm
  · exact (right.2 (by omega)).symm
  · exact (tight.fareyTriangle farey.triangle (h.ccw_of_ne farey.triangle.ccw ne' (Ne.symm (mt right.1 (by omega)))
      (mt left.1 (by omega)))).apex_eq

end MappingClasses.Cutting
