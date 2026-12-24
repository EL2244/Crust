import MappingClasses.Closed.Words.Routes

/-!
# The triangle with three colours

If the circle is cut into three coloured arcs, then at most one triangle has a corner of each colour. Two bisections
find it. The first finds a triangle with two colours, and the second follows such triangles towards the third colour.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- Some corner of the triangle has the colour `A`. -/
def HasCorner (A : Cusp → Prop) (X : Chord) : Prop := A X.1 ∨ A X.2 ∨ A (apex X.1 X.2)

open Classical in
/-- A last triangle with the property `g` on the route from `X` to `Z`. -/
def lastWith (g : Chord → Prop) (X Z : Chord) : Chord := if g Z then Z else lostAt g X Z

open Classical in
/-- The side of the triangle that begins at a corner of colour `A`. -/
def sideFrom (A : Cusp → Prop) (X : Chord) : Chord :=
  if A X.1 then X else if A X.2 then (X.2, apex X.1 X.2) else (apex X.1 X.2, X.1)

open Classical in
/-- The triangle with the colours `A`, `B`, `C`, given edges that begin at cusps of these colours. -/
def tricolour (A B C : Cusp → Prop) (X Y Z : Chord) : Chord :=
  let M := lastWith (HasCorner A) X Y
  sideFrom A <| if HasCorner B M then lastWith (fun E => HasCorner A E ∧ HasCorner B E) M Z
    else lastWith (fun E => HasCorner A E ∧ HasCorner C E) M Y

@[ptime] theorem ptime_tricolour {α : Type} {e : α → Tree} {A B C : α → Cusp → Prop} {X Y Z : α → Chord}
    (hA : PDec (ext e fun _ => Cusp) fun p => A p.1 p.2) (hB : PDec (ext e fun _ => Cusp) fun p => B p.1 p.2)
    (hC : PDec (ext e fun _ => Cusp) fun p => C p.1 p.2) (hX : PTime e X) (hY : PTime e Y) (hZ : PTime e Z) :
    PTime e fun a => tricolour (A a) (B a) (C a) (X a) (Y a) (Z a) := by
  unfold tricolour
  polytime

variable {A B C : Cusp → Prop} {M X Y Z : Chord} {x y z : Cusp}

private theorem ofTriangles_hasCorner : OfTriangles (HasCorner A) := fun x y z t h => by
  simp only [HasCorner, t.apex_eq, t.rotate.apex_eq] at h ⊢
  exact or_rotate.1 h

/-- On the way to a cusp of the third colour, a last triangle with the first two colours has all three. -/
private theorem hasCorner_third (order : (∀ a b c, A a → B b → C c → Ccw a b c) ∨ ∀ a b c, A a → B b → C c → Ccw a c b)
    (cover : ∀ p, A p ∨ B p ∨ C p) (hM : Farey M.1 M.2) (hZ : Farey Z.1 Z.2) (start : HasCorner A M ∧ HasCorner B M)
    (stop : C Z.1) :
    let N := lastWith (fun E => HasCorner A E ∧ HasCorner B E) M Z
    Farey N.1 N.2 ∧ HasCorner A N ∧ HasCorner B N ∧ HasCorner C N := by
  unfold lastWith
  split
  next h => exact ⟨hZ, h.1, h.2, .inl stop⟩
  next h =>
    obtain ⟨hE, -, right, ⟨hA, hB⟩, after⟩ := OfTriangles.isLostAt (g := fun E => HasCorner A E ∧ HasCorner B E)
      (fun x y z t => .imp (ofTriangles_hasCorner x y z t) (ofTriangles_hasCorner x y z t)) hM hZ start h
    generalize lostAt _ M Z = E at *
    refine ⟨hE, hA, hB, ?_⟩
    -- An edge of one colour cannot separate the other two.
    have notA : ¬ (A E.1 ∧ A E.2 ∧ B (apex E.1 E.2)) := fun ⟨h₁, h₂, h₃⟩ => by
      obtain o | o := order <;> by_picture [hE.triangle.ccw, o _ _ _ h₁ h₃ stop, o _ _ _ h₂ h₃ stop, right]
    have notB : ¬ (B E.1 ∧ B E.2 ∧ A (apex E.1 E.2)) := fun ⟨h₁, h₂, h₃⟩ => by
      obtain o | o := order <;> by_picture [hE.triangle.ccw, o _ _ _ h₃ h₁ stop, o _ _ _ h₃ h₂ stop, right]
    have apart : ¬ (A (apex E.1 E.2) ∧ B (apex E.1 E.2)) := fun ⟨h₁, h₂⟩ => by
      obtain o | o := order <;> by_picture [o _ _ _ h₁ h₂ stop]
    have first := cover E.1
    have second := cover E.2
    simp only [HasCorner, Prod.swap] at hA hB after ⊢
    clear order cover right h start
    grind

/-- If there is a triangle with all three colours, the search finds it. -/
theorem tricolour_eq (order : ∀ a b c, A a → B b → C c → Ccw a b c) (cover : ∀ p, A p ∨ B p ∨ C p) (hX : Farey X.1 X.2)
    (hY : Farey Y.1 Y.2) (hZ : Farey Z.1 Z.2) (aX : A X.1) (bY : B Y.1) (cZ : C Z.1) (t : FareyTriangle x y z)
    (ax : A x) (by' : B y) (cz : C z) : tricolour A B C X Y Z = (x, y) := by
  have unique {N : Chord} (hN : Farey N.1 N.2) (hA : HasCorner A N) (hB : HasCorner B N) (hC : HasCorner C N) :
      sideFrom A N = (x, y) := by
    have first {u v w : Cusp} (s : FareyTriangle u v w) (au : A u) (hB : B u ∨ B v ∨ B w) (hC : C u ∨ C v ∨ C w) :
        (u, v) = (x, y) := by
      obtain ⟨b, eb, hb⟩ : ∃ b, (b = u ∨ b = v ∨ b = w) ∧ B b := by simpa using hB
      obtain ⟨c, ec, hc⟩ : ∃ c, (c = u ∨ c = v ∨ c = w) ∧ C c := by simpa using hC
      obtain ⟨rfl, rfl⟩ : b = v ∧ c = w := by by_picture [s.ccw, eb, ec, order _ _ _ au hb hc]
      have same {u v w x y z : Cusp} (s : FareyTriangle u v w) (t : FareyTriangle x y z) (o₁ : Ccw u y z)
          (o₂ : Ccw u v z) (o₃ : Ccw x v z) (o₄ : Ccw u y w) (o₅ : Ccw x y w) : u = x := by
        by_picture [t.ccw, o₁, o₂, o₃, o₄, o₅, s.farey.not_linked t.rotate.rotate.farey,
          t.farey.not_linked s.rotate.rotate.farey]
      exact Prod.ext
        (same s t (order _ _ _ au by' cz) (order _ _ _ au hb cz) (order _ _ _ ax hb cz) (order _ _ _ au by' hc)
          (order _ _ _ ax by' hc))
        (same s.rotate t.rotate (order _ _ _ ax hb cz).rotate (order _ _ _ ax hb hc).rotate
          (order _ _ _ ax by' hc).rotate (order _ _ _ au hb cz).rotate (order _ _ _ au by' cz).rotate)
    unfold sideFrom
    split_ifs with h₁ h₂
    · exact first hN.triangle h₁ hB hC
    · exact first hN.triangle.rotate h₂ (or_rotate.1 hB) (or_rotate.1 hC)
    · exact first hN.triangle.rotate.rotate ((hA.resolve_left h₁).resolve_left h₂) (or_rotate.2 hB) (or_rotate.2 hC)
  obtain ⟨hM, hA, other⟩ : let M := lastWith (HasCorner A) X Y
      Farey M.1 M.2 ∧ HasCorner A M ∧ (HasCorner B M ∨ HasCorner C M) := by
    unfold lastWith
    split
    next h => exact ⟨hY, h, .inl (.inl bY)⟩
    next h =>
      obtain ⟨hE, -, -, before, after⟩ := ofTriangles_hasCorner.isLostAt hX hY (.inl aX) h
      exact ⟨hE, before, ((cover _).resolve_left fun h => after (.inr (.inl h))).imp .inl .inl⟩
  dsimp only [tricolour]
  split
  next hB =>
    obtain ⟨hN, a, b, c⟩ := hasCorner_third (.inl order) cover hM hZ ⟨hA, hB⟩ cZ
    exact unique hN a b c
  next hB =>
    obtain ⟨hN, a, c, b⟩ :=
      hasCorner_third (.inr fun a c b ha hc hb => order a b c ha hb hc) (fun p => (cover p).imp_right .symm)
      hM hY ⟨hA, other.resolve_left hB⟩ bY
    exact unique hN a b c

end MappingClasses
