import MappingClasses.Arcs.Basic
import MappingClasses.Circle.Order

/-!
# The interval behind a chord

An oriented chord *hides* the open interval that runs counterclockwise from its first end to its second. We allow the
two ends to be equal, and then the chord hides just that one cusp. This file compares such intervals.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Combing

/-- The cusp `x` lies behind the chord `u`. -/
def Hides (u : Chord) (x : Cusp) : Prop := Ccw u.1 x u.2 ∨ u.1 = x ∧ u.2 = x

/-- The cusp `p` is an end of the chord `u`. -/
def HasEnd (u : Chord) (p : Cusp) : Prop := u.1 = p ∨ u.2 = p

/-- All that `u` hides is hidden by `w`. -/
def Within (u w : Chord) : Prop :=
  (u.1 = w.1 ∨ Ccw w.1 u.1 w.2) ∧ (u.2 = w.2 ∨ Ccw w.1 u.2 w.2) ∧ ¬ Ccw w.1 u.2 u.1

/-- The two chords hide disjoint intervals. -/
def Separate (u v : Chord) : Prop :=
  ¬ Ccw u.1 v.1 u.2 ∧ ¬ Ccw u.1 v.2 u.2 ∧ ¬ Ccw v.1 u.1 v.2 ∧ ¬ Ccw v.1 u.2 v.2 ∧ ¬ (u.1 = v.1 ∧ u.2 = v.2)

/-- The chord from `p` to `q` lies in front of `w`: neither of its ends lies strictly behind `w`, and they are not both
ends of `w`. -/
def InFront (w : Chord) (p q : Cusp) : Prop := ¬ Ccw w.1 p w.2 ∧ ¬ Ccw w.1 q w.2 ∧ ¬ (HasEnd w p ∧ HasEnd w q)

variable {u v w : Chord} {p q r x y z : Cusp} {γ : Perm Cusp}

theorem hides_self (x : Cusp) : Hides (x, x) x := .inr ⟨rfl, rfl⟩

theorem Within.hides (h : Within u w) (hx : Hides u x) : Hides w x := by by_picture [h, hx]

theorem Within.trans (h : Within u v) (h' : Within v w) : Within u w := by by_picture [h, h']

theorem Within.antisymm (h : Within u w) (h' : Within w u) : u = w := Prod.ext_iff.2 (by by_picture [h, h'])

theorem Separate.symm (h : Separate u v) : Separate v u := by by_picture [h]

/-- If two chords do not cross, their intervals are nested or disjoint, or cover the circle. -/
theorem compare_intervals (h : ¬ Linked u.1 u.2 w.1 w.2) :
    Within u w ∨ Within w u ∨ Separate u w ∨ u.1 ≠ u.2 ∧ Within (u.2, u.1) w := by
  by_picture [h]

/-- Two intervals cannot cover the circle if there is a chord in front of both. -/
theorem InFront.compare (hw : InFront w p q) (hp : ¬ Ccw u.1 p u.2) (hq : ¬ Ccw u.1 q u.2)
    (h : ¬ Linked u.1 u.2 w.1 w.2) : Within u w ∨ Within w u ∨ Separate u w := by
  refine (compare_intervals h).imp_right (.imp_right (·.resolve_right fun cover => hw.2.2 ⟨?_, ?_⟩))
  · by_picture [cover, hp, hw.1]
  · by_picture [cover, hq, hw.2.1]

/-- Disjoint intervals lie in the same cyclic order as their ends. -/
theorem ccw_of_ends (uv : Separate u v) (vw : Separate v w) (wu : Separate w u) (hp : HasEnd u p) (hq : HasEnd v q)
    (hr : HasEnd w r) (hx : Hides u x) (hy : Hides v y) (hz : Hides w z) (h : Ccw p q r) : Ccw x y z := by
  have move {u : Chord} {p x q r : Cusp} (hp : HasEnd u p) (hx : Hides u x) (hq : ¬ Ccw u.1 q u.2)
      (hr : ¬ Ccw u.1 r u.2) (h : Ccw p q r) : Ccw q r x := by by_picture [hp, hx, hq, hr, h]
  have out {u v : Chord} {q : Cusp} (uv : Separate u v) (hq : HasEnd v q ∨ Hides v q) : ¬ Ccw u.1 q u.2 := by
    by_picture [uv, hq]
  exact move hr hz (out wu (.inr hx)) (out vw.symm (.inr hy)) <|
    move hq hy (out vw (.inl hr)) (out uv.symm (.inr hx)) <|
    move hp hx (out uv (.inl hq)) (out wu.symm (.inl hr)) h

theorem hides_smul (hγ : PreservesOrder γ) : Hides (γ • u) (γ x) ↔ Hides u x := by
  simp only [Hides, smul_chord, hγ.ccw_iff, γ.injective.eq_iff]

theorem within_smul (hγ : PreservesOrder γ) : Within (γ • u) (γ • w) ↔ Within u w := by
  simp only [Within, smul_chord, hγ.ccw_iff, γ.injective.eq_iff]

theorem separate_smul (hγ : PreservesOrder γ) : Separate (γ • u) (γ • v) ↔ Separate u v := by
  simp only [Separate, smul_chord, hγ.ccw_iff, γ.injective.eq_iff]

end Combing

end MappingClasses
