import MappingClasses.Groups.DehnNielsenBaer
import MappingClasses.Growth.Monogon

/-!
# The arc that grows on a side

Given a class and an arc system, we assign to each side of the system an arc that can be added to it, its *sprout*. The
rule involves no choice (`Sprout.unique`) and commutes with conjugation (`Sprout.map`). It fails only if the side runs
beside a reducing curve, and it gives nothing new only if the side belongs to a triangle.
-/

noncomputable section

namespace MappingClasses.Growth

open Equiv Triangulation

/-- The arc that grows on the left of the side `x y` of the system `E`. It cuts off the next corner if it can. Otherwise
it is a spoke, or it comes from the first image of the side that escapes. -/
inductive Sprout (T : Triangulation) (f : Perm Cusp) (E : Set Chord) (x y : Cusp) : Chord → Prop
  | ear {z} (corner : IsCorner E x y z) (ne : ¬ T.SameArc (x, y) (y, z)) : Sprout T f E x y (x, z)
  | spoke {γ z p} (monogon : IsMonogon T E γ x y z) (fixed : γ p = p) : Sprout T f E x y (y, p)
  | segment {γ z n q v} (monogon : IsMonogon T E γ x y z) (free : ∀ p, γ p ≠ p) (le : n ≤ T.size)
      (trapped : ∀ i < n, ∀ q, ¬ Escapes (T.arcs {f ^ i • (x, y)}) γ x z q)
      (first : IsFirstEscape (T.arcs {f ^ n • (x, y)}) γ x z q) (slides : Slides E y q v) : Sprout T f E x y (y, v)

variable {T T' : Triangulation} {E E' : Set Chord} {f f' γ ψ : Perm Cusp} {q v x y z : Cusp} {a a' c c' : Chord}

/-- The sprout can be added to the system. -/
theorem Sprout.isArcSystem (h : Sprout T f E x y c) (hf : IsLift T T f) (hE : T.IsLiftedSystem E) :
    T.IsArcSystem (insert c E) := by
  cases h with
  | ear corner ne => exact hE.insert_ear corner ne
  | spoke monogon fixed => exact monogon.insert_spoke fixed
  | segment monogon free _ _ first slides =>
    exact monogon.insert_segment free ((hE.isArcSystem.isArc monogon.corner.first).map (hf.pow _)).isArcSystem.lifted
      first slides

/-- If the sprout is in the system already, then the side belongs to a triangle. -/
theorem Sprout.triangle (h : Sprout T f E x y c) (mem : c ∈ E) (next : IsCorner E x y z) : (x, z) ∈ E := by
  cases h with
  | ear corner => exact corner.unique next ▸ mem
  | spoke monogon fixed => exact absurd mem (monogon.spoke_notMem fixed)
  | segment monogon free _ _ first slides => exact absurd mem (monogon.segment_notMem free first.escapes.1 slides)

/-- A side has at most one sprout. -/
theorem Sprout.unique (h : Sprout T f E x y c) (h' : Sprout T f E x y c') : c = c' := by
  cases h with
  | ear corner ne =>
    cases h' with
    | ear corner' => rw [corner.unique corner']
    | spoke monogon' | segment monogon' => exact absurd (monogon'.corner.unique corner ▸ monogon'.sameArc) ne
  | @spoke γ z p monogon fixed =>
    cases h' with
    | ear corner' ne => exact absurd (monogon.corner.unique corner' ▸ monogon.sameArc) ne
    | @spoke _ _ p' monogon' fixed' =>
      obtain ⟨-, rfl⟩ := monogon.unique monogon'
      rw [show p' = p from not_not.1 fun ne => (monogon.ccw_of_fixed fixed ne).ne₂₃ fixed']
    | segment monogon' free => exact absurd ((monogon.unique monogon').2 ▸ fixed) (free p)
  | @segment γ z n q v monogon free _ trapped first slides =>
    cases h' with
    | ear corner' ne => exact absurd (monogon.corner.unique corner' ▸ monogon.sameArc) ne
    | @spoke _ _ p monogon' fixed => exact absurd ((monogon'.unique monogon).2 ▸ fixed) (free p)
    | @segment _ _ n' q' v' monogon' _ _ trapped' first' slides' =>
      obtain ⟨rfl, rfl⟩ := monogon.unique monogon'
      obtain rfl : n = n' := le_antisymm (not_lt.1 fun lt => trapped _ lt _ first'.escapes)
        (not_lt.1 fun lt => trapped' _ lt _ first.escapes)
      obtain rfl : q = q' := by
        by_picture [(monogon.order_of_far free first.escapes.1).2.2, (monogon.order_of_far free first'.escapes.1).2.2,
          first.first first'.escapes, first'.first first.escapes]
      rw [slides.unique slides']

/-! ## The rule commutes with conjugation -/

/-- `ψ` maps the chords in `E` onto those in `E'`. -/
def MapsOnto (ψ : Perm Cusp) (E E' : Set Chord) : Prop := ∀ u v, (ψ u, ψ v) ∈ E' ↔ (u, v) ∈ E

theorem mapsOnto_arcs_singleton (hψ : IsLift T T' ψ) (same : T'.SameArc (ψ • a) a') :
    MapsOnto ψ (T.arcs {a}) (T'.arcs {a'}) := fun u v => by
  have key {b b' : Chord} (same : T'.SameArc (ψ • b) b') : T'.SameArc b' (ψ u, ψ v) ↔ T.SameArc b (u, v) :=
    Iff.trans ⟨same.trans, same.symm.trans⟩ (sameArc_smul_iff (b := (u, v)) hψ)
  simp only [arcs, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
  exact or_congr (key same) (key (b := a.swap) same.swap)

namespace MapsOnto

variable (h : MapsOnto ψ E E') (hψ : IsLift T T' ψ)
include h hψ

theorem isCorner (corner : IsCorner E x y z) : IsCorner E' (ψ x) (ψ y) (ψ z) := by
  refine ⟨(h _ _).2 corner.first, (h _ _).2 corner.second, hψ.ccw corner.ccw, fun {w} mem => ?_⟩
  obtain ⟨w, rfl⟩ := ψ.surjective w
  exact mt hψ.ccw_iff.1 (corner.empty ((h _ _).1 mem))

theorem misses (misses : Misses E x y) : Misses E' (ψ x) (ψ y) := fun {u v} mem => by
  obtain ⟨u, rfl⟩ := ψ.surjective u
  obtain ⟨v, rfl⟩ := ψ.surjective v
  exact mt hψ.linked_iff.1 (misses ((h _ _).1 mem))

theorem slides (slides : Slides E y q v) : Slides E' (ψ y) (ψ q) (ψ v) :=
  slides.imp (fun ⟨misses, eq⟩ => ⟨h.misses hψ misses, congrArg ψ eq⟩) fun ⟨b, first⟩ =>
    ⟨ψ b, (h _ _).2 first.mem, hψ.ccw first.right, hψ.ccw first.left, h.misses hψ first.misses_right,
      h.misses hψ first.misses_left⟩

theorem isMonogon (hE' : T'.IsLiftedSystem E') (monogon : IsMonogon T E γ x y z) :
    IsMonogon T' E' (ψ * γ * ψ⁻¹) (ψ x) (ψ y) (ψ z) :=
  ⟨hE', h.isCorner hψ monogon.corner, hψ.conj_mem monogon.mem, by simp [monogon.middle], by simp [monogon.last]⟩

theorem escapes_iff : Escapes E' (ψ * γ * ψ⁻¹) (ψ x) (ψ z) (ψ q) ↔ Escapes E γ x z q := by
  rw [Escapes, Escapes, apply_mem_leftOf_conj hψ.preservesOrder, ψ.surjective.exists]
  simp only [h _ _, hψ.ccw_iff]

end MapsOnto

/-- A conjugator takes sprouts to sprouts. -/
theorem Sprout.map (h : Sprout T f E x y c) (hf : IsLift T T f) (hψ : Conjugates T T' ψ f f')
    (hE' : T'.IsLiftedSystem E') (onto : MapsOnto ψ E E') : Sprout T' f' E' (ψ x) (ψ y) (ψ • c) := by
  have lift := hψ.isLift
  have images (i : ℕ) : MapsOnto ψ (T.arcs {f ^ i • (x, y)}) (T'.arcs {f' ^ i • (ψ x, ψ y)}) :=
    mapsOnto_arcs_singleton lift (.symm ⟨_, (hψ.pow hf i).mem, by simp [smul_chord], by simp [smul_chord]⟩)
  cases h with
  | @ear z corner ne =>
    exact .ear (onto.isCorner lift corner) (mt (sameArc_smul_iff (a := (x, y)) (b := (y, z)) lift).1 ne)
  | spoke monogon fixed => exact .spoke (onto.isMonogon lift hE' monogon) (by simp [fixed])
  | segment monogon free le trapped first slides =>
    refine .segment (onto.isMonogon lift hE' monogon) (ψ.surjective.forall.2 fun p => by simpa using free p)
      (le.trans lift.size_eq.le)
      (fun i lt => ψ.surjective.forall.2 fun q => mt ((images i).escapes_iff lift).1 (trapped i lt q))
      ⟨((images _).escapes_iff lift).2 first.escapes, fun {q'} escapes => ?_⟩ (onto.slides lift slides)
    obtain ⟨q', rfl⟩ := ψ.surjective q'
    exact mt lift.ccw_iff.1 (first.first (((images _).escapes_iff lift).1 escapes))

end MappingClasses.Growth
