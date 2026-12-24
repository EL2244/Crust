import MappingClasses.Closed.Pushing.Flags
import MappingClasses.Compute.Sequences

/-!
# Bisecting the route between two triangles

An oriented Farey edge stands for the triangle on its left. The triangles form a tree, and the *route* between two of
them is the shortest path in that tree. It may be exponentially long. But its edges are those that one chord crosses, so
we can compute any one of them, and find by bisection where a property of triangles is lost. In this way we also find
the median of three triangles.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

variable {E X Z : Chord} {x y z : Cusp}

open Classical in
/-- The corner of the triangle `X` that faces away from `Z`. -/
def farCorner (X Z : Chord) : Cusp :=
  if ¬ OnLeft X Z then apex X.1 X.2 else if ¬ OnLeft (X.2, apex X.1 X.2) Z then X.1 else X.2

/-- A triangle lies on the left of an edge if one of its corners does. -/
theorem FareyTriangle.onLeft_iff_corner (t : FareyTriangle x y z) (hE : Farey E.1 E.2) :
    OnLeft E (x, y) ↔ Ccw E.1 E.2 x ∨ Ccw E.1 E.2 y ∨ Ccw E.1 E.2 z := by
  dsimp only [OnLeft]
  by_picture [t.ccw, hE.ne, hE.not_linked t.farey, hE.not_linked t.rotate.farey, hE.not_linked t.rotate.rotate.farey]

theorem FareyTriangle.onLeft_next (t : FareyTriangle x y z) (hE : Farey E.1 E.2) :
    OnLeft E (x, y) ↔ OnLeft E (y, z) := by
  rw [t.onLeft_iff_corner hE, t.rotate.onLeft_iff_corner hE, or_rotate]

private theorem onLeft_of_farCorner (hE : Farey E.1 E.2) (hX : Farey X.1 X.2) (h : Ccw E.1 E.2 (farCorner X Z)) :
    OnLeft E X := by
  refine (hX.triangle.onLeft_iff_corner hE).2 ?_
  unfold farCorner at h
  split_ifs at h <;> simp [h]

private theorem ccw_farCorner (hE : Farey E.1 E.2) (hX : Farey X.1 X.2) (ne : Z.1 ≠ Z.2) (left : OnLeft E X)
    (right : ¬ OnLeft E Z) : Ccw E.1 E.2 (farCorner X Z) := by
  have t := hX.triangle
  have within : ¬ Ccw E.2 E.1 X.1 ∧ ¬ Ccw E.2 E.1 X.2 ∧ ¬ Ccw E.2 E.1 (apex X.1 X.2) := by
    by_picture [left, t.ccw, hE.not_linked t.farey, hE.not_linked t.rotate.farey, hE.not_linked t.rotate.rotate.farey]
  unfold farCorner
  split_ifs with first second <;> dsimp only [OnLeft] at *
  · by_picture [hE.ne, t.ccw, within, right, first, second, ne]
  · by_picture [hE.ne, t.ccw, within, right, first, second, ne]
  · by_picture [hE.ne, t.ccw, within, right, first, ne]

/-- The edges between two triangles are those that the chord between their far corners crosses. -/
theorem mem_edgesCrossed_farCorner (hX : Farey X.1 X.2) (hZ : Farey Z.1 Z.2) :
    E ∈ edgesCrossed (farCorner X Z) (farCorner Z X) ↔ Farey E.1 E.2 ∧ ¬ OnLeft E X ∧ OnLeft E Z := by
  refine and_congr_right fun hE => ?_
  rw [← onLeft_swap hE.ne hX.ne]
  refine ⟨.imp (onLeft_of_farCorner (E := E.swap) hE.symm hX) (onLeft_of_farCorner hE hZ), fun ⟨h, h'⟩ => ?_⟩
  exact ⟨ccw_farCorner (E := E.swap) hE.symm hX hZ.ne h fun k => (onLeft_swap hE.ne hZ.ne).1 k h',
    ccw_farCorner hE hZ hX.ne h' ((onLeft_swap hE.ne hX.ne).1 h)⟩

/-- The property `g` of an edge depends only on the triangle on its left. -/
def OfTriangles (g : Chord → Prop) : Prop := ∀ x y z, FareyTriangle x y z → g (x, y) → g (y, z)

variable {g : Chord → Prop}

/-- Two triangles that no edge separates are the same. -/
private theorem OfTriangles.of_forall (hg : OfTriangles g) (hX : Farey X.1 X.2) (hZ : Farey Z.1 Z.2)
    (h : ∀ E : Chord, Farey E.1 E.2 → OnLeft E Z → OnLeft E X) (start : g X) : g Z := by
  obtain ⟨x, y⟩ := Z
  have t := hZ.triangle
  generalize apex (x, y).1 (x, y).2 = z at t
  have h₁ := h (x, y) hZ (onLeft_self _)
  have h₂ := h (y, z) t.rotate.farey (.inl t.rotate.ccw)
  have h₃ := h (z, x) t.rotate.rotate.farey (.inr (.inl ⟨.inr rfl, t.rotate.rotate.ccw⟩))
  obtain ⟨u, v⟩ := X
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : u = x ∧ v = y ∨ u = y ∧ v = z ∨ u = z ∧ v = x := by
    dsimp only [OnLeft] at *
    by_picture [t.ccw, h₁, h₂, h₃, hX.not_linked t.farey, hX.not_linked t.rotate.farey,
      hX.not_linked t.rotate.rotate.farey]
  exacts [start, hg _ _ _ t.rotate.rotate (hg _ _ _ t.rotate start), hg _ _ _ t.rotate.rotate start]

/-- An edge on the route from `X` to `Z` at which the property `g` is lost. -/
def lostAt (g : Chord → Prop) (X Z : Chord) : Chord :=
  let a := farCorner X Z
  let b := farCorner Z X
  (crossedEdge a b (bisect (fun k => k < weight a b ∧ g (crossedEdge a b k).swap) (weight a b))).swap

/-- The route from `X` to `Z` loses the property `g` when it crosses the edge `E` from left to right. -/
structure IsLostAt (g : Chord → Prop) (X Z E : Chord) : Prop where
  farey : Farey E.1 E.2
  left : OnLeft E X
  right : ¬ OnLeft E Z
  before : g E
  after : ¬ g E.swap

/-- If a property holds at the beginning of a route and fails at its end, bisection finds a step at which it is lost. -/
theorem OfTriangles.isLostAt (hg : OfTriangles g) (hX : Farey X.1 X.2) (hZ : Farey Z.1 Z.2) (start : g X)
    (stop : ¬ g Z) : IsLostAt g X Z (lostAt g X Z) := by
  have between {E : Chord} := (mem_edgesCrossed_farCorner (E := E) hX hZ).symm.trans mem_edgesCrossed_iff_crossedEdge
  dsimp only [lostAt]
  generalize farCorner X Z = a, farCorner Z X = b at between
  have listed {k : ℕ} (lt : k < weight a b) := between.2 ⟨k, lt, rfl⟩
  have pos : 0 < weight a b := Nat.pos_of_ne_zero fun zero => stop <| hg.of_forall hX hZ (fun E hE left => by
    by_contra right
    simpa [zero] using between.1 ⟨hE, right, left⟩) start
  have ne : a ≠ b := fun eq => pos.ne' (weight_eq_zero_iff.2 (.inl eq))
  -- An edge that lies before one of the listed edges has `Z` on its left, and one that lies after has `X` on its right.
  have earlier {E : Chord} {k : ℕ} (lt : k < weight a b) (hE : Farey E.1 E.2) (right : ¬ OnLeft E X)
      (left : OnLeft E (crossedEdge a b k).swap) : ∃ j < k, crossedEdge a b j = E := by
    obtain ⟨hF, rightF, leftF⟩ := listed lt
    dsimp only [OnLeft, Prod.swap] at left
    have beyond : Beyond E.1 E.2 (crossedEdge a b k).1 (crossedEdge a b k).2 := by
      by_picture [hE.ne, hF.ne, hE.not_linked hF, left, right, rightF, hX.ne]
    obtain ⟨j, -, rfl⟩ := between.1 ⟨hE, right, by by_picture [hE.ne, hF.ne, beyond, leftF]⟩
    exact ⟨j, lt_of_not_ge fun le => by by_picture [hE.ne, left, beyond_crossedEdge ne le], rfl⟩
  have later {E Y : Chord} {k : ℕ} (lt : k < weight a b) (hE : Farey E.1 E.2) (right : ¬ OnLeft E (crossedEdge a b k))
      (left : OnLeft E Y) (leftY : OnLeft (crossedEdge a b k) Y) : ¬ OnLeft E X ∧ ∀ j ≤ k, crossedEdge a b j ≠ E := by
    obtain ⟨hF, rightF, -⟩ := listed lt
    have beyond : Beyond (crossedEdge a b k).1 (crossedEdge a b k).2 E.1 E.2 := by
      by_picture [hE.ne, hF.ne, hE.not_linked hF, right, left, leftY]
    refine ⟨by by_picture [hE.ne, hF.ne, beyond, rightF], ?_⟩
    rintro j le rfl
    by_picture [hE.ne, hF.ne, right, beyond_crossedEdge ne le]
  have first : g (crossedEdge a b 0).swap := hg.of_forall (Z := Prod.swap _) hX (listed pos).1.symm
    (fun E hE left => by_contra fun right => by simpa using earlier pos hE right left) start
  obtain ⟨lt, ⟨-, before⟩, after⟩ := bisect_spec (p := fun k => k < weight a b ∧ g (crossedEdge a b k).swap)
    (N := weight a b) ⟨pos, first⟩ (by simp)
  generalize bisect _ _ = k at lt before after
  obtain ⟨hF, rightF, leftF⟩ := listed lt
  refine ⟨hF.symm, (onLeft_swap hF.ne hX.ne).2 rightF, fun h => (onLeft_swap hF.ne hZ.ne).1 h leftF,
    before, fun on => ?_⟩
  -- The triangle after edge `k` is the one before edge `k + 1`, or else it is `Z`.
  by_cases more : k + 1 < weight a b
  · refine after ⟨more,
      hg.of_forall (Z := Prod.swap _) hF (listed more).1.symm (fun E hE left => by_contra fun right => ?_) on⟩
    by_cases same : crossedEdge a b (k + 1) = crossedEdge a b k
    · exact after ⟨more, same ▸ before⟩
    obtain ⟨rightX, new⟩ := later lt hE right left (by
      dsimp only [OnLeft, Prod.swap]
      by_picture [hF.ne, (listed more).1.ne, beyond_crossedEdge ne k.le_succ, Prod.ext_iff.not.1 same])
    obtain ⟨j, le, eq⟩ := earlier more hE rightX left
    exact new j (by omega) eq
  · refine stop (hg.of_forall hF hZ (fun E hE left => by_contra fun right => ?_) on)
    obtain ⟨rightX, new⟩ := later lt hE right left leftF
    obtain ⟨j, le, eq⟩ := between.1 ⟨hE, rightX, left⟩
    exact new j (by omega) eq

@[ptime] theorem ptime_lostAt {A : Type} {e : A → Tree} {g : A → Chord → Prop} {X Z : A → Chord}
    (hg : PDec (ext e fun _ => Chord) fun p => g p.1 p.2) (hX : PTime e X) (hZ : PTime e Z) :
    PTime e fun a => lostAt (g a) (X a) (Z a) := by
  have start : PTime e fun a => farCorner (X a) (Z a) := by polytime
  have stop : PTime e fun a => farCorner (Z a) (X a) := by polytime
  have edge : PolyTime fun p : Cusp × Cusp × Binary ℕ => crossedEdge p.1 p.2.1 p.2.2.val := by polytime
  dsimp only [lostAt]
  polytime

/-! ## Medians -/

/-- Some side of the triangle `X` has both `Y` and `Z` beyond it. -/
def Together (Y Z X : Chord) : Prop :=
  ∃ E ∈ [X, (X.2, apex X.1 X.2), (apex X.1 X.2, X.1)], ¬ OnLeft E Y ∧ ¬ OnLeft E Z

variable {Y : Chord}

theorem together_iff (hX : Farey X.1 X.2) (hY : Y.1 ≠ Y.2) (hZ : Z.1 ≠ Z.2) :
    Together Y Z X ↔ ∃ E : Chord, Farey E.1 E.2 ∧ OnLeft E X ∧ ¬ OnLeft E Y ∧ ¬ OnLeft E Z := by
  have t := hX.triangle
  simp only [Together, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  refine ⟨?_, fun ⟨E, hE, left, h, h'⟩ => ?_⟩
  · rintro (h | h | h)
    exacts [⟨_, hX, onLeft_self X, h⟩, ⟨(_, _), t.rotate.farey, .inl t.rotate.ccw, h⟩,
      ⟨(_, _), t.rotate.rotate.farey, .inr (.inl ⟨.inr rfl, t.rotate.rotate.ccw⟩), h⟩]
  have beyond {u v : Cusp} (ne : u ≠ v) (b : Beyond E.1 E.2 u v) : ¬ OnLeft (u, v) Y ∧ ¬ OnLeft (u, v) Z := by
    constructor <;> dsimp only [OnLeft]
    exacts [by by_picture [hE.ne, ne, b, h, hY], by by_picture [hE.ne, ne, b, h', hZ]]
  refine .imp (beyond hX.ne) (.imp (beyond t.ccw.ne₂₃) (beyond t.ccw.ne₁₃.symm)) ?_
  by_picture [left, hE.ne, t.ccw, hE.not_linked t.farey, hE.not_linked t.rotate.farey,
    hE.not_linked t.rotate.rotate.farey]

open Classical in
/-- The triangle in which the routes between three triangles part. -/
def medianTriangle (X Y Z : Chord) : Chord := if Together Y Z X then (lostAt (Together Y Z) X Y).swap else X

/-- No edge separates the triangle `K` from two of the three others. -/
structure IsMedianTriangle (X Y Z K : Chord) : Prop where
  farey : Farey K.1 K.2
  most : ∀ E : Chord, Farey E.1 E.2 → OnLeft E K →
    (OnLeft E X ∨ OnLeft E Y) ∧ (OnLeft E X ∨ OnLeft E Z) ∧ (OnLeft E Y ∨ OnLeft E Z)

theorem Together.isLostAt (h : Together Y Z X) (hX : Farey X.1 X.2) (hY : Farey Y.1 Y.2) (hZ : Z.1 ≠ Z.2) :
    IsLostAt (Together Y Z) X Y (lostAt (Together Y Z) X Y) := by
  refine OfTriangles.isLostAt (fun x y z t h => ?_) hX hY h fun h => ?_
  · obtain ⟨E, hE, left, h⟩ := (together_iff (X := (x, y)) t.farey hY.ne hZ).1 h
    exact (together_iff (X := (y, z)) t.rotate.farey hY.ne hZ).2 ⟨E, hE, (t.onLeft_next hE).1 left, h⟩
  · obtain ⟨E, -, left, right, -⟩ := (together_iff hY hY.ne hZ).1 h
    exact right left

/-- The median is where, coming from `X`, we first have `Y` and `Z` beyond different sides. -/
theorem isMedianTriangle (hX : Farey X.1 X.2) (hY : Farey Y.1 Y.2) (hZ : Z.1 ≠ Z.2) :
    IsMedianTriangle X Y Z (medianTriangle X Y Z) := by
  have apart {K E : Chord} (hK : Farey K.1 K.2) (h : ¬ Together Y Z K) (hE : Farey E.1 E.2) (left : OnLeft E K) :
      OnLeft E Y ∨ OnLeft E Z := by_contra fun no => h ((together_iff hK hY.ne hZ).2 ⟨E, hE, left, not_or.1 no⟩)
  unfold medianTriangle
  split_ifs with h
  swap
  · exact ⟨hX, fun E hE left => ⟨.inl left, .inl left, apart hX h hE left⟩⟩
  obtain ⟨hF, leftX, rightY, before, after⟩ := h.isLostAt hX hY hZ
  generalize lostAt (Together Y Z) X Y = F at *
  have rightZ : ¬ OnLeft F Z := by
    obtain ⟨E, hE, left, h, h'⟩ := (together_iff hF hY.ne hZ).1 before
    have beyond : Beyond E.1 E.2 F.1 F.2 := by by_picture [hE.ne, hF.ne, hE.not_linked hF, left, h, rightY, hY.ne]
    by_picture [hE.ne, hF.ne, beyond, h']
  refine ⟨hF.symm, fun E hE left => ?_⟩
  have one {W : Chord} (ne : W.1 ≠ W.2) (right : ¬ OnLeft F W) : OnLeft E X ∨ OnLeft E W := by
    dsimp only [OnLeft, Prod.swap] at left
    obtain b | b : Beyond E.1 E.2 F.1 F.2 ∨ Beyond E.1 E.2 F.2 F.1 := by
      by_picture [hE.ne, hF.ne, hE.not_linked hF, left]
    exacts [.inl (by by_picture [hE.ne, hF.ne, b, leftX]), .inr (by by_picture [hE.ne, hF.ne, b, right, ne])]
  exact ⟨one hY.ne rightY, one hZ rightZ, apart (K := F.swap) hF.symm after hE left⟩

@[polytime] theorem polyTime_medianTriangle :
    PolyTime fun p : Chord × Chord × Chord => medianTriangle p.1 p.2.1 p.2.2 := by
  polytime

end MappingClasses
