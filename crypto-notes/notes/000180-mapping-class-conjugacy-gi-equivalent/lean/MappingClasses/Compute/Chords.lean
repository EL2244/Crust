import MappingClasses.Compute.CuspCode
import MappingClasses.Cover.Weight
import MappingClasses.Arcs.Defs

/-!
# Computing in the Farey tessellation

A *chord* is a pair of cusps, which stands for the geodesic between them. We decide the cyclic order of cusps and
whether a chord is an edge, and find the corner in which a chord begins, the turns that it takes, and its weight.

Every question about an edge and a cusp is answered by moving the edge to the base edge and reading the address of the
cusp. Two cusps are compared where their addresses part. The corner in which a chord begins is found by walking there
from its other end.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Compressed

/-! ## What is to be computed -/

section Definitions

variable {γ : Perm Cusp} {a b y z : Cusp} {E c d : Chord}

open Classical in
/-- The turns that lead from the edge `E` to the cusp `z` on its left. -/
@[irreducible] def turnWord (E : Chord) (z : Cusp) : Word Bool :=
  if h : Farey E.1 E.2 ∧ Ccw E.1 E.2 z then ⟨(exists_walkApex h.1 h.2).choose⟩ else default

theorem walkApex_turnWord (h : Farey E.1 E.2) (left : Ccw E.1 E.2 z) : walkApex E (turnWord E z).toList = z := by
  rw [turnWord, dite_eq_left ⟨h, left⟩]
  exact (exists_walkApex h left).choose_spec

theorem turnWord_walkApex (h : Farey E.1 E.2) (w : List Bool) : turnWord E (walkApex E w) = ⟨w⟩ :=
  Word.ext (walkApex_injective h (walkApex_turnWord h (ccw_walkApex h w)))

theorem walkEdge_turnWord {F : Chord} (h : Farey E.1 E.2) (h' : Farey F.1 F.2) (beyond : Beyond E.1 E.2 F.1 F.2) :
    walkEdge E (turnWord E (apex F.1 F.2)).toList = F := by
  obtain ⟨w, rfl⟩ := exists_walkEdge h h' beyond
  rw [← walkApex, turnWord_walkApex h]

open Classical in
/-- The edge that is reached from the edge `E` by a compressed sequence of turns. -/
@[irreducible] def walkWord (E : Chord) (w : Word Bool) : Chord := if Farey E.1 E.2 then walkEdge E w.toList else E

theorem walkWord_eq (h : Farey E.1 E.2) (w : Word Bool) : walkWord E w = walkEdge E w.toList := by
  rw [walkWord, ite_eq_left h]

theorem exists_cornerOf (ne : a ≠ b) : ∃ y, Farey a y ∧ (b = y ∨ Ccw y b (apex a y)) := by
  by_cases edge : Farey a b
  · exact ⟨b, edge, .inl rfl⟩
  obtain ⟨E, t, h⟩ := exists_first_edge ne edge
  exact ⟨E.2, t.rotate.rotate.farey, .inr (t.rotate.rotate.apex_eq ▸ h.rotate)⟩

/-- The chord from `a` to `b` is the edge from `a` to `cornerOf a b`, or begins in the corner on the left of that
edge. -/
@[irreducible] def cornerOf (a b : Cusp) : Cusp := if h : a = b then a else (exists_cornerOf h).choose

theorem cornerOf_spec (ne : a ≠ b) :
    Farey a (cornerOf a b) ∧ (b = cornerOf a b ∨ Ccw (cornerOf a b) b (apex a (cornerOf a b))) := by
  rw [cornerOf, dite_eq_right ne]
  exact (exists_cornerOf ne).choose_spec

theorem FareyTriangle.cornerOf_eq (t : FareyTriangle a y z) (h : b = y ∨ Ccw y b z) : cornerOf a b = y := by
  obtain ⟨edge, h'⟩ := cornerOf_spec (a := a) (b := b) (by by_picture [t.ccw, h])
  by_picture [t.ccw, h, edge.triangle.ccw, h', edge.not_linked t.rotate.farey,
    t.farey.not_linked edge.triangle.rotate.farey]

theorem Farey.cornerOf_eq (h : Farey a b) : cornerOf a b = b := h.triangle.cornerOf_eq (.inl rfl)

theorem modular.cornerOf_apply (h : γ ∈ modular) (a b : Cusp) : cornerOf (γ a) (γ b) = γ (cornerOf a b) := by
  by_cases ne : a = b
  · simp [cornerOf, ne]
  obtain ⟨edge, side⟩ := cornerOf_spec ne
  exact (edge.triangle.map h).cornerOf_eq (side.imp (congrArg γ) (modular.preservesOrder h ·))

/-- The first edge that the chord from `a` to `b` crosses. -/
def firstEdge (a b : Cusp) : Chord := (apex a (cornerOf a b), cornerOf a b)

theorem fareyTriangle_firstEdge (ne : a ≠ b) : FareyTriangle (firstEdge a b).2 (firstEdge a b).1 a :=
  (cornerOf_spec ne).1.triangle.rotate

theorem ccw_firstEdge (ne : a ≠ b) (h : ¬ Farey a b) : Ccw (firstEdge a b).1 (firstEdge a b).2 b :=
  let ⟨edge, side⟩ := cornerOf_spec ne
  (side.resolve_left fun eq => h (eq ▸ edge)).rotate.rotate

/-- The turns that the chord from `a` to `b` takes between the edges that it crosses. -/
def chordTurns (a b : Cusp) : Word Bool := turnWord (firstEdge a b) b

theorem walkApex_chordTurns (ne : a ≠ b) (h : ¬ Farey a b) : walkApex (firstEdge a b) (chordTurns a b).toList = b :=
  walkApex_turnWord (fareyTriangle_firstEdge ne).farey.symm (ccw_firstEdge ne h)

theorem weight_eq_length_chordTurns (ne : a ≠ b) (h : ¬ Farey a b) :
    weight a b = (chordTurns a b).toList.length + 1 := by
  rw [← weight_walkApex (fareyTriangle_firstEdge ne), walkApex_chordTurns ne h]

/-- The member of the modular group that takes the base edge to the edge at which a chord begins. -/
def ofChord (c : Chord) : Perm Cusp := ofEdge c.1 (cornerOf c.1 c.2)

theorem ofChord_mem (c : Chord) : ofChord c ∈ modular := ofEdge_mem _ _

theorem modular.ofChord_apply (h : γ ∈ modular) (ne : a ≠ b) : ofChord (γ a, γ b) = γ * ofChord (a, b) := by
  rw [ofChord, modular.cornerOf_apply h, modular.ofEdge_apply h (cornerOf_spec ne).1, ofChord]

open Classical in
/-- The member of the modular group that takes the chord `c` to the chord `d` if there is exactly one, and otherwise
`1`. -/
@[irreducible] def carry (c d : Chord) : Perm Cusp :=
  if h : c.1 ≠ c.2 ∧ ∃ γ ∈ modular, γ c.1 = d.1 ∧ γ c.2 = d.2 then h.2.choose else 1

theorem carry_mem (c d : Chord) : carry c d ∈ modular := by
  unfold carry
  split
  next h => exact h.2.choose_spec.1
  next => exact one_mem _

theorem carry_eq {c d : Chord} {γ : Perm Cusp} (hγ : γ ∈ modular) (ne : c.1 ≠ c.2) (h₁ : γ c.1 = d.1)
    (h₂ : γ c.2 = d.2) : carry c d = γ := by
  have h : ∃ γ ∈ modular, γ c.1 = d.1 ∧ γ c.2 = d.2 := ⟨γ, hγ, h₁, h₂⟩
  rw [carry, dite_eq_left ⟨ne, h⟩]
  exact modular.ext h.choose_spec.1 hγ ne (h.choose_spec.2.1.trans h₁.symm) (h.choose_spec.2.2.trans h₂.symm)

/-- A walk that begins with a right turn ends before the cusp that faces it, and one that begins with a left turn ends
after that cusp. -/
theorem ccw_walkApex_cons (h : Farey E.1 E.2) (w : List Bool) :
    Ccw E.2 (walkApex E (false :: w)) (walkApex E []) ∧ Ccw (walkApex E []) (walkApex E (true :: w)) E.1 :=
  ⟨(ccw_walkApex (farey_turnEdge h false) w).rotate, (ccw_walkApex (farey_turnEdge h true) w).rotate⟩

/-- The ends of two walks are ordered as the turns at which they part. -/
theorem ccw_walkApex_iff (h : Farey E.1 E.2) (u v : List Bool) : Ccw E.2 (walkApex E u) (walkApex E v) ↔
    u[commonPrefixLength u v]? = some false ∨ v[commonPrefixLength u v]? = some true := by
  obtain ⟨p, u, v, rfl, rfl, length, part⟩ := exists_commonPrefix u v
  have edge := farey_walkEdge h p
  have beyond := beyond_walkEdge h p
  have split (w : List Bool) : walkApex E (p ++ w) = walkApex (walkEdge E p) w := by simp [walkApex, walkEdge_append]
  simp only [length, split, List.getElem?_append_right le_rfl, Nat.sub_self]
  generalize walkEdge E p = F at edge beyond
  refine Iff.trans (b := Ccw F.2 (walkApex F u) (walkApex F v))
    (by by_picture [h.ne, beyond, ccw_walkApex edge u, ccw_walkApex edge v]) ?_
  have middle := ccw_walkApex edge []
  have hu := ccw_walkApex_cons edge u.tail
  have hv := ccw_walkApex_cons edge v.tail
  rcases u with _ | ⟨_ | _, u⟩ <;> rcases v with _ | ⟨_ | _, v⟩ <;> simp at part hu hv ⊢
  · exact hv.1.asymm
  · by_picture [middle, hv.2]
  · exact hu.1
  · by_picture [middle, hu.1, hv.2]
  · by_picture [middle, hu.2]
  · by_picture [middle, hu.2, hv.1]

end Definitions

/-! ## The algorithms -/

variable {A : Type} {e : A → Tree} {x y z : A → Cusp} {γ : A → Perm Cusp} {c d E : A → Chord} {w : A → Word Bool}

/-- The order of two cusps can be read from their addresses. If they are on the same side of the base edge, we look
where their turns part. Otherwise the negative cusps come first, then `0`, the positive cusps, and `∞`. -/
private theorem ofAddress_lt_iff (p q : Bool × Option (Word Bool)) : ofAddress p < ofAddress q ↔
    if p.1 = q.1 ∧ p.2.isSome ∧ q.2.isSome then
      (p.2.getD default).get? ((p.2.getD default).commonPrefixLength (q.2.getD default)) = some false ∨
      (q.2.getD default).get? ((p.2.getD default).commonPrefixLength (q.2.getD default)) = some true
    else (if p.1 then (if p.2.isSome then 0 else 1) else if p.2.isSome then 2 else 3) <
      (if q.1 then (if q.2.isSome then 0 else 1) else if q.2.isSome then 2 else 3) := by
  have lt : (0 : Cusp) < ⊤ := WithTop.coe_lt_top 0
  have left (w : List Bool) : 0 < walkApex (⊤, 0) w ∧ walkApex (⊤, 0) w < ⊤ := by
    by_picture [lt, show Ccw (⊤ : Cusp) 0 _ from ccw_walkApex (E := (⊤, 0)) farey_base w]
  have right (w : List Bool) : walkApex (0, ⊤) w < 0 := by
    by_picture [lt, show Ccw (0 : Cusp) ⊤ _ from ccw_walkApex (E := (0, ⊤)) farey_base.symm w,
      le_top (a := walkApex (0, ⊤) w)]
  rcases p with ⟨_ | _, _ | ⟨⟨u⟩⟩⟩ <;> rcases q with ⟨_ | _, _ | ⟨⟨v⟩⟩⟩ <;> simp [ofAddress, half, edgeOf]
  case false.some.false.some =>
    rw [← ccw_walkApex_iff (E := (⊤, 0)) farey_base]
    by_picture [left u, left v]
  case true.some.true.some =>
    rw [← ccw_walkApex_iff (E := (0, ⊤)) farey_base.symm]
    by_picture [lt, right u, right v]
  all_goals grind

@[ptime] theorem pdec_cusp_lt (hx : PTime e x) (hy : PTime e y) : PDec e fun a => x a < y a := by
  have eq (a : A) := ofAddress_lt_iff (address (x a)) (address (y a))
  simp only [ofAddress_address] at eq
  exact .congr (by polytime) eq

/-- The cyclic order of three cusps can be decided. -/
@[ptime] theorem pdec_ccw (hx : PTime e x) (hy : PTime e y) (hz : PTime e z) :
    PDec e fun a => Ccw (x a) (y a) (z a) := by
  simp only [ccw_def]
  polytime

private theorem ptime_turnWord_edgeOf (hγ : Spelled e γ) (hz : PTime e z) :
    PTime e fun a => turnWord (edgeOf (γ a)) (z a) := by
  classical
  refine .congr (f := fun a => if Ccw (γ a ⊤) (γ a 0) (z a) then (address ((γ a)⁻¹ (z a))).2.getD default else default)
    (by polytime [Spelled.apply]) fun a => ?_
  split
  next left =>
    have : (γ a)⁻¹ (z a) = ofAddress (false, some (turnWord (edgeOf (γ a)) (z a))) := Perm.inv_eq_iff_eq.2
      ((walkApex_turnWord (E := edgeOf _) (farey_base.map (hγ.mem a)) left).symm.trans
        (walkApex_map (E := (⊤, 0)) (hγ.mem a) farey_base _))
    rw [this, address_ofAddress, Option.getD_some]
  next right => rw [turnWord, dite_eq_right fun h => right h.2]

/-- To find the corner in which the chord from `x` to `y` begins, take an edge at `y` that has `x` as an end or on its
left, and walk from it to the edge that faces `x`. -/
private theorem exists_spelled_corner (hx : PTime e x) (hy : PTime e y) :
    ∃ γ, Spelled e γ ∧ ∀ a, x a ≠ y a → γ a ⊤ = x a ∧ cornerOf (x a) (y a) = γ a 0 := by
  classical
  obtain ⟨δ, hδ, side⟩ : ∃ δ, Spelled e δ ∧ ∀ a, (y a = δ a ⊤ ∨ y a = δ a 0) ∧ ¬ Ccw (δ a 0) (δ a ⊤) (x a) := by
    obtain ⟨γ, hγ, top⟩ := exists_spelled hy
    refine ⟨fun a => if Ccw (γ a 0) (γ a ⊤) (x a) then γ a * S else γ a, by polytime [Spelled.apply], fun a => ?_⟩
    dsimp only
    split
    next h => exact ⟨.inr (by simp [top]), by simp only [Perm.mul_apply, S_top, S_zero]; by_picture [h]⟩
    next h => exact ⟨.inl (top a).symm, h⟩
  obtain ⟨g, hg, walk⟩ : ∃ g, Spelled e g ∧
      ∀ a, walkEdge (edgeOf (δ a)) (turnWord (edgeOf (δ a)) (x a)).toList = edgeOf (g a) :=
    ⟨_, hδ.mul (.turns (ptime_turnWord_edgeOf hδ hx)), fun a => walkEdge_edgeOf (hδ.mem a) _⟩
  refine ⟨fun a => if Ccw (δ a ⊤) (δ a 0) (x a) then (if g a 0 = y a then g a * N * S else g a * N * N)
    else if δ a ⊤ = x a then δ a else δ a * S, by polytime [Spelled.apply], fun a ne => ?_⟩
  have edge := farey_base.map (hδ.mem a)
  by_cases left : Ccw (δ a ⊤) (δ a 0) (x a)
  · have facing := walkApex_turnWord (E := edgeOf _) edge left
    have beyond := beyond_walkEdge (E := edgeOf _) edge (turnWord (edgeOf (δ a)) (x a)).toList
    simp only [walkApex, walk] at facing beyond
    have t := facing ▸ (farey_base.map (hg.mem a)).triangle
    rw [apex_edgeOf (hg.mem a)] at facing
    by_cases last : g a 0 = y a
    · simpa [left, last, facing] using t.rotate.farey.symm.cornerOf_eq
    · simpa [left, last, facing] using
        t.rotate.rotate.cornerOf_eq (b := y a) (by by_picture [left, (side a).1, t.ccw, beyond, last])
  · obtain ⟨h, h'⟩ | ⟨h, h'⟩ : x a = δ a ⊤ ∧ y a = δ a 0 ∨ x a = δ a 0 ∧ y a = δ a ⊤ := by
      by_picture [ne, edge.ne, left, side a]
    · simp [h, h', edge.cornerOf_eq]
    · simp [h, h', edge.symm.cornerOf_eq, farey_base.ne]

@[ptime] theorem ptime_cornerOf (hx : PTime e x) (hy : PTime e y) : PTime e fun a => cornerOf (x a) (y a) := by
  obtain ⟨γ, hγ, corner⟩ := exists_spelled_corner hx hy
  refine (PTime.ite (.eq hx hy) hx (hγ.apply (.const 0))).congr fun a => ?_
  split
  next h => rw [cornerOf, dite_eq_left h]
  next h => exact (corner a h).2

@[ptime] theorem pdec_farey (hx : PTime e x) (hy : PTime e y) : PDec e fun a => Farey (x a) (y a) :=
  ((PDec.ne hx hy).and (.eq (ptime_cornerOf hx hy) hy)).congr fun _ =>
    ⟨fun h => ⟨h.ne, h.cornerOf_eq⟩, fun h => h.2 ▸ (cornerOf_spec h.1).1⟩

@[ptime] protected theorem Compressed.Spelled.ofEdge (hx : PTime e x) (hy : PTime e y) :
    Spelled e fun a => ofEdge (x a) (y a) := by
  classical
  obtain ⟨γ, hγ, corner⟩ := exists_spelled_corner hx hy
  refine (Spelled.ite (pdec_farey hx hy) hγ .one).congr fun a => ?_
  split
  next h => rw [← modular.ofEdge_eq (hγ.mem a), (corner a h.ne).1, ← (corner a h.ne).2, h.cornerOf_eq]
  next h => rw [ofEdge, dite_eq_right h]

@[ptime] theorem ptime_apex (hx : PTime e x) (hy : PTime e y) : PTime e fun a => apex (x a) (y a) := by
  classical
  refine .congr (f := fun a => if Farey (x a) (y a) then ofEdge (x a) (y a) 1 else apex ⊤ ⊤)
    (by polytime [Spelled.apply]) fun a => ?_
  split
  next h => rw [← apex_edgeOf (ofEdge_mem _ _), h.ofEdge_top, h.ofEdge_zero]
  next h => exact congrArg Classical.epsilon (funext fun _ => propext (iff_of_false (h ·.1) (·.1.ne rfl)))

@[ptime] theorem ptime_turnWord (hE : PTime e E) (hz : PTime e z) : PTime e fun a => turnWord (E a) (z a) := by
  classical
  refine (PTime.ite (pdec_farey hE.fst hE.snd) (ptime_turnWord_edgeOf (.ofEdge hE.fst hE.snd) hz)
    (.const default)).congr fun a => ?_
  split
  next h => rw [edgeOf, h.ofEdge_top, h.ofEdge_zero]
  next h => rw [turnWord, dite_eq_right (h ·.1)]

@[ptime] theorem ptime_walkWord (hE : PTime e E) (hw : PTime e w) : PTime e fun a => walkWord (E a) (w a) := by
  classical
  refine .congr (f := fun a =>
    if Farey (E a).1 (E a).2 then edgeOf (ofEdge (E a).1 (E a).2 * turns (w a).toList) else E a)
    (by polytime [Spelled.apply]) fun a => ?_
  unfold walkWord
  split
  next h => rw [← walkEdge_edgeOf (ofEdge_mem _ _), edgeOf, h.ofEdge_top, h.ofEdge_zero]
  next => rfl

/-- The number of edges that a chord crosses can be computed, in binary. -/
@[ptime] theorem btime_weight (hx : PTime e x) (hy : PTime e y) : BTime e fun a => weight (x a) (y a) := by
  classical
  refine .congr (f := fun a => if x a = y a ∨ Farey (x a) (y a) then 0 else (chordTurns (x a) (y a)).length + 1)
    (by polytime) fun a => ?_
  split
  next h => exact weight_eq_zero_iff.2 h
  next h => exact weight_eq_length_chordTurns (h ∘ .inl) (h ∘ .inr)

/-- A member of the modular group that takes one chord to another must match the edges at which they begin. -/
@[ptime] protected theorem Compressed.Spelled.carry (hc : PTime e c) (hd : PTime e d) :
    Spelled e fun a => carry (c a) (d a) := by
  obtain ⟨g, hg, eq⟩ : ∃ g, Spelled e g ∧ ∀ a, g a = ofChord (d a) * (ofChord (c a))⁻¹ := ⟨_, by polytime, fun _ => rfl⟩
  refine .congr (γ := fun a => if (c a).1 ≠ (c a).2 ∧ g a (c a).1 = (d a).1 ∧ g a (c a).2 = (d a).2 then g a else 1)
    (by polytime [Spelled.apply]) fun a => ?_
  split
  next h => exact carry_eq (hg.mem a) h.1 h.2.1 h.2.2
  next h =>
    rw [carry, dite_eq_right]
    rintro ⟨ne, γ, hγ, h₁, h₂⟩
    have := modular.ofChord_apply hγ ne
    rw [h₁, h₂] at this
    exact h (by simp [eq, this, ne, h₁, h₂])

end MappingClasses
