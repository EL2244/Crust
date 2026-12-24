import MappingClasses.Cover.CommonCover
import MappingClasses.Growth.Grown
import MappingClasses.Growth.Search
import MappingClasses.Tracing.Classes

/-!
# Growing the canonical frame in polynomial time

There are few steps, and each multiplies the weights by a factor with polynomially many bits. We keep the codes short by
tracing every new arc afresh from its coordinates.
-/

noncomputable section

namespace MappingClasses.Growth

open Complexity Equiv Triangulation

variable {T : Triangulation} {f γ : Lift} {L : List Chord} {a w : Chord} {t x y z : Cusp}

/-- One can find the third corner of the triangle on the left of an arc, in some triangulation that contains the arc. -/
theorem canFind_opposite : CanFind (fun ((T, w) : Triangulation × Chord) => T.IsArc w)
    fun (T, w) (t : Cusp) => ∃ T' φ, IsLift T T' φ ∧ FareyTriangle (φ w.1) (φ w.2) (φ t) := by
  refine ⟨fun (T, w) => let φ := (canFind_frame.run (T, [w])).2; φ.1⁻¹ (apex (φ.1 w.1) (φ.1 w.2)), by polytime,
    fun (T, w) arc => ?_⟩
  obtain ⟨lift, edge⟩ := canFind_frame.spec (T, [w]) (arc.isArcSystem.mono fun _ => List.mem_singleton.1)
  exact ⟨_, _, lift, by simpa using (edge w List.mem_cons_self).triangle⟩

/-- The sprout of the side `x y` of a monogon, or else the reducing curve `γ` beside it. The cusp `t` comes from
`canFind_opposite`. It is the puncture inside the monogon if there is one, and otherwise lies across the axis of `γ`. -/
def sproutAlone (T : Triangulation) (f : Lift) (L : List Chord) (γ : Lift) (x y z t : Cusp) : Chord ⊕ Lift :=
  if γ.1 t = t then .inl (y, t) else
    match (List.range (T.size + 1)).findSome? fun n => firstEscape T ((T.power f n).1 x, (T.power f n).1 y) γ x z t with
    | some q => .inl (y, canFind_slide.run (T, L, y, q))
    | none => .inr γ

theorem sproutAlone_spec (hf : IsLift T T f.1) (system : T.IsArcSystem {a | a ∈ L})
    (h : IsMonogon T (T.arcs {a | a ∈ L}) γ.1 x y z)
    (opposite : ∃ T' φ, IsLift T T' φ ∧ FareyTriangle (φ x) (φ y) (φ t)) :
    (sproutAlone T f L γ x y z t).elim (Sprout T f.1 (T.arcs {a | a ∈ L}) x y) (Reduces T f.1 ·.1) := by
  obtain ⟨T', φ, hφ, triangle⟩ := opposite
  simp only [sproutAlone, hf.power_eq, Subgroup.coe_pow]
  split_ifs with fixed
  · exact .spoke h fixed
  have free (p : Cusp) (eq : γ.1 p = p) : False :=
    fixed (φ.injective ((h.triangle_of_fixed eq hφ triangle.farey).unique triangle) ▸ eq)
  have search (n : ℕ) {o} (eq : firstEscape T (f.1 ^ n • (x, y)) γ x z t = o) := eq ▸
    firstEscape_spec h free (h.far_of_triangle free hφ triangle)
      ((h.system.isArcSystem.isArc h.corner.first).map (hf.pow n))
  split
  next q found =>
    obtain ⟨earlier, n, later, range, first, trapped⟩ := List.findSome?_eq_some_iff.1 found
    have le : n ≤ T.size := Nat.le_of_lt_succ (List.mem_range.1 (by simp [range]))
    have eq : earlier = List.range n := by
      obtain ⟨k, -, rfl, rest⟩ := List.range'_eq_append_iff.1 (List.range_eq_range' ▸ range)
      simp [← (List.range'_eq_cons_iff.1 rest.symm).1, List.range_eq_range']
    exact .segment h free le (fun i lt => search i (trapped i (eq ▸ List.mem_range.2 lt))) (search n first)
      (canFind_slide.spec (T, L, y, q) system)
  next trapped =>
    exact h.reduces free hf fun n le =>
      search n (List.findSome?_eq_none_iff.1 trapped n (List.mem_range.2 (Nat.lt_succ_of_le le)))

/-- One can find the sprout of a side, or a reducing curve. -/
theorem canFind_sprout : CanFind
    (fun ((T, f, L, w) : Triangulation × Lift × List Chord × Chord) =>
      IsLift T T f.1 ∧ T.IsArcSystem {a | a ∈ L} ∧ w ∈ T.arcs {a | a ∈ L})
    fun (T, f, L, w) (o : Chord ⊕ Lift) => o.elim (Sprout T f.1 (T.arcs {a | a ∈ L}) w.1 w.2) (Reduces T f.1 ·.1) := by
  classical
  refine CanFind.bind (Q := fun (T, _, L, w) (z : Cusp) => IsCorner (T.arcs {a | a ∈ L}) w.1 w.2 z)
    ⟨fun (T, _, L, x, y) => canFind_slide.run (T, L, x, (T.loop y)⁻¹ x), by polytime, ?_⟩
    ⟨fun ((T, f, L, x, y), z) => if T.SameArc (y, z) (x, y) then
      sproutAlone T f L (toLift (carry (y, z) (x, y))) x y z (canFind_opposite.run (T, x, y)) else .inl (x, z),
      by polytime, ?_⟩
  · rintro ⟨T, _, L, x, y⟩ ⟨-, system, mem⟩
    exact Slides.isCorner (canFind_slide.spec (T, L, x, (T.loop y)⁻¹ x) system) system.lifted mem
  rintro ⟨⟨T, f, L, x, y⟩, z⟩ ⟨⟨hf, system, mem⟩, (corner : IsCorner _ x y z)⟩
  dsimp only
  split_ifs with same
  · obtain ⟨γ, hγ, middle, last⟩ := same
    rw [carry_eq (deck_le_modular hγ) corner.ccw.ne₂₃ middle last]
    exact sproutAlone_spec hf system ((coe_toLift (deck_le_lifts hγ)).symm ▸ ⟨system.lifted, corner, hγ, middle, last⟩)
      (canFind_opposite.spec (T, x, y) (system.lifted.isArcSystem.isArc mem))
  · exact .ear corner (mt .symm same)

open Classical in
/-- Of the listed sides, take the first that gives a new arc or a reducing curve. -/
def nextSprout (T : Triangulation) (f : Lift) (L S : List Chord) : Option (Chord ⊕ Lift) :=
  (S.map fun w => canFind_sprout.run (T, f, L, w)).find? fun
    | .inl c => decide (¬ ∃ w ∈ sides L, T.SameArc w c)
    | .inr _ => true

@[polytime] theorem polyTime_nextSprout :
    PolyTime fun p : Triangulation × Lift × List Chord × List Chord => nextSprout p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  polytime

/-- Either all the sprouts are in the system, or we get the first new one, or a reducing curve. -/
theorem nextSprout_spec (hf : IsLift T T f.1) (system : T.IsArcSystem {a | a ∈ L}) {S : List Chord}
    (sub : S ⊆ sides L) :
    (nextSprout T f L S).elim (∀ w ∈ S, ∃ c ∈ T.arcs {a | a ∈ L}, Sprout T f.1 (T.arcs {a | a ∈ L}) w.1 w.2 c)
      (Sum.elim (FirstNew T f.1 (T.arcs {a | a ∈ L}) S) (Reduces T f.1 ·.1)) := by
  induction S with
  | nil => exact nofun
  | cons w S ih =>
    have sprout := canFind_sprout.spec (T, f, L, w)
      ⟨hf, system, mem_arcs_iff_sides.2 ⟨w, sub List.mem_cons_self, .refl w⟩⟩
    rw [nextSprout, List.map_cons, List.find?_cons, ← nextSprout]
    generalize canFind_sprout.run (T, f, L, w) = o at sprout ⊢
    obtain c | γ := o
    on_goal 2 => exact sprout
    by_cases old : c ∈ T.arcs {a | a ∈ L} <;>
      simp only [← mem_arcs_iff_sides, old, not_true, not_false_iff, decide_true, decide_false]
    on_goal 2 => exact .here sprout old
    have rest := ih (List.subset_of_cons_subset sub)
    generalize nextSprout T f L S = o at rest ⊢
    obtain _ | b | γ := o
    exacts [List.forall_mem_cons.2 ⟨⟨c, old, sprout⟩, rest⟩, .later sprout old rest, rest]

/-- One step of the growth. -/
def grow (T : Triangulation) (f : Lift) (L : List Chord) : List Chord :=
  match nextSprout T f L (sides L) with
  | some (.inl c) => T.tidyArc c :: L
  | _ => L

/-- One can let an arc grow until it stops. -/
theorem canFind_grown : CanFind (fun ((T, f, a) : Triangulation × Lift × Chord) => IsLift T T f.1 ∧ T.IsArc a)
    fun (T, f, a) (L : List Chord) => Grown T f.1 a L ∧ ∀ c, nextSprout T f L (sides L) ≠ some (.inl c) := by
  obtain ⟨c, short⟩ := exists_codeLength_tidyArc_le
  -- We make `T.size` steps. The bound on the state comes from `Grown.weight_lt`. After `i` steps the list consists of
  -- freshly traced arcs, and has more than `i` of them unless it has stopped growing.
  refine (canFind_loop (P := fun ((T, f, a) : Triangulation × Lift × Chord) => IsLift T T f.1 ∧ T.IsArc a)
    (fun (T, _, a) => [T.tidyArc a]) (fun (T, f, _) => grow T f) (fun (T, _) => T.size)
    (fun (T, f, a) => T.size * ((T.size +
      ((weight a.1 a.2).log2 + 1 + T.size * (T.size * (canFind_normBits.run (T, T, f) + 2) + 4)) + 2) ^ c + 1) + 1)
    (fun (T, f, a) i L => Grown T f.1 a L ∧ (∀ b ∈ L, T.tidyArc b = b) ∧
      (i < L.length ∨ ∀ c, nextSprout T f L (sides L) ≠ some (.inl c))) ?_ ?_).mono (fun _ => id)
    fun (T, f, a) L ⟨hf, ha⟩ ⟨grown, _, done⟩ => ⟨grown, done.resolve_left (grown.length_le hf ha).not_gt⟩
  · rintro ⟨T, f, a⟩ ⟨-, ha⟩
    exact ⟨.start ha.sameArc_tidyArc, List.forall_mem_singleton.2 ha.sameArc_tidyArc.tidyArc_eq.symm, .inl one_pos⟩
  rintro ⟨T, f, a⟩ ⟨hf, ha⟩ i - L ⟨grown, tidy, long⟩
  dsimp only
  have small {L} (grown : Grown T f.1 a L) (tidy : ∀ b ∈ L, T.tidyArc b = b) :=
    have light := grown.weight_lt hf ha (canFind_normBits.spec (T, T, f) hf).1 Nat.lt_log2_self
    codeLength_list_le (grown.length_le hf ha) fun b mem => (congrArg codeLength (tidy b mem)).ge.trans <|
      short T b _ <| (light b mem).trans_le <| Nat.pow_le_pow_right two_pos <|
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (grown.length_le hf ha)) _
  unfold grow
  split
  next b found =>
    have system := grown.isArcSystem hf ha
    have first := nextSprout_spec hf system (List.Subset.refl _)
    rw [found] at first
    obtain ⟨-, x, y, sprout⟩ := FirstNew.sprout first
    have same := ((sprout.isArcSystem hf system.lifted).isArc (.inl rfl)).sameArc_tidyArc
    replace tidy : ∀ b' ∈ T.tidyArc b :: L, T.tidyArc b' = b' := List.forall_mem_cons.2 ⟨same.tidyArc_eq.symm, tidy⟩
    exact ⟨⟨grown.step first same, tidy, .inl (Nat.succ_lt_succ (long.resolve_right fun done => done b found))⟩,
      small (grown.step first same) tidy⟩
  next done => exact ⟨⟨grown, tidy, .inr done⟩, small grown tidy⟩

/-- If no side has a new sprout, then the system is a triangulation, and is the only one that contains it. -/
theorem frameEdges_subset {T' : Triangulation} {φ : Perm Cusp} (system : T.IsArcSystem {a | a ∈ L})
    (nonempty : (T.arcs {a | a ∈ L}).Nonempty)
    (old : ∀ w ∈ sides L, ∃ c ∈ T.arcs {a | a ∈ L}, Sprout T f.1 (T.arcs {a | a ∈ L}) w.1 w.2 c) (hφ : IsLift T' T φ)
    (sub : T.arcs {a | a ∈ L} ⊆ frameEdges φ) : frameEdges φ ⊆ T.arcs {a | a ∈ L} := by
  have hE := system.lifted
  obtain ⟨T₀, ψ, hψ, eq⟩ := hE.exists_frame_eq nonempty fun x y z corner => by
    obtain ⟨w, mem, same⟩ := mem_arcs_iff_sides.1 corner.first
    obtain ⟨δ, hδ, rfl⟩ := sameArc_iff.1 same.symm
    obtain ⟨c, old, sprout⟩ := old _ mem
    exact hE.mem_of_sameArc (sameArc_smul hδ (x, z)).symm (sprout.triangle old (corner.deck hE hδ))
  rw [← eq] at sub ⊢
  exact fun _ edge => hψ.mem_frameEdges (hφ.isLiftedSystem.ne edge) fun mem =>
    hφ.isLiftedSystem.not_linked edge (sub mem)

/-- **From any simple arc one can grow its canonical frame, or else a reducing curve.** -/
theorem canFind_canonicalFrame : CanFind (fun ((T, f, a) : Triangulation × Lift × Chord) => IsLift T T f.1 ∧ T.IsArc a)
    fun (T, f, a) (o : Lift ⊕ Lift) => o.elim (IsCanonicalFrame T f.1 a ·.1) (Reduces T f.1 ·.1) := by
  refine canFind_grown.bind ⟨fun ((T, f, a), L) =>
    match nextSprout T f L (sides L) with
    | some (.inr γ) => .inr γ
    | _ => let φ := (canFind_frame.run (T, L)).2; .inl (φ⁻¹ * toLift (ofEdge (φ.1 a.1) (φ.1 a.2))), by polytime, ?_⟩
  rintro ⟨⟨T, f, a⟩, L⟩ ⟨⟨hf, ha⟩, grown, done⟩
  have system := grown.isArcSystem hf ha
  have outcome := nextSprout_spec hf system (List.Subset.refl _)
  have frame := canFind_frame.spec (T, L) system
  dsimp only
  generalize nextSprout T f L (sides L) = o, canFind_frame.run (T, L) = F at outcome done frame ⊢
  obtain _ | c | γ := o
  on_goal 2 => exact absurd rfl (done c)
  on_goal 2 => exact outcome
  -- No side has a new sprout. Take a frame for the system, and move its base edge to `a`.
  obtain ⟨T', φ⟩ := F
  obtain ⟨hφ, edges⟩ := frame
  have sub : T.arcs {a | a ∈ L} ⊆ frameEdges φ.1⁻¹ := hφ.inv.isLiftedSystem.arcs_subset edges
  have base : Farey (φ.1 a.1) (φ.1 a.2) := sub grown.mem_arcs
  have mem := ofEdge_mem (φ.1 a.1) (φ.1 a.2)
  show IsCanonicalFrame T f.1 a (φ.1⁻¹ * (toLift _).1)
  rw [coe_toLift (modular_le_lifts mem)]
  exact ⟨hφ.inv.preservesOrder.mul (modular.preservesOrder mem), by simp [base.ofEdge_top, base.ofEdge_zero], L, grown,
    fun x y edge => frameEdges_subset system ⟨a, grown.mem_arcs⟩ outcome hφ.inv sub
      (by simpa [frameEdges] using edge.map mem)⟩

end MappingClasses.Growth
