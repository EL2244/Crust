import MappingClasses.Closed.Pieces.Cut
import MappingClasses.Pieces.Cut

/-!
# Discarding the pair of pants, and putting it back

The pieces of the punctured surface are those of the closed surface and one more, the pair of pants around the puncture.
This file passes between the two lists, by comparing the rims of their ends. Discarding the pair of pants shows that a
closed surface can be cut (`IsWallSystem.exists_closedCut`). Putting it back (`ClosedCut.exists_cutsInto`) will let us
glue on the punctured surface.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

variable {T : Triangulation} {W : Set T.Circle} {R : Set (Perm Cusp)} {I I' E E' : Type} {piece : I → Triangulation}
  {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E} {c : I → Cusp → Cusp} {a : Chord}

namespace Triangulation

/-- A list of pieces and ends is complete if different ends have different rims, and opposite ends have opposite
rims. -/
theorem CutsInto.of_rims [Nonempty I] (isPiece : ∀ i, T.IsPiece R (piece i) (c i))
    (exists_end : ∀ i p, ∃ x, pieceOf x = i ∧ ∃ δ ∈ (piece i).deck, δ p = cusp x) (rim : E → Perm Cusp)
    (rim_eq : ∀ x, T.rim (piece (pieceOf x)) (c (pieceOf x)) (cusp x) = rim x)
    (distinct : ∀ x y, T.SameCurve (rim x) (rim y) → x = y)
    (joined : ∀ x, (opp x = x ∧ ∃ p, rim x = T.loop p) ∨ T.IsCurve (rim x) ∧ T.SameCurve (rim x)⁻¹ (rim (opp x))) :
    T.CutsInto R piece pieceOf cusp opp c where
  nonempty := ‹_›
  isPiece := isPiece
  exists_end := exists_end
  eq_of_fibre x y δ hδ same := by
    have h := isPiece (pieceOf x)
    obtain ⟨g, induces, eq⟩ := h.exists_induces_of_fibre (isPiece _) (.of_mem hδ) (h.system.preserves hδ) same
    exact distinct x y ⟨δ, hδ, by rw [← rim_eq, ← rim_eq, ← eq, h.rim_of_induces (isPiece _) (.of_mem hδ) induces]⟩
  of_cusp x p fibre := ((joined x).resolve_right fun k =>
    k.1.not_sameCurve_loop p (rim_eq x ▸ (isPiece _).rim_of_cusp fibre ▸ .refl _)).1
  of_side x γ hγ fibre := by
    have h := isPiece (pieceOf (opp x))
    obtain rfl := (rim_eq x).symm.trans ((isPiece _).rim_of_side hγ fibre)
    obtain ⟨curve, same⟩ := (joined x).resolve_left fun ⟨_, p, eq⟩ =>
      (h.system.isCurve _ hγ).not_sameCurve_loop p (eq ▸ .refl _)
    rw [← rim_eq (opp x)] at same
    obtain ⟨p, fibre⟩ | ⟨β, hβ, fibre⟩ := h.fibre (cusp (opp x))
    · exact absurd (h.rim_of_cusp fibre ▸ same.symm) (curve.inv.not_sameCurve_loop p)
    · exact ⟨β, h.rim_of_side hβ fibre ▸ same, fibre⟩

/-- The ends of the pieces of a curve system can be listed. -/
theorem IsCurveSystem.exists_ends (hR : T.IsCurveSystem R) :
    ∃ (I E : Type) (piece : I → Triangulation) (pieceOf : E → I)
    (cusp : E → Cusp) (opp : E → E) (c : I → Cusp → Cusp), T.CutsInto R piece pieceOf cusp opp c := by
  obtain ⟨C, -⟩ := hR.exists_cut
  let E := Σ i, {n // ∃ p, (C.piece i).puncture p = n}
  let rim (x : E) := T.rim (C.piece x.1) (C.collapse x.1) x.2.2.choose
  have ends (i p) : ∃ x : E, x.1 = i ∧ ∃ δ ∈ (C.piece i).deck, δ p = x.2.2.choose :=
    ⟨⟨i, _, p, rfl⟩, rfl, puncture_eq_iff.1 (Exists.choose_spec (p := fun q => (C.piece i).puncture q = _) _).symm⟩
  have (x : E) : ∃ y, (y = x ∧ ∃ p, rim x = T.loop p) ∨ T.IsCurve (rim x) ∧ T.SameCurve (rim x)⁻¹ (rim y) := by
    obtain loop | mem := (C.isPiece x.1).rim_cases x.2.2.choose
    · exact ⟨x, .inl ⟨rfl, loop⟩⟩
    obtain ⟨i, p, δ, hδ, fibre⟩ := C.exists_side (hR.inv_mem _ mem)
    obtain ⟨y, rfl, g, hg, eq⟩ := ends i p
    exact ⟨y, .inr ⟨hR.isCurve _ mem, .trans ⟨δ, hδ, ((C.isPiece _).rim_of_side
      (hR.conj_mem _ (hR.inv_mem _ mem) δ hδ) fibre).symm⟩ (by simpa only [eq] using (C.isPiece _).sameCurve_rim hg p)⟩⟩
  choose opp joined using this
  have : Nonempty (Fin C.count) := ⟨⟨0, C.count_pos⟩⟩
  refine ⟨_, E, _, _, _, opp, _, .of_rims C.isPiece ends rim (fun _ => rfl) ?_ joined⟩
  rintro ⟨i, m, hm⟩ ⟨j, n, hn⟩ ⟨δ, hδ, eq⟩
  obtain ⟨rfl, g, hg, -, near⟩ := C.eq_of_fibre hδ ((C.isPiece i).fibre_of_conj_rim (C.isPiece j) hδ eq)
  obtain rfl : m = n := hm.choose_spec.symm.trans ((puncture_eq_iff.2 ⟨g, hg, near⟩).trans hn.choose_spec)
  rfl

namespace CutsInto

variable [T.IsClosed] (h : T.CutsInto (T.curvesOver W a) piece pieceOf cusp opp c) (hW : T.IsWallSystem W)
  (ha : T.IsArc a) (mem : T.point a ∈ W)

omit [T.IsClosed] in
theorem side_eq_rim (x : E) : (h.side x).1 = T.rim (piece (pieceOf x)) (c (pieceOf x)) (cusp x) :=
  h.chart_val (loop_mem ..)

include h hW ha mem

/-- The pair of pants is the piece that has an end which is not joined to another. -/
theorem isPantsRim_iff (i : I) (p : Cusp) :
    T.IsPantsRim a (T.rim (piece i) (c i) p) ↔ ∃ x, pieceOf x = i ∧ opp x = x := by
  constructor
  · intro inner
    obtain ⟨z, same⟩ := (hW.isPantsRim ha mem (h.isPiece i) inner).2 none
    obtain ⟨x, rfl, g, hg, eq⟩ := h.exists_end i z
    refine ⟨x, rfl, ((h.side_cases x).resolve_right fun k => k.2.1.1.not_sameCurve_loop a.1 ?_).1⟩
    rw [h.side_eq_rim, ← eq]
    exact same.trans ((h.isPiece _).sameCurve_rim hg z)
  · rintro ⟨x, rfl, fixed⟩
    obtain ⟨-, q, eq⟩ := (h.side_cases x).resolve_right fun k => k.1 fixed
    exact (hW.isPantsRim ha mem (h.isPiece _) (y := cusp x) ⟨none, h.side_eq_rim x ▸ eq ▸ sameCurve_loop _ q⟩).1 p

open Classical Finset in
/-- Discarding the pair of pants removes at most one piece, and at least two sides of curves. -/
theorem card_outer [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] {s : Finset I}
    (outer : ∀ i, i ∈ s ↔ ¬ ∃ x, pieceOf x = i ∧ opp x = x) :
    Fintype.card I ≤ #s + 1 ∧ #{x | pieceOf x ∈ s} + 2 ≤ #{x | opp x ≠ x} := by
  obtain ⟨x₀, -, fixed, -⟩ := h.exists_side_eq_loop ⊤
  have loop {x} (fixed : opp x = x) : T.SameCurve (T.pantsRim a none) (h.side x).1 := by
    obtain ⟨-, q, eq⟩ := (h.side_cases x).resolve_right fun k => k.1 fixed
    exact eq ▸ sameCurve_loop _ q
  constructor
  · refine (card_le_card fun i _ => mem_insert.2 (or_iff_not_imp_right.2 fun inner => ?_)).trans
      (card_insert_le (pieceOf x₀) s)
    obtain ⟨x, rfl, fixed'⟩ := not_not.1 (mt (outer i).2 inner)
    obtain ⟨δ, hδ, eq⟩ := (loop fixed').symm.trans (loop fixed)
    exact congrArg _ (h.eq_of_isConj (isConj_iff.2 ⟨⟨δ, hδ⟩, Subtype.ext eq⟩))
  have (t : Bool) : ∃ x, pieceOf x ∉ s ∧ T.SameCurve (T.pantsRim a (some t)) (h.side x).1 := by
    obtain ⟨z, same⟩ :=
      (hW.isPantsRim ha mem (h.isPiece _) ((h.isPantsRim_iff hW ha mem _ ⊤).2 ⟨x₀, rfl, fixed⟩)).2 (some t)
    obtain ⟨x, eq, g, hg, near⟩ := h.exists_end (pieceOf x₀) z
    refine ⟨x, fun k => (outer _).1 k ⟨x₀, eq.symm, fixed⟩, ?_⟩
    rw [h.side_eq_rim, eq, ← near]
    exact same.trans ((h.isPiece _).sameCurve_rim hg z)
  choose x inner same using this
  have joined (t) : opp (x t) ≠ x t := fun k => nomatch ha.eq_of_sameCurve_pantsRim ((loop k).trans (same t).symm)
  have ne : x true ≠ x false := fun k =>
    absurd (ha.eq_of_sameCurve_pantsRim (l := some false) ((same true).trans (k ▸ (same false).symm))) (by simp)
  calc _ = #(insert (x true) (insert (x false) ({x | pieceOf x ∈ s} : Finset E))) := by simp [inner, ne]
    _ ≤ _ := card_le_card fun y hy => by
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hy ⊢
      obtain rfl | rfl | hy := hy
      exacts [joined _, joined _, fun k => (outer _).1 hy ⟨y, rfl, k⟩]

/-- The outer pieces, however they and their ends are numbered, are the pieces of the closed surface. -/
theorem exists_closedCut {ι : I' → I} {κ : E' → E} {pieceOf' : E' → I'} (hι : Function.Injective ι)
    (hκ : Function.Injective κ) (comm : ∀ x, ι (pieceOf' x) = pieceOf (κ x))
    (outer : ∀ i, ¬ ∃ x, pieceOf x = ι i ∧ opp x = x)
    (onto : ∀ y, (¬ ∃ x, pieceOf x = pieceOf y ∧ opp x = x) → ∃ x, κ x = y) :
    ∃ opp', ∃ C : ClosedCut T W (fun i => piece (ι i)) pieceOf' (fun x => cusp (κ x)) opp',
      C.arc = a ∧ C.collapse = fun i => c (ι i) := by
  replace outer (i p) := mt (h.isPantsRim_iff hW ha mem (ι i) p).1 (outer i)
  have rims (i p) := ((h.isPiece (ι i)).rim_cases p).resolve_left fun ⟨q, eq⟩ =>
    outer i p ⟨none, eq ▸ sameCurve_loop _ q⟩
  have unique (w) (hw : w ∈ W) :
      ∃! x, (T.axis (T.rim (piece (ι (pieceOf' x))) (c (ι (pieceOf' x))) (cusp (κ x)))).SameCurve w := by
    obtain ⟨γ, hγ, out, lies⟩ := hW.exists_outer ha mem hw
    obtain ⟨y, δ, -, eq⟩ := h.exists_side hγ
    have same : T.SameCurve (h.side y).1 γ := ⟨δ, δ.2, eq⟩
    rw [h.side_eq_rim] at same
    obtain ⟨x, rfl⟩ := onto y fun k => out (((h.isPantsRim_iff hW ha mem _ _).2 k).of_sameCurve same)
    rw [← comm] at same
    replace lies := (same.axis (rims _ _).1).trans lies
    refine ⟨x, lies, fun z k => hκ ?_⟩
    obtain ⟨ε, hε, eq⟩ := ha.sameCurve_of_outer (rims _ _) (rims _ _) (outer _ _) (outer _ _) (k.trans lies.symm)
    rw [comm, comm, ← h.side_eq_rim, ← h.side_eq_rim] at eq
    exact h.eq_of_isConj (isConj_iff.2 ⟨⟨ε, hε⟩, Subtype.ext eq⟩)
  choose opp' joined using fun x => (unique _ (hW.rev_mem _ (rims (pieceOf' x) (cusp (κ x))).2.2)).exists
  refine ⟨opp', ⟨a, _, hW, ha, mem, fun _ => h.isPiece _, outer, fun i p => ?_, unique, joined⟩, rfl, rfl⟩
  obtain ⟨y, eq, near⟩ := h.exists_end (ι i) p
  obtain ⟨x, rfl⟩ := onto y (eq ▸ mt (h.isPantsRim_iff hW ha mem _ p).2 (outer i p))
  exact ⟨x, hι ((comm x).trans eq), near⟩

end CutsInto

/-- A closed surface can be cut with the puncture on any curve of the system. -/
theorem IsWallSystem.exists_closedCut [T.IsClosed] (hW : T.IsWallSystem W) {w : T.Circle} (hw : w ∈ W) :
    ∃ (I E : Type) (piece : I → Triangulation) (pieceOf : E → I) (cusp : E → Cusp) (opp : E → E)
      (C : ClosedCut T W piece pieceOf cusp opp), T.point C.arc = w := by
  obtain ⟨I, E, piece, pieceOf, cusp, opp, c, h⟩ := (hW.isCurveSystem w.isArc).exists_ends
  let Outer (i : I) := ¬ ∃ x, pieceOf x = i ∧ opp x = x
  obtain ⟨_, C, eq, -⟩ := h.exists_closedCut hW w.isArc (by simpa using hw) (I' := {i // Outer i})
    (E' := {x // Outer (pieceOf x)}) (pieceOf' := fun x => ⟨_, x.2⟩) Subtype.val_injective Subtype.val_injective
    (fun _ => rfl) (·.2) fun y outer => ⟨⟨y, outer⟩, rfl⟩
  exact ⟨_, _, _, _, _, _, C, by simp [eq]⟩

end Triangulation

open Classical in
/-- How the ends are joined when a pair of pants is inserted between the end `x₀` and its opposite. The three new ends
are indexed as in `pantsRim`. -/
def oppWithPants (opp : E → E) (x₀ : E) : E ⊕ Option Bool → E ⊕ Option Bool
  | .inl x => if x = x₀ then .inr (some true) else if x = opp x₀ then .inr (some false) else .inl (opp x)
  | .inr none => .inr none
  | .inr (some s) => .inl (bif s then x₀ else opp x₀)

/-- Together with a pair of pants, the pieces of the closed surface are those of the punctured one. -/
theorem ClosedCut.exists_cutsInto [T.IsClosed] (C : ClosedCut T W piece pieceOf cusp opp) {x₀ : E}
    (here : (C.wallOf x₀).SameCurve (T.point C.arc)) : ∃ (Y : Triangulation) (y : Option Bool → Cusp) (c : Cusp → Cusp),
    Y.IsPants y ∧ T.CutsInto (T.curvesOver W C.arc) (fun i : Option I => i.elim Y piece)
      (Sum.elim (fun x => some (pieceOf x)) fun _ => none) (Sum.elim cusp y) (oppWithPants opp x₀)
        (·.elim c C.collapse) := by
  have ha := C.isArc
  obtain ⟨Y, c, y, h, pants, rims⟩ := C.system.exists_pants ha C.point_mem
  -- The rims of `x₀` and its opposite are the two curves beside the arc.
  have near (s : Bool) {x} (eq : x = bif s then x₀ else opp x₀) :
      T.SameCurve (C.rim (pieceOf x) (cusp x)) (T.beside (C.arc.dir s)) := by
    refine ha.sameCurve_of_outer (C.rim_mem ..) (C.system.pushOffs_subset ha C.point_mem (beside_dir_mem_pushOffs s))
      (C.outer _ _) (ha.not_isPantsRim_beside s) (.trans ?_ (ha.dir s).sameCurve_axis_beside)
    cases s <;> rw [eq]
    exacts [(C.sameCurve_opp x₀).trans (ha.point_swap ▸ here.rev :), here]
  refine ⟨Y, y, c, pants, .of_rims (by rintro (_ | i); exacts [h, C.isPiece i]) ?_
    (Sum.elim (fun x => C.rim (pieceOf x) (cusp x)) (T.pantsRim C.arc)) (by rintro (x | k); exacts [rfl, rims k]) ?_ ?_⟩
  · rintro (_ | i) p
    · exact (pants.exists_corner p).elim fun k near => ⟨.inr k, rfl, near⟩
    · exact (C.exists_end i p).elim fun x k => ⟨.inl x, congrArg some k.1, k.2⟩
  · rintro (x | k) (z | l) same
    · exact congrArg _ (C.eq_of_sameCurve (same.axis (C.isCurve ..)))
    · exact absurd ⟨l, same.symm⟩ (C.outer _ _)
    · exact absurd ⟨k, same⟩ (C.outer _ _)
    · exact congrArg _ (ha.eq_of_sameCurve_pantsRim same)
  rintro (x | _ | s)
  · refine .inr ⟨C.isCurve .., ?_⟩
    rw [oppWithPants]
    split_ifs with first second
    · exact (near true first).inv
    · exact (near false second).inv
    refine ha.sameCurve_of_outer (h.system.inv_mem _ (C.rim_mem ..)) (C.rim_mem ..) ?_ (C.outer _ _)
      ((C.isCurve _ (cusp x)).axis_inv ▸ (C.sameCurve_opp x).symm)
    rintro ⟨_ | s, same⟩
    · exact (C.isCurve ..).inv.not_sameCurve_loop _ same
    have := C.eq_of_sameCurve (y := x) (((near s rfl).trans (by simpa [pantsRim] using same.inv)).axis (C.isCurve ..))
    cases s
    exacts [second this.symm, first this.symm]
  · exact .inl ⟨rfl, _, rfl⟩
  · exact .inr ⟨(ha.dir s).isCurve_beside.inv, (near s rfl).symm⟩

end MappingClasses
