import MappingClasses.Groups.DehnNielsenBaer
import MappingClasses.Pieces.Existence

/-!
# All the pieces together

We choose one region in each orbit of the deck group, which gives a list of the pieces (`exists_cut`). Every puncture
and every side of a curve is an end of exactly one of them. The triangles of the surface are shared out among the
pieces, so there are few pieces, and their Euler characteristics add up.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T Y : Triangulation} {R : Set (Perm Cusp)} {c c' : Cusp → Cusp} {γ δ g : Perm Cusp} {x y z y' : Cusp}

namespace Triangulation

/-- The two regions lie over the same piece. -/
def SamePiece (T : Triangulation) (c c' : Cusp → Cusp) : Prop := ∃ g, ∃ δ ∈ T.deck, Induces c c' δ g

theorem samePiece_equivalence : Equivalence T.SamePiece where
  refl _ := ⟨1, 1, one_mem _, .one⟩
  symm := fun ⟨_, _, mem, i⟩ => ⟨_, _, inv_mem mem, i.inv⟩
  trans := fun ⟨_, _, mem, i⟩ ⟨_, _, mem', i'⟩ => ⟨_, _, mul_mem mem' mem, i'.mul i⟩

theorem IsPiece.samePiece_iff {Y' : Triangulation} (h : T.IsPiece R Y c) (h' : T.IsPiece R Y' c')
    (o : Ccw (c x) (c y) (c z)) : T.SamePiece c c' ↔ ∃ δ ∈ T.deck, Ccw (c' (δ x)) (c' (δ y)) (c' (δ z)) := by
  refine ⟨fun ⟨g, δ, mem, i⟩ => ⟨δ, mem, ?_⟩, fun ⟨δ, mem, o'⟩ => ?_⟩
  · rw [i, i, i]
    exact (h.isLift h' (.of_mem mem) i).ccw o
  · exact (h.exists_induces h' (.of_mem mem) (h.system.preserves mem) o o').imp fun _ i => ⟨δ, mem, i⟩

theorem IsPiece.card_edgesIn (h : T.IsPiece R Y c) : (T.edgesIn c).card = Y.size := by
  obtain ⟨Y', g, hg, tight⟩ := h.exists_tight
  have same : T.edgesIn c = T.edgesIn (g ∘ c) := Finset.ext fun e => by simp [mem_edgesIn, hg.ccw_iff]
  have := hg.size_eq
  rw [same, (h.lift_comp hg).card_edgesIn_of_isTight tight]
  omega

/-- Every curve system cuts the surface into finitely many pieces. -/
theorem IsCurveSystem.exists_cut (hR : T.IsCurveSystem R) : ∃ C : Cut T R, ∀ i, IsTight (C.collapse i) := by
  classical
  have t (e) := (T.over_liftEdge e).farey.triangle
  choose Y c piece tight o using fun e => hR.exists_piece (t e).ccw
  have same := T.samePiece_equivalence
  let s : Setoid (Fin T.size) := ⟨fun e e' => T.SamePiece (c e) (c e'), fun _ => same.refl _, same.symm, same.trans⟩
  obtain ⟨n, ⟨number⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  choose pick hpick using fun i => Quotient.exists_rep (number.symm i)
  refine ⟨⟨n, fun i => Y (pick i), fun i => c (pick i), fun _ => piece _, fun x y z t' => ?_⟩, fun _ => tight _⟩
  have key (i) : (∃ δ ∈ T.deck, Ccw (c (pick i) (δ x)) (c (pick i) (δ y)) (c (pick i) (δ z))) ↔
      number (Quotient.mk s (T.under x y)) = i := by
    rw [← (T.over_under t'.farey).mem_edgesIn t', (T.over_liftEdge _).mem_edgesIn (t _),
      ← (piece _).samePiece_iff (piece _) (o _), ← number.eq_symm_apply, ← hpick]
    exact ⟨Quotient.sound (s := s), Quotient.exact⟩
  exact ⟨_, (key _).2 rfl, fun i h => ((key i).1 h).symm⟩

end Triangulation

namespace Cut

variable (C : Cut T R) {i j : Fin C.count}

theorem count_pos : 0 < C.count := (C.existsUnique _ _ _ fareyTriangle_base).exists.elim fun i _ => i.pos

include C in
theorem system : T.IsCurveSystem R := (C.isPiece ⟨0, C.count_pos⟩).system

/-- Every piece is in the list. -/
theorem exists_of_isPiece (h : T.IsPiece R Y c) : ∃ i g, ∃ δ ∈ T.deck, Induces c (C.collapse i) δ g :=
  let ⟨x, y, z, t, o⟩ := h.exists_fareyTriangle
  (C.existsUnique x y z t).exists.imp fun i => (h.samePiece_iff (C.isPiece i) o).2

/-- No piece is listed twice. -/
theorem eq_of_induces (hδ : δ ∈ T.deck) (h : Induces (C.collapse i) (C.collapse j) δ g) : i = j :=
  let ⟨x, y, z, t, o⟩ := (C.isPiece i).exists_fareyTriangle
  (C.existsUnique x y z t).unique ⟨1, one_mem _, o⟩ (((C.isPiece i).samePiece_iff (C.isPiece j) o).1 ⟨g, δ, hδ, h⟩)

/-- Every side of a curve is an end. -/
theorem exists_side (hγ : γ ∈ R) : ∃ i y, ∃ δ ∈ T.deck, C.collapse i ⁻¹' {y} = leftOf (δ * γ * δ⁻¹) := by
  obtain ⟨Y, c, y, h, side⟩ := C.system.exists_piece_side hγ
  obtain ⟨i, g, δ, mem, hg⟩ := C.exists_of_isPiece h
  exact ⟨i, g y, δ, mem, hg.fibre_side (T.preservesOrder_of_mem mem) side⟩

/-- Every puncture is an end. -/
theorem exists_cusp (x : Cusp) : ∃ i y, ∃ δ ∈ T.deck, C.collapse i ⁻¹' {y} = {δ x} := by
  obtain ⟨Y, c, y, h, cusp⟩ := C.system.exists_piece_cusp x
  obtain ⟨i, g, δ, mem, hg⟩ := C.exists_of_isPiece h
  exact ⟨i, g y, δ, mem, by rw [hg.fibre_apply, cusp, Set.image_singleton]⟩

/-- Different ends are different sides or punctures. -/
theorem eq_of_fibre (hδ : δ ∈ T.deck) (same : ∀ x, C.collapse j (δ x) = y' ↔ C.collapse i x = y) :
    i = j ∧ ∃ g ∈ (C.piece j).deck, Induces (C.collapse i) (C.collapse j) δ g ∧ g y = y' := by
  obtain ⟨g, hg, eq⟩ := (C.isPiece i).exists_induces_of_fibre (C.isPiece j) (.of_mem hδ) (C.system.preserves hδ) same
  obtain rfl := C.eq_of_induces hδ hg
  exact ⟨rfl, g, (C.isPiece i).mem_deck_of_induces hδ hg, hg, eq⟩

/-- Euler characteristics add up. -/
theorem sum_size : ∑ i, (C.piece i).size = T.size := by
  have shared (e) : ∃! i, e ∈ T.edgesIn (C.collapse i) := by
    have t := (T.over_liftEdge e).farey.triangle
    simpa only [(T.over_liftEdge e).mem_edgesIn t] using C.existsUnique _ _ _ t
  choose owner mem unique using shared
  have fibre (i) : T.edgesIn (C.collapse i) = Finset.univ.filter (owner · = i) :=
    Finset.ext fun e => by simpa using ⟨fun h => (unique e i h).symm, fun h => h ▸ mem e⟩
  simp only [← (C.isPiece _).card_edgesIn, fibre]
  rw [← Finset.card_eq_sum_card_fiberwise fun _ _ => by simp]
  simp

theorem size_le (i : Fin C.count) : (C.piece i).size ≤ T.size :=
  C.sum_size ▸ Finset.single_le_sum (f := fun i => (C.piece i).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem count_le : C.count ≤ T.size := by
  simpa [C.sum_size] using
    Finset.card_nsmul_le_sum .univ (fun i => (C.piece i).size) 1 fun i _ => (C.piece i).size_pos

end Cut

end MappingClasses
