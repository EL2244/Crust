import Shared.Complexity.Classes.RecognizedNumbers
import MappingClasses.Cutting.Screws
import MappingClasses.Gluing.Dissects

/-!
# Computing the dissection of a class

A dissection (`Pieces/Dissection`) holds the data that Lemma 7.7 compares. To compute it, we number the ends of the
pieces, and collect the restrictions of the class, the pairs of ends that are the sides of a curve, and the screw
numbers.
-/

noncomputable section

namespace MappingClasses.Cutting

open Complexity Equiv Triangulation

section
variable (T : Triangulation) (L : List Lift)

/-- The number of an end. -/
def endNumber (i : ℕ) (y : Cusp) : ℕ := (sorted (T.ends L)).idxOf (T.endName L i y)

/-- The end is a puncture of the surface, since the loop around it fixes a cusp. -/
abbrev IsPuncture (i : ℕ) (y : Cusp) : Prop := (T.boundary L i y).1 (T.expand L i y) = T.expand L i y

/-- The numbered ends. -/
abbrev End : Type := Fin (sorted (T.ends L)).length

end

variable {T : Triangulation} {L : List Lift} {f : Lift} {i : Fin (T.pieceCount L)} {x : End T L} {p y : Cusp}
  {γ : Perm Cusp}

/-- The piece to which an end belongs. -/
def pieceOf (x : End T L) : Fin (T.pieceCount L) :=
  ⟨((sorted (T.ends L)).get x).1, (mem_ends.1 (mem_sorted.1 (List.get_mem ..))).1⟩

/-- The chosen cusp over an end. -/
def cuspOf (x : End T L) : Cusp := ((sorted (T.ends L)).get x).2

/-- The end under a cusp of a piece. -/
def endAt (i : Fin (T.pieceCount L)) (y : Cusp) : End T L :=
  ⟨endNumber T L i y, List.idxOf_lt_length_of_mem (mem_sorted.2 (endName_mem_ends i.2 y))⟩

section
variable {A : Type} {e : A → Tree} {T : A → Triangulation} {L : A → List Lift} {x : ∀ a, End (T a) (L a)}

@[ptime] theorem ptime_pieceOf (hT : PTime e T) (hL : PTime e L) (hx : PTime e x) : PTime e fun a => pieceOf (x a) := by
  polytime

@[ptime] theorem ptime_cuspOf (hT : PTime e T) (hL : PTime e L) (hx : PTime e x) : PTime e fun a => cuspOf (x a) := by
  polytime

@[ptime] theorem ptime_endAt {i : ∀ a, Fin ((T a).pieceCount (L a))} {y : A → Cusp} (hT : PTime e T) (hL : PTime e L)
    (hi : PTime e i) (hy : PTime e y) : PTime e fun a => endAt (i a) (y a) := by
  polytime

end

theorem eq_endAt_iff : x = endAt i y ↔
    pieceOf x = i ∧ (T.piece L (pieceOf x)).puncture (cuspOf x) = (T.piece L i).puncture y := by
  rw [← (List.nodup_iff_injective_get.1 (nodup_sorted _)).eq_iff, ← (mem_ends.1 (mem_sorted.1 (List.get_mem _ x))).2,
    show List.get _ (endAt i y) = T.endName L i y from List.getElem_idxOf _, endName_eq_iff, Fin.ext_iff]
  rfl

variable (h : T.IsCurveSystem (T.curves L)) (hf : IsLift T T f.1) (invariant : Preserves f.1 (T.curves L))

/-- The piece to which the class takes a piece. -/
def nextPiece (i : Fin (T.pieceCount L)) : Fin (T.pieceCount L) :=
  ⟨(canFind_restriction.run (T, L, f, i.val)).1, (canFind_restriction.spec (T, L, f, i.val) ⟨h, hf, invariant⟩).1⟩

/-- The end to which the class takes an end. -/
def nextEnd (x : End T L) : End T L :=
  endAt (nextPiece h hf invariant (pieceOf x)) ((canFind_restriction.run (T, L, f, (pieceOf x).val)).2.1 (cuspOf x))

theorem restricts_nextPiece (i : Fin (T.pieceCount L)) :
    h.cut.Restricts h.cut f.1 i (nextPiece h hf invariant i) (canFind_restriction.run (T, L, f, i.val)).2.1 :=
  let ⟨_, δ, hδ, induces⟩ := canFind_restriction.spec (T, L, f, i.val) ⟨h, hf, invariant⟩
  ⟨(h.isPiece _).isLift (h.isPiece _) (hf.deck_mul hδ) induces, δ, hδ, induces⟩

theorem nextPiece_injective : Function.Injective (nextPiece h hf invariant) := fun i j eq =>
  (((restricts_nextPiece h hf invariant i).inv hf).unique (eq ▸ (restricts_nextPiece h hf invariant j).inv hf)).1

theorem nextEnd_injective : Function.Injective (nextEnd h hf invariant) := fun x x' eq => by
  obtain ⟨piece, puncture⟩ := eq_endAt_iff.1 (rfl : nextEnd h hf invariant x = _)
  obtain ⟨piece', puncture'⟩ := eq_endAt_iff.1 eq
  have same := nextPiece_injective h hf invariant (piece.symm.trans piece')
  rw [puncture, ← same, (restricts_nextPiece h hf invariant _).1.puncture_eq_iff] at puncture'
  exact (eq_endAt_iff.2 ⟨same, same ▸ puncture'⟩).trans (eq_endAt_iff.2 ⟨rfl, rfl⟩).symm

/-- The dissection of a class along an invariant curve system. -/
def dissection : Dissection where
  count := T.pieceCount L
  ends := (sorted (T.ends L)).length
  piece i := T.piece L i
  next := .ofBijective _ (nextPiece_injective h hf invariant).bijective_of_finite
  map i := (canFind_restriction.run (T, L, f, i.val)).2
  pieceOf x := pieceOf x
  cusp x := cuspOf x
  act := .ofBijective _ (nextEnd_injective h hf invariant).bijective_of_finite
  opp x :=
    let found := canFind_side.run (T, L, (T.boundary L (pieceOf x) (cuspOf x))⁻¹)
    if side : ¬ IsPuncture T L (pieceOf x) (cuspOf x) ∧ found.1 < T.pieceCount L then endAt ⟨found.1, side.2⟩ found.2.1
    else x
  screw x :=
    if IsPuncture T L (pieceOf x) (cuspOf x) then ⟨0⟩ else canFind_screw.run (T, f, T.boundary L (pieceOf x) (cuspOf x))

/-- These data describe the class. -/
theorem dissects_dissection : (dissection h hf invariant).Dissects T (T.curves L) f.1 fun i => T.collapse L i.val where
  isLift := hf
  preserves := invariant
  isPiece i := h.isPiece i.val
  existsUnique _ _ _ := h.existsUnique_piece
  induces i := (restricts_nextPiece h hf invariant i).2
  existsUnique_end i p := ⟨endAt i p, eq_endAt_iff.1 rfl, fun _ => eq_endAt_iff.2⟩
  pieceOf_act x := (eq_endAt_iff.1 rfl).1
  puncture_act x := (eq_endAt_iff.1 (rfl : nextEnd h hf invariant x = _)).2
  of_cusp x p cusp := by
    have puncture : IsPuncture T L (pieceOf x) (cuspOf x) := by
      rw [IsPuncture, h.boundary_of_cusp (i := pieceOf x) (y := cuspOf x) cusp,
        show T.expand L (pieceOf x) (cuspOf x) = p from cusp.subset (h.collapse_expand ..), T.loop_apply_self]
    exact ⟨dite_eq_right fun side => side.1 puncture, congrArg Binary.val (ite_eq_left puncture)⟩
  of_side x γ hγ side := by
    obtain rfl := h.boundary_of_side (i := pieceOf x) (y := cuspOf x) hγ side
    have curve : ¬ IsPuncture T L (pieceOf x) (cuspOf x) := (h.isCurve _ hγ).apply_ne _
    obtain ⟨lt, hδ, other⟩ := canFind_side.spec (T, L, (T.boundary L (pieceOf x) (cuspOf x))⁻¹) ⟨h, h.inv_mem _ hγ⟩
    obtain ⟨β, same, other⟩ := h.side_endName other
    rw [show (dissection h hf invariant).opp x = _ from dite_eq_left ⟨curve, lt⟩,
      show (dissection h hf invariant).screw x = _ from ite_eq_right curve]
    exact ⟨canFind_screw.spec (T, f, _) ⟨hf, _, h, invariant, hγ⟩, β, .trans ⟨_, hδ, rfl⟩ same,
      (congrArg (fun p : ℕ × Cusp => T.collapse L p.1 ⁻¹' {p.2}) (List.getElem_idxOf _)).trans other⟩

-- The code of a dissection is that of a tuple with ten entries.
set_option synthInstance.maxSize 1024

/-- One can test whether a code is that of a dissection. -/
theorem recognized_dissection {A : Type} {e : A → Tree} : Recognized e fun _ => Dissection :=
  .of_codes
    (β := fun _ => Σ n k, (Fin n → Triangulation) × Perm (Fin n) × (Fin n → Lift) × (Fin k → Fin n) × (Fin k → Cusp) ×
      Perm (Fin k) × (Fin k → Fin k) × (Fin k → Binary ℚ)) (by polytime)
    (fun _ D => ⟨D.count, D.ends, D.piece, D.next, D.map, D.pieceOf, D.cusp, D.act, D.opp, D.screw⟩) (fun _ _ => rfl)
    fun _ ⟨n, k, a, b, c, d, e, f, g, h⟩ => ⟨⟨n, k, a, b, c, d, e, f, g, h⟩, rfl⟩

@[local ptime] theorem ptime_ofBijective {A : Type} {e : A → Tree} {n : A → ℕ} {σ : ∀ a, Fin (n a) → Fin (n a)}
    {bijective : ∀ a, Function.Bijective (σ a)} (hσ : PTime e fun a i => σ a i) :
    PTime e fun a => Equiv.ofBijective (σ a) (bijective a) := .equiv hσ

/-- One can find the dissection of a class along any invariant curve system. -/
theorem canFind_dissects : CanFind
    (fun ((T, L, f) : Triangulation × List Lift × Lift) =>
      T.IsCurveSystem (T.curves L) ∧ IsLift T T f.1 ∧ Preserves f.1 (T.curves L))
    fun (T, L, f) (D : Dissection) => ∃ c, D.Dissects T (T.curves L) f.1 c :=
  have : Nonempty Dissection := ⟨⟨0, 0, Fin.elim0, 1, Fin.elim0, Fin.elim0, Fin.elim0, 1, Fin.elim0, Fin.elim0⟩⟩
  .of_ptime (f := fun a => dissection a.2.1 a.2.2.1 a.2.2.2) (by polytime) (fun _ => ⟨_, dissects_dissection ..⟩)
    recognized_dissection

end MappingClasses.Cutting
