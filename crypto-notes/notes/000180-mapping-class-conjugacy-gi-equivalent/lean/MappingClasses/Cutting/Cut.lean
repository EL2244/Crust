import MappingClasses.Cutting.Expand
import MappingClasses.Cutting.Piece
import MappingClasses.Tracing.Curves

/-!
# Computing the pieces of a curve system

Given a curve system, one can list its pieces, and pass from the universal cover of the surface to that of a piece and
back (Proposition 9.2(a) of note 000179 on braids). Each piece is listed under the first edge that belongs to it.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Cutting

variable (T : Triangulation) (code : SystemCode)

open Classical in
/-- The first edge of each piece. -/
def roots : List (Fin T.size) :=
  (List.finRange T.size).filter fun e => ∀ d, Joined T (fun e => partner T code e) e d → e ≤ d

/-- The first edge of the `i`-th piece. -/
def root (i : ℕ) : Fin T.size := (roots T code).getD i ⟨0, T.size_pos⟩

variable {T code}

/-- Every edge lies in the component of exactly one root. -/
theorem existsUnique_root (pairing : IsPairing T (partner T code)) (e : Fin T.size) :
    ∃! i : Fin (roots T code).length, Joined T (partner T code) (root T code i) e := by
  have mem {e} : e ∈ roots T code ↔ ∀ d, Joined T (partner T code) e d → e ≤ d := by simp [roots]
  have eq (i : Fin (roots T code).length) : root T code i = (roots T code).get i := by simp [root]
  obtain ⟨d, joined, least⟩ := Set.exists_min_image {d | Joined T (partner T code) d e} id (Set.toFinite _) ⟨e, .refl⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem (mem.2 fun d' path => least d' (.trans (path.symm pairing) joined))
  simp only [eq]
  exact ⟨i, joined, fun j path => List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
    (le_antisymm (mem.1 (List.get_mem ..) _ (.trans path (Joined.symm pairing joined))) (least _ path))⟩

end Cutting

namespace Triangulation

open Cutting

section
variable (T : Triangulation) (L : List Lift)

/-- The number of pieces of the curves in `L`. -/
@[irreducible] def pieceCount : ℕ := (roots T (canFind_systemCode.run (T, L))).length

/-- The `i`-th piece of the curves in `L`. -/
@[irreducible] def piece (i : ℕ) : Triangulation :=
  let code := canFind_systemCode.run (T, L)
  pieceAt T code (root T code i)

/-- The map that collapses the universal cover onto a region over the `i`-th piece. -/
@[irreducible] def collapse (i : ℕ) (x : Cusp) : Cusp :=
  let code := canFind_systemCode.run (T, L)
  collapseAt T code (root T code i) x

/-- The central edge that collapses to the edge `G` of the `i`-th piece. -/
def centralEdge (i : ℕ) (G : Chord) : Chord :=
  let code := canFind_systemCode.run (T, L)
  expandEdge T code (T.edge (root T code i)) G

/-- A cusp that collapses to `y`. -/
@[irreducible] def expand (i : ℕ) (y : Cusp) : Cusp := (T.centralEdge L i (y, cornerOf y (if y = ⊤ then 0 else ⊤))).1

/-- A closed path of the `i`-th piece, as a closed path of the surface. -/
@[irreducible] def inclusion (i : ℕ) (δ : Lift) : Lift :=
  toLift (carry (T.centralEdge L i (⊤, 0)) (T.centralEdge L i (δ.1 ⊤, δ.1 0)))

end

section
variable {A : Type} {e : A → Tree} {T : A → Triangulation} {L : A → List Lift} {i : A → ℕ} {x : A → Cusp} {δ : A → Lift}
  (hT : PTime e T) (hL : PTime e L)
include hT hL

@[ptime] theorem ptime_pieceCount : PTime e fun a => (T a).pieceCount (L a) := by
  unfold pieceCount
  polytime

@[ptime] theorem ptime_piece (hi : PTime e i) : PTime e fun a => (T a).piece (L a) (i a) := by
  unfold piece
  polytime

@[ptime] theorem ptime_collapse (hi : PTime e i) (hx : PTime e x) :
    PTime e fun a => (T a).collapse (L a) (i a) (x a) := by
  unfold collapse
  polytime

@[ptime] theorem ptime_expand (hi : PTime e i) (hx : PTime e x) : PTime e fun a => (T a).expand (L a) (i a) (x a) := by
  unfold expand
  polytime

@[ptime] theorem ptime_inclusion (hi : PTime e i) (hδ : PTime e δ) :
    PTime e fun a => (T a).inclusion (L a) (i a) (δ a) := by
  unfold inclusion
  polytime

end

namespace IsCurveSystem

variable {T : Triangulation} {L : List Lift} (h : T.IsCurveSystem (T.curves L)) {x y z : Cusp}
include h

private theorem code_eq : canFind_systemCode.run (T, L) = T.systemCode (T.curves L) := canFind_systemCode.spec (T, L) h

private theorem collapse_eq (i : ℕ) :
    T.collapse L i = collapseAt T (T.systemCode (T.curves L)) (root T (T.systemCode (T.curves L)) i) := by
  unfold collapse
  rw [h.code_eq]

/-- What we compute is a piece of the system. -/
theorem isPiece (i : ℕ) : T.IsPiece (T.curves L) (T.piece L i) (T.collapse L i) := by
  rw [h.collapse_eq, piece, h.code_eq]
  exact (pieceAt_spec h _).1

theorem isTight (i : ℕ) : IsTight (T.collapse L i) := h.collapse_eq i ▸ (pieceAt_spec h _).2.1

theorem central_centralEdge (i : ℕ) (edge : Farey x y) : Central (T.collapse L i) (T.centralEdge L i (x, y)) ∧
    (T.centralEdge L i (x, y)).map (T.collapse L i) (T.collapse L i) = (x, y) := by
  rw [centralEdge, h.code_eq]
  exact central_expandEdge (h.isPiece i) (h.isTight i) (h.collapse_eq i ▸ (pieceAt_spec h _).2.2) edge

theorem collapse_expand (i : ℕ) (y : Cusp) : T.collapse L i (T.expand L i y) = y := by
  have ne : y ≠ if y = ⊤ then 0 else ⊤ := by split <;> simp [*]
  rw [expand]
  exact congrArg Prod.fst (h.central_centralEdge i (cornerOf_spec ne).1).2

/-- `inclusion` computes the embedding of the fundamental group of the piece. -/
theorem inclusion_eq {i : ℕ} {δ : Lift} (hδ : δ.1 ∈ (T.piece L i).deck) :
    (T.inclusion L i δ).1 = T.embed (T.collapse L i) δ.1 := by
  obtain ⟨hE, base⟩ := h.central_centralEdge i farey_base
  obtain ⟨hF, image⟩ := h.central_centralEdge i (farey_base.map (deck_le_modular hδ))
  obtain ⟨central, moved⟩ := hE.embed (h.isPiece i) hδ
  have eq := central.unique (h.isPiece i) (h.isTight i) hF (by rw [moved, base, image]; rfl)
  have mem := (h.isPiece i).embed_mem hδ
  rw [inclusion, ← eq, carry_eq (deck_le_modular mem) hE.farey.ne rfl rfl, coe_toLift (deck_le_lifts mem)]

theorem existsUnique_piece (t : FareyTriangle x y z) : ∃! i : Fin (T.pieceCount L), ∃ δ ∈ T.deck,
    Ccw (T.collapse L i (δ x)) (T.collapse L i (δ y)) (T.collapse L i (δ z)) := by
  have joined (d : Fin T.size) := let ⟨piece, tight, central, _⟩ := pieceAt_spec h d
    central.joined_iff (e := T.under x y) piece tight
  simp only [← (T.over_under t.farey).mem_edgesIn t]
  simp only [h.collapse_eq, ← joined, (T.over_edge _).under_eq]
  rw [pieceCount, h.code_eq]
  exact existsUnique_root (isPairing_partner h) _

/-- **The pieces that we compute are all the pieces,** each of them once. -/
@[reducible] def cut : Cut T (T.curves L) :=
  ⟨T.pieceCount L, fun i => T.piece L i, fun i => T.collapse L i, fun i => h.isPiece i,
    fun _ _ _ => h.existsUnique_piece⟩

end IsCurveSystem

end Triangulation

end MappingClasses
