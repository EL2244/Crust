import MappingClasses.Closed.Pieces.Glue
import MappingClasses.Closed.Pushing.Bridge
import MappingClasses.Closed.Realization.Standard
import MappingClasses.Examples.Ends
import MappingClasses.Examples.Multitwists

/-!
# A graph encoded in tori and twisted tubes (Section 2)

Let a closed surface consist of tori that are joined by tubes, and give every tube one right-handed twist. Two such
classes are conjugate if and only if their graphs are isomorphic. A conjugator takes tubes to tubes, and so tori to
tori. Conversely, the tubes at a torus can be slid around into any order.

Here the surface is given. The reduction in `Hardness` builds a surface for every graph, from spheres instead of tori.
-/

noncomputable section

namespace MappingClasses.Examples

open Equiv Finset Triangulation

variable {T T' : Triangulation} [T.IsClosed] [T'.IsClosed] {W : Set T.Circle} {W' : Set T'.Circle} {ψ : Perm Cusp}
  {I I' E E' : Type} {piece : I → Triangulation} {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E}
  {piece' : I' → Triangulation} {pieceOf' : E' → I'} {cusp' : E' → Cusp} {opp' : E' → E'}

/-- With its punctures filled in, the surface has Euler characteristic zero. -/
def IsTorus (Y : Triangulation) : Prop := Y.size = 6 * Y.vertices

/-- A graph is given by its half-edges. Each lies at the vertex `pieceOf x`, and forms an edge together with `opp x`. -/
def GraphsIsomorphic (pieceOf : E → I) (opp : E → E) (pieceOf' : E' → I') (opp' : E' → E') : Prop :=
  ∃ (σ : I ≃ I') (η : E ≃ E'), ∀ x, pieceOf' (η x) = σ (pieceOf x) ∧ η (opp x) = opp' (η x)

variable (C : ClosedCut T W piece pieceOf cusp opp) (C' : ClosedCut T' W' piece' pieceOf' cusp' opp')

/-- A class that takes curves to curves takes pieces to pieces and ends to ends. -/
private theorem exists_maps (hψ : IsLift T T' ψ) (image : ∀ x, hψ.circle x ∈ W' ↔ x ∈ W) : ∃ (σ : I → I') (η : E → E'),
    (∀ x, pieceOf' (η x) = σ (pieceOf x)) ∧ ∀ x y, y = η x ↔ (C'.wallOf y).SameCurve (hψ.circle (C.wallOf x)) := by
  choose σ _ _ restricts using C.exists_restricts C' hψ image
  choose η same unique using fun x => C'.existsUnique _ ((image (C.wallOf x)).2 (C.wall_mem ..))
  exact ⟨σ, η, fun x => ((restricts _).map_end
    ((Circle.isConj_iff_sameCurve (C'.chart_loop ..) (hψ.onPi_push_wall (C.chart_loop ..))).2 (same x))).1,
    fun x y => ⟨(· ▸ same x), unique x y⟩⟩

include C C'

/-- So it induces an isomorphism of the dual graphs. -/
theorem graphsIsomorphic_of_isLift (hψ : IsLift T T' ψ) (image : ∀ x, hψ.circle x ∈ W' ↔ x ∈ W) :
    GraphsIsomorphic pieceOf opp pieceOf' opp' := by
  have cancel (x : T'.Circle) : hψ.circle (hψ.inv.circle x) = x := hψ.circle.apply_symm_apply x
  obtain ⟨σ, η, pieces, ends⟩ := exists_maps C C' hψ image
  obtain ⟨σ', η', pieces', ends'⟩ := exists_maps C' C hψ.inv fun x => by rw [← image, cancel]
  have inverse (x : E) (y : E') : y = η x ↔ x = η' y := by
    rw [ends, ends', ← hψ.sameCurve_circle, cancel]
    exact ⟨.symm, .symm⟩
  have left (x : E) := ((inverse x _).1 rfl).symm
  have right (y : E') := ((inverse _ y).2 rfl).symm
  refine ⟨⟨σ, σ', fun i => ?_, fun j => ?_⟩, ⟨η, η', left, right⟩, fun x => ⟨pieces x, ((ends _ _).2 ?_).symm⟩⟩
  · obtain ⟨x, rfl, -⟩ := C.exists_end i ⊤
    rw [← pieces, ← pieces', left]
  · obtain ⟨y, rfl, -⟩ := C'.exists_end j ⊤
    rw [← pieces', ← pieces, right]
  · exact ((C'.sameCurve_opp _).trans ((ends x _).1 rfl).rev).trans
      (hψ.rev_circle _ ▸ hψ.sameCurve_circle.2 (C.sameCurve_opp x).symm)

/-- If all pieces are tori, every isomorphism of the dual graphs is induced by a class. -/
theorem exists_isLift_of_graphsIsomorphic (tori : ∀ i, IsTorus (piece i)) (tori' : ∀ j, IsTorus (piece' j))
    (h : GraphsIsomorphic pieceOf opp pieceOf' opp') :
    ∃ (ψ : Perm Cusp) (hψ : IsLift T T' ψ), ∀ x, hψ.circle x ∈ W' ↔ x ∈ W := by
  obtain ⟨σ, η, h⟩ := h
  have ends (i : I) := (C'.hasEnds (σ i)).comp
    (η.subtypeEquiv (p := (pieceOf · = i)) fun x => by rw [(h x).1, σ.injective.eq_iff])
  choose u lifts slides using fun i =>
    (C.hasEnds i).exists_isLift (ends i) (by rw [tori, tori', (C.hasEnds i).vertices_eq, (ends i).vertices_eq])
  obtain ⟨G, glue⟩ := C.atlas.exists_isGluing C'.atlas lifts (fun x => (h x).2) (fun x => (h x).1)
    fun x => slides _ ⟨x, rfl⟩
  obtain ⟨ψ, hψ, seams⟩ := C.exists_isLift_hasSeams C' glue
  exact ⟨ψ, hψ, C.circle_mem_iff C' hψ η fun x =>
    (seams.restricts.choose_spec.1 x).isConj_side rfl (by rw [seams.map_cusp])⟩

omit C C'

/-- **Section 2.** Let two lists of curves cut two closed surfaces into tori. The products of the twists about them are
conjugate if and only if the dual graphs are isomorphic. -/
theorem tori_and_tubes {f f' : MappingClass} {L L' : List (Perm Cusp)} (closed : f.S.closed) (closed' : f'.S.closed)
    (twists : f.lift = f.S.T.twistAll L) (twists' : f'.lift = f'.S.T.twistAll L')
    (hL : f.S.T.DistinctCurves L) (hL' : f'.S.T.DistinctCurves L')
    (C : ClosedCut f.S.T (f.S.T.wallsOf L) piece pieceOf cusp opp)
    (C' : ClosedCut f'.S.T (f'.S.T.wallsOf L') piece' pieceOf' cusp' opp')
    (tori : ∀ i, IsTorus (piece i)) (tori' : ∀ j, IsTorus (piece' j)) :
    Conjugate f f' ↔ GraphsIsomorphic pieceOf opp pieceOf' opp' := by
  have := f.S.isClosed closed
  have := f'.S.isClosed closed'
  simp only [Conjugate, closed, closed', true_and, MappingClass.isConjugator_iff_closed closed', twists, twists']
  have iff {ψ} := hL.closedConjugates_iff (ψ := ψ) hL' C.system C'.system C.point_mem C'.point_mem
  refine ⟨fun ⟨ψ, h⟩ => graphsIsomorphic_of_isLift C C' h.isLift ((iff h.isLift).1 h), fun h => ?_⟩
  obtain ⟨ψ, hψ, image⟩ := exists_isLift_of_graphsIsomorphic C C' tori tori' h
  exact ⟨ψ, (iff hψ).2 image⟩

/-- The hypotheses can be met: any curve cuts the surface of genus `2`, which has `18` oriented edges, into one or two
tori. There is no hypothesis on `γ`, because `T.axis γ` is some curve even when `γ` is not one. -/
theorem exists_cut_into_tori {γ : Perm Cusp} (size : T.size = 18) : ∃ (I E : Type) (piece : I → Triangulation)
    (pieceOf : E → I) (cusp : E → Cusp) (opp : E → E) (_ : ClosedCut T (T.wallsOf [γ]) piece pieceOf cusp opp),
      ∀ i, IsTorus (piece i) := by
  classical
  rw [show T.wallsOf [γ] = (T.axis γ).walls by simp [wallsOf]]
  obtain ⟨I, E, piece, pieceOf, cusp, opp, C, -⟩ := (T.axis γ).isWallSystem_walls.exists_closedCut
    (Circle.self_mem_walls _)
  refine ⟨_, _, _, _, _, _, C, fun i => ?_⟩
  obtain ⟨x, rfl, -⟩ := C.exists_end i ⊤
  have sides (y : E) : y = x ∨ y = opp x := by
    obtain ⟨p, hp, eq | eq⟩ := (Circle.walls_eq (C.wall_mem (pieceOf x) (cusp x))).superset (C.wall_mem (pieceOf y)
      (cusp y))
    exacts [.inl (C.eq_of_sameCurve ⟨p, hp, eq⟩).symm,
      .inr (C.eq_of_sameCurve ((C.sameCurve_opp x).trans ⟨p, hp, eq⟩)).symm]
  let _ : Fintype E := ⟨{x, opp x}, by simpa⟩
  let _ : Fintype I := ⟨{pieceOf x, pieceOf (opp x)}, fun i => by
    obtain ⟨y, rfl, -⟩ := C.exists_end i ⊤
    obtain rfl | rfl := sides y <;> simp⟩
  have total : 6 + ∑ i ∈ {pieceOf x, pieceOf (opp x)}, (piece i).size = 18 := C.sum_size.trans size
  rw [IsTorus, (C.hasEnds _).vertices_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter,
    show univ = {x, opp x} from rfl, sum_pair (C.opp_ne x).symm, ite_eq_left rfl]
  split
  next same => rw [same, pair_eq_singleton, sum_singleton] at total; omega
  next ne =>
    rw [sum_pair (Ne.symm ne)] at total
    have := six_le_size (piece (pieceOf x))
    have := six_le_size (piece (pieceOf (opp x)))
    omega

/-- All the hypotheses on one class at once, for the twist about a curve in genus `2`. -/
theorem exists_twisted_tori : ∃ (f : MappingClass) (L : List (Perm Cusp)), f.S.closed ∧ L ≠ [] ∧
    f.lift = f.S.T.twistAll L ∧ f.S.T.DistinctCurves L ∧ ∃ (I E : Type) (piece : I → Triangulation) (pieceOf : E → I)
      (cusp : E → Cusp) (opp : E → E) (_ : ClosedCut f.S.T (f.S.T.wallsOf L) piece pieceOf cusp opp),
        ∀ i, IsTorus (piece i) := by
  obtain ⟨T, _, _, h, -⟩ := Orbifold.Shape.exists_triangulation ⟨2, [0], by simp⟩ (by simp) (by simp)
  have : T.IsClosed := ⟨h.vertices_eq_length, h.genus_eq_genus.ge⟩
  have size : T.size = 18 := by
    have : T.size / 6 + 2 = 5 := h.euler_formula
    have := six_dvd_size T
    omega
  obtain ⟨γ, hγ, -⟩ := Circle.exists_isCurve (default : T.Circle)
  exact ⟨⟨⟨T, true, fun _ => ⟨h.vertices_eq_length, h.genus_eq_genus.ge⟩⟩, T.twist γ, hγ.isLift_twist⟩, [γ], rfl, nofun,
    by simp [twistAll], ⟨by simpa, by simp⟩, exists_cut_into_tori size⟩

end MappingClasses.Examples
