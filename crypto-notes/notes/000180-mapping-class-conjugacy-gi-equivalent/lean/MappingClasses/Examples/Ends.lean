import MappingClasses.Closed.Pieces.Action
import MappingClasses.Closed.Pieces.Existence
import MappingClasses.Cutting.Dissect
import MappingClasses.Periodic.Identity

/-!
# Recognizing pieces by counting

A piece is determined by its Euler characteristic and its ends, and the ends can be slid around into any order. Euler
characteristics add up when pieces are glued. That is often enough to tell what the pieces of a curve system are.
-/

noncomputable section

namespace MappingClasses

open Equiv Finset Triangulation

variable {T T' Y : Triangulation} {R : Set (Perm Cusp)} {γ : Perm Cusp} {I I' E E' : Type} {piece : I → Triangulation}
  {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E}

namespace Triangulation

/-- The family `p` has exactly one cusp over each puncture. -/
def HasEnds (T : Triangulation) (p : E → Cusp) : Prop := ∀ x, ∃! k, T.puncture (p k) = T.puncture x

namespace HasEnds

variable {p p' : E → Cusp}

theorem injective (h : T.HasEnds p) : Function.Injective fun k => T.puncture (p k) :=
  fun _ l eq => (h (p l)).unique eq rfl

theorem range_eq (h : T.HasEnds p) : Set.range T.puncture = Set.range fun k => T.puncture (p k) :=
  Set.ext fun _ => ⟨fun ⟨x, eq⟩ => eq ▸ (h x).exists, fun ⟨_, eq⟩ => ⟨_, eq⟩⟩

theorem vertices_eq (h : T.HasEnds p) : T.vertices = Nat.card E := by
  rw [← T.ncard_range_puncture, h.range_eq, Set.ncard_range_of_injective h.injective]

theorem comp (h : T.HasEnds p) (η : E' ≃ E) : T.HasEnds fun k => p (η k) := fun x =>
  η.existsUnique_congr_right.2 (h x)

/-- The loops around the ends add up to zero in homology. -/
theorem sum_loop_eq_zero [Fintype E] (h : T.HasEnds p) {χ : Perm Cusp → ℤ}
    (mul : ∀ γ ∈ T.deck, ∀ δ ∈ T.deck, χ (γ * δ) = χ γ + χ δ) : ∑ k, χ (T.loop (p k)) = 0 := by
  rw [← sum_image (f := fun x => χ (T.loop x)) fun _ _ _ _ eq => h.injective (congrArg T.puncture eq)]
  refine IsTransversal.sum_loop_eq_zero (fun x => ?_) mul
  obtain ⟨k, eq, unique⟩ := h x
  refine ⟨p k, ⟨mem_image_of_mem p (mem_univ k), eq⟩, fun _ ⟨mem, eq⟩ => ?_⟩
  obtain ⟨l, -, rfl⟩ := mem_image.1 mem
  rw [unique l eq]

/-- Two surfaces with the same Euler characteristic and the same ends are homeomorphic, end for end. -/
theorem exists_isLift (h : T.HasEnds p) (h' : T'.HasEnds p') (size : T.size = T'.size) :
    ∃ φ, IsLift T T' φ ∧ ∀ k, T'.puncture (φ (p k)) = T'.puncture (p' k) := by
  have : Nonempty E := ⟨(h ⊤).choose⟩
  obtain ⟨name, left⟩ := h.injective.hasLeftInverse
  have left (k : E) : name (T.puncture (p k)) = k := left k
  obtain ⟨φ, lift, induces⟩ := exists_isLift_of_size_eq (ω := fun n => T'.puncture (p' (name n))) size <| by
    rw [h.range_eq, h'.range_eq]
    refine ⟨fun _ _ => ⟨_, rfl⟩, ?_, Set.range_subset_iff.2 fun k => ⟨_, ⟨k, rfl⟩, by simp only [left]⟩⟩
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ eq
    simp only [left] at eq
    rw [h'.injective eq]
  exact ⟨φ, lift, fun k => by rw [induces, left]⟩

end HasEnds

/-! ## Planar surfaces -/

/-- A piece must leave at least two triangles, or six oriented edges, for each of the other pieces. -/
theorem _root_.MappingClasses.Cut.size_add_le (C : Cut T R) (i : Fin C.count) :
    (C.piece i).size + (C.count - 1) * 6 ≤ T.size := by
  rw [← C.sum_size, ← add_sum_erase _ _ (mem_univ i)]
  simpa using card_nsmul_le_sum (univ.erase i) (fun j => (C.piece j).size) 6 fun j _ => six_le_size _

/-- In genus `0`, every curve separates. -/
theorem IsCurve.exists_cut_of_genus_eq_zero (hγ : T.IsCurve γ) (planar : T.genus = 0) :
    ∃ C : Cut T (T.saturate {γ}), 2 ≤ C.count := by
  have spec := Cutting.canFind_dissects.spec (T, [⟨γ, deck_le_lifts hγ.mem⟩], 1)
  simp only [show T.curves [⟨γ, deck_le_lifts hγ.mem⟩] = T.saturate {γ} by simp [curves, saturate]] at spec
  generalize Cutting.canFind_dissects.run _ = D at spec
  obtain ⟨c, h⟩ := spec ⟨hγ.isCurveSystem, .one T, .one⟩
  obtain ⟨x, -, ne, -⟩ := h.cutsInto.exists_side (subset_saturate rfl)
  have : 0 < #{x | D.opp x ≠ x} := card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ x, ne⟩⟩
  have := h.betti
  exact ⟨h.cut, show 2 ≤ D.count by omega⟩

/-- A pair of pants has no curves. -/
theorem not_isCurve_of_size_le (small : T.size ≤ 6) {p q : Cusp} (ne : T.puncture p ≠ T.puncture q) :
    ¬ T.IsCurve γ := by
  intro hγ
  have : 2 ≤ T.vertices := by
    rw [← T.ncard_range_puncture, ← Set.ncard_pair ne]
    exact Set.ncard_le_ncard (by simp [Set.insert_subset_iff])
      ((Set.finite_lt_nat T.size).subset (Set.range_subset_iff.2 T.puncture_lt))
  obtain ⟨C, two⟩ := hγ.exists_cut_of_genus_eq_zero (by rw [genus]; omega)
  have := C.size_add_le ⟨0, C.count_pos⟩
  have := (C.piece ⟨0, C.count_pos⟩).size_pos
  omega

/-! ## Adding up the pieces -/

theorem CutsInto.exists_equiv {c : I → Cusp → Cusp} (h : T.CutsInto R piece pieceOf cusp opp c) :
    ∃ (C : Cut T R) (e : I ≃ Fin C.count), ∀ i, (piece i).size = (C.piece (e i)).size := by
  obtain ⟨C, -⟩ := h.system.exists_cut
  choose e g δ hδ induces using fun i => C.exists_of_isPiece (h.isPiece i)
  refine ⟨C, .ofBijective e ⟨fun i j eq => ?_, fun k => ?_⟩,
    fun i => ((h.isPiece i).isLift (C.isPiece _) (.of_mem (hδ i)) (induces i)).size_eq⟩
  · have across := (induces j).inv.mul (eq ▸ induces i)
    exact (Atlas.Restricts.unique ((h.restricts_iff h (.one T) (a := 1)).2 .one)
      ((h.restricts_iff h (.one T) (a := ⟨_, mul_mem (inv_mem (hδ j)) (hδ i)⟩⁻¹)).2 across)).1.symm
  · obtain ⟨i, a, eq⟩ := h.region_surjective (C.isPiece k).isRegion
    obtain ⟨u, hu⟩ := ((h.isPiece i).exists_induces_iff (C.isPiece k) (preservesOrder_of_mem a.2)
      (h.system.preserves a.2)).2 eq
    exact ⟨i, C.eq_of_induces (mul_mem a.2 (inv_mem (hδ i))) (hu.mul (induces i).inv)⟩

theorem IsPants.size_eq {y} (h : Y.IsPants y) : Y.size = 6 := (exists_isLift_pants h).choose_spec.1.size_eq.symm

end Triangulation

namespace ClosedCut

variable [T.IsClosed] {W : Set T.Circle} (C : ClosedCut T W piece pieceOf cusp opp)
include C

theorem sameCurve_wall {i : I} {p q : Cusp} (eq : (piece i).puncture p = (piece i).puncture q) :
    (C.wall i p).SameCurve (C.wall i q) := by
  obtain ⟨g, hg, rfl⟩ := puncture_eq_iff.1 eq
  exact ⟨_, (C.chart i g).2, (C.chart_wall hg p).symm⟩

theorem hasEnds (i : I) : (piece i).HasEnds fun x : {x // pieceOf x = i} => cusp x := fun p => by
  obtain ⟨x, rfl, near⟩ := C.exists_end i p
  have near := puncture_eq_iff.2 near
  refine ⟨⟨x, rfl⟩, near.symm, fun ⟨y, same⟩ eq => Subtype.ext (C.eq_of_sameCurve ?_)⟩
  rw [wallOf, same]
  exact C.sameCurve_wall (eq.trans near)

theorem finite : Finite I := by
  obtain ⟨x, here, -⟩ := C.existsUnique _ C.point_mem
  obtain ⟨_, _, _, -, h⟩ := C.exists_cutsInto here
  obtain ⟨_, e, -⟩ := h.exists_equiv
  exact .of_injective _ (e.injective.comp (Option.some_injective I))

/-- The Euler characteristics of the pieces add up to that of the closed surface. A punctured surface has the Euler
characteristic `-size / 6`, and the term `6` accounts for filling in the vertex of `T`. -/
theorem sum_size [Fintype I] : 6 + ∑ i, (piece i).size = T.size := by
  obtain ⟨x, here, -⟩ := C.existsUnique _ C.point_mem
  obtain ⟨_, _, _, pants, h⟩ := C.exists_cutsInto here
  obtain ⟨C, e, sizes⟩ := h.exists_equiv
  rw [← C.sum_size, ← Fintype.sum_equiv e _ _ sizes, Fintype.sum_option, ← pants.size_eq]
  rfl

/-- A class that takes the closed paths around the ends to those of another cut takes curves to curves. -/
theorem circle_mem_iff [T'.IsClosed] {W' : Set T'.Circle} {piece' : I' → Triangulation} {pieceOf' : E' → I'}
    {cusp' : E' → Cusp} {opp' : E' → E'} (C' : ClosedCut T' W' piece' pieceOf' cusp' opp') {φ : Perm Cusp}
    (hφ : IsLift T T' φ) (η : E ≃ E') (sides : ∀ x, IsConj (C'.atlas.side (η x)) (hφ.onPi (C.atlas.side x)))
    (w : T.Circle) : hφ.circle w ∈ W' ↔ w ∈ W := by
  have walls (x : E) : (C'.wallOf (η x)).SameCurve (hφ.circle (C.wallOf x)) :=
    (Circle.isConj_iff_sameCurve (C'.chart_loop ..) (hφ.onPi_push_wall (C.chart_loop ..))).1 (sides x)
  refine ⟨fun mem => ?_, fun mem => ?_⟩
  · obtain ⟨x, same, -⟩ := C'.existsUnique _ mem
    obtain ⟨x, rfl⟩ := η.surjective x
    exact C.system.mem_of_sameCurve (C.wall_mem ..) (hφ.sameCurve_circle.1 ((walls x).symm.trans same))
  · obtain ⟨x, same, -⟩ := C.existsUnique _ mem
    exact C'.system.mem_of_sameCurve (C'.wall_mem ..) ((walls x).trans (hφ.sameCurve_circle.2 same))

/-- The pieces may be renamed, and replaced by any surfaces with the same Euler characteristics and the same ends. -/
theorem nonempty_of_size_eq {piece' : I' → Triangulation} {pieceOf' : E' → I'} {cusp' : E' → Cusp} {opp' : E' → E'}
    {σ : I' → I} (hσ : Function.Injective σ) (η : E' ≃ E) (map_piece : ∀ x, pieceOf (η x) = σ (pieceOf' x))
    (map_opp : ∀ x, η (opp' x) = opp (η x)) (size : ∀ i, (piece (σ i)).size = (piece' i).size)
    (ends : ∀ i, (piece' i).HasEnds fun x : {x // pieceOf' x = i} => cusp' x) :
    Nonempty (ClosedCut T W piece' pieceOf' cusp' opp') := by
  choose ψ lift induces using fun i =>
    ((C.hasEnds (σ i)).comp (η.subtypeEquiv fun x => by rw [map_piece, hσ.eq_iff])).exists_isLift (ends i) (size i)
  have isPiece (i : I') := (C.isPiece (σ i)).lift_comp (lift i)
  have rim (i : I') (p : Cusp) : T.rim (piece' i) (ψ i ∘ C.collapse (σ i)) p = C.rim (σ i) ((ψ i)⁻¹ p) := by
    simpa [ClosedCut.rim] using
      (C.isPiece (σ i)).rim_of_induces (isPiece i) (.one T) (g := ψ i) (fun _ => rfl) ((ψ i)⁻¹ p)
  have wall (x : E') : (C.wall (σ (pieceOf' x)) ((ψ (pieceOf' x))⁻¹ (cusp' x))).SameCurve (C.wallOf (η x)) := by
    rw [wallOf, map_piece]
    exact C.sameCurve_wall ((lift _).puncture_eq_iff.1 (by simpa using (induces _ ⟨x, rfl⟩).symm))
  refine ⟨⟨C.arc, _, C.system, C.isArc, C.point_mem, isPiece, fun i p => rim i p ▸ C.outer _ _, fun i p => ?_,
    fun w hw => ?_, fun x => ?_⟩⟩
  · obtain ⟨x, eq, -⟩ := ends i p
    exact ⟨x, x.2, puncture_eq_iff.1 eq.symm⟩
  · obtain ⟨x, same, unique⟩ := C.existsUnique w hw
    obtain ⟨x, rfl⟩ := η.surjective x
    simp only [rim]
    exact ⟨x, (wall x).trans same, fun y same => η.injective (unique _ ((wall y).symm.trans same))⟩
  · rw [rim, rim]
    exact ((map_opp x ▸ wall (opp' x)).trans (C.sameCurve_opp (η x))).trans (wall x).symm.rev

end ClosedCut

end MappingClasses
