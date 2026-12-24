import MappingClasses.Cutting.Collapse
import MappingClasses.Cutting.Component
import MappingClasses.Cutting.Strips
import MappingClasses.Pieces.Existence

/-!
# The piece that contains a given triangle

The triangles of the pieces are the central regions of the triangles of the surface, and the strips say how their sides
are paired. We know from `Pieces/Existence` that there is a piece with such a triangulation. Here we check that what we
compute is that piece, with its edges numbered anew.
-/

noncomputable section

namespace MappingClasses.Cutting

open Complexity Equiv Triangulation

section
variable (T : Triangulation) (code : SystemCode) (root : Fin T.size)

/-- The piece that contains the central region on the left of the edge `root`. -/
def pieceAt : Triangulation := component T (fun e => partner T code e) root

open Classical in
/-- Its collapse map, which takes our lift of `root` to the edge from `∞` to `0`. -/
def collapseAt (b : Cusp) : Cusp :=
  let E := T.edge root
  if Ccw E.1 E.2 b then collapseBeyond T code E ⟨cornerWeight T code root⟩ (⊤, 0) b
  else if Ccw E.2 E.1 b then collapseBeyond T code (E.2, E.1) ⟨cornerWeight T code (T.next root)⟩ (0, ⊤) b
  else if b = E.1 then ⊤ else 0

end

variable {T Y : Triangulation} {R : Set (Perm Cusp)} {c : Cusp → Cusp} {E F : Chord} {e root : Fin T.size}

theorem under_nextEdge (hE : Farey E.1 E.2) : T.under (nextEdge E).1 (nextEdge E).2 = T.next (T.under E.1 E.2) :=
  under_next hE.triangle

section
variable (h : T.IsPiece R Y c) (tight : IsTight c)
include h tight

/-- Two central edges lie over the same edge of the piece exactly if they lie over the same edge of the surface. -/
theorem Central.under_eq_iff (hE : Central c E) (hF : Central c F) :
    Y.under (c E.1) (c E.2) = Y.under (c F.1) (c F.2) ↔ T.under E.1 E.2 = T.under F.1 F.2 :=
  h.under_eq_iff tight hE.farey.triangle hF.farey.triangle hE.ccw hF.ccw

/-- All central edges of a region can be reached from one of them, by going around triangles and along strips. -/
theorem Central.induction {P : Chord → Prop} (hE : Central c E) (base : P E)
    (partner : ∀ F, Central c F → P F → P (partnerEdge T (T.systemCode R) F))
    (next : ∀ F, Central c F → P F → P (nextEdge F))
    (hF : Central c F) : P F := by
  suffices ∃ F', Central c F' ∧ F'.map c c = (c F.1, c F.2) ∧ P F' from
    this.elim fun F' ⟨hF', image, holds⟩ => hF'.unique h tight hF image ▸ holds
  refine (hE.triangle tight).farey.induction (P := fun u v => ∃ F, Central c F ∧ F.map c c = (u, v) ∧ P F)
    ⟨E, hE, rfl, base⟩ ?_ ?_ (hF.triangle tight).farey
  · rintro _ _ - ⟨⟨x, y⟩, hF, ⟨⟩, holds⟩
    exact ⟨_, (hF.partner h).1, (hF.partner h).2, partner _ hF holds⟩
  · rintro _ _ z t ⟨⟨x, y⟩, hF, ⟨⟩, holds⟩
    exact ⟨_, hF.next, Prod.ext rfl ((hF.triangle tight).unique t), next _ hF holds⟩

/-- The edges of a piece form one component. -/
theorem Central.joined_iff (hE : Central c E) :
    Joined T (Cutting.partner T (T.systemCode R)) (T.under E.1 E.2) e ↔ e ∈ T.edgesIn c := by
  trans ∃ F, Central c F ∧ T.under F.1 F.2 = e
  · refine ⟨fun path => ?_, fun ⟨F, hF, eq⟩ => eq ▸ ?_⟩
    · induction path with
      | refl => exact ⟨E, hE, rfl⟩
      | tail _ step ih =>
        obtain ⟨F, hF, rfl⟩ := ih
        obtain rfl | rfl := step
        exacts [⟨_, (hF.partner h).1, under_partnerEdge hF.farey⟩, ⟨_, hF.next, under_nextEdge hF.farey⟩]
    · exact hE.induction h tight (P := fun F => Joined T _ _ (T.under F.1 F.2)) .refl
        (fun F hF path => .tail path (.inl (under_partnerEdge hF.farey)))
        (fun F hF path => .tail path (.inr (under_nextEdge hF.farey))) hF
  · rw [T.mem_edgesIn]
    exact ⟨fun ⟨F, hF, eq⟩ => ⟨_, _, _, hF.farey.triangle, eq ▸ T.over_under hF.farey, hF.ccw⟩,
      fun ⟨x, y, z, t, lies, o⟩ => ⟨(x, y), ⟨t.farey, t.apex_eq.symm ▸ o⟩, lies.under_eq⟩⟩

end

theorem exists_central (hR : T.IsCurveSystem R) (hE : Farey E.1 E.2) :
    ∃ Y c, T.IsPiece R Y c ∧ IsTight c ∧ Central c E :=
  let ⟨Y, c, h, tight, o⟩ := hR.exists_piece hE.triangle.ccw
  ⟨Y, c, h, tight, hE, o⟩

/-- The strips pair up the sides of the central regions. -/
theorem isPairing_partner (hR : T.IsCurveSystem R) : IsPairing T (partner T (T.systemCode R)) := by
  intro e
  obtain ⟨Y, c, h, tight, hE⟩ := exists_central hR (T.over_edge e).farey
  rw [← (T.over_edge e).under_eq, ← under_partnerEdge hE.farey]
  generalize T.edge e = E at hE
  obtain ⟨hF, image⟩ := hE.partner h
  generalize partnerEdge _ _ E = F at hF image
  obtain ⟨first, second⟩ : c F.1 = c E.2 ∧ c F.2 = c E.1 := Prod.ext_iff.1 image
  constructor
  · rw [← under_partnerEdge hF.farey,
      (hF.partner h).1.unique h tight hE ((hF.partner h).2.trans (Prod.ext second first))]
  · rw [Ne, ← hF.under_eq_iff h tight hE, first, second, under_rev (hE.triangle tight).farey]
    exact Y.rev_ne _

/-- The triangulation that we compute is that of the piece, with another edge as its first. -/
theorem isLift_pieceAt (h : T.IsPiece R Y c) (tight : IsTight c) (hE : Central c E) {μ : Perm Cusp} (hμ : μ ∈ modular)
    (first : μ (c E.1) = ⊤) (second : μ (c E.2) = 0) : IsLift Y (pieceAt T (T.systemCode R) (T.under E.1 E.2)) μ := by
  generalize hZ : pieceAt .. = Z
  obtain ⟨name, injective, base, rev, next⟩ := (isPairing_partner h.system).exists_names hZ.symm
  have names {F} (hF : Central c F) : name (Z.under (μ (c F.1)) (μ (c F.2))) = T.under F.1 F.2 := by
    refine hE.induction h tight (P := fun F => name (Z.under (μ (c F.1)) (μ (c F.2))) = T.under F.1 F.2)
      (by simp only [first, second, under_base, base]) (fun F hF ih => ?_) (fun F hF ih => ?_) hF
    · obtain ⟨one, two⟩ : c (partnerEdge _ _ F).1 = c F.2 ∧ c (partnerEdge _ _ F).2 = c F.1 :=
        Prod.ext_iff.1 (hF.partner h).2
      rw [under_partnerEdge hF.farey, one, two, under_rev ((hF.triangle tight).map hμ).farey, rev, ih]
    · rw [under_nextEdge hF.farey, ← ih, ← next, ← under_next ((hF.triangle tight).map hμ)]
      rfl
  refine ⟨fun o => modular.preservesOrder hμ o, fun γ => ?_⟩
  have edge := (hE.triangle tight).farey
  rw [mem_deck_iff (edge.map hμ), mem_deck_iff edge, mul_mem_cancel_right (inv_mem hμ), mul_mem_cancel_left hμ]
  refine and_congr_right fun hγ => ?_
  obtain ⟨⟨x, y, z⟩, t, hx, hy, hz⟩ := (h.existsUnique_fareyTriangle tight ((hE.triangle tight).map hγ)).exists
  have hF : Central c (x, y) := ⟨t.farey, by rw [t.apex_eq, hx, hy, hz]; exact modular.preservesOrder hγ hE.ccw⟩
  rw [← injective.eq_iff, names hE, ← hx, ← hy, hF.under_eq_iff h tight hE, ← names hF, hx, hy]
  simp

/-- **What we compute is the piece that contains the triangle on the left of `root`.** -/
theorem pieceAt_spec (hR : T.IsCurveSystem R) (root : Fin T.size) :
    let c := collapseAt T (T.systemCode R) root
    T.IsPiece R (pieceAt T (T.systemCode R) root) c ∧ IsTight c ∧ Central c (T.edge root) ∧
      (T.edge root).map c c = (⊤, 0) := by
  have lies := T.over_edge root
  obtain ⟨c, h, tight, hE, first, second⟩ : ∃ c, T.IsPiece R (pieceAt T (T.systemCode R) root) c ∧ IsTight c ∧
      Central c (T.edge root) ∧ c (T.edge root).1 = ⊤ ∧ c (T.edge root).2 = 0 := by
    obtain ⟨Y, c, h, tight, hE⟩ := exists_central hR lies.farey
    obtain ⟨μ, hμ, first, second⟩ := (hE.triangle tight).farey.exists_modular farey_base
    exact ⟨μ ∘ c, lies.under_eq ▸ h.lift_comp (isLift_pieceAt h tight hE hμ first second),
      fun x y edge ne => (tight edge (mt (congrArg μ) ne)).map hμ, ⟨hE.farey, modular.preservesOrder hμ hE.ccw⟩,
        first, second⟩
  suffices collapseAt T (T.systemCode R) root = c from this ▸ ⟨h, tight, hE, Prod.ext first second⟩
  obtain ⟨sum, left, right, -⟩ := depth_cases h lies hE.ccw.ne₁₂
  have := mt left.2 hE.ccw.ne₁₃.symm
  have := mt right.2 hE.ccw.ne₂₃.symm
  funext b
  simp only [collapseAt]
  split_ifs with before behind eq
  · rw [← collapseBeyond_eq h tight hE.farey hE.ccw.ne₁₂ before]
    congr 3
    exacts [by omega, first.symm, second.symm]
  · rw [← collapseBeyond_eq (E := (_, _)) h tight hE.farey.symm hE.ccw.ne₁₂.symm behind]
    congr 3
    exacts [show _ = depth R c (T.edge root).2 by omega, second.symm, first.symm]
  · rw [eq, first]
  · rw [← second, show b = (T.edge root).2 by by_picture [before, behind, eq, hE.farey.ne]]

end MappingClasses.Cutting
