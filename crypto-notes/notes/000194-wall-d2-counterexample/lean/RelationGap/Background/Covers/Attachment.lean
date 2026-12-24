import RelationGap.Background.Covers.Lifting
import RelationGap.Background.Cells.Attachment

/-!
# The cells of a covering space

If B is obtained from A by attaching cells, then the preimage of B is obtained from that of A by attaching their lifts.
-/

open Set Filter Topology

namespace RelationGap

variable {E X J : Type} [TopologicalSpace E] [TopologicalSpace X] {n : ℕ} {p : C(E, X)} {A B : Set X}
  {Φ : J → C(Disc n, X)}

variable (p Φ) in
/-- A cell of the cover: a cell of the base, with a lift of its characteristic map. -/
@[ext] structure LiftedCell where
  cell : J
  map : C(Disc n, E)
  proj : p.comp map = Φ cell

theorem LiftedCell.proj_apply (l : LiftedCell p Φ) (x : Disc n) : p (l.map x) = Φ l.cell x :=
  DFunLike.congr_fun l.proj x

theorem Attachment.preimage (h : Attachment A B Φ) (hp : IsCoveringMap p) :
    Attachment (p ⁻¹' A) (p ⁻¹' B) (LiftedCell.map (p := p) (Φ := Φ)) where
  mem_iff {e} := by
    refine h.mem_iff.trans (or_congr_right ⟨fun ⟨j, x, hx⟩ => ?_, fun ⟨l, x, hx⟩ => ⟨l.cell, x, ?_⟩⟩)
    · obtain ⟨g, hg, hgx⟩ := hp.exists_lift (Φ j) x e hx.symm
      exact ⟨⟨j, g, hg⟩, x, hgx⟩
    · rw [← hx, l.proj_apply]
  cell_mem_iff {l x} := by rw [mem_preimage, l.proj_apply, h.cell_mem_iff]
  injective {l l' x y} hx hxy := by
    obtain ⟨hl, rfl⟩ := h.injective (i := l.cell) (j := l'.cell) (y := y) hx (by rw [← l.proj_apply, hxy, l'.proj_apply])
    exact ⟨LiftedCell.ext hl (hp.lift_unique (by rw [l.proj, l'.proj, hl]) x hxy), rfl⟩
  openIn {O} hA hΦ e heB heO := by
    obtain ⟨s, he, hs⟩ := hp.isLocalHomeomorph e
    have up {e} (h : e ∈ s.source) : s.symm (p e) = e := hs ▸ s.left_inv h
    have down {x} (h : x ∈ s.target) : p (s.symm x) = x := hs ▸ s.right_inv h
    -- The part of O on the sheet through e projects to an open subset of B.
    have hB : OpenIn B (s.target ∩ s.symm ⁻¹' O) := by
      refine h.openIn (fun a ha ⟨haU, haO⟩ => mem_nhdsWithin_iff_eventually.2 ?_)
        fun j => isOpen_iff_eventually.2 fun x ⟨hxU, hxO⟩ => ?_
      · have := hA.eventually (a := s.symm a) (by rwa [mem_preimage, down haU]) haO
        filter_upwards [s.open_target.mem_nhds haU, (s.continuousAt_symm haU).tendsto.eventually this] with u hu huO huA
        exact ⟨hu, huO (by rwa [mem_preimage, down hu])⟩
      · obtain ⟨g, hg, hgx⟩ := hp.exists_lift (Φ j) x _ (down hxU)
        filter_upwards [(s.open_target.preimage (Φ j).continuous).mem_nhds hxU,
          (hΦ ⟨j, g, hg⟩).mem_nhds (show g x ∈ O from hgx ▸ hxO),
          (s.open_source.preimage g.continuous).mem_nhds (show g x ∈ _ from hgx ▸ s.map_target hxU)] with y hyU hyO hy
        exact ⟨hyU, by rwa [← hg, mem_preimage, p.comp_apply, up hy]⟩
    have := hB.eventually heB ⟨hs ▸ s.map_source he, by rwa [mem_preimage, up he]⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [(p.continuous.tendsto e).eventually this, s.open_source.mem_nhds he] with e' hO he' he'B
    exact up he' ▸ (hO he'B).2

end RelationGap
