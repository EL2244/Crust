import HyperbolicNonsofic.Topology.Covers
import Shared.Algebra.Graphs.Walks

/-!
# Every cover is described by permutations

Over a connected complex all the fibres of a cover have the same size, so the vertices of the cover can be named as
pairs `(v, j)` with `j` in a fixed set of sheets. Each edge of the base then permutes the sheets (Section 4.1).
-/

namespace AbstractSimplicialComplex

open Equiv Finset

variable {V W : Type} [DecidableEq V] {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W} {π : W → V}

/-- Names `point (v, j)` for the vertices of `Y`, such that the faces at `(u, j)` can reach `v` only on the sheet
`perm u v j`. -/
structure Sheets (Y : AbstractSimplicialComplex W) (π : W → V) (J : Type) where
  point : V × J ≃ W
  proj_point : ∀ x, π (point x) = x.1
  perm : V → V → Perm J
  follow : ∀ {t u v j}, t ∈ Y.faces → point (u, j) ∈ t → v ∈ t.image π → point (v, perm u v j) ∈ t

theorem isCover_id : X.IsCover X id where
  injOn _ _ := Set.injOn_id _
  bijOn _ := by rw [show image (id : V → V) = id from funext fun _ => image_id]; exact Set.bijOn_id _

theorem IsCover.image_mem_triangles (h : Y.IsCover X π) {t : Finset W} (ht : t ∈ Y.triangles) :
    t.image π ∈ X.triangles :=
  ⟨h.image_mem_faces ht.1, (card_image_of_injOn (h.injOn t ht.1)).trans ht.2⟩

variable [DecidableEq W]

/-- An edge lifts in exactly one way from each point over its start. -/
theorem IsCover.existsUnique_lift_edge (h : Y.IsCover X π) {u v : V} (edge : {u, v} ∈ X.faces) (a : {w // π w = u}) :
    ∃! b : {w // π w = v}, {a.1, b.1} ∈ Y.faces := by
  obtain ⟨a, rfl⟩ := a
  obtain ⟨t, ⟨face, ha⟩, above⟩ := (h.bijOn a).surjOn ⟨edge, mem_insert_self ..⟩
  obtain ⟨b, hb, rfl⟩ := mem_image.1 (show v ∈ t.image π by simp [above])
  exact ⟨⟨b, rfl⟩, pair_mem face ha hb, fun c face' => Subtype.ext (h.eq_of_pair_mem face' (pair_mem face ha hb) c.2)⟩

/-- So an edge matches the fibres over its two ends. -/
theorem IsCover.exists_matching (h : Y.IsCover X π) {u v : V} (edge : {u, v} ∈ X.faces) :
    ∃ m : {w // π w = u} ≃ {w // π w = v}, ∀ a b, {a.1, b.1} ∈ Y.faces → b = m a := by
  choose f face unique using h.existsUnique_lift_edge edge
  choose g face' unique' using h.existsUnique_lift_edge (pair_comm u v ▸ edge)
  exact ⟨⟨f, g, fun a => (unique' _ _ (by dsimp only; rw [pair_comm]; exact face a)).symm,
    fun b => (unique _ _ (by dsimp only; rw [pair_comm]; exact face' b)).symm⟩, unique⟩

/-- The fibre over any vertex can serve as the set of sheets. -/
theorem IsCover.nonempty_sheets (h : Y.IsCover X π) (connected : X.skeleton.Connected) (o : V) :
    Nonempty (Y.Sheets π {w // π w = o}) := by
  have same_size (v) : Nonempty ({w // π w = o} ≃ {w // π w = v}) :=
    (connected.1 o v).imp (P := fun v => Nonempty ({w // π w = o} ≃ {w // π w = v}))
      (fun a b adj ⟨e⟩ => ⟨e.trans (h.exists_matching (adj.2.elim id (pair_comm b a ▸ ·))).choose⟩) ⟨.refl _⟩
  have name (v) := (same_size v).some
  have permutes (u v) : ∃ p : Perm {w // π w = o},
      ∀ t ∈ Y.faces, ∀ j, (name u j).1 ∈ t → v ∈ t.image π → (name v (p j)).1 ∈ t := by
    by_cases edge : {u, v} ∈ X.faces
    · obtain ⟨m, hm⟩ := h.exists_matching edge
      refine ⟨((name u).trans m).trans (name v).symm, fun t face j ha hv => ?_⟩
      obtain ⟨b, hb, above⟩ := mem_image.1 hv
      simpa [← hm (name u j) ⟨b, above⟩ (pair_mem face ha hb)] using hb
    · exact ⟨1, fun t face j ha hv =>
        (edge (pair_mem (h.image_mem_faces face) (mem_image.2 ⟨_, ha, (name u j).2⟩) hv)).elim⟩
  choose perm follow using permutes
  exact ⟨((sigmaEquivProd ..).symm.trans (sigmaCongrRight name)).trans (sigmaFiberEquiv π), fun x => (name x.1 x.2).2,
    perm, fun face => follow _ _ _ face _⟩

end AbstractSimplicialComplex
