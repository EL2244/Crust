import MappingClasses.Cover.Weight
import MappingClasses.Pieces.Basic

/-!
# Restriction does not increase the norm

The curves cut each triangle of the surface into a central part and strips. In a tight piece (`IsTight`), the triangles
are the central parts, and each edge is a class of parallel segments of edges of the surface. So an arc of the piece
crosses no more edges than any arc of the surface that collapses to it, however long the curves are. This gives
inequality (9.2) of note 000179 on braids, which is why a surface can be cut many times in succession. We also count the
edges of a piece.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' Y Y' : Triangulation} {R R' : Set (Perm Cusp)} {c c' : Cusp → Cusp} {φ g : Perm Cusp}
  {u v w x y z : Cusp}

theorem IsTight.fareyTriangle (tight : IsTight c) (t : FareyTriangle x y z) (o : Ccw (c x) (c y) (c z)) :
    FareyTriangle (c x) (c y) (c z) :=
  ⟨tight t.1 o.ne₁₂, tight t.2.1 o.ne₂₃, tight t.2.2.1 o.ne₁₃.symm, o⟩

namespace Triangulation.IsPiece

/-- Each edge of the piece is a segment of an edge of the surface. -/
theorem exists_farey (h : T.IsPiece R Y c) (tight : IsTight c) (e : Farey u v) :
    ∃ x y, Farey x y ∧ c x = u ∧ c y = v := by
  obtain ⟨x, y, z, t, o⟩ := h.exists_fareyTriangle
  refine (tight t.farey o.ne₁₂).induction (P := fun u v => ∃ x y, Farey x y ∧ c x = u ∧ c y = v)
    ⟨x, y, t.farey, rfl, rfl⟩ (fun _ _ _ ⟨x, y, e, hx, hy⟩ => ⟨y, x, e.symm, hy, hx⟩) ?_ e
  rintro _ _ w t ⟨x, y, e, rfl, rfl⟩
  obtain ⟨w, rfl⟩ := h.surjective w
  obtain ⟨x', y', z, t', hx, hy, o⟩ := h.reflectsOrder.exists_fareyTriangle e t.ccw
  rw [← hx, ← hy] at o t
  exact ⟨y', z, t'.2.1, hy, (tight.fareyTriangle t' o).unique t⟩

/-- Each triangle of the piece is the centre of exactly one triangle of the surface. -/
theorem existsUnique_fareyTriangle (h : T.IsPiece R Y c) (tight : IsTight c) (t : FareyTriangle u v w) :
    ∃! p : Cusp × Cusp × Cusp, FareyTriangle p.1 p.2.1 p.2.2 ∧ c p.1 = u ∧ c p.2.1 = v ∧ c p.2.2 = w := by
  obtain ⟨x₀, y₀, e, rfl, rfl⟩ := h.exists_farey tight t.farey
  obtain ⟨w, rfl⟩ := h.surjective w
  obtain ⟨x, y, z, t', hx, hy, o⟩ := h.reflectsOrder.exists_fareyTriangle e t.ccw
  rw [← hx, ← hy] at o t ⊢
  rw [← (tight.fareyTriangle t' o).unique t]
  refine ⟨(x, y, z), ⟨t', rfl, rfl, rfl⟩, fun p ⟨s, h₁, h₂, h₃⟩ => Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · exact h.reflectsOrder.corner_eq t' s o h₁ h₂ h₃
  · exact h.reflectsOrder.corner_eq t'.rotate s.rotate o.rotate h₂ h₃ h₁
  · exact h.reflectsOrder.corner_eq t'.rotate.rotate s.rotate.rotate o.rotate.rotate h₃ h₁ h₂

/-- Collapsing does not increase the weight of an arc. -/
theorem weight_le (h : T.IsPiece R Y c) (tight : IsTight c) (a b : Cusp) : weight (c a) (c b) ≤ weight a b := by
  have crossed : edgesCrossed (c a) (c b) ⊆ Prod.map c c '' edgesCrossed a b := by
    rintro ⟨u, v⟩ ⟨edge, ha, hb⟩
    obtain ⟨x, y, e, rfl, rfl⟩ := h.exists_farey (u := u) (v := v) tight edge
    exact ⟨(x, y), ⟨e, h.ccw ha, h.ccw hb⟩, rfl⟩
  rw [weight_eq_ncard, weight_eq_ncard]
  exact (Set.ncard_le_ncard crossed ((finite_edgesCrossed a b).image _)).trans
    (Set.ncard_image_le (finite_edgesCrossed a b))

/-- **Restriction does not increase the norm.** This is inequality (9.2) of the note on braids. -/
theorem normBits (h : T.IsPiece R Y c) (h' : T'.IsPiece R' Y' c') (tight : IsTight c) (tight' : IsTight c')
    (hg : Induces c c' φ g) {H : ℕ} (hφ : NormBits φ H) : NormBits g H := by
  refine fun u v edge => ⟨?_, ?_⟩
  · obtain ⟨x, y, e, rfl, rfl⟩ := h.exists_farey tight edge
    rw [← hg, ← hg]
    exact (h'.weight_le tight' _ _).trans_lt (hφ x y e).1
  · obtain ⟨x, y, e, rfl, rfl⟩ := h'.exists_farey tight' edge
    rw [← hg.inv, ← hg.inv]
    exact (h.weight_le tight _ _).trans_lt (hφ x y e).2

/-! ## The edges of a piece -/

/-- The sides of two central parts lie over the same edge of the piece exactly if they lie over the same edge of the
surface. -/
theorem under_eq_iff {x' y' z' : Cusp} (h : T.IsPiece R Y c) (tight : IsTight c) (t : FareyTriangle x y z)
    (t' : FareyTriangle x' y' z') (o : Ccw (c x) (c y) (c z)) (o' : Ccw (c x') (c y') (c z')) :
    Y.under (c x) (c y) = Y.under (c x') (c y') ↔ T.under x y = T.under x' y' := by
  have s := tight.fareyTriangle t o
  have s' := tight.fareyTriangle t' o'
  refine ⟨fun eq => ?_, fun eq => ?_⟩
  · obtain ⟨δ, mem, hx, hy⟩ := (Y.over_under s.farey).exists_deck (eq ▸ Y.over_under s'.farey)
    obtain ⟨γ, hγ, i⟩ := (h.mem_deck δ).1 mem
    have hz := (hx ▸ hy ▸ s.map (deck_le_modular mem)).unique s'
    obtain ⟨⟩ := (h.existsUnique_fareyTriangle tight s').unique (y₁ := (γ x, γ y, γ z)) (y₂ := (x', y', z'))
      ⟨t.map (deck_le_modular hγ), (i x).trans hx, (i y).trans hy, (i z).trans hz⟩ ⟨t', rfl, rfl, rfl⟩
    exact (under_apply hγ x y).symm
  · obtain ⟨γ, hγ, rfl, rfl⟩ := (T.over_under t.farey).exists_deck (eq ▸ T.over_under t'.farey)
    obtain rfl := t'.unique (t.map (deck_le_modular hγ))
    obtain ⟨δ, i⟩ := h.exists_induces h (.of_mem hγ) (h.system.preserves hγ) o o'
    rw [i, i, under_apply (h.mem_deck_of_induces hγ i)]

end Triangulation.IsPiece

open Classical in
/-- The oriented edges of the surface that have a central part of the piece on their left. -/
def Triangulation.edgesIn (T : Triangulation) (c : Cusp → Cusp) : Finset (Fin T.size) :=
  Finset.univ.filter fun e => ∃ x y z, FareyTriangle x y z ∧ T.Over x y e ∧ Ccw (c x) (c y) (c z)

theorem Triangulation.mem_edgesIn {e : Fin T.size} :
    e ∈ T.edgesIn c ↔ ∃ x y z, FareyTriangle x y z ∧ T.Over x y e ∧ Ccw (c x) (c y) (c z) := by
  simp [edgesIn]

theorem Triangulation.Over.mem_edgesIn {e : Fin T.size} (lies : T.Over x y e) (t : FareyTriangle x y z) :
    e ∈ T.edgesIn c ↔ ∃ δ ∈ T.deck, Ccw (c (δ x)) (c (δ y)) (c (δ z)) := by
  refine T.mem_edgesIn.trans ⟨fun ⟨x', y', z', t', lies', o⟩ => ?_, fun ⟨δ, mem, o⟩ =>
    ⟨_, _, _, t.map (deck_le_modular mem), lies.map mem, o⟩⟩
  obtain ⟨δ, mem, rfl, rfl⟩ := lies.exists_deck lies'
  exact ⟨δ, mem, t'.unique (t.map (deck_le_modular mem)) ▸ o⟩

/-- These edges are as many as the oriented edges of the piece. -/
theorem Triangulation.IsPiece.card_edgesIn_of_isTight (h : T.IsPiece R Y c) (tight : IsTight c) :
    (T.edgesIn c).card = Y.size := by
  choose! x y z t lies o using fun e => (T.mem_edgesIn (c := c) (e := e)).1
  refine (Finset.card_bij (t := Finset.univ) (fun e _ => Y.under (c (x e)) (c (y e))) (by simp)
    (fun e he e' he' eq => ?_) fun d _ => ?_).trans (by simp)
  · rwa [h.under_eq_iff tight (t e he) (t e' he') (o e he) (o e' he'), (lies e he).under_eq,
      (lies e' he').under_eq] at eq
  · obtain ⟨u, v, hd⟩ := Y.exists_over d
    obtain ⟨⟨a, b, w⟩, s, rfl, rfl, hw⟩ := (h.existsUnique_fareyTriangle tight hd.farey.triangle).exists
    have kept : Ccw (c a) (c b) (c w) := hw ▸ hd.farey.triangle.ccw
    have he := T.mem_edgesIn.2 ⟨a, b, w, s, T.over_under s.farey, kept⟩
    exact ⟨_, he, ((h.under_eq_iff tight (t _ he) s (o _ he) kept).2 (lies _ he).under_eq).trans hd.under_eq⟩

end MappingClasses
