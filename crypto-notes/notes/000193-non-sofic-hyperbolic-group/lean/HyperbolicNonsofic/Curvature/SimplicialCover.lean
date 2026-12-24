import HyperbolicNonsofic.Complex.Links
import HyperbolicNonsofic.Curvature.Combing
import HyperbolicNonsofic.Curvature.UniversalCover
import HyperbolicNonsofic.Topology.Simplices

/-!
# The universal cover as a simplicial complex

Two facts about the universal cover, translated from ordered triples into the sets of vertices that `Definitions` uses:
it is a cover, and all lamps on it can be put out.
-/

namespace HyperbolicNonsofic.TriangleComplex

open Finset

variable {V W Λ : Type} [DecidableEq V] [DecidableEq W] [Group Λ] [DecidableEq Λ] {Y : TriangleComplex V}
  {T : SimpleGraph V} {s : Finset V} {a b : V}

/-- A face lies in a triangle that starts at any given one of its vertices. -/
theorem exists_tri_of_mem_face (hs : s ∈ Y.toSimplicial.faces) (ha : a ∈ s) : ∃ v w, Y.Tri a v w ∧ s ⊆ {a, v, w} := by
  obtain ⟨-, u, v, w, h, hs⟩ := hs
  obtain rfl | rfl | rfl : a = u ∨ a = v ∨ a = w := by simpa using hs ha
  exacts [⟨_, _, h, hs⟩, ⟨_, _, h.rotate, by grind⟩, ⟨_, _, h.rotate.rotate, by grind⟩]

theorem near_of_mem_face (hs : s ∈ Y.toSimplicial.faces) (ha : a ∈ s) (hb : b ∈ s) : Y.Near a b :=
  pair_mem_faces.1 (AbstractSimplicialComplex.pair_mem hs ha hb)

/-- The projection is injective on the star of a vertex. -/
theorem Presentation.eq_of_near {V Λ : Type} [Group Λ] {Y : TriangleComplex V} {T : SimpleGraph V}
    (P : Y.Presentation T Λ) {a b c : V × Λ} (hb : P.cover.Near a b) (hc : P.cover.Near a c) (e : b.1 = c.1) :
    b = c := by
  have base {a b} (h : P.cover.graph.Adj a b) : Y.graph.Adj a.1 b.1 :=
    Or.imp (P.arc_cover.1 · |>.1) (P.arc_cover.1 · |>.1) h
  obtain rfl | hb := hb <;> obtain rfl | hc := hc
  exacts [rfl, ((base hc).ne e).elim, ((base hb).ne e.symm).elim, P.eq_of_adj hb hc e]

theorem Presentation.isCover (P : Y.Presentation T Λ) : P.cover.toSimplicial.IsCover Y.toSimplicial Prod.fst := by
  have star {s t a b c} (hs : s ∈ P.cover.toSimplicial.faces ∧ a ∈ s) (ht : t ∈ P.cover.toSimplicial.faces ∧ a ∈ t)
      (hb : b ∈ s) (hc : c ∈ t) : b.1 = c.1 → b = c :=
    P.eq_of_near (near_of_mem_face hs.1 hs.2 hb) (near_of_mem_face ht.1 ht.2 hc)
  refine ⟨fun s hs b hb c hc => star ⟨hs, hb⟩ ⟨hs, hb⟩ hb hc, fun a => ⟨?_, fun s hs t ht e => ?_, ?_⟩⟩
  · rintro s ⟨⟨ne, u, v, w, h, hs⟩, ha⟩
    exact ⟨⟨ne.image _, _, _, _, h.1, by simpa using image_subset_image (f := Prod.fst) hs⟩, mem_image_of_mem _ ha⟩
  · refine Subset.antisymm (fun b hb => ?_) fun c hc => ?_
    · obtain ⟨c, hc, e⟩ := mem_image.1 (e ▸ mem_image_of_mem Prod.fst hb)
      exact star hs ht hb hc e.symm ▸ hc
    · obtain ⟨b, hb, e⟩ := mem_image.1 (e.symm ▸ mem_image_of_mem Prod.fst hc)
      exact star hs ht hb hc e ▸ hb
  · rintro s ⟨hs, ha⟩
    obtain ⟨v, w, h, hs⟩ := exists_tri_of_mem_face hs ha
    let b := (v, a.2 * P.γ a.1 v)
    let c := (w, b.2 * P.γ v w)
    have mem : a ∈ ({a, b, c} : Finset _).filter (·.1 ∈ s) := by simpa
    refine ⟨_, ⟨⟨⟨a, mem⟩, a, b, c, ⟨h, rfl, rfl⟩, filter_subset ..⟩, mem⟩, ?_⟩
    rw [← filter_image (p := (· ∈ s)), filter_mem_eq_inter, inter_eq_right]
    simpa using hs

/-- On a simply connected complex of nonpositive curvature, any lamps can be put out. -/
theorem SimplyConnected.exists_mismatches_eq_empty (hY : Y.SimplyConnected) (curved : Y.NonpositivelyCurved) (p : V → W)
    (φ : Finset W → ZMod 2) : ∃ β, Y.toSimplicial.mismatches p φ β = ∅ := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : V → V → ZMod 2, ∀ u v w, Y.Tri u v w → β u v + β v w + β w u = φ (image p {u, v, w}) :=
    hY.exists_primitive curved (fun u v w => Multiplicative.ofAdd (φ (image p {u, v, w})))
      fun u v w => by congr 3; grind
  let switches (s : Finset V) := ∑ u ∈ s, ∑ v ∈ s, if Y.Arc u v then β u v else 0
  have edge {u v} (h : Y.Arc u v) : switches {u, v} = β u v := by
    have loop (x) : ¬ Y.Arc x x := fun h => h.ne rfl
    simp only [switches, sum_pair h.ne, h, h.asymm, loop, ite_true, ite_false, zero_add, add_zero]
  refine ⟨switches, Set.eq_empty_of_forall_notMem fun t ⟨ht, ne⟩ => ne ?_⟩
  obtain ⟨u, v, w, h, rfl⟩ := mem_triangles_toSimplicial.1 ht
  rw [coboundary_three h.arc₁₂.ne h.arc₂₃.ne h.arc₃₁.ne.symm, edge h.arc₁₂, edge h.arc₂₃,
    edge h.arc₃₁, hβ u v w h]

end HyperbolicNonsofic.TriangleComplex
