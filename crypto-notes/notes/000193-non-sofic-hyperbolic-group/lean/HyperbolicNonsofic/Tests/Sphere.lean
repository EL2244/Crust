import HyperbolicNonsofic.Complex.Links
import HyperbolicNonsofic.Topology.Covers
import HyperbolicNonsofic.TrueCovers.Sheets

/-!
# Tests of the condition on cochains

A coboundary fails the condition of Theorem 1.2, and the sphere with one lamp lit, the test case of Section 2, meets it.
The main theorems use none of this.
-/

namespace HyperbolicNonsofic

open Finset AbstractSimplicialComplex

/-- A coboundary is not far from the coboundaries. -/
theorem coboundary_not_far {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (X : AbstractSimplicialComplex V)
    (β : Finset V → ZMod 2) {c : ℝ} (hc : 0 ≤ c) : ¬ X.FarFromCoboundariesOnCovers (coboundary β) c := fun far => by
  have := far V X id isCover_id β
  simp [mismatches] at this
  exact this.not_ge (by positivity)

/-- The sphere, as the boundary of a tetrahedron. -/
def sphere : AbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ s ≠ univ}
  isRelLowerSet_faces := fun _ h => ⟨h.1, fun _ ht ne => ⟨ne, fun e => h.2 (univ_subset_iff.1 (e ▸ ht))⟩⟩
  singleton_mem v := ⟨singleton_nonempty v, by revert v; decide⟩

/-- One of its four triangles is lit. -/
def oneLamp (t : Finset (Fin 4)) : ZMod 2 := if t = {1, 2, 3} then 1 else 0

/-- Each switch toggles two lamps, so some lamp stays on. -/
theorem exists_lamp_on (β : Finset (Fin 4) → ZMod 2) : ∃ i, coboundary β (univ.erase i) ≠ oneLamp (univ.erase i) := by
  by_contra! h
  have parity : ∑ i, coboundary β (univ.erase i) = ∑ i, oneLamp (univ.erase i) := sum_congr rfl fun i _ => h i
  have faces : univ.erase (0 : Fin 4) = {1, 2, 3} ∧ univ.erase (1 : Fin 4) = {0, 2, 3} ∧
      univ.erase (2 : Fin 4) = {0, 1, 3} ∧ univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  rw [show ∑ i, oneLamp (univ.erase i) = 1 by decide, Fin.sum_univ_four, faces.1, faces.2.1, faces.2.2.1, faces.2.2.2,
    coboundary_three, coboundary_three, coboundary_three, coboundary_three, pair_comm 3 1, pair_comm 3 0,
    pair_comm 2 0] at parity <;> try decide
  revert parity
  generalize β {0, 1} = a, β {0, 2} = b, β {0, 3} = c, β {1, 2} = d, β {1, 3} = e, β {2, 3} = f
  revert a b c d e f
  decide

variable {W : Type} [DecidableEq W] {Y : AbstractSimplicialComplex W} {p : W → Fin 4}

/-- Each vertex of a cover of the sphere lies on a copy of the sphere. -/
theorem exists_copy (h : Y.IsCover sphere p) (w : W) : ∃ q : Fin 4 → W, (∀ v, p (q v) = v) ∧
    (∀ x, {w, x} ∈ Y.faces → q (p x) = x) ∧ ∀ s ∈ sphere.faces, s.image q ∈ Y.faces := by
  have lift (a : W) {s} (hs : s ∈ sphere.faces) (ha : p a ∈ s) : ∃ t ∈ Y.faces, a ∈ t ∧ t.image p = s :=
    let ⟨t, ⟨ht, mem⟩, e⟩ := (h.bijOn a).surjOn ⟨hs, ha⟩; ⟨t, ht, mem, e⟩
  have small : ∀ a b c : Fin 4, ({a, b, c} : Finset _) ≠ univ := by decide
  have near (v) : ∃ x, p x = v ∧ {w, x} ∈ Y.faces := by
    obtain ⟨t, ht, mem, e⟩ := lift w (s := {p w, v, v}) ⟨by simp, small _ _ _⟩ (by simp)
    obtain ⟨x, hx, e⟩ := mem_image.1 (show v ∈ t.image p by simp [e])
    exact ⟨x, e, pair_mem ht mem hx⟩
  choose q above adj using near
  have back (x) (hx : {w, x} ∈ Y.faces) : q (p x) = x := h.eq_of_pair_mem (adj _) hx (above _)
  have face {t} (ht : t ∈ Y.faces) (back : ∀ x ∈ t, q (p x) = x) : (t.image p).image q ∈ Y.faces := by
    rwa [image_image, image_congr (f := q ∘ p) (g := id) back, image_id]
  have star {s} (hs : s ∈ sphere.faces) (hw : p w ∈ s) : s.image q ∈ Y.faces := by
    obtain ⟨t, ht, mem, rfl⟩ := lift w hs hw
    exact face ht fun x hx => back x (pair_mem ht mem hx)
  refine ⟨q, above, back, fun s hs => ?_⟩
  obtain ⟨a, ha⟩ := hs.1
  obtain ⟨t, ht, mem, rfl⟩ := lift (q a) hs (by rwa [above])
  refine face ht fun x hx => h.eq_of_pair_mem ?_ (pair_mem ht mem hx) (above _)
  exact pair_mem (star (s := {p w, a, p x}) ⟨by simp, small _ _ _⟩ (by simp)) (by simp) (by simp)

/-- Every copy of the sphere has a lamp on. -/
theorem exists_copy_with_lamp_on (h : Y.IsCover sphere p) (β : Finset W → ZMod 2) (w : W) :
    ∃ q : Fin 4 → W, (∀ v, p (q v) = v) ∧ (∀ x, {w, x} ∈ Y.faces → q (p x) = x) ∧
      ∃ s : Finset (Fin 4), s.image q ∈ Y.mismatches p oneLamp β := by
  obtain ⟨q, above, back, faces⟩ := exists_copy h w
  have injective : q.Injective := Function.LeftInverse.injective above
  obtain ⟨i, on⟩ := exists_lamp_on fun s => β (s.image q)
  refine ⟨q, above, back, univ.erase i, ⟨faces _ ⟨card_pos.1 (by simp), by simp⟩, ?_⟩, ?_⟩
  · simp [card_image_of_injective _ injective]
  · rw [image_image, image_congr (f := p ∘ q) (g := id) fun v _ => above v, image_id]
    rw [coboundary, sum_image injective.injOn]
    simpa only [coboundary, image_erase injective] using on

/-- Unlike `X`, the sphere has no cover, finite or infinite, on which the lamps go out. -/
theorem sphere_keeps_its_light [Nonempty W] (h : Y.IsCover sphere p) (β : Finset W → ZMod 2) :
    (Y.mismatches p oneLamp β).Nonempty :=
  let ⟨_, _, _, _, on⟩ := exists_copy_with_lamp_on h β (Classical.arbitrary W); ⟨_, on⟩

/-- The sphere with one lamp lit meets every clause of Theorem 1.2 but the one on curvature. -/
theorem sphere_example : sphere.skeleton.Connected ∧ sphere.HasDimension 2 ∧
    sphere.FarFromCoboundariesOnCovers oneLamp (1 / 9) := by
  refine ⟨?_, ⟨⟨{1, 2, 3}, ⟨by simp, by decide⟩, by decide⟩, ?_⟩, fun W _ _ ⟨w⟩ Y p h β => ?_⟩
  · have pairs : ∀ a b : Fin 4, ({a, b} : Finset _) ≠ univ := by decide
    exact ⟨fun a b => (eq_or_ne a b).elim (· ▸ .rfl) fun ne =>
      SimpleGraph.Adj.reachable ⟨ne, .inl ⟨by simp, pairs a b⟩⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact Nat.le_of_lt_succ (card_lt_card (ssubset_univ_iff.2 hs.2))
  classical
  have lamp := exists_copy_with_lamp_on h β
  -- A lamp serves at most four triangles, those of its copy.
  let r (t m : Finset W) := ∀ x ∈ t, ∀ y ∈ m, p x = p y → x = y
  have three {t} (ht : t ∈ Y.triangles) : #(t.image p) = 3 := (card_image_of_injOn (h.injOn t ht.1)).trans ht.2
  have count : #Y.triangles.toFinset * 1 ≤ #(Y.mismatches p oneLamp β).toFinset * 4 := by
    refine card_mul_le_card_mul r (fun t ht => ?_) fun m hm => ?_
    · have ht := Set.mem_toFinset.1 ht
      obtain ⟨w, hw⟩ := (Y.isRelLowerSet_faces ht.1).1
      obtain ⟨q, above, back, s, on⟩ := lamp w
      refine card_pos.2 ⟨_, (mem_bipartiteAbove _).2 ⟨Set.mem_toFinset.2 on, fun x hx y hy e => ?_⟩⟩
      obtain ⟨v, -, rfl⟩ := mem_image.1 hy
      rw [← back x (pair_mem ht.1 hw hx), e, above]
    · refine (card_le_card_of_injOn (t := powersetCard 3 univ) (image p) (fun t ht => ?_) fun t ht t' ht' e => ?_).trans
        (by simp)
      · simpa using three (Set.mem_toFinset.1 ((mem_bipartiteBelow _).1 ht).1)
      obtain ⟨⟨ht, rt⟩, ht', rt'⟩ := And.intro ((mem_bipartiteBelow _).1 ht) ((mem_bipartiteBelow _).1 ht')
      rw [Set.mem_toFinset] at ht ht' hm
      have meet : ∀ a b : Finset (Fin 4), #a = 3 → #b = 3 → ∃ v ∈ a, v ∈ b := by decide
      obtain ⟨v, hv, hv'⟩ := meet _ _ (three ht) (three hm.1)
      obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, ey⟩, x', hx', e'⟩ := And.intro (mem_image.1 hv) <|
        And.intro (mem_image.1 hv') (mem_image.1 (e ▸ hv))
      obtain rfl := rt x hx y hy ey.symm
      obtain rfl := rt' x' hx' x hy e'
      exact (h.bijOn x').injOn ⟨ht.1, hx⟩ ⟨ht'.1, hx'⟩ e
  obtain ⟨_, -, -, _, on⟩ := lamp w
  have pos : 0 < #(Y.mismatches p oneLamp β).toFinset := card_pos.2 ⟨_, Set.mem_toFinset.2 on⟩
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  have := (Nat.cast_le (α := ℝ)).2 count
  have := (Nat.cast_pos (α := ℝ)).2 pos
  push_cast at *
  linarith

end HyperbolicNonsofic
