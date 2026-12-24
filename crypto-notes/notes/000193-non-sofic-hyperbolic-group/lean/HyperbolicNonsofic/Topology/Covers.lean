import HyperbolicNonsofic.Topology.Simplices

/-!
# A simplicial cover as a map of spaces

Extended linearly, a simplicial cover maps the open star of each vertex homeomorphically onto the open star of its
image. The four parts of this are `eq_of_map_eq`, `exists_map_eq`, `continuous_map` and `isOpenMap_map`.
-/

noncomputable section

namespace AbstractSimplicialComplex

open Finset

variable {V W : Type} [DecidableEq V] {p : W → V} {a b c : W}

/-- The linear extension of a map on vertices. -/
def push (p : W → V) (q : W → ℝ) (v : V) : ℝ := ∑ᶠ w, if p w = v then q w else 0

theorem push_apply {q : W → ℝ} (h : ∀ c, q c ≠ 0 → p c = p b → c = b) : push p q (p b) = q b :=
  (finsum_eq_single _ b (by grind)).trans (ite_eq_left rfl)

theorem exists_of_push_ne_zero {q : W → ℝ} {v : V} (h : push p q v ≠ 0) : ∃ w, p w = v ∧ q w ≠ 0 := by
  contrapose! h
  simp +contextual [push, h]

namespace IsCover

variable [DecidableEq W] {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W} (h : Y.IsCover X p)
include h

/-- A cover is injective on a vertex and its neighbours. -/
theorem eq_of_pair_mem (hb : {a, b} ∈ Y.faces) (hc : {a, c} ∈ Y.faces) (e : p b = p c) : b = c := by
  have : ({a, b} : Finset W) = {a, c} :=
    (h.bijOn a).injOn ⟨hb, mem_insert_self ..⟩ ⟨hc, mem_insert_self ..⟩ (by simp [e])
  exact h.injOn _ hb (by simp) (by simp [this]) e

omit [DecidableEq W] in
theorem image_mem_faces {t : Finset W} (ht : t ∈ Y.faces) : t.image p ∈ X.faces :=
  let ⟨a, ha⟩ := (Y.isRelLowerSet_faces ht).1
  ((h.bijOn a).mapsTo ⟨ht, ha⟩).1

theorem push_mem_simplex {t : Finset W} {q : W → ℝ} (ht : t ∈ Y.faces) (hq : q ∈ simplex t) :
    push p q ∈ simplex (t.image p) := by
  refine (mem_simplex_congr (h.injOn t ht)
    (fun b hb => push_apply fun c hc => h.injOn t ht (mem_of_weight_ne_zero hq hc) hb) (mem_simplex.1 hq).2.2
    fun v => not_imp_comm.1 fun ne => ?_).1 hq
  obtain ⟨w, rfl, hw⟩ := exists_of_push_ne_zero ne
  exact mem_image_of_mem p (mem_of_weight_ne_zero hq hw)

/-- The map between the spaces. -/
def map (q : Y.realization) : X.realization :=
  ⟨push p q, let ⟨_, ht, hq⟩ := mem_realization.1 q.2; simplex_subset (h.image_mem_faces ht) (h.push_mem_simplex ht hq)⟩

variable {q q' : Y.realization}

theorem map_apply (ha : q.1 a ≠ 0) (hb : {a, b} ∈ Y.faces) : (h.map q).1 (p b) = q.1 b :=
  push_apply fun _ hc => h.eq_of_pair_mem (pair_mem_of_weight_ne_zero q ha hc) hb

open Classical in
/-- The inverse of the map on the open star of `a`. -/
theorem eq_on_star (ha : q.1 a ≠ 0) : q.1 = fun b => if {a, b} ∈ Y.faces then (h.map q).1 (p b) else 0 := by
  ext b
  split_ifs with hb
  exacts [(h.map_apply ha hb).symm, not_imp_comm.1 (pair_mem_of_weight_ne_zero q ha) hb]

theorem eq_of_map_eq (ha : q.1 a ≠ 0) (ha' : q'.1 a ≠ 0) (e : h.map q = h.map q') : q = q' :=
  Subtype.ext (by rw [h.eq_on_star ha, h.eq_on_star ha', e])

theorem exists_mem_simplex {t : Finset W} (ht : t ∈ Y.faces) {x : X.realization} (hx : x.1 ∈ simplex (t.image p)) :
    ∃ q : Y.realization, q.1 ∈ simplex t ∧ h.map q = x := by
  let q (w : W) := if w ∈ t then x.1 (p w) else 0
  have hq : q ∈ simplex t :=
    (mem_simplex_congr (h.injOn t ht) (fun _ hw => (ite_eq_left hw).symm) (fun _ => (ite_eq_right ·)) (mem_simplex.1 hx).2.2).2 hx
  refine ⟨⟨q, simplex_subset ht hq⟩, hq, Subtype.ext (funext fun v => ?_)⟩
  by_cases hv : v ∈ t.image p
  · obtain ⟨b, hb, rfl⟩ := mem_image.1 hv
    exact (push_apply fun c hc => h.injOn t ht (mem_of_weight_ne_zero hq hc) hb).trans (ite_eq_left hb)
  · exact ((mem_simplex.1 (h.push_mem_simplex ht hq)).2.2 v hv).trans ((mem_simplex.1 hx).2.2 v hv).symm

theorem exists_map_eq {x : X.realization} (ha : x.1 (p a) ≠ 0) : ∃ q : Y.realization, q.1 a ≠ 0 ∧ h.map q = x := by
  obtain ⟨s, hs, hx⟩ := mem_realization.1 x.2
  obtain ⟨t, ⟨ht, mem⟩, rfl⟩ := (h.bijOn a).surjOn ⟨hs, mem_of_weight_ne_zero hx ha⟩
  obtain ⟨q, hq, rfl⟩ := h.exists_mem_simplex ht hx
  obtain ⟨b, e, hb⟩ := exists_of_push_ne_zero ha
  exact ⟨q, h.injOn t ht (mem_of_weight_ne_zero hq hb) mem e ▸ hb, rfl⟩

theorem continuous_map : Continuous h.map := by
  refine (continuous_pi fun v => continuous_iff_continuousAt.2 fun q => ?_).subtype_mk _
  obtain ⟨a, ha⟩ := exists_weight_ne_zero q
  by_cases near : ∃ b, p b = v ∧ {a, b} ∈ Y.faces
  · obtain ⟨b, rfl, hb⟩ := near
    exact (continuous_weight b).continuousAt.congr
      ((eventually_weight_ne_zero ha).mono fun _ ha => (h.map_apply ha hb).symm)
  · refine (continuousAt_const (y := 0)).congr ((eventually_weight_ne_zero ha).mono fun q ha => by_contra fun ne => ?_)
    exact near ((exists_of_push_ne_zero (Ne.symm ne)).imp fun _ => .imp_right (pair_mem_of_weight_ne_zero q ha))

theorem isOpenMap_map : IsOpenMap h.map := by
  classical
  rintro _ ⟨U, hU, rfl⟩
  refine isOpen_iff_eventually.2 ?_
  rintro _ ⟨q, hq : q.1 ∈ U, rfl⟩
  obtain ⟨a, ha⟩ := exists_weight_ne_zero q
  have inverse : Continuous fun (x : X.realization) b => if {a, b} ∈ Y.faces then x.1 (p b) else 0 :=
    continuous_pi fun b => (continuous_weight _).if_const _ continuous_const
  have star : (h.map q).1 (p a) ≠ 0 := by rwa [h.map_apply ha (pair_mem_of_weight_ne_zero q ha ha)]
  rw [h.eq_on_star ha] at hq
  filter_upwards [eventually_weight_ne_zero star, (hU.preimage inverse).mem_nhds hq] with x star hx
  obtain ⟨q', ha', rfl⟩ := h.exists_map_eq star
  exact ⟨q', show q'.1 ∈ U by rwa [h.eq_on_star ha'], rfl⟩

end IsCover

end AbstractSimplicialComplex
