import MappingClasses.Groups.Dual

/-!
# The once-punctured surface with a given boundary word

A *boundary word* is a word, such as a product of commutators, that can describe the loop around the only puncture of a
surface. We construct a triangulated surface together with a free basis in which it does so, and call this a *marking*.
Write the word on the sides of a polygon, and glue each letter to its inverse. The surface is that of the dual polygon,
around whose vertex the letters are met in the order of the word.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {α : Type} {W : List (α × Bool)}

/-- `W` is what one reads around the boundary of a disc with bands, one for each generator. Each generator and each
inverse occurs once. The last condition says that a polygon with `W` on its sides is glued up with a single vertex. -/
structure IsBoundaryWord (W : List (α × Bool)) : Prop where
  nodup : W.Nodup
  mem : ∀ l, l ∈ W
  long : 2 < W.length
  connected : ∀ P : α × Bool → Prop, W.IsChain (fun a b => P (a.1, !a.2) ↔ P b) → ∀ a b, P a → P b

/-- A once-punctured surface, with a free basis of its deck group in which the clockwise peripheral loop spells `W`. -/
structure Marking (W : List (α × Bool)) where
  T : Triangulation
  /-- The generators, as deck transformations. -/
  petal : α → Lift
  /-- What is read on crossing an edge. -/
  label : Fin T.size → List (α × Bool)
  /-- The deck transformation of a word. -/
  iso : FreeGroup α ≃* T.deck
  iso_of : ∀ a, (iso (.of a)).1 = (petal a).1
  isCocycle : T.IsCocycle fun e => FreeGroup.mk (label e)
  holonomy_iso : ∀ w, T.holonomy (fun e => FreeGroup.mk (label e)) (iso w).1 = w
  iso_boundary : (iso (.mk W)).1 = (T.loop ⊤)⁻¹
  vertices_eq : T.vertices = 1
  size_eq : T.size + 6 = 3 * W.length

namespace IsBoundaryWord

open Classical in
/-- The place of a letter in the word. -/
def place (W : List (α × Bool)) (l : α × Bool) : ℕ := W.idxOf l

/-- The place of the inverse of the letter at `j`. -/
def partner (W : List (α × Bool)) (j : ℕ) : ℕ := (W.map fun l => place W (l.1, !l.2)).getD j 0

theorem place_lt (h : IsBoundaryWord W) (l : α × Bool) : place W l < W.length := by
  classical exact List.idxOf_lt_length_of_mem (h.mem l)

theorem getElem_place (h : IsBoundaryWord W) (l : α × Bool) : W[place W l]'(h.place_lt l) = l := by
  classical exact List.getElem_idxOf _

theorem place_getElem (h : IsBoundaryWord W) {j : ℕ} (hj : j < W.length) : place W W[j] = j :=
  (List.getElem_inj h.nodup).1 (h.getElem_place W[j])

theorem partner_place (h : IsBoundaryWord W) (l : α × Bool) : partner W (place W l) = place W (l.1, !l.2) := by
  simp [partner, h.place_lt l, h.getElem_place]

/-- The polygon that has the word on its sides. -/
abbrev polygon (h : IsBoundaryWord W) : Fan where
  n := W.length
  opp := partner W
  two_lt := h.long
  opp_lt j hj := by rw [← h.place_getElem hj, h.partner_place]; exact h.place_lt _
  opp_opp j hj := by rw [← h.place_getElem hj, h.partner_place, h.partner_place, Bool.not_not]
  opp_ne j hj eq := by
    rw [← h.place_getElem hj, h.partner_place] at eq
    simpa [eq, h.getElem_place, Prod.ext_iff] using h.getElem_place (W[j].1, !W[j].2)

theorem oneVertex (h : IsBoundaryWord W) : h.polygon.OneVertex := fun j hj => by
  have pos : 0 < W.length := Nat.zero_lt_of_lt hj
  rw [← h.place_getElem hj]
  refine h.connected (fun l => ∃ k, h.polygon.met k = place W l) (List.isChain_iff_getElem.2 fun i hi => ?_) W[0] _
    ⟨0, (h.place_getElem pos).symm⟩
  have lt : i < W.length := by omega
  rw [← h.partner_place, h.place_getElem, h.place_getElem, ← h.polygon.exists_met_glued_iff (h.polygon.opp_lt i lt),
    Fan.glued, h.polygon.opp_opp i lt, ite_eq_right hi.ne]

/-- The deck transformation of a letter. -/
def petal (h : IsBoundaryWord W) (l : α × Bool) : h.oneVertex.dual.T.deck :=
  ⟨_, h.oneVertex.dual.petal_mem (h.polygon.time (place W l))⟩

/-- The letter on an edge, if there is one. -/
def label (h : IsBoundaryWord W) (e : Fin h.oneVertex.dual.T.size) : List (α × Bool) :=
  if h.oneVertex.dual.IsSide e then W[h.polygon.met (Fan.vertex e)]?.toList else []

theorem mk_label (h : IsBoundaryWord W) :
    (fun e => FreeGroup.mk (h.label e)) = h.oneVertex.dual.label fun i => FreeGroup.mk W[h.polygon.met i]?.toList :=
  funext fun _ => apply_ite FreeGroup.mk ..

theorem letter_time (h : IsBoundaryWord W) (l : α × Bool) :
    W[h.polygon.met (h.polygon.time (place W l))]?.toList = [l] := by
  simp [h.oneVertex.met_time (h.place_lt l), h.place_lt l, h.getElem_place]

theorem exists_letter (h : IsBoundaryWord W) {i : ℕ} (hi : i < W.length) : ∃ l, h.polygon.time (place W l) = i :=
  ⟨W[h.polygon.met i]'(h.polygon.met_lt i), by rw [h.place_getElem, h.oneVertex.time_met hi]⟩

theorem opp_time (h : IsBoundaryWord W) (l : α × Bool) :
    h.oneVertex.dual.opp (h.polygon.time (place W l)) = h.polygon.time (place W (l.1, !l.2)) := by
  simp only [h.oneVertex.met_time (h.place_lt l), h.partner_place]

theorem letter_opp (h : IsBoundaryWord W) (i : ℕ) (hi : i < W.length) :
    FreeGroup.mk W[h.polygon.met (h.oneVertex.dual.opp i)]?.toList = (FreeGroup.mk W[h.polygon.met i]?.toList)⁻¹ := by
  obtain ⟨l, rfl⟩ := h.exists_letter hi
  rw [h.opp_time, h.letter_time, h.letter_time]
  rfl

theorem isCocycle (h : IsBoundaryWord W) : h.oneVertex.dual.T.IsCocycle fun e => FreeGroup.mk (h.label e) :=
  h.mk_label ▸ Fan.isCocycle_label _ h.letter_opp

theorem hom_petal (h : IsBoundaryWord W) (l : α × Bool) : h.isCocycle.hom (h.petal l) = .mk [l] := by
  rw [Triangulation.IsCocycle.hom_apply, h.mk_label, ← h.letter_time]
  exact h.oneVertex.dual.holonomy_petal h.letter_opp (h.oneVertex.time_lt (h.place_lt l))

/-- The deck transformation of a word. -/
def spell (h : IsBoundaryWord W) : FreeGroup α →* h.oneVertex.dual.T.deck := FreeGroup.lift fun a => h.petal (a, true)

theorem spell_mk (h : IsBoundaryWord W) (w : List (α × Bool)) :
    (h.spell (.mk w)).1 = (w.map fun l => (h.petal l).1).prod := by
  rw [spell, FreeGroup.lift_mk, Subgroup.val_list_prod, List.map_map]
  refine congrArg _ (List.map_congr_left ?_)
  rintro ⟨a, _ | _⟩ -
  · have := h.oneVertex.dual.petal_opp (h.oneVertex.time_lt (h.place_lt (a, true)))
    rw [h.opp_time] at this
    exact this.symm
  · rfl

theorem hom_comp_spell (h : IsBoundaryWord W) : h.isCocycle.hom.comp h.spell = .id _ :=
  FreeGroup.ext_hom _ _ fun a => (congrArg h.isCocycle.hom FreeGroup.lift_apply_of).trans (h.hom_petal (a, true))

theorem spell_comp_hom (h : IsBoundaryWord W) : h.spell.comp h.isCocycle.hom = .id _ :=
  h.oneVertex.dual.hom_ext fun i hi => by
    obtain ⟨l, rfl⟩ := h.exists_letter hi
    show h.spell (h.isCocycle.hom (h.petal l)) = h.petal l
    exact Subtype.ext (by rw [h.hom_petal, h.spell_mk]; exact mul_one _)

/-- The surface of a boundary word. -/
@[irreducible] def marking (h : IsBoundaryWord W) : Marking W where
  T := h.oneVertex.dual.T
  petal a := ⟨_, Triangulation.deck_le_lifts (h.petal (a, true)).2⟩
  label := h.label
  iso := h.spell.toMulEquiv h.isCocycle.hom h.hom_comp_spell h.spell_comp_hom
  iso_of _ := congrArg Subtype.val FreeGroup.lift_apply_of
  isCocycle := h.isCocycle
  holonomy_iso := DFunLike.congr_fun h.hom_comp_spell
  iso_boundary := (h.spell_mk W).trans <| by
    rw [h.oneVertex.dual_loop, inv_inv]
    exact congrArg _ (List.ext_getElem (by simp) fun j _ _ => by simp [petal, h.place_getElem])
  vertices_eq := Fan.vertices_eq_one _ h.oneVertex.dual_oneVertex
  size_eq := show 3 * (W.length - 2) + 6 = _ by have := h.long; omega

end IsBoundaryWord

end MappingClasses
