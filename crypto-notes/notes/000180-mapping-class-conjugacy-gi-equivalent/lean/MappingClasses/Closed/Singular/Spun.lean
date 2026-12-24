import MappingClasses.Closed.Singular.Tiling
import MappingClasses.Closed.Singular.Sperner
import MappingClasses.Closed.Words.Tiles

/-!
# The spun triangulation is a tiling

A tile is the image of a Farey triangle under the map that spins an outer region, if that image has three distinct
corners. We check the axioms of `IsTiling`. Tiles of one region do not cross because Farey edges do not, and tiles of
different regions are separated by a wall. There are few orbits because each triangle gives at most one tile. Sperner's
lemma is applied twice, first in the tree of regions and then among the triangles of one region.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Triangulation

/-- A monotone map of the cusps that takes three values takes them on a triangle, and one of the values can be
prescribed. -/
theorem exists_triangle {α : Type} [LinearOrder α] {c : Cusp → α} {u v w : Cusp} (h : ReflectsOrder c)
    (o : Ccw (c u) (c v) (c w)) : ∃ x y z, FareyTriangle x y z ∧ c x = c u ∧ Ccw (c x) (c y) (c z) := by
  obtain ⟨x, y, edge, hx, hy⟩ : ∃ x y, Farey x y ∧ c x = c u ∧ c y ≠ c u := by
    by_contra! const
    have all (y : Cusp) : c y = c u := by
      induction farey_connected u y with
      | refl => rfl
      | tail _ edge ih => exact const _ _ edge ih
    exact o.ne₁₂ (all v).symm
  obtain ⟨t, k | k⟩ : ∃ t, Ccw (c x) (c y) (c t) ∨ Ccw (c y) (c x) (c t) := by
    by_cases e : c y = c v
    exacts [⟨w, by by_picture [o, hx, e]⟩, ⟨v, by by_picture [o, hx, hy, e]⟩]
  · obtain ⟨x', y', z, triangle, ex, ey, k⟩ := h.exists_fareyTriangle edge k
    exact ⟨x', y', z, triangle, ex.trans hx, ex ▸ ey ▸ k⟩
  · obtain ⟨y', x', z, triangle, ey, ex, k⟩ := h.exists_fareyTriangle edge.symm k
    exact ⟨x', z, y', triangle.rotate, ex.trans hx, ex ▸ ey ▸ k.rotate⟩

variable {T : Triangulation} [T.IsClosed] {ℓ : Chord} {V : Set (Perm Cusp)} {a b c : T.Circle} {u : Cusp}

/-! ## Tiles and their corners -/

/-- The tiles that come from spinning the triangulation about its edge `ℓ`. -/
def spun (T : Triangulation) (ℓ : Chord) (a b c : T.Circle) : Prop := ∃ p, T.TileAt ℓ p a b c

/-- The three points come from a triangle that is spun in the region `V`. -/
def TileIn (V : Set (Perm Cusp)) (a b c : T.Circle) : Prop :=
  ∃ x y z, FareyTriangle x y z ∧ spin T V x = a ∧ spin T V y = b ∧ spin T V z = c

theorem spun_iff (hℓ : T.IsArc ℓ) : spun T ℓ a b c ↔ Ccw a b c ∧ ∃ V, Outer T ℓ V ∧ TileIn V a b c := by
  constructor
  · rintro ⟨_, ccw, V, x, y, z, hV, triangle, -, ⟨α, hα, hx, rfl⟩, ⟨β, hβ, hy, rfl⟩, γ, hγ, hz, rfl⟩
    have h := outer_of_ccw hℓ hV hα hβ hγ ccw
    exact ⟨ccw, V, h, x, y, z, triangle, h.spin_eq hα hx, h.spin_eq hβ hy, h.spin_eq hγ hz⟩
  · rintro ⟨ccw, V, h, x, y, z, triangle, rfl, rfl, rfl⟩
    have wall (x : Cusp) : ∃ α ∈ walls V, x ∈ leftOf α ∧ T.axis α = spin T V x :=
      let ⟨_, _, wall, left, _⟩ := h.exists_beside x
      ⟨_, wall, left, (h.spin_eq wall left).symm⟩
    exact ⟨_, ccw, V, x, y, z, h.isRegion, triangle, rfl, wall x, wall y, wall z⟩

namespace Outer

variable (h : Outer T ℓ V)
include h

theorem spun_of_ccw {x y z : Cusp} (triangle : FareyTriangle x y z) (ccw : Ccw (spin T V x) (spin T V y) (spin T V z)) :
    spun T ℓ (spin T V x) (spin T V y) (spin T V z) :=
  (spun_iff h.1).2 ⟨ccw, V, h, x, y, z, triangle, rfl, rfl, rfl⟩

/-- A tile belongs to every outer region that has its first corner. -/
theorem tileIn (tile : spun T ℓ (spin T V u) b c) : TileIn V (spin T V u) b c := by
  obtain ⟨-, V', h', x, y, z, triangle, e, rfl, rfl⟩ := (spun_iff h.1).1 tile
  obtain ⟨γ, hγ, -, same⟩ := h'.exists_contractible h e
  exact ⟨_, _, _, triangle.map (deck_le_modular hγ), (same x).trans e, same y, same z⟩

theorem corner (u : Cusp) : Corner (spun T ℓ) (spin T V u) := by
  obtain ⟨w, -, far⟩ := h.exists_near (spin T V u).rev_ne.symm
  obtain ⟨v, -, near⟩ := h.exists_near far.ne₁₂.symm
  obtain ⟨x, y, z, triangle, e, ccw⟩ :=
    exists_triangle (u := u) (v := v) (w := w) h.reflectsOrder (by by_picture [far, near])
  exact ⟨_, _, e ▸ h.spun_of_ccw triangle ccw⟩

/-- A triangle is spun to a tile in only one region. -/
theorem eq_regionAmid {x y z : Cusp} (ccw : Ccw (spin T V x) (spin T V y) (spin T V z)) :
    V = regionAmid (T.pushOffs ℓ) x y z := by
  refine h.isRegion.eq_of_subset (h.system.isRegion_regionAmid x y z) fun γ hγ => ⟨h.isRegion.subset hγ, ?_⟩
  obtain ⟨β, hβ, sub⟩ := h.system.exists_wall h.isRegion hγ
  have apart {x y : Cusp} (ne : spin T V x ≠ spin T V y) (hx : x ∈ leftOf γ) (hy : y ∈ leftOf γ) : False :=
    ne ((h.spin_eq_iff hβ (sub hy)).2 (sub hx))
  have := apart ccw.ne₁₂
  have := apart ccw.ne₂₃
  have := apart ccw.ne₁₃
  clear apart sub
  tauto

end Outer

/-- The corners of the tiling are the ends of the walls over `ℓ`. -/
theorem corner_iff (hℓ : T.IsArc ℓ) : Corner (spun T ℓ) a ↔ a ∈ (T.point ℓ).walls := by
  constructor
  · rintro ⟨b, c, tile⟩
    obtain ⟨-, V, h, x, -, -, -, rfl, -⟩ := (spun_iff hℓ).1 tile
    exact h.spin_mem_walls x
  · intro mem
    obtain ⟨V, u, h, rfl⟩ := exists_outer hℓ mem
    exact h.corner u

theorem mem_walls_of_corner (hℓ : Farey ℓ.1 ℓ.2) (h : Corner (spun T ℓ) a) : a ∈ (T.point ℓ).walls :=
  (corner_iff (isArc_of_farey hℓ)).1 h

/-- Tiles do not cross. -/
theorem not_linked_spun {a' b' c' : T.Circle} (hℓ : T.IsArc ℓ) (tile : spun T ℓ a b c) (tile' : spun T ℓ a' b' c') :
    ¬ Linked a b a' b' := by
  obtain ⟨-, V, h, x, y, z, triangle, rfl, rfl, -⟩ := (spun_iff hℓ).1 tile
  obtain ⟨t, same, u, behind⟩ := h.exists_behind ((corner_iff hℓ).1 ⟨_, _, tile'⟩)
  by_cases e : spin T V u = a'
  · obtain ⟨x', y', z', triangle', ex, ey, -⟩ := h.tileIn (e ▸ tile')
    rw [← e, ← ex, ← ey]
    exact mt h.reflectsOrder.linked (triangle.farey.not_linked triangle'.farey)
  -- Otherwise the second tile lies behind the wall at `u`, and the first does not.
  obtain ⟨ccw, V', h', x', y', -, -, rfl, rfl, -⟩ := (spun_iff hℓ).1 tile'
  have flip (a b : T.Circle) : a.rev = b ↔ a = b.rev := Circle.rev_eq_iff
  have inj (a b : T.Circle) : a.rev = b.rev ↔ a = b := Circle.rev_inj
  have first : spin T V' x' = (spin T V u).rev ∨
      Ccw (spin T V u) (spin T V' x') (spin T V u).rev ∧ Ccw (spin T V u) (spin T V' x').rev (spin T V u).rev := by
    obtain rfl | rfl := same <;> simp only [Circle.Nested, Circle.rev_rev] at behind <;>
      by_picture [behind, e, flip (spin T V u) (spin T V' x')]
  have second : ¬ Ccw (spin T V u).rev (spin T V' y') (spin T V u) := by
    have between := (h'.adjacent_iff.2 ⟨ccw.ne₁₂.symm, y', rfl⟩).2.2 (spin T V u).rev
      ((Circle.walls_eq (Circle.rev_mem_walls (h'.spin_mem_walls x'))).symm ▸ Circle.rev_mem_walls (h.spin_mem_walls u))
    have apart := Circle.not_transverse_of_mem_walls
      ((Circle.walls_eq (h.spin_mem_walls u)).symm ▸ h'.spin_mem_walls y')
    simp only [Circle.Nested, Circle.Facing, Circle.rev_rev] at between
    by_picture [first, flip (spin T V' x') (spin T V u), h'.facing ccw.ne₁₂.symm, between, apart,
      flip (spin T V' y') (spin T V u), inj (spin T V' y') (spin T V u)]
  have front (x : Cusp) : spin T V x = spin T V u ∨ Ccw (spin T V u).rev (spin T V x) (spin T V u) :=
    or_iff_not_imp_left.2 fun ne => (h.facing ne).1.trans (h.facing ne).2
  by_picture [(spin T V u).rev_ne, first.imp_right And.left, second, front x, front y]

/-! ## Sperner's lemma -/

section

variable {A B C : Set T.Circle} (ccw : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, Ccw a b c) (cover : ∀ z, z ∈ A ∨ z ∈ B ∨ z ∈ C)
include ccw cover

private theorem continues_of_ample (hℓ : T.IsArc ℓ) (hA : Ample (spun T ℓ) A) (hB : Ample (spun T ℓ) B)
    (hC : Ample (spun T ℓ) C) : Continues ℓ A ∧ IsInterval (B ∪ C) := by
  obtain ⟨b, hb, -⟩ := hB.corner
  obtain ⟨c, hc, -⟩ := hC.corner
  have key {a a' x y : T.Circle} (ha : a ∈ A) (ha' : a' ∈ A) (hx : x ∈ B ∪ C) (hy : y ∈ B ∪ C) :
      ¬ Linked x y a a' := by
    obtain hx | hx := hx <;> obtain hy | hy := hy
    · by_picture [ccw a ha x hx c hc, ccw a ha y hy c hc, ccw a' ha' x hx c hc, ccw a' ha' y hy c hc]
    · by_picture [ccw a ha x hx y hy, ccw a' ha' x hx y hy]
    · by_picture [ccw a ha y hy x hx, ccw a' ha' y hy x hx]
    · by_picture [ccw a ha b hb x hx, ccw a ha b hb y hy, ccw a' ha' b hb x hx, ccw a' ha' b hb y hy]
  refine ⟨fun z hz wall => ?_,
    fun x hx y hy a ha a' ha' => key ((cover a).resolve_right ha) ((cover a').resolve_right ha') hx hy⟩
  obtain ⟨z', hz', o, ho, later⟩ := hA.later z hz ((corner_iff hℓ).2 wall)
  exact ⟨z', later.ne₂₃.symm, fun t between => (cover t).resolve_right fun ht =>
    key hz hz' ht ((cover o).resolve_left ho) (by by_picture [later, between])⟩

/-- Some region has a corner in each of three ample arcs. -/
theorem exists_outer_sees (hℓ : T.IsArc ℓ) (hA : Ample (spun T ℓ) A) (hB : Ample (spun T ℓ) B)
    (hC : Ample (spun T ℓ) C) : ∃ V, Outer T ℓ V ∧ Sees V A ∧ Sees V B ∧ Sees V C := by
  obtain ⟨cA, iBC⟩ := continues_of_ample ccw cover hℓ hA hB hC
  obtain ⟨cB, iCA⟩ := continues_of_ample (fun b hb c hc a ha => (ccw a ha b hb c hc).rotate)
    (fun z => or_rotate.1 (cover z)) hℓ hB hC hA
  obtain ⟨cC, iAB⟩ := continues_of_ample (fun c hc a ha b hb => (ccw a ha b hb c hc).rotate.rotate)
    (fun z => or_rotate.2 (cover z)) hℓ hC hA hB
  obtain ⟨a, ha, wa⟩ := hA.corner
  obtain ⟨b, hb, wb⟩ := hB.corner
  obtain ⟨c, hc, wc⟩ := hC.corner
  rw [corner_iff hℓ] at wa wb wc
  obtain ⟨V₀, u, h₀, rfl⟩ := exists_outer hℓ wa
  obtain ⟨V₁, h₁, second, kept₁⟩ := h₀.exists_sees cB wb hb
  obtain ⟨V, h, third, kept⟩ := h₁.exists_sees cC wc hc
  exact ⟨V, h, kept A cA (Set.union_comm C A ▸ iCA) (kept₁ A cA iAB ⟨u, ha⟩), kept B cB iBC second, third⟩

/-- If a region has a corner in each of the three arcs, then so has one of its tiles. -/
theorem Outer.exists_spun {v w : Cusp} (h : Outer T ℓ V) (hu : spin T V u ∈ A) (hv : spin T V v ∈ B)
    (hw : spin T V w ∈ C) : ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, spun T ℓ a b c := by
  -- Colour each cusp by the arc to which it is spun. This colouring is monotone.
  choose colour spec using fun x : Cusp =>
    show ∃ k : ℕ, k = 0 ∧ spin T V x ∈ A ∨ k = 1 ∧ spin T V x ∈ B ∨ k = 2 ∧ spin T V x ∈ C by
      simpa [exists_or] using cover _
  have order {x y z : Cusp} (o : Ccw (colour x) (colour y) (colour z)) : Ccw (spin T V x) (spin T V y) (spin T V z) ∧
      (colour x = 0 → spin T V x ∈ A ∧ spin T V y ∈ B ∧ spin T V z ∈ C) := by
    obtain ⟨ex, hx⟩ | ⟨ex, hx⟩ | ⟨ex, hx⟩ := spec x <;> obtain ⟨ey, hy⟩ | ⟨ey, hy⟩ | ⟨ey, hy⟩ := spec y <;>
      obtain ⟨ez, hz⟩ | ⟨ez, hz⟩ | ⟨ez, hz⟩ := spec z <;> simp [ccw_def, ex, ey, ez] at o
    exacts [⟨ccw _ hx _ hy _ hz, fun _ => ⟨hx, hy, hz⟩⟩, ⟨(ccw _ hz _ hx _ hy).rotate, by omega⟩,
      ⟨(ccw _ hy _ hz _ hx).rotate.rotate, by omega⟩]
  have eu : colour u = 0 := by
    obtain k | k | k := spec u
    exacts [k.1, absurd rfl (ccw _ hu _ k.2 _ hw).ne₁₂, absurd rfl (ccw _ hu _ hv _ k.2).ne₁₃]
  have ev : colour v = 1 := by
    obtain k | k | k := spec v
    exacts [absurd rfl (ccw _ k.2 _ hv _ hw).ne₁₂, k.1, absurd rfl (ccw _ hu _ hv _ k.2).ne₂₃]
  have ew : colour w = 2 := by
    obtain k | k | k := spec w
    exacts [absurd rfl (ccw _ k.2 _ hv _ hw).ne₁₃, absurd rfl (ccw _ hu _ k.2 _ hw).ne₂₃, k.1]
  obtain ⟨x, y, z, triangle, e, o⟩ := exists_triangle (u := u) (v := v) (w := w)
    (fun _ _ _ o => h.reflectsOrder (order o).1) (.inl (by omega))
  obtain ⟨hx, hy, hz⟩ := (order o).2 (e.trans eu)
  exact ⟨_, hx, _, hy, _, hz, h.spun_of_ccw triangle (order o).1⟩

end

/-! ## The tiling -/

/-- There is at most one orbit of tiles for each oriented edge. -/
theorem exists_finset_spun (hℓ : T.IsArc ℓ) : ∃ F : Finset (T.Circle × T.Circle × T.Circle), F.card ≤ T.size ∧
    ∀ a b c, spun T ℓ a b c → ∃ g ∈ T.pi, (g a, g b, g c) ∈ F := by
  let corners (x y z : Cusp) :=
    let V := regionAmid (T.pushOffs ℓ) x y z
    (spin T V x, spin T V y, spin T V z)
  refine ⟨Finset.univ.image fun e => corners (T.liftEdge e).1 (T.liftEdge e).2 (apex (T.liftEdge e).1 (T.liftEdge e).2),
    Finset.card_image_le.trans (by simp), fun a b c tile => ?_⟩
  obtain ⟨ccw, V, h, x, y, z, triangle, rfl, rfl, rfl⟩ := (spun_iff hℓ).1 tile
  obtain ⟨γ, hγ, ex, ey⟩ := (T.over_under triangle.farey).exists_deck (T.over_liftEdge _)
  refine ⟨_, push_mem_pi hγ, Finset.mem_image.2 ⟨T.under x y, Finset.mem_univ _, ?_⟩⟩
  replace ccw := preservesOrder_of_mem_mod (pi_le_mod (push_mem_pi hγ)) ccw
  simp only [← h.spin_deck_conj hγ] at ccw ⊢
  rw [← ex, ← ey, (triangle.map (deck_le_modular hγ)).apex_eq, (h.deck_conj hγ).eq_regionAmid ccw]

/-- **Spinning the triangulation about one of its edges gives a tiling of the closed surface.** -/
theorem isTiling_spun (hℓ : Farey ℓ.1 ℓ.2) : IsTiling T.pi (spun T ℓ) T.size :=
  have arc : T.IsArc ℓ := isArc_of_farey hℓ
  { preservesOrder _ hg := preservesOrder_of_mem_mod (pi_le_mod hg)
    ccw := fun ⟨_, tile⟩ => tile.1
    rotate := fun tile => by
      obtain ⟨ccw, V, h, x, y, z, triangle, rfl, rfl, rfl⟩ := (spun_iff arc).1 tile
      exact h.spun_of_ccw triangle.rotate ccw.rotate
    not_linked := not_linked_spun arc
    map := fun hg ⟨_, tile⟩ => ⟨_, tile.map arc hg⟩
    free := fun hg tile first second => by
      obtain ⟨ccw, V, h, x, y, z, -, rfl, rfl, -⟩ := (spun_iff arc).1 tile
      obtain ⟨k, rfl⟩ := Circle.exists_eq_zpow_push hg first
      have side := (h.facing ccw.ne₁₂.symm).1.trans (h.facing ccw.ne₁₂.symm).2
      obtain rfl : k = 0 :=
        by_contra fun ne => (Circle.eq_of_zpow_push_apply_eq ne second).elim side.ne₂₃ side.ne₁₂.symm
      exact zpow_zero _
    few := exists_finset_spun arc
    dense := fun ne =>
      let ⟨_, hg, between, _⟩ := Circle.exists_apply_inside (T.point ℓ) ne
      ⟨_, (corner_iff arc).2 ⟨_, hg, .inl rfl⟩, between⟩
    exists_tile := fun ccw cover hA hB hC =>
      let ⟨_, h, ⟨_, hu⟩, ⟨_, hv⟩, _, hw⟩ := exists_outer_sees ccw cover arc hA hB hC
      h.exists_spun ccw cover hu hv hw }

/-- The edge about which we shall spin the triangulation. -/
def baseEdge : Chord := (⊤, 0)

theorem farey_baseEdge : Farey baseEdge.1 baseEdge.2 := by simp [baseEdge, Farey, Cusp.num, Cusp.den]

end MappingClasses.Singular
