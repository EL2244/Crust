import MappingClasses.Cover.Recognition
import MappingClasses.Pieces.Tight

/-!
# Every region is a piece

The ends that are seen from a region are intervals of cusps, so they form a circle. The Farey triangles whose corners
lie in three different ends tessellate this circle. Any such tessellation is a copy of Farey's, and the stabilizer of
the region acts on it freely, with finitely many orbits. The quotient is the piece.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T Y : Triangulation} {R V : Set (Perm Cusp)} {c : Cusp → Cusp} {γ : Perm Cusp} {x x' y z : Cusp}

theorem SameEnd.symm (h : SameEnd V x y) : SameEnd V y x := h.imp .symm fun ⟨γ, mem, hx, hy⟩ => ⟨γ, mem, hy, hx⟩

/-! ## Triangulating a collapsed circle -/

section Collapsed

variable {α : Type} [LinearOrder α] {q : Cusp → α}

/-- The images of the edges that are not collapsed. -/
private def KeptEdge (q : Cusp → α) (u v : α) : Prop := u ≠ v ∧ ∃ x y, Farey x y ∧ q x = u ∧ q y = v

variable (order : ReflectsOrder q) (onto : Function.Surjective q)
  (dense : ∀ x y, q x ≠ q y → ∃ z, Ccw (q x) (q y) (q z))
include order dense

private theorem exists_kept_triangle {u v : α} (edge : KeptEdge q u v) :
    ∃ x y z, FareyTriangle x y z ∧ q x = u ∧ q y = v ∧ Ccw u v (q z) := by
  obtain ⟨ne, x, y, e, rfl, rfl⟩ := edge
  exact (dense x y ne).elim fun _ => order.exists_fareyTriangle e

include onto

/-- If the collapsed circle is densely ordered, then the edges that are kept tessellate it. -/
private theorem isTessellation_keptEdge : IsTessellation (KeptEdge q) where
  symm := fun ⟨ne, x, y, e, hx, hy⟩ => ⟨ne.symm, y, x, e.symm, hy, hx⟩
  not_linked := by
    rintro _ _ _ _ ⟨-, x, y, e, rfl, rfl⟩ ⟨-, x', y', e', rfl, rfl⟩ linked
    exact e.not_linked e' (order.linked linked)
  exists_apex edge := by
    obtain ⟨x, y, z, t, rfl, rfl, o⟩ := exists_kept_triangle order dense edge
    exact ⟨q z, o, ⟨o.ne₂₃, y, z, t.2.1, rfl, rfl⟩, o.ne₁₃.symm, z, x, t.2.2.1, rfl, rfl⟩
  finite := onto.forall₂.2 fun a b => ((finite_farey_linked a b).image (Prod.map q q)).subset <| by
    rintro ⟨u, v⟩ ⟨⟨-, x, y, e, (rfl : q x = u), (rfl : q y = v)⟩, linked⟩
    exact ⟨(x, y), ⟨e, order.linked linked⟩, rfl⟩

/-- Let every deck transformation that takes one triple that `q` keeps apart to another preserve the fibres of `q`. Then
the collapsed circle is the circle of cusps of a surface, whose deck group consists of these transformations. -/
private theorem exists_surface (t : FareyTriangle x y z) (o : Ccw (q x) (q y) (q z))
    (stable : ∀ γ ∈ T.deck, ∀ x y z, Ccw (q x) (q y) (q z) → Ccw (q (γ x)) (q (γ y)) (q (γ z)) →
      ∀ a b, q (γ a) = q (γ b) ↔ q a = q b) :
    ∃ (Y : Triangulation) (c : Cusp → Cusp), Function.Surjective c ∧ ReflectsOrder c ∧ IsTight c ∧
      (∀ a b, c a = c b ↔ q a = q b) ∧ ∀ δ, δ ∈ Y.deck ↔ ∃ γ ∈ T.deck, Induces c c γ δ := by
  -- The stabilizer acts on the tessellation without torsion and with finitely many orbits of edges.
  let G : Subgroup (Perm α) :=
    { carrier := {δ | ∃ γ ∈ T.deck, ∀ x, q (γ x) = δ (q x)}
      one_mem' := ⟨1, one_mem _, fun _ => rfl⟩
      mul_mem' := fun ⟨γ, mem, i⟩ ⟨γ', mem', i'⟩ => ⟨γ * γ', mul_mem mem mem', fun x => by simp [i, i']⟩
      inv_mem' := fun {δ} ⟨γ, mem, i⟩ => ⟨γ⁻¹, inv_mem mem, fun x => δ.injective (by simp [← i])⟩ }
  have edges : ∀ δ ∈ G, ∀ u v, KeptEdge q u v → KeptEdge q (δ u) (δ v) := by
    rintro δ ⟨γ, mem, i⟩ _ _ ⟨ne, x, y, e, rfl, rfl⟩
    exact ⟨δ.injective.ne ne, _, _, e.map (T.deck_le_modular mem), i x, i y⟩
  have free : ∀ δ ∈ G, δ ^ 6 = 1 → δ = 1 := by
    rintro δ ⟨γ, mem, i⟩ torsion
    have still (x) : q ((γ ^ 6) x) = (δ ^ 6) (q x) := by simp [pow_succ, i]
    obtain rfl := T.eq_one_of_pow_eq_one (n := 6) mem (by decide)
      (order.eq_one t o (T.deck_le_modular (pow_mem mem 6)) fun x => by rw [still, torsion]; rfl)
    exact Equiv.ext (onto.forall.2 fun x => (i x).symm)
  have cofinite : ∃ s : Set (α × α), s.Finite ∧ ∀ u v, KeptEdge q u v → ∃ δ ∈ G, (δ u, δ v) ∈ s := by
    choose! a b d t' lies o' using
      fun e (h : ∃ x y z, FareyTriangle x y z ∧ T.Over x y e ∧ Ccw (q x) (q y) (q z)) => h
    refine ⟨Set.range fun e => (q (a e), q (b e)), Set.finite_range _, fun u v edge => ?_⟩
    obtain ⟨x, y, z, t, rfl, rfl, o⟩ := exists_kept_triangle order dense edge
    have h : ∃ a b d, FareyTriangle a b d ∧ T.Over a b (T.under x y) ∧ Ccw (q a) (q b) (q d) :=
      ⟨x, y, z, t, T.over_under t.farey, o⟩
    obtain ⟨γ, mem, hx, hy⟩ := (T.over_under t.farey).exists_deck (lies _ h)
    have hz := (hx ▸ hy ▸ t.map (T.deck_le_modular mem)).unique (t' _ h)
    obtain ⟨δ, i⟩ := exists_equiv_of_same_fibres (c' := fun x => q (γ x)) onto (onto.comp γ.surjective)
      (stable γ mem x y z o (by rw [hx, hy, hz]; exact o' _ h))
    exact ⟨δ, ⟨γ, mem, i⟩, T.under x y, by rw [← i, ← i, hx, hy]⟩
  -- So it is the deck group of a triangulation.
  obtain ⟨Y, φ, hφ, -, -, farey, deck⟩ := (isTessellation_keptEdge order onto dense).exists_triangulation (G := G)
    ⟨o.ne₁₂, x, y, t.farey, rfl, rfl⟩
    (fun δ ⟨γ, mem, i⟩ => order.preservesOrder order onto (T.preservesOrder_of_mem mem) i) edges free cofinite
  refine ⟨Y, fun x => φ.symm (q x), φ.symm.surjective.comp onto, fun _ _ _ o => order (by simpa using hφ o),
    fun x y e ne => (farey _ _).1 ⟨φ.injective.ne ne, x, y, e, by simp⟩, fun _ _ => φ.symm.injective.eq_iff,
    fun δ => (deck δ).trans ⟨?_, ?_⟩⟩
  · exact fun ⟨β, ⟨γ, mem, i⟩, j⟩ => ⟨γ, mem, fun x => φ.injective (by simp [i, j])⟩
  · exact fun ⟨γ, mem, i⟩ => ⟨(φ.symm.trans δ).trans φ, ⟨γ, mem, fun x => φ.symm_apply_eq.1 (i x)⟩, by simp⟩

end Collapsed

namespace Triangulation

namespace IsCurveSystem

/-! ## The circle of ends -/

variable (hR : T.IsCurveSystem R)
include hR

theorem sameEnd_walls (hV : IsRegion R V) (h : SameEnd V x y) : SameEnd (walls V) x y :=
  h.imp_right fun ⟨_, mem, hx, hy⟩ => (hR.exists_wall hV mem).imp fun _ ⟨wall, le⟩ => ⟨wall, le hx, le hy⟩

theorem sameEnd_trans (hV : IsRegion R V) (h : SameEnd V x y) (h' : SameEnd V y z) : SameEnd V x z := by
  obtain rfl | ⟨γ, wall, hx, hy⟩ := hR.sameEnd_walls hV h
  · exact h'
  obtain rfl | ⟨β, wall', hy', hz⟩ := hR.sameEnd_walls hV h'
  exacts [h, .inr ⟨γ, wall.1, hx, hR.eq_of_mem_walls hV wall wall' hy hy' ▸ hz⟩]

/-- An end is an interval. -/
theorem ccw_of_sameEnd (hV : IsRegion R V) (h : SameEnd V x x') (o : Ccw x y z) (hy : ¬ SameEnd V x y)
    (hz : ¬ SameEnd V x z) : Ccw x' y z := by
  obtain rfl | ⟨γ, mem, hx, hx'⟩ := h
  · exact o
  have hy : y ∉ leftOf γ := fun h => hy (.inr ⟨γ, mem, hx, h⟩)
  have hz : z ∉ leftOf γ := fun h => hz (.inr ⟨γ, mem, hx, h⟩)
  by_picture [o, (hR.isHyperbolic (hV.subset mem)).not_linked hx hx' hy hz, ne_of_mem_of_not_mem hx' hy,
    ne_of_mem_of_not_mem hx' hz]

/-- Between two ends there is a third: the image of the second under the loop around the first. -/
theorem exists_third_end (hV : IsRegion R V) (apart : ¬ SameEnd V x y) :
    ∃ z, Ccw x y z ∧ ¬ SameEnd V y z ∧ ¬ SameEnd V x z := by
  -- A deck transformation that keeps the region and moves `y` within its end is a power of the curve at that end.
  have power {τ} (mem : τ ∈ T.deck) (keeps : conjSet τ V = V) (o : Ccw x y (τ y)) (same : SameEnd V y (τ y)) :
      ∃ β ∈ V, y ∈ leftOf β ∧ ∃ k : ℤ, τ = β ^ k := by
    obtain ⟨β, wall, hy, hy'⟩ := (hR.sameEnd_walls hV same).resolve_left o.ne₂₃
    have order := preservesOrder_of_mem mem
    have moved : τ * β * τ⁻¹ ∈ walls V := keeps ▸ conjSet_walls order ▸ conj_mem_conjSet.2 wall
    exact ⟨β, wall.1, hy, (hR.isCurve β (hV.subset wall.1)).exists_zpow_of_conj_eq mem
      (hR.eq_of_mem_walls hV moved wall ((apply_mem_leftOf_conj order).2 hy) hy')⟩
  by_cases cusp : V = regionAt R x
  · have o := T.ccw_loop (p := x) (x := y) fun eq => apart (.inl eq.symm)
    have deck := T.loop_mem x
    have keeps : conjSet (T.loop x) V = V := by
      rw [cusp, conjSet_regionAt (preservesOrder_of_mem deck), preserves_iff.1 (hR.preserves deck), loop_apply_self]
    refine ⟨_, o, fun same => ?_, not_or.2 ⟨o.ne₁₃, fun ⟨γ, mem, hx, _⟩ => (cusp ▸ mem).2 hx⟩⟩
    obtain ⟨β, mem, -, k, eq⟩ := power deck keeps o same
    exact ((hR.isHyperbolic (hV.subset mem)).zpow (k := k) fun zero => T.loop_ne_one x (by simp [eq, zero])).apply_ne x
      (eq ▸ T.loop_apply_self x)
  · obtain ⟨γ, wall, hx⟩ : ∃ γ ∈ walls V, x ∈ leftOf γ := by simpa [hR.eq_regionAt_iff hV] using cusp
    obtain ⟨hγ, right⟩ := (hR.mem_walls_iff hV).1 wall
    have curve := hR.isCurve γ hγ
    have axis := curve.isHyperbolic
    have hy : y ∉ leftOf γ := fun h => apart (.inr ⟨γ, wall.1, hx, h⟩)
    have keeps : conjSet γ V = V := by
      rw [right, conjSet_regionRight axis.preservesOrder, preserves_iff.1 (hR.preserves curve.mem),
        mul_inv_cancel_right]
    refine ⟨_, axis.ccw_right hx hy, fun same => ?_, fun same => apart ((sameEnd_conjSet axis.preservesOrder).1 ?_)⟩
    · obtain ⟨β, mem, hy', k, eq⟩ := power curve.mem keeps (axis.ccw_right hx hy) same
      obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ :=
        curve.eq_of_zpow_eq (hR.isCurve β (hV.subset mem)) one_ne_zero ((zpow_one γ).trans eq)
      exacts [hy hy', (hV.inv_mem_iff β (hV.subset mem)).1 wall.1 mem]
    · rw [keeps]
      exact hR.sameEnd_trans hV (.inr ⟨γ, wall.1, axis.apply_mem_leftOf.2 hx, hx⟩) same

/-- We order the ends by choosing a cusp in each. -/
private theorem exists_circle (hV : IsRegion R V) : ∃ (α : Type) (_ : LinearOrder α) (q : Cusp → α),
    Function.Surjective q ∧ ReflectsOrder q ∧ ∀ x y, q x = q y ↔ SameEnd V x y := by
  let s : Setoid Cusp := ⟨SameEnd V, fun _ => .inl rfl, SameEnd.symm, hR.sameEnd_trans hV⟩
  have same (x y) : Quotient.mk s x = Quotient.mk s y ↔ SameEnd V x y := ⟨Quotient.exact, Quotient.sound (s := s)⟩
  choose pick hpick using Quotient.exists_rep (s := s)
  refine ⟨Quotient s, .lift' pick (Function.LeftInverse.injective hpick), Quotient.mk s, Quotient.exists_rep,
    fun x y z (o : Ccw (pick _) (pick _) (pick _)) => ?_, same⟩
  have h₁ := mt (congrArg pick) o.ne₁₂
  have h₂ := mt (congrArg pick) o.ne₂₃
  have h₃ := mt (congrArg pick) o.ne₁₃
  have step {a a' b d} := hR.ccw_of_sameEnd (x := a) (x' := a') (y := b) (z := d) hV
  simp only [← same] at step
  exact (step (hpick _) (step (hpick _) (step (hpick _) o (by rwa [hpick, hpick]) (by rwa [hpick, hpick])).rotate
    (by rwa [hpick, hpick]) (by rwa [hpick, eq_comm])).rotate (by rwa [hpick, eq_comm])
      (by rwa [hpick, eq_comm])).rotate

/-! ## The pieces -/

/-- **Every region is the universal cover of a piece.** -/
theorem exists_piece_region (hV : IsRegion R V) : ∃ Y c, T.IsPiece R Y c ∧ IsTight c ∧ regionOf R c = V := by
  obtain ⟨α, _, q, onto, order, same⟩ := exists_circle hR hV
  have amid {x y z} (o : Ccw x y z) : V = regionAmid R x y z ↔ Ccw (q x) (q y) (q z) := by
    simp only [hR.eq_regionAmid_iff hV o, ← same]
    exact ⟨fun h => order.ccw_of_ne o h.1 h.2.1 h.2.2, fun o => ⟨o.ne₁₂, o.ne₂₃, o.ne₁₃.symm⟩⟩
  have dense (x y) (ne : q x ≠ q y) : ∃ z, Ccw (q x) (q y) (q z) :=
    (hR.exists_third_end hV (mt (same x y).2 ne)).imp fun z ⟨o, hy, hx⟩ =>
      order.ccw_of_ne o ne (mt (same y z).1 hy) (Ne.symm (mt (same x z).1 hx))
  -- A deck transformation that keeps the centre of one triangle in the region keeps the whole region.
  obtain ⟨x, y, z, t, centre⟩ := hR.exists_eq_regionAmid hV
  obtain ⟨Y, c, onto, reflects, tight, fibres, deck⟩ :=
    exists_surface (T := T) order onto dense t ((amid t.ccw).1 centre) fun γ mem x y z o o' a b => by
      have keeps : conjSet γ V = V := by
        refine Eq.trans ?_ ((amid (order o')).2 o').symm
        rw [(amid (order o)).2 o, conjSet_regionAmid (preservesOrder_of_mem mem), preserves_iff.1 (hR.preserves mem)]
      rw [same, same, ← sameEnd_conjSet (x := a) (preservesOrder_of_mem mem), keeps]
  -- It remains to see that the fibres are single cusps and sides of boundary lines.
  simp only [same] at fibres
  have small {γ} (mem : γ ∈ V) : ∃ y, leftOf γ ⊆ c ⁻¹' {y} :=
    (hR.isHyperbolic (hV.subset mem)).exists_left.elim fun x hx =>
      ⟨c x, fun y hy => (fibres y x).2 (.inr ⟨γ, mem, hy, hx⟩)⟩
  have piece : T.IsPiece R Y c := by
    refine ⟨hR, onto, (reflects ·), onto.forall.2 fun x => ?_, fun γ hγ => ?_, deck⟩
    · by_cases side : ∃ γ ∈ walls V, x ∈ leftOf γ
      · obtain ⟨γ, wall, hx⟩ := side
        refine .inr ⟨γ, hV.subset wall.1, Set.ext fun y =>
          (fibres y x).trans ⟨fun h => ?_, fun hy => .inr ⟨γ, wall.1, hy, hx⟩⟩⟩
        obtain rfl | ⟨β, wall', hy, hx'⟩ := hR.sameEnd_walls hV h
        exacts [hx, hR.eq_of_mem_walls hV wall wall' hx hx' ▸ hy]
      · exact .inl ⟨x, Set.ext fun y => (fibres y x).trans
          ⟨fun h => (hR.sameEnd_walls hV h).resolve_right fun ⟨γ, wall, _, hx⟩ => side ⟨γ, wall, hx⟩, .inl⟩⟩
    · by_cases mem : γ ∈ V
      exacts [(small mem).imp fun _ => .inl, (small ((hV.inv_mem_iff γ hγ).2 mem)).imp fun _ => .inr]
  exact ⟨Y, c, piece, tight, (hV.eq_of_subset piece.isRegion fun γ mem => ⟨hV.subset mem, small mem⟩).symm⟩

/-- There is a piece at the centre of every triangle. -/
theorem exists_piece (o : Ccw x y z) : ∃ Y c, T.IsPiece R Y c ∧ IsTight c ∧ Ccw (c x) (c y) (c z) :=
  let ⟨Y, c, h, tight, eq⟩ := hR.exists_piece_region (hR.isRegion_regionAmid x y z)
  ⟨Y, c, h, tight, (h.regionOf_eq_regionAmid_iff o).1 eq⟩

/-- There is a piece on the right of every curve of the system. -/
theorem exists_piece_side (hγ : γ ∈ R) : ∃ Y c y, T.IsPiece R Y c ∧ c ⁻¹' {y} = leftOf γ :=
  let ⟨Y, c, h, _, eq⟩ := hR.exists_piece_region (hR.isRegion_regionRight hγ)
  ((h.regionOf_eq_regionRight_iff hγ).1 eq).elim fun y side => ⟨Y, c, y, h, side⟩

/-- There is a piece at every puncture. -/
theorem exists_piece_cusp (x : Cusp) : ∃ Y c y, T.IsPiece R Y c ∧ c ⁻¹' {y} = {x} :=
  let ⟨Y, c, h, _, eq⟩ := hR.exists_piece_region (hR.isRegion_regionAt x)
  ⟨Y, c, c x, h, h.regionOf_eq_regionAt_iff.1 eq⟩

end IsCurveSystem

/-- Every piece has a tight triangulation. -/
theorem IsPiece.exists_tight (h : T.IsPiece R Y c) : ∃ Y' g, IsLift Y Y' g ∧ IsTight (g ∘ c) := by
  obtain ⟨Y', c', h', tight, eq⟩ := h.system.exists_piece_region h.isRegion
  obtain ⟨g, hg⟩ := h.exists_induces_of_subset h' eq.symm.subset
  exact ⟨Y', g, h.isLift h' (.one T) hg, (funext hg : c' = g ∘ c) ▸ tight⟩

/-- A property of pieces spreads from one region to another if it passes across each of the axes between them. -/
theorem IsPiece.induction {Y₁ : Triangulation} {c₁ : Cusp → Cusp} {P : (Cusp → Cusp) → Prop} (h : T.IsPiece R Y c)
    (h₁ : T.IsPiece R Y₁ c₁) (base : ∀ c' g, Induces c c' 1 g → P c')
    (step : ∀ γ ∈ regionOf R c, γ ∉ regionOf R c₁ → ∀ Y Y' c c' y y', T.IsPiece R Y c → T.IsPiece R Y' c' →
      c ⁻¹' {y} = leftOf γ → c' ⁻¹' {y'} = leftOf γ⁻¹ → P c → P c') : P c₁ := by
  have hR := h.system
  refine hR.region_induction
    (P := fun V => regionOf R c ∩ regionOf R c₁ ⊆ V → ∀ Y' c', T.IsPiece R Y' c' → regionOf R c' = V → P c')
    h.isRegion (fun _ Y' c' h' eq => ?_) (fun γ mem ih between Y' c' h' eq => ?_) h₁.isRegion
      (fun _ => And.right) _ _ h₁ rfl
  · exact (h.exists_induces_of_subset h' eq.symm.subset).elim (base c')
  have back {β} (both : β ∈ regionOf R c ∩ regionOf R c₁) : β ∈ regionRight R γ ∧ β ≠ γ :=
    (hR.regionRight_inv mem.1 ▸ between both).resolve_left fun eq =>
      (h.isRegion.inv_mem_iff γ mem.1).1 (eq ▸ both.1) mem
  obtain ⟨Y₀, c₀, y, h₀, side⟩ := hR.exists_piece_side mem.1
  obtain ⟨y', side'⟩ := (h'.regionOf_eq_regionRight_iff (hR.inv_mem γ mem.1)).1 eq
  exact step γ mem (fun mem₁ => (back ⟨mem, mem₁⟩).2 rfl) _ _ _ _ y y' h₀ h' side side'
    (ih (fun _ both => (back both).1) _ _ h₀ ((h₀.regionOf_eq_regionRight_iff mem.1).2 ⟨y, side⟩))

end Triangulation

end MappingClasses
