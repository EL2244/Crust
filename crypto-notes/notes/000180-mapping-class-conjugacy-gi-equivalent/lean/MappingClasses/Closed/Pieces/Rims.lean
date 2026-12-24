import MappingClasses.Groups.Pants
import MappingClasses.Closed.Pieces.Systems
import MappingClasses.Gluing.Charts
import MappingClasses.Pieces.Existence

/-!
# The piece around the puncture

When a curve system contains the two curves beside an arc, these bound a pair of pants together with the puncture. We
call the other pieces *outer*. They are the pieces of the closed surface: this file shows, by (8.1), that their ends
correspond exactly to the sides of its curves. We recognize an end by its *rim*, the closed path around it.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- A chord in the given direction, or in the opposite one. -/
def Chord.dir (a : Chord) (s : Bool) : Chord := bif s then a else a.swap

theorem Chord.swap_dir (a : Chord) (s : Bool) : (a.dir s).swap = a.dir !s := by cases s <;> rfl

namespace Triangulation

variable {T T' Y Y' : Triangulation} {R R' : Set (Perm Cusp)} {c c' : Cusp → Cusp} {β γ g φ : Perm Cusp} {y y' p : Cusp}
  {a : Chord} {W : Set T.Circle} {w : T.Circle}

/-! ## Rims -/

/-- The closed path of the surface that runs around the end `y` of the piece `Y`. -/
def rim (T Y : Triangulation) (c : Cusp → Cusp) (y : Cusp) : Perm Cusp := T.embed c (Y.loop y)

namespace IsPiece

variable (h : T.IsPiece R Y c)
include h

theorem rim_mem (y : Cusp) : T.rim Y c y ∈ T.deck := h.embed_mem (Y.loop_mem y)

theorem induces_rim (y : Cusp) : Induces c c (T.rim Y c y) (Y.loop y) := h.induces_embed (Y.loop_mem y)

theorem rim_of_side (hγ : γ ∈ R) (fibre : c ⁻¹' {y} = leftOf γ) : T.rim Y c y = γ :=
  h.embed_eq (h.system.isCurve γ hγ).mem (h.induces_loop_of_side hγ fibre)

theorem rim_of_cusp (fibre : c ⁻¹' {y} = {p}) : T.rim Y c y = T.loop p :=
  h.embed_eq (T.loop_mem p) (h.induces_loop_of_cusp fibre)

theorem rim_cases (y : Cusp) : (∃ p, T.rim Y c y = T.loop p) ∨ T.rim Y c y ∈ R :=
  (h.fibre y).imp (fun ⟨p, fibre⟩ => ⟨p, h.rim_of_cusp fibre⟩) fun ⟨_, hγ, fibre⟩ => h.rim_of_side hγ fibre ▸ hγ

theorem rim_of_induces (h' : T'.IsPiece R' Y' c') (hφ : IsLift T T' φ) (i : Induces c c' φ g) (y : Cusp) :
    T'.rim Y' c' (g y) = φ * T.rim Y c y * φ⁻¹ := by
  rw [rim, (h.isLift h' hφ i).loop_apply, h.embed_conj h' hφ i (Y.loop_mem y), rim]

theorem rim_apply (hg : g ∈ Y.deck) (y : Cusp) : T.rim Y c (g y) = T.embed c g * T.rim Y c y * (T.embed c g)⁻¹ :=
  h.rim_of_induces h (.of_mem (h.embed_mem hg)) (h.induces_embed hg) y

theorem sameCurve_rim (hg : g ∈ Y.deck) (y : Cusp) : T.SameCurve (T.rim Y c y) (T.rim Y c (g y)) :=
  ⟨_, h.embed_mem hg, (h.rim_apply hg y).symm⟩

theorem fibre_of_conj_rim (h' : T.IsPiece R Y' c') (hγ : γ ∈ T.deck) (eq : γ * T.rim Y c y * γ⁻¹ = T.rim Y' c' y')
    (p : Cusp) : c' (γ p) = y' ↔ c p = y := by
  rw [h.eq_iff_not_ccw, h'.eq_iff_not_ccw, ← rim, ← rim, ← eq, conj_inv,
    apply_mem_leftOf_conj (preservesOrder_of_mem hγ)]

/-- Pieces that have one end in common have all their ends in common. -/
theorem exists_conj_rim (h' : T.IsPiece R Y' c') (same : T.SameCurve (T.rim Y c y) (T.rim Y' c' y')) :
    ∃ δ ∈ T.deck, ∃ g : Perm Cusp, ∀ z, T.rim Y' c' (g z) = δ * T.rim Y c z * δ⁻¹ := by
  obtain ⟨δ, hδ, eq⟩ := same
  obtain ⟨g, i, -⟩ := h.exists_induces_of_fibre h' (.of_mem hδ) (h.system.preserves hδ) (h.fibre_of_conj_rim h' hδ eq)
  exact ⟨δ, hδ, g, h.rim_of_induces h' (.of_mem hδ) i⟩

theorem exists_sameCurve_rim (h' : T.IsPiece R Y' c') (same : T.SameCurve (T.rim Y c y) (T.rim Y' c' y')) (z : Cusp) :
    ∃ z', T.SameCurve (T.rim Y c z) (T.rim Y' c' z') :=
  let ⟨δ, hδ, g, eq⟩ := h.exists_conj_rim h' same
  ⟨g z, δ, hδ, (eq z).symm⟩

end IsPiece

/-! ## The pair of pants -/

/-- The loops at the three cusps `y k` have product `1`, so that `Y` is a pair of pants with these three ends. -/
def IsPants (Y : Triangulation) (y : Option Bool → Cusp) : Prop :=
  Y.loop (y none) * Y.loop (y (some true)) * Y.loop (y (some false)) = 1

theorem IsPants.exists_corner {y} (h : Y.IsPants y) (p : Cusp) : ∃ k, ∃ γ ∈ Y.deck, γ p = y k := by
  obtain eq | eq | eq := puncture_cases_of_loops h p <;> exact ⟨_, puncture_eq_iff.1 eq⟩

/-- The three loops generate the fundamental group. -/
theorem IsPants.deck_le {y} (h : Y.IsPants y) {K : Subgroup (Perm Cusp)} (loops : ∀ k, Y.loop (y k) ∈ K) :
    Y.deck ≤ K := fun γ hγ => by
  obtain ⟨φ, hφ, first, second, -⟩ := exists_isLift_pants h
  let K' := K.comap (MulAut.conj φ).toMonoidHom
  have even {i} (hi : i = 0 ∨ i = 2) : pants.petal i ∈ K' := by
    show φ * _ * φ⁻¹ ∈ K
    rw [← pants_loop_succ hi, ← hφ.loop_apply]
    obtain rfl | rfl := hi
    exacts [first ▸ loops _, second ▸ loops _]
  have petals : ∀ i < 4, pants.petal i ∈ K'
    | 0, _ | 2, _ => even (by omega)
    | 1, _ => (pants.petal_opp (i := 0) (by decide) ▸ inv_mem (even (.inl rfl)) :)
    | 3, _ => (pants.petal_opp (i := 2) (by decide) ▸ inv_mem (even (.inr rfl)) :)
  have mem : φ * _ * φ⁻¹ ∈ K := pants.domain.isCocycle.holonomy_mem (K := K') (fun e => by
    rw [← pants.label_petal, Fan.label]
    split
    exacts [petals _ (pants.vertex_lt e.2), one_mem _]) (hφ.inv_conj_mem hγ)
  rw [pants.domain.holonomy_eq_self (hφ.inv_conj_mem hγ)] at mem
  simpa [mul_assoc] using mem

/-- The rims of the pair of pants around the arc `a`. The index `none` stands for the puncture, and the other two for
the curves beside the arc. -/
def pantsRim (T : Triangulation) (a : Chord) : Option Bool → Perm Cusp
  | none => T.loop a.1
  | some s => (T.beside (a.dir s))⁻¹

/-- `γ` runs around an end of the pair of pants around the arc `a`. -/
def IsPantsRim (T : Triangulation) (a : Chord) (γ : Perm Cusp) : Prop := ∃ k, T.SameCurve (T.pantsRim a k) γ

theorem IsPantsRim.of_sameCurve (h : T.IsPantsRim a γ) (same : T.SameCurve γ β) : T.IsPantsRim a β :=
  h.imp fun _ k => k.trans same

theorem IsCurve.not_sameCurve_loop (hγ : T.IsCurve γ) (p : Cusp) : ¬ T.SameCurve (T.loop p) γ := fun same =>
  (same.symm.isCurve hγ).apply_ne p (T.loop_apply_self p)

theorem IsArc.dir (ha : T.IsArc a) : ∀ s, T.IsArc (a.dir s)
  | true => ha
  | false => ha.swap

theorem beside_dir_mem_pushOffs : ∀ s, T.beside (a.dir s) ∈ T.pushOffs a
  | true => subset_saturate (.inl rfl)
  | false => subset_saturate (.inr rfl)

variable [T.IsClosed]

theorem sameCurve_loop (p q : Cusp) : T.SameCurve (T.loop p) (T.loop q) := by
  obtain ⟨δ, hδ, rfl⟩ := T.exists_deck_apply p q
  exact ⟨δ, hδ, (loop_deck_apply hδ p).symm⟩

namespace IsArc

variable (ha : T.IsArc a)
include ha

theorem eq_of_beside_mem {s t : Bool} (h : T.beside (a.dir t) ∈ T.saturate {T.beside (a.dir s)}) : s = t := by
  cases s <;> cases t
  exacts [rfl, absurd h ha.swap.beside_swap_notMem, absurd h ha.beside_swap_notMem, rfl]

theorem eq_of_sameCurve_pantsRim : ∀ {k l}, T.SameCurve (T.pantsRim a k) (T.pantsRim a l) → k = l
  | none, none, _ => rfl
  | none, some t, h => absurd h ((ha.dir t).isCurve_beside.inv.not_sameCurve_loop _)
  | some s, none, h => absurd h.symm ((ha.dir s).isCurve_beside.inv.not_sameCurve_loop _)
  | some _, some _, h => congrArg some (ha.eq_of_beside_mem ⟨_, rfl, .inl (by simpa [pantsRim] using h.inv)⟩)

theorem not_isPantsRim_beside (t : Bool) : ¬ T.IsPantsRim a (T.beside (a.dir t)) := by
  rintro ⟨_ | s, h⟩
  · exact (ha.dir t).isCurve_beside.not_sameCurve_loop _ h
  · obtain rfl := ha.eq_of_beside_mem ⟨_, rfl, .inr h⟩
    exact (ha.dir s).isCurve_beside.not_sameCurve_inv h.symm

end IsArc

/-- A curve that runs beside an arc is a boundary line of the region of its cusps. -/
private theorem RunsBeside.mem_walls (h : T.RunsBeside γ p) (hR : T.IsCurveSystem R) (hγ : γ ∈ R)
    (avoids : ∀ β ∈ R, T.Avoids β (p, γ p)) : γ⁻¹ ∈ walls (regionAt R p) := by
  have hyp := hR.isHyperbolic hγ
  obtain ⟨y, hy⟩ := hyp.exists_right
  refine ⟨⟨hR.inv_mem γ hγ, fun k => hyp.mem_leftOf_inv.1 k h.mem_leftOf⟩, fun β hβ sub => ?_⟩
  exact hR.eq_of_leftOf_eq hβ.1 (hR.inv_mem γ hγ) (Set.Subset.antisymm (h.leftOf_inv_subset hyp.apply_ne
    (hR.isHyperbolic hβ.1) (avoids β hβ.1) hβ.2 (sub (hyp.mem_leftOf_inv.2 hy)) hy) sub)

namespace IsWallSystem

variable (hW : T.IsWallSystem W) (ha : T.IsArc a) (mem : T.point a ∈ W)
include hW ha mem

/-- The piece that contains the puncture is a pair of pants. -/
theorem exists_pants :
    ∃ Y c y, T.IsPiece (T.curvesOver W a) Y c ∧ Y.IsPants y ∧ ∀ k, T.rim Y c (y k) = T.pantsRim a k := by
  have hR := hW.isCurveSystem ha
  obtain ⟨Y, c, y₀, h, fibre⟩ := hR.exists_piece_cusp a.1
  obtain rfl : c a.1 = y₀ := (Set.ext_iff.1 fibre a.1).2 rfl
  have side {γ} (runs : T.RunsBeside γ a.1) (hγ : γ ∈ T.pushOffs a)
      (avoids : ∀ β, T.Avoids β a → T.Avoids β (a.1, γ a.1)) : ∃ y, T.rim Y c y = γ⁻¹ := by
    have wall := runs.mem_walls hR (hW.pushOffs_subset ha mem hγ) fun β hβ => avoids β hβ.2.1
    exact ((h.mem_walls_iff wall.1.1).1 (h.regionOf_eq_regionAt_iff.2 fibre ▸ wall)).imp fun _ => h.rim_of_side wall.1.1
  have back : T.beside a.swap a.2 = a.1 := ha.swap.beside_apply
  have : ∀ k, ∃ y, T.rim Y c y = T.pantsRim a k
    | none => ⟨_, h.rim_of_cusp fibre⟩
    | some true => side (γ := T.beside a) ha.runsBeside (beside_dir_mem_pushOffs true)
        fun β k => by rwa [ha.beside_apply]
    | some false => side (γ := T.beside a.swap)
        (by simpa [back] using ha.swap.runsBeside.conj (.of_mem ha.swap.runsBeside.mem)) (beside_dir_mem_pushOffs false)
        fun β k δ hδ sep => k _ (mul_mem hδ ha.swap.runsBeside.mem) (by simpa [back] using sep.symm)
  choose y rims using this
  refine ⟨Y, c, y, h, Induces.unique h.surjective
    (((h.induces_rim _).mul (h.induces_rim _)).mul (h.induces_rim _)) ?_, rims⟩
  simpa [rims, pantsRim, Chord.dir, ha.beside_swap, mul_assoc] using Induces.one

/-- If one end of a piece belongs to the pair of pants, then the piece is the pair of pants. -/
theorem isPantsRim (h : T.IsPiece (T.curvesOver W a) Y c) (inner : T.IsPantsRim a (T.rim Y c y)) :
    (∀ z, T.IsPantsRim a (T.rim Y c z)) ∧ ∀ k, ∃ z, T.SameCurve (T.pantsRim a k) (T.rim Y c z) := by
  obtain ⟨P, d, corner, piece, pants, rims⟩ := hW.exists_pants ha mem
  obtain ⟨k, same⟩ := inner
  rw [← rims] at same
  refine ⟨fun z => ?_, fun l => rims l ▸ piece.exists_sameCurve_rim h same _⟩
  obtain ⟨z', same⟩ := h.exists_sameCurve_rim piece same.symm z
  obtain ⟨l, g, hg, eq⟩ := pants.exists_corner z'
  exact ⟨l, by rw [← rims, ← eq]; exact (same.trans (piece.sameCurve_rim hg z')).symm⟩

/-- When the puncture is filled in, all boundary lines of a region over the pair of pants become one wall. -/
theorem exists_axis_rim_eq (h : T.IsPiece (T.curvesOver W a) Y c) (inner : T.IsPantsRim a (T.rim Y c y)) :
    ∃ w : T.Circle, ∀ z, T.IsCurve (T.rim Y c z) → T.axis (T.rim Y c z) = w ∨ T.axis (T.rim Y c z) = w.rev := by
  obtain ⟨P, d, corner, piece, pants, rims⟩ := hW.exists_pants ha mem
  obtain ⟨k, same⟩ := inner
  obtain ⟨δ, hδ, u, eq⟩ := piece.exists_conj_rim h (rims k ▸ same)
  have walls : ∀ s, T.wall (a.dir s) = T.wall a ∨ T.wall (a.dir s) = (T.wall a).rev
    | true => .inl rfl
    | false => .inr ha.wall_swap
  -- The three rims fix the wall of the arc, and so does the whole group of the pair of pants.
  let K : Subgroup (Perm Cusp) :=
    { carrier := {g | g ∈ P.deck ∧ T.push (T.embed d g) (T.wall a) = T.wall a}
      one_mem' := ⟨one_mem _, by simp [piece.embed_one]⟩
      mul_mem' := fun h k => ⟨mul_mem h.1 k.1, by
        rw [piece.embed_mul h.1 k.1, push_mul (piece.embed_mem h.1) (piece.embed_mem k.1), Perm.mul_apply, k.2, h.2]⟩
      inv_mem' := fun h => ⟨inv_mem h.1, by
        rw [piece.embed_inv h.1, push_inv (piece.embed_mem h.1), Perm.inv_eq_iff_eq, h.2]⟩ }
  have fixes : P.deck ≤ K := pants.deck_le fun l => ⟨P.loop_mem _, by
    rw [← rim, rims]
    obtain _ | s := l
    · simp [pantsRim]
    have hb := (ha.dir s).runsBeside.mem
    rw [pantsRim, push_inv hb, Perm.inv_eq_iff_eq, ← (ha.dir s).push_wall hb (ha.dir s).beside_apply]
    obtain e | e := walls s <;> rw [e]
    exacts [(Circle.push_apply_self _).symm, by simpa using (T.wall a).rev.push_apply_rev.symm]⟩
  -- Every boundary line is a translate under this group of one of the two curves beside the arc.
  refine ⟨T.push δ (T.wall a), fun z curve => ?_⟩
  obtain ⟨z, rfl⟩ := u.surjective z
  obtain ⟨l, near⟩ := pants.exists_corner z
  obtain ⟨g, hg, rfl⟩ := puncture_eq_iff.1 (puncture_eq_iff.2 near).symm
  have inP := SameCurve.isCurve (.symm ⟨δ, hδ, (eq _).symm⟩) curve
  have corner := rims l ▸ (piece.sameCurve_rim hg _).symm.isCurve inP
  rw [eq, inP.axis_deck_conj hδ, piece.rim_apply hg, rims, corner.axis_deck_conj (piece.embed_mem hg)]
  obtain _ | s := l
  · exact absurd (.refl _) (corner.not_sameCurve_loop _)
  rw [pantsRim, (ha.dir s).isCurve_beside.axis_inv, (ha.dir s).axis_beside]
  obtain e | e := walls s <;> rw [e]
  · rw [← Circle.rev_apply (pi_le_mod (push_mem_pi (piece.embed_mem hg))), (fixes hg).2]
    exact .inr (Circle.rev_apply (pi_le_mod (push_mem_pi hδ)) _).symm
  · rw [Circle.rev_rev, (fixes hg).2]
    exact .inl rfl

/-! ## The ends of the outer pieces -/

/-- Every side of a curve of the closed surface is an end of an outer piece. -/
theorem exists_outer (hw : w ∈ W) : ∃ γ ∈ T.curvesOver W a, ¬ T.IsPantsRim a γ ∧ (T.axis γ).SameCurve w := by
  rw [← hW.image_curvesOver ha mem] at hw
  obtain ⟨γ, hγ, rfl⟩ := hw
  by_cases inner : T.IsPantsRim a γ
  swap
  · exact ⟨γ, hγ, inner, .refl _⟩
  obtain ⟨_ | s, same⟩ := inner
  · exact absurd same (hγ.1.not_sameCurve_loop _)
  have hb := (ha.dir s).isCurve_beside
  refine ⟨_, hW.pushOffs_subset ha mem (beside_dir_mem_pushOffs !s), ha.not_isPantsRim_beside _,
    ((ha.dir !s).sameCurve_axis_beside.symm.trans ?_).trans (same.axis hb.inv)⟩
  rw [pantsRim, hb.axis_inv, ← a.swap_dir, (ha.dir s).point_swap]
  exact (ha.dir s).sameCurve_axis_beside.rev

end IsWallSystem

theorem exists_beside_of_not_isPantsRim (h : γ ∈ T.pushOffs a) (outer : ¬ T.IsPantsRim a γ) :
    ∃ s, T.SameCurve (T.beside (a.dir s)) γ := by
  obtain ⟨_, rfl | rfl, same | same⟩ := h
  exacts [⟨true, same⟩, absurd ⟨some true, same⟩ outer, ⟨false, same⟩, absurd ⟨some false, same⟩ outer]

/-- Ends of outer pieces that become homotopic on the closed surface are equal. -/
theorem IsArc.sameCurve_of_outer (ha : T.IsArc a) (hγ : γ ∈ T.curvesOver W a) (hβ : β ∈ T.curvesOver W a)
    (oγ : ¬ T.IsPantsRim a γ) (oβ : ¬ T.IsPantsRim a β) (h : (T.axis γ).SameCurve (T.axis β)) : T.SameCurve γ β := by
  obtain same | ⟨mγ, mβ⟩ := ha.sameCurve_or_mem_pushOffs hγ.1 hβ.1 hγ.2.1 hβ.2.1 h
  · exact same
  obtain ⟨s, hs⟩ := exists_beside_of_not_isPantsRim mγ oγ
  obtain ⟨t, ht⟩ := exists_beside_of_not_isPantsRim mβ oβ
  obtain rfl | rfl := Bool.eq_or_eq_not t s
  · exact hs.symm.trans ht
  obtain ⟨p, hp, eq⟩ := (((ha.dir s).sameCurve_axis_beside.trans (hs.axis (ha.dir s).isCurve_beside)).trans h).trans
    ((ha.dir !s).sameCurve_axis_beside.trans (ht.axis (ha.dir !s).isCurve_beside)).symm
  rw [← a.swap_dir, (ha.dir s).point_swap] at eq
  exact absurd eq.symm (Circle.apply_ne_rev hp _)

end Triangulation

end MappingClasses
