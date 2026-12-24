import MappingClasses.Closed.Periodic.Sliding
import MappingClasses.Closed.Words.Minimal

/-!
# Crossings that survive on the closed surface

Let the arcs `a` and `ℓ` close up to curves that cross at the puncture, and let a chord miss all lifts of `ℓ`. Then the
chord forms no *pinch* with `a`, that is, no bigon whose other side runs through the puncture, since an end of `ℓ` would
be caught in it. So the lifts of `a` that the chord crosses lie on different walls, which come one after another between
the two ends of the chord.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} [T.IsClosed] {a c f g : Chord} {x y : Cusp} {ℓ : T.Circle}

/-- The wall `w` leaves the wall `z` on its left, or coincides with it. -/
def Leaves (w z : T.Circle) : Prop := ¬ Ccw w.rev z w ∧ ¬ Ccw w.rev z.rev w

/-- `c` crosses the chord from `x` to `y`, and has `x` on its left. -/
private def Cuts (x y : Cusp) (c : Chord) : Prop := Ccw x c.1 y ∧ Ccw y c.2 x

section
variable (ha : T.IsArc a) (across : (T.point a).Transverse ℓ) (apart : T.Apart ℓ.chord (x, y))
include ha across apart

/-- The chord does not come back to the wall that it has just crossed. -/
private theorem no_pinch (hf : f ∈ T.arcs {a}) {k : ℤ} (pos : 0 < k) (enters : Cuts y x f) :
    ¬ Cuts x y (T.beside f.swap ^ k • f) := fun leaves => by
  have arc := ha.of_mem_arcs hf
  obtain ⟨m, which, side⟩ : ∃ m, (m = ℓ ∨ m = ℓ.rev) ∧ Ccw (T.point f) m (T.point f).rev := by
    have : Ccw (T.point f) ℓ (T.point f).rev ∨ Ccw (T.point f) ℓ.rev (T.point f).rev := by
      by_picture [across, (ha.mem_arcs_iff_point arc).1 hf, ends (T.point f) (T.point a)]
    exact this.elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
  obtain ⟨z, hz, rfl, sector⟩ := arc.exists_inSector side
  have misses : ¬ Linked x y f.1 z := (apart_of_mem_arcs (A := {ℓ.chord}) (by rintro _ rfl; exact apart.symm)
    ((ℓ.isArc.mem_arcs_iff_point hz).2 (by simpa using which))).not_linked
  have order (i j : ℤ) := arc.swap.isCurve_beside.isHyperbolic.ccw_zpow_left (x := f.2) arc.swap.runsBeside.mem_leftOf
    (sector.notMem_leftOf arc hz) (i := i) (j := j)
  have back : T.beside f.swap f.2 = f.1 := arc.swap.beside_apply
  have h₁ := (order 0 1).2 one_pos
  have h₂ := mt (order k 1).1 (by omega)
  have h₃ := (order k (k + 1)).2 (by omega)
  simp only [zpow_add_one, zpow_zero, zpow_one, Perm.mul_apply, Perm.one_apply, back] at h₁ h₂ h₃
  simp only [Cuts, smul_chord] at leaves
  by_picture [h₁, h₂, h₃, enters, leaves, misses]

/-- The walls come in the same order as the lifts. -/
private theorem nested_of_cuts (hf : f ∈ T.arcs {a}) (hg : g ∈ T.arcs {a}) (cf : Cuts x y f) (cg : Cuts x y g)
    (later : ¬ OnLeft f g) : (T.wall g).Nested (T.wall f) := by
  induction eq : chordsBetween (T.arcs {a}) f.swap g using Nat.strong_induction_on generalizing f g with | _ n ih => ?_
  have E := ha.lifted
  obtain same | ⟨c, hc, left, right⟩ := E.sameRegion_or (swap_mem_arcs hf) hg
  · have arc := ha.of_mem_arcs hf
    have bounds : T.Bounds f.swap g := by constructor <;> rwa [arcs_singleton_eq (swap_mem_arcs hf)]
    have facing := (bounds.eq_or_facing arc.swap).resolve_left fun eq => by
      obtain ⟨k, eq⟩ := bounds.exists_zpow_smul arc.swap eq
      rcases lt_trichotomy k 0 with neg | rfl | pos
      · have same : T.beside g.swap = T.beside f := eq ▸ arc.beside_zpow_smul k
        refine no_pinch (x := y) (y := x) ha across apart.swap_right hg (neg_pos.2 neg) cg ?_
        rw [same, eq, zpow_neg, Prod.swap_swap, inv_smul_smul]
        exact cf.symm
      · have cg : Cuts y x f := And.symm (by simpa [eq, Cuts] using cg)
        by_picture [cf, cg]
      · exact no_pinch ha across apart (swap_mem_arcs hf) pos cf.symm (eq ▸ cg)
    rw [arc.wall_swap] at facing
    by_picture [back (T.wall f), facing]
  have fewer := E.chordsBetween_lt (swap_mem_arcs hf) hg hc left right
  have ⟨cc, after⟩ : Cuts x y c ∧ ¬ OnLeft f c := by
    simp only [OnLeft, Prod.fst_swap, Prod.snd_swap] at left
    by_picture [cf, cg, later, E.not_linked (x := f.1) (y := f.2) (u := g.1) (v := g.2) hf hg,
      E.ne (x := c.1) (y := c.2) hc, left, right, E.not_linked (x := f.1) (y := f.2) (u := c.1) (v := c.2) hf hc,
      E.not_linked (x := g.1) (y := g.2) (u := c.1) (v := c.2) hg hc]
  exact nested_trans (ih _ (eq ▸ fewer.2) hc hg cc cg right rfl) (ih _ (eq ▸ fewer.1) hf hc cf cc after rfl)

/-- They come after the wall through the beginning of the chord. -/
private theorem leaves_of_cuts (hg : g ∈ T.arcs {a}) (cg : Cuts x y g) :
    Leaves (T.wall g) (T.push (T.position x) (T.point a)) := by
  have E := ha.lifted
  obtain ⟨q, hf, sector⟩ := ha.exists_sector cg.2.ne₁₃
  have start := (sector.resolve_left
    (by rintro rfl; exact E.not_linked (u := g.1) (v := g.2) hf hg (.inl cg))).sameRegion ha hf
  have arc := ha.of_mem_arcs hf
  suffices Leaves (T.wall g) (T.wall (x, q)) by
    rcases (ha.mem_arcs_iff_point arc).1 hf with eq | eq
    · exact eq ▸ this
    · rw [wall.eq_1 T (x, q), eq, ← Circle.rev_apply (pi_le_mod (push_mem_pi (T.position_mem _)))] at this
      simpa [Leaves] using this.symm
  induction eq : chordsBetween (T.arcs {a}) (x, q) g using Nat.strong_induction_on generalizing g with | _ n ih => ?_
  obtain same | ⟨c, hc, left, right⟩ := E.sameRegion_or hf hg
  · have bounds : T.Bounds (x, q) g := by constructor <;> rwa [arcs_singleton_eq hf]
    by_picture [bounds.eq_or_facing arc, ends (T.wall g) (T.wall (x, q))]
  have cc : Cuts x y c := by
    have left := (start c hc).1 left
    dsimp only [OnLeft] at left
    by_picture [cg, E.ne (x := c.1) (y := c.2) hc, left, right,
      E.not_linked (x := g.1) (y := g.2) (u := c.1) (v := c.2) hg hc]
  by_picture [nested_of_cuts ha across apart hc hg cc cg right,
    ih _ (eq ▸ (E.chordsBetween_lt hf hg hc left right).1) hc cc rfl]

end

/-- The crossings of the arcs `e` and `b` are bounded by the number of walls between `b` and its push along `e`. -/
theorem arcInter_le_card {b e : T.Circle} {s : Finset T.Circle} (across : b.Transverse ℓ)
    (apart : T.Apart ℓ.chord e.chord) (all : ∀ w ∈ b.walls, Leaves w b → Leaves w.rev (e.push b) → w ∈ s) :
    T.arcInter e.chord b.chord ≤ s.card := by
  have ha := b.isArc
  rw [← point_chord b] at across
  rw [← Circle.ncard_cuts, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn T.wall (fun c ⟨hc, h₁, h₂⟩ => ?_)
    (fun f ⟨hf, cf⟩ g ⟨hg, cg⟩ eq => ?_) s.finite_toSet
  · have first := leaves_of_cuts (x := ⊤) (y := e.1) ha across apart hc ⟨h₁, h₂.rotate⟩
    have last := leaves_of_cuts (x := e.1) (y := ⊤) ha across apart.swap_right (swap_mem_arcs hc) ⟨h₂.rotate, h₁⟩
    rw [point_chord] at first last
    rw [push_of_mem_contractible (mem_contractible_of_apply_eq (T.position_mem ⊤) (T.position_apply_top ⊤))] at first
    rw [(ha.of_mem_arcs hc).wall_swap] at last
    exact all _ (by simpa using ha.mem_walls_wall.2 ⟨c, hc, rfl⟩) first last
  · have cf : Cuts ⊤ e.1 f := cf.imp_right Ccw.rotate
    have cg : Cuts ⊤ e.1 g := cg.imp_right Ccw.rotate
    have h₁ := mt (nested_of_cuts ha across apart hf hg cf cg) (eq ▸ nested_irrefl _)
    have h₂ := mt (nested_of_cuts ha across apart hg hf cg cf) (eq ▸ nested_irrefl _)
    exact Prod.ext_iff.2 (by by_picture [cf, cg, h₁, h₂])

end Lines

end MappingClasses
