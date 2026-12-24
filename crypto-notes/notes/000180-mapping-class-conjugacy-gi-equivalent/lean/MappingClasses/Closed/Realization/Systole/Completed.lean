import MappingClasses.Closed.Periodic.Orbit
import MappingClasses.Closed.Realization.Systole.Shortest
import MappingClasses.Closed.Singular.Thurston.Main
import MappingClasses.Leaf.Steady

/-!
# Translations and walls on the completed circle

The circle `T.Circle` has only the ends of simple closed geodesics as its points, so we pass to its completion `β`.
There every loop of infinite order is a translation: some power has a fixed point, which is the end of a wall, or else
lies at no corner of an invariant tiling by ideal triangles. We also show that the walls over finitely many curves are
locally finite, so that they can serve as the lines of `Shortest`.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Systole

open Singular Triangulation

variable {T : Triangulation} [T.IsClosed] {β : Type} [LinearOrder β] [CompactCircle β] {ι : T.Circle → β}
  {θ : Perm T.Circle} {φ : Perm β} {a b c : β}

/-- A deck transformation that fixes a point other than a corner of a tile is a translation. -/
theorem exists_flows_of_not_corner {G : Subgroup (Perm β)} {Tile : β → β → β → Prop} {K : ℕ} (t : IsTiling G Tile K)
    (hφ : φ ∈ G) (ne : φ ≠ 1) (not_corner : ¬ Corner Tile a) (fixed : φ a = a) : ∃ u v, Flows φ u v := by
  suffices ∃ b, ∃ ψ, (ψ = φ ∨ ψ = φ⁻¹) ∧ b ≠ a ∧ ψ b = b ∧ ψ a = a ∧ ∀ z, z ≠ b → z ≠ a → Linked a z b (ψ z) by
    obtain ⟨b, ψ, rfl | rfl, ne, source, sink, moves⟩ := this
    exacts [⟨b, a, t.preservesOrder _ hφ, ne, source, sink, moves⟩,
      ⟨a, b, inv_inv φ ▸ Flows.inv ⟨(t.preservesOrder _ hφ).inv, ne, source, sink, moves⟩⟩]
  have compact := @CompactCircle.reopen β _ _
  have tiling := @t.reopen
  obtain ⟨o, same, least⟩ := exists_linearOrder_at a
  have := compact same
  simp only [Linked, ← same]
  obtain ⟨b, ψ, eq, h⟩ : ∃ b ψ, (ψ = φ ∨ ψ = φ⁻¹) ∧ Pulls G a b ψ :=
    (OpenedAt.exists_pulls ⟨tiling same, least, not_corner⟩ hφ fixed ne).imp fun b h =>
      h.elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
  refine ⟨b, ψ, eq, h.lt.ne', h.fixes', h.fixes, fun z hb ha => ?_⟩
  have lt := (not_lt.1 (least z)).lt_of_ne' ha
  by_picture [h.lt, lt, hb, h.fixes ▸ h.mono lt, h.down z, h.up z]

variable (d : IsDense ι)
include d

/-- The push along an arc translates along its wall. -/
theorem flows_push {x : T.Circle} (e : Extends ι x.push φ) : Flows φ (ι x.rev) (ι x) := by
  have ne := d.injective.ne x.rev_ne
  have source : φ (ι x.rev) = ι x.rev := by rw [e.2, x.push_apply_rev]
  have sink : φ (ι x) = ι x := by rw [e.2, x.push_apply_self]
  refine .of_exists_pow e.1 ne source sink fun z hu hv => ?_
  obtain side | side : Ccw z (ι x) (ι x.rev) ∨ Ccw (ι x.rev) (ι x) z := by by_picture [ne, hu, hv]
  all_goals
    refine (converges_pow_push d e hu _ _ side).exists.imp fun n near => ?_
    have stays := e.1.pow n side
    rw [Perm.pow_apply_eq_self_of_apply_eq_self source, Perm.pow_apply_eq_self_of_apply_eq_self sink] at stays
    by_picture [side, stays, near]

/-- As a class of the punctured surface, `θ` turns about the puncture by a rational angle. So a power has a fixed
point. -/
theorem exists_pow_apply_eq (hθ : θ ∈ T.mod) (e : Extends ι θ φ) : ∃ n : ℕ, 0 < n ∧ ∃ a, (φ ^ n) a = a := by
  have base : T.IsArc (⊤, 0) := isArc_of_farey farey_base
  have onwards {g : Perm Cusp} {ψ : Perm β} (steady : Leaf.Steady T ⊤ g) (e : Extends ι (T.act g) ψ)
      (up : Ccw ⊤ 0 (g 0)) : ∃ a, ψ a = a := by
    have top (n : ℕ) := Perm.pow_apply_eq_self_of_apply_eq_self steady.turns.apply_eq n
    have image (n : ℕ) : g ^ n • ((⊤, 0) : Chord) = (⊤, (g ^ n) 0) := Prod.ext (top n) rfl
    have arc (n : ℕ) : T.IsArc (⊤, (g ^ n) 0) := image n ▸ base.map (steady.isLift.pow n)
    have step (n : ℕ) : Ccw ⊤ ((g ^ n) 0) ((g ^ (n + 1)) 0) := by
      simpa only [top, pow_succ, Perm.mul_apply] using (steady.isLift.pow n).ccw up
    have later {i j : ℕ} (lt : i < j) : Ccw ⊤ ((g ^ i) 0) ((g ^ j) 0) :=
      Nat.le_induction (step i) (fun j _ ih => ih.trans (step j)) j lt
    have order {i j : ℕ} (pos : 0 < i) (lt : i < j) :
        Ccw (ι (T.point (⊤, 0))) ((ψ ^ i) (ι (T.point (⊤, 0)))) ((ψ ^ j) (ι (T.point (⊤, 0)))) := by
      simp only [(e.pow _).2, ← act_pow steady.isLift, act_point (steady.isLift.pow _) base, image]
      exact d.preservesOrder (ccw_point (arc 0) (arc i) (arc j) (later pos) (later lt) (steady.slow farey_base.ne j))
    obtain ⟨F, le, _, a, limit⟩ := exists_converges Filter.atTop fun n : ℕ => (ψ ^ n) (ι (T.point (⊤, 0)))
    exact ⟨a, apply_eq_of_converges e.1 le limit fun i j pos lt => by
      by_picture [order pos i.lt_succ_self, order i.succ_pos lt, order (Nat.zero_lt_of_lt lt) j.lt_succ_self]⟩
  obtain ⟨f, hf, -, rfl⟩ := mem_mod_iff.1 hθ
  obtain ⟨n, pos, -, g, same, steady⟩ := Leaf.exists_steady_pow hf ⊤
  replace e := e.pow n
  rw [← act_pow hf, ← (act_eq_act_iff steady.isLift (hf.pow n)).2 same] at e
  refine ⟨n, pos, ?_⟩
  obtain up | fixed | down := ccw_trichotomy farey_base.ne.symm
    (show g 0 ≠ ⊤ from steady.turns.apply_eq ▸ g.injective.ne farey_base.ne.symm)
  · exact onwards steady e up
  · exact ⟨ι (T.point (⊤, 0)), by
      rw [e.2, act_point steady.isLift base, show g • ((⊤, 0) : Chord) = (⊤, 0) from
        Prod.ext steady.turns.apply_eq fixed.symm]⟩
  · refine (onwards steady.inv (act_inv steady.isLift ▸ e.inv) ?_).imp fun a h => (Perm.inv_eq_iff_eq.1 h).symm
    simpa [← steady.isLift.preservesOrder.ccw_iff (y := 0), steady.turns.apply_eq] using down

/-- A loop of infinite order is a translation. -/
theorem exists_flows (hθ : θ ∈ T.pi) (infinite : ¬ IsOfFinOrder θ) (e : Extends ι θ φ) : ∃ u v, Flows φ u v := by
  obtain ⟨n, pos, a, fixed⟩ := exists_pow_apply_eq d (pi_le_mod hθ) e
  have ne : θ ^ n ≠ 1 := fun one => infinite (isOfFinOrder_iff_pow_eq_one.2 ⟨n, pos, one⟩)
  suffices ∃ u v, Flows (φ ^ n) u v from this.imp fun _ => .imp fun _ h => h.of_pow e.1
  by_cases arc : ∃ x, ι x = a
  · obtain ⟨x, rfl⟩ := arc
    obtain ⟨k, eq⟩ := Circle.exists_eq_zpow_push (pow_mem hθ n) (d.injective (((e.pow n).2 x).symm.trans fixed))
    obtain ⟨y, m, eq⟩ : ∃ (y : T.Circle) (m : ℕ), θ ^ n = y.push ^ m := by
      obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
      exacts [⟨x, m, eq⟩, ⟨x.rev, m, by simpa [x.push_rev] using eq⟩]
    obtain ⟨P, eP⟩ := d.exists_extends (preservesOrder_of_mem_mod y.push_mem_mod)
    exact ⟨_, _, (d.eq_iff (e.pow n) (eP.pow m)).2 eq ▸
      (flows_push d eP).pow (Nat.pos_of_ne_zero fun zero => ne (by simpa [zero] using eq))⟩
  · exact exists_flows_of_not_corner ((isTiling_spun (ℓ := (⊤, 0)) farey_base).image d) ⟨_, pow_mem hθ n, e.pow n⟩
      (mt (d.eq_iff (e.pow n) .one).1 ne) (fun ⟨_, _, x, _, _, _, eq, _⟩ => arc ⟨x, eq⟩) fixed

/-- Between two points, on the side away from a third, lies a wall of any given curve. -/
private theorem exists_wall_between (x : T.Circle) (h : Ccw b a c) :
    ∃ y ∈ x.walls, Ccw b a (ι y) ∧ Ccw b (ι y) (ι y.rev) ∧ Ccw b (ι y.rev) c := by
  obtain ⟨u, hu⟩ := d.dense h.ne₂₃
  obtain ⟨v, hv⟩ := d.dense hu.ne₂₃
  obtain ⟨p, hp, inside, inside'⟩ := Circle.exists_apply_inside x (mt (congrArg ι) hv.ne₁₂)
  rw [← Circle.rev_apply (pi_le_mod hp)] at inside'
  have mem := Circle.apply_mem_walls hp x.self_mem_walls
  have between {y : T.Circle} (inside : Ccw u y v) : Ccw b a (ι y) ∧ Ccw b (ι y) c := by
    by_picture [h, hu, hv, d.preservesOrder inside]
  obtain order | order : Ccw b (ι (p x)) (ι (p x).rev) ∨ Ccw b (ι (p x).rev) (ι (p x)) := by
    by_picture [between inside, between inside', d.injective.ne (p x).rev_ne]
  · exact ⟨_, mem, (between inside).1, order, (between inside').2⟩
  · exact ⟨_, Circle.rev_mem_walls mem, (p x).rev_rev.symm ▸ ⟨(between inside').1, order, (between inside).2⟩⟩

/-- Finitely many walls of a curve separate two points from two others. -/
theorem finite_separating (x : T.Circle) {a a' b b' : β} (ha : a ≠ a') (hb : b ≠ b') : {w ∈ x.walls |
    Ccw (ι w) a (ι w.rev) ∧ Ccw (ι w) a' (ι w.rev) ∧ ¬ Ccw (ι w) b (ι w.rev) ∧ ¬ Ccw (ι w) b' (ι w.rev)}.Finite := by
  refine by_contra fun infinite => infinite ?_
  obtain ⟨w, -, separates⟩ := Set.Infinite.nonempty infinite
  have small {a a' b : β} (h : Ccw b a a' ∨ Ccw b a' a) : ∃ y ∈ x.walls, Ccw b (ι y) (ι y.rev) ∧
      (Ccw b a (ι y) ∧ Ccw b (ι y.rev) a' ∨ Ccw b a' (ι y) ∧ Ccw b (ι y.rev) a) := by
    obtain h | h := h <;> obtain ⟨y, hy, h₁, h₂, h₃⟩ := exists_wall_between d x h
    exacts [⟨y, hy, h₂, .inl ⟨h₁, h₃⟩⟩, ⟨y, hy, h₂, .inr ⟨h₁, h₃⟩⟩]
  obtain ⟨y, hy, inner⟩ := small (a := a) (a' := a') (b := b) (by by_picture [ha, separates])
  obtain ⟨z, hz, outer⟩ := small (a := b) (a' := b') (b := a) (by by_picture [hb, separates])
  have walls := Circle.walls_eq (Circle.rev_mem_walls hz)
  refine (Circle.finite_nested (walls ▸ hy : y ∈ z.rev.walls)).subset fun w ⟨hw, h₁, h₂, h₃, h₄⟩ => ⟨walls ▸ hw, ?_⟩
  simp only [Circle.Nested, z.rev_rev, ← d.preservesOrder.ccw_iff]
  exact ⟨by by_picture [outer, h₁, h₃, h₄], by by_picture [inner, h₁, h₂, h₃]⟩

/-- The images of a curve under a periodic class form a locally finite family of lines. -/
theorem isGrid_lines {f : Perm Cusp} {q : ℕ} (period : Lines.HasPeriod T f q) (x : T.Circle) :
    IsGrid (extensions ι (T.extended f)) ((fun w => (ι w, ι w.rev)) '' T.lines f x) where
  order := fun _ ⟨_, _, e⟩ => e.1
  map := by
    rintro φ ⟨g, hg, e⟩ _ ⟨w, hw, rfl⟩
    exact ⟨g w, (Lines.apply_mem_lines hg).2 hw, by simp only [e.2, Circle.rev_apply (period.le_mod hg)]⟩
  swap := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.rev, (period.fewCurves x).rev_mem hw, by simp only [w.rev_rev]⟩
  finite a a' b b' ha hb := by
    refine (((Finset.range q).finite_toSet.biUnion fun j _ => finite_separating d ((T.act f ^ j) x) ha hb).image
      fun w => (ι w, ι w.rev)).subset ?_
    rintro _ ⟨⟨w, hw, rfl⟩, separates⟩
    obtain ⟨j, lt, mem⟩ := period.mem_lines_iff.1 hw
    exact ⟨w, Set.mem_biUnion (x := j) (Finset.mem_range.2 lt) ⟨mem, separates⟩, rfl⟩

end Systole

end MappingClasses
