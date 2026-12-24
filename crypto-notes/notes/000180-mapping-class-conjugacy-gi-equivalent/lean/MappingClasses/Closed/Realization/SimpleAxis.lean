import MappingClasses.Closed.Realization.Systole.Completed
import MappingClasses.Closed.Realization.Systole.HalfPlanes

/-!
# A free action has an invariant curve system

If no lift is a rotation, then every lift but the identity is a translation of the completed circle (`Systole/Flows`,
`Systole/Completed`), and the axis of a shortest one crosses none of its images (`Systole/Shortest`).

It remains to see that this axis is a *wall*, that is, that it covers a curve which closes up a simple arc at the
puncture. These are the curves along which we can cut. If it were not, its ends would be missing from the circle of
simple arcs, and `Systole/Tracks` and `Systole/HalfPlanes` rule that out.
-/

noncomputable section

namespace MappingClasses

open Equiv Singular Triangulation

variable {T : Triangulation} [T.IsClosed]

/-- The axis of a loop has an end at a simple arc if it crosses none of its translates. -/
theorem Systole.exists_end_eq {β : Type} [LinearOrder β] [CompactCircle β] {ι : T.Circle → β} (d : IsDense ι)
    {φ : Perm β} {u v : β} (hφ : φ ∈ extensions ι T.pi) (flows : Flows φ u v)
    (simple : ∀ ψ ∈ extensions ι T.pi, ¬ Linked u v (ψ u) (ψ v)) : ∃ x, ι x = u ∨ ι x = v := by
  by_contra missing
  -- The translates of the axis, in both directions, and the half planes that they bound.
  let Line (a b : β) := ∃ ψ ∈ extensions ι T.pi, ψ u = a ∧ ψ v = b ∨ ψ v = a ∧ ψ u = b
  let half (a b : β) : Set T.Circle := {x | Ccw a (ι x) b}
  have preimage {g : Perm T.Circle} {ψ : Perm β} (e : Extends ι g ψ) (a b : β) :
      ⇑g ⁻¹' half a b = half (ψ⁻¹ a) (ψ⁻¹ b) := Set.ext fun x => by simp [half, ← e.1.ccw_iff (y := ι x), e.2]
  have avoids {a b : β} (line : Line a b) (x : T.Circle) : a ≠ b ∧ ι x ≠ a ∧ ι x ≠ b := by
    obtain ⟨ψ, ⟨g, -, e⟩, ends⟩ := line
    obtain ⟨x, rfl⟩ := g.surjective x
    have ne := not_or.1 (not_exists.1 missing x)
    rw [← e.2]
    by_picture [ends, ψ.injective.ne flows.ne, ψ.injective.ne ne.1, ψ.injective.ne ne.2]
  have axis : Line u v := ⟨1, one_mem _, .inl ⟨rfl, rfl⟩⟩
  suffices planes : AreHalfPlanes {V | ∃ a b, Line a b ∧ half a b = V} by
    obtain ⟨x, hx⟩ := d.dense flows.ne
    obtain ⟨y, hy⟩ := d.dense flows.ne.symm
    have : Ccw u (ι y) v := planes.mem_of_mem ⟨u, v, axis, rfl⟩ hx y
    by_picture [hy, this]
  constructor
  · -- The half planes are closed under complements, because no simple arc is an endpoint.
    rintro _ ⟨a, b, line, rfl⟩
    exact ⟨b, a, line.imp fun _ => .imp_right fun h => h.symm.imp .symm .symm,
      Set.ext fun x => show Ccw b (ι x) a ↔ ¬ Ccw a (ι x) b by by_picture [avoids line x]⟩
  · -- The fundamental group permutes them.
    rintro g hg _ ⟨a, b, ⟨χ, hχ, ends⟩, rfl⟩
    obtain ⟨ψ, e⟩ := d.exists_extends (preservesOrder_of_mem_mod (pi_le_mod hg))
    exact ⟨_, _, ⟨ψ⁻¹ * χ, mul_mem (inv_mem ⟨g, hg, e⟩) hχ, by simpa using ends⟩, (preimage e a b).symm⟩
  · -- They are nested, because the axis is simple.
    rintro _ ⟨a, b, line, rfl⟩ _ ⟨a', b', line', rfl⟩ ⟨w, hw⟩ ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
    have unlinked : ¬ Linked a b a' b' := by
      obtain ⟨ψ, hψ, ends⟩ := line
      obtain ⟨χ, hχ, ends'⟩ := line'
      have : ¬ Linked (ψ u) (ψ v) (χ u) (χ v) := fun linked =>
        simple _ (mul_mem (inv_mem hψ) hχ) (by simpa using hψ.choose_spec.2.1.inv.linked linked)
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := ends <;> obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := ends' <;> by_picture [this]
    simp only [half, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq] at hw hx hy hz
    by_picture [unlinked, hw, hx, avoids line' x, hy, avoids line y, hz, avoids line z, avoids line' z]
  · -- They are open and closed.
    rintro _ ⟨a, b, line, rfl⟩ y z ne
    obtain side | side : Ccw a (ι y) b ∨ Ccw b (ι y) a := by by_picture [avoids line y]
    all_goals
      obtain ⟨p, q, hp, hq, near⟩ := d.exists_around side
      filter_upwards [Circle.eventually_ccw_pow_push (d.preservesOrder.ccw_iff.1 near) ne] with n late
      show Ccw a _ b ↔ Ccw a _ b
      by_picture [side, hp, hq, d.preservesOrder late]
  · -- Up to translation, finitely many lines cross the wall `y`. For we can move such a line to the axis, and then
    -- the wall along the axis, until it is one of the finitely many that pass between `z` and its image.
    intro y
    obtain ⟨z, hz⟩ := CompactCircle.dense flows.ne
    have moves := flows.moves z hz.ne₁₂.symm hz.ne₂₃
    have finite := finite_separating d y (a := v) (a' := φ z) (by by_picture [moves]) hz.ne₁₂
    let carry (w : T.Circle) := Classical.epsilon fun g => g ∈ T.pi ∧ g y = w
    refine ⟨_, ((finite.union (finite.image Circle.rev)).prod (Set.toFinite {half u v, half v u})).image
      fun p => ⇑(carry p.1) ⁻¹' p.2, ?_⟩
    rintro _ ⟨a, b, line, rfl⟩ (mem : Ccw a _ b) (notMem : ¬ Ccw a _ b)
    have linked : Linked a b (ι y) (ι y.rev) := by by_picture [avoids line y.rev, mem, notMem]
    obtain ⟨ψ, hψ, ends⟩ := line
    obtain ⟨w, hw, front, back⟩ : ∃ w, (w = y ∨ w = y.rev) ∧ Ccw (ι w) (ψ v) (ι w.rev) ∧ Ccw (ι w.rev) (ψ u) (ι w) := by
      simp only [exists_eq_or_imp, exists_eq_left, y.rev_rev]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := ends <;> by_picture [linked]
    have order := hψ.choose_spec.2.1.inv
    obtain ⟨k, passes⟩ := flows.exists_passes hz.ne₁₂.symm hz.ne₂₃ (p := ψ⁻¹ (ι w)) (q := ψ⁻¹ (ι w.rev))
      (by simpa using order front) (by simpa using order back)
    obtain ⟨g, hg, e⟩ := mul_mem (zpow_mem hφ k) (inv_mem hψ)
    simp only [← Perm.mul_apply, e.2, ← Circle.rev_apply (pi_le_mod hg)] at passes
    obtain ⟨hc, same⟩ : carry (g y) ∈ T.pi ∧ carry (g y) y = g y :=
      Classical.epsilon_spec (p := fun g' => g' ∈ T.pi ∧ g' y = g y) ⟨g, hg, rfl⟩
    obtain ⟨j, eq⟩ := Circle.exists_eq_zpow_push (x := y) (mul_mem (inv_mem hc) hg) (Perm.inv_eq_iff_eq.2 same.symm)
    obtain ⟨U, hU, image⟩ : ∃ U ∈ ({half u v, half v u} : Set _), ⇑g ⁻¹' U = half a b := by
      have := And.intro (preimage e u v) (preimage e v u)
      simp only [mul_inv_rev, inv_inv, ← zpow_neg, Perm.mul_apply, flows.zpow_source, flows.zpow_sink] at this
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := ends
      exacts [⟨_, .inl rfl, this.1⟩, ⟨_, .inr rfl, this.2⟩]
    refine ⟨_, ⟨(g y, U), ⟨?_, hU⟩, rfl⟩, j,
      by rw [← Set.preimage_comp, ← Perm.coe_mul, ← eq, mul_inv_cancel_left, image]⟩
    obtain rfl | rfl := hw
    exacts [.inl ⟨⟨g, hg, .inl rfl⟩, passes⟩,
      .inr ⟨_, ⟨⟨g, hg, .inr rfl⟩, passes⟩, by rw [Circle.rev_apply (pi_le_mod hg), y.rev_rev]⟩]

open Systole in
/-- If no lift of a power of a periodic class is a rotation, then some curve crosses none of its images. -/
theorem Triangulation.ClosedPeriodic.exists_reduces {f : Perm Cusp} (periodic : T.ClosedPeriodic f) (hf : IsLift T T f)
    (free : ∀ ψ ∈ T.extended f, IsOfFinOrder ψ → ψ = 1) : ∃ x, T.Reduces f x := by
  obtain ⟨q, pos, mem⟩ := periodic
  have period : Lines.HasPeriod T f q := ⟨hf, pos, mem⟩
  obtain ⟨β, _, _, ι, d⟩ := Singular.exists_completed_circle T
  obtain ⟨P, eP⟩ := d.exists_extends (preservesOrder_of_mem_mod (default : T.Circle).push_mem_mod)
  have translations : ∀ φ ∈ extensions ι (T.extended f), φ ≠ 1 → ∃ u v, Flows φ u v := fun φ ⟨g, hg, e⟩ ne =>
    (exists_flows d (period.pow_mem_pi hg) (fun finite => ne ((d.eq_iff e .one).2 (free g hg (finite.of_pow pos.ne'))))
      (e.pow q)).imp fun _ => .imp fun _ flows => flows.of_pow e.1
  -- Measure lengths by crossings with the images of any one curve.
  obtain ⟨φ, ⟨g, hg, e⟩, u, v, flows, simple⟩ := (isGrid_lines d period (default : T.Circle).rev).exists_simple_axis
    translations ⟨_, Lines.pi_le_extended (Circle.push_mem_pi _), eP⟩ (flows_push d eP)
    ⟨_, Lines.self_mem_lines, by simp only [Circle.rev_rev]⟩
  obtain ⟨x, hx⟩ := exists_end_eq d ⟨_, period.pow_mem_pi hg, e.pow q⟩ (flows.pow pos)
    fun ψ ⟨h, hh, e⟩ => simple ψ ⟨h, Lines.pi_le_extended hh, e⟩
  -- The translation fixes the arc `x`, and so also the other end of its wall.
  have fixed : g x = x := d.injective (by rw [← e.2]; exact hx.elim (· ▸ flows.source) (· ▸ flows.sink))
  have hx' := flows.eq_or_eq (z := ι x.rev) (by rw [e.2, ← Circle.rev_apply (period.le_mod hg), fixed])
  refine ⟨x, fun h hh transverse => ?_⟩
  obtain ⟨ψ, e⟩ := d.exists_extends (preservesOrder_of_mem_mod (period.le_mod hh))
  have linked := d.preservesOrder.linked transverse
  rw [Circle.rev_apply (period.le_mod hh), ← e.2, ← e.2] at linked
  obtain hx | hx := hx <;> obtain hx' | hx' := hx' <;> rw [hx, hx'] at linked <;>
    by_picture [linked, simple ψ ⟨h, hh, e⟩]

end MappingClasses
