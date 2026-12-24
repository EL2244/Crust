import MappingClasses.Curves.Stabilizer
import MappingClasses.Cover.Turns

/-!
# Twist coefficients and screw numbers

These are the definitions of Sections 6.3 and 7.2. The cusps on either side of the axis of `γ` form a line, which `γ`
shifts along itself. A lift that fixes the axis has a translation number on each of the two lines, and their difference
is the twist coefficient. We compare orbits under the lift with orbits under `γ`, and so need no parametrization.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {g γ ψ : Perm Cusp} {p x : Cusp} {θ : ℚ}

/-- On the right of the axis of `γ`, the lift `g` has translation number `θ`. The cusps there are ordered as they are
seen from any cusp `p` on the left. -/
def Slides (g γ : Perm Cusp) (θ : ℚ) : Prop := ∀ p ∈ leftOf γ, ∀ x ∉ leftOf γ, Translates (Ccw p) γ g x θ

theorem apply_mem_leftOf_of_commute (order : PreservesOrder g) (comm : Commute g γ) :
    g x ∈ leftOf γ ↔ x ∈ leftOf γ := by
  rw [← apply_mem_leftOf_conj order (x := x), comm.eq, mul_inv_cancel_right]

/-- The cusps on the right of an axis form a line. -/
theorem IsHyperbolic.isLineMap_right (h : IsHyperbolic γ) (order : PreservesOrder g) (comm : Commute g γ)
    (hp : p ∈ leftOf γ) : IsLineMap (Ccw p) {x | x ∉ leftOf γ} γ g := by
  have keeps {g : Perm Cusp} (order : PreservesOrder g) (comm : Commute g γ) :
      KeepsLine (Ccw p) {x | x ∉ leftOf γ} g := by
    have side {x} := apply_mem_leftOf_of_commute (x := x) order comm
    refine ⟨fun x => not_congr side, fun x hx y hy => ?_⟩
    have apart := h.not_linked hp (side.2 hp) (mt side.1 hx) (mt side.1 hy)
    have ne {a b} (ha : a ∈ leftOf γ) (hb : b ∉ leftOf γ) : a ≠ g b := fun eq => hb (side.1 (eq ▸ ha))
    rw [← order.ccw_iff (x := p) (y := x)]
    by_picture [apart, ne hp hx, ne hp hy, ne (side.2 hp) hx, ne (side.2 hp) hy]
  refine ⟨⟨fun _ => not_ccw_self_right, Ccw.trans, fun x hx y hy => ccw_trichotomy (hx <| · ▸ hp) (hy <| · ▸ hp),
    keeps h.preservesOrder (.refl γ), fun x hx => h.ccw_right hp hx, fun x hx y hy => ?_⟩, keeps order comm, comm⟩
  obtain ⟨n, later⟩ := h.exists_ccw_pow_right hp hx hy
  exact ⟨n, by simpa using later⟩

theorem Slides.conj (h : Slides g γ θ) (order : PreservesOrder ψ) : Slides (ψ * g * ψ⁻¹) (ψ * γ * ψ⁻¹) θ := by
  intro p hp x hx n k
  obtain ⟨p, rfl⟩ := ψ.surjective p
  obtain ⟨x, rfl⟩ := ψ.surjective x
  rw [apply_mem_leftOf_conj order] at hp hx
  simpa [conj_pow, conj_zpow, order.ccw_iff] using h p hp x hx n k

namespace Triangulation

/-- The class `f` fixes the curve `γ` and each of its sides, and has twist coefficient `θ` there. This is the left
translation number minus the right one, for a lift that fixes the axis. -/
def TwistsBy (T : Triangulation) (f γ : Perm Cusp) (θ : ℚ) : Prop :=
  ∃ δ ∈ T.deck, Commute (δ * f) γ ∧ ∃ left right, Slides (δ * f) γ⁻¹ (-left) ∧ Slides (δ * f) γ right ∧ θ = left - right

/-- The screw number of a curve is the twist coefficient of the first power that fixes it and each of its sides. -/
def HasScrew (T : Triangulation) (f γ : Perm Cusp) (θ : ℚ) : Prop :=
  ∃ q, IsLeast {n : ℕ | 0 < n ∧ T.SameCurve γ (f ^ n * γ * (f ^ n)⁻¹)} q ∧ T.TwistsBy (f ^ q) γ θ

end Triangulation

end MappingClasses
