import MappingClasses.Curves.Defs
import MappingClasses.Cover.Lifts

/-!
# An axis runs through a ladder of edges

A symmetry `γ` of the tessellation that has no periodic cusp takes some edge to an edge beyond it. The images of that
edge under the powers of `γ` are the *rungs* of a *ladder*, through which the axis runs. Every cusp lies between two
consecutive rungs, at their left ends or at their right ends. The cusps of the first kind move clockwise, and the others
counterclockwise. This takes the place of hyperbolic geometry in all that we prove about axes.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- A symmetry of the tessellation that has no periodic cusp, and so translates along an axis. -/
structure IsHyperbolic (γ : Perm Cusp) : Prop where
  mem_modular : γ ∈ modular
  pow_apply_ne : ∀ (x : Cusp) (n : ℕ), 0 < n → (γ ^ n) x ≠ x

/-- The edge from `x` to `y` is a rung: `γ` takes it to an edge beyond it, with which it has no end in common. -/
structure IsLadderEdge (γ : Perm Cusp) (x y : Cusp) : Prop where
  mem : γ ∈ modular
  farey : Farey x y
  ahead : Ccw y (γ y) (γ x) ∧ Ccw y (γ x) x

variable {γ : Perm Cusp} {x y z : Cusp}

theorem IsHyperbolic.apply_ne (h : IsHyperbolic γ) (x : Cusp) : γ x ≠ x := by
  simpa using h.pow_apply_ne x 1 (by omega)

/-- A hyperbolic symmetry has a rung, since it reverses no edge and rotates no triangle. -/
theorem IsHyperbolic.exists_isLadderEdge (h : IsHyperbolic γ) : ∃ x y, IsLadderEdge γ x y := by
  suffices ∃ x y, Farey x y ∧ Beyond x y (γ x) (γ y) by
    obtain ⟨x, y, e, hy, hx⟩ := this
    exact ⟨x, y, h.mem_modular, e, hy.resolve_left (h.apply_ne y), hx.resolve_left (h.apply_ne x)⟩
  refine modular.exists_beyond h.mem_modular (fun {x y} _ k => h.pow_apply_ne x 2 (by omega) (by simp [pow_two, k]))
    fun {x y z} t k => h.pow_apply_ne x 3 (by omega) ?_
  have image := t.map h.mem_modular
  rcases k with k | k <;> rw [k.1, k.2] at image
  · simp [pow_succ, k, image.unique t.rotate]
  · simp [pow_succ, k, image.rotate.unique t]

namespace IsLadderEdge

private theorem succ (k : ℤ) (z : Cusp) : (γ ^ (k + 1)) z = γ ((γ ^ k) z) := by
  rw [← mul_self_zpow, Perm.mul_apply]

variable (h : IsLadderEdge γ x y)
include h

theorem order : PreservesOrder γ := modular.preservesOrder h.mem

theorem inv : IsLadderEdge γ⁻¹ y x := by
  have h₁ : Ccw (γ⁻¹ y) y x := by simpa using h.order.inv h.ahead.1
  have h₂ : Ccw (γ⁻¹ y) x (γ⁻¹ x) := by simpa using h.order.inv h.ahead.2
  exact ⟨inv_mem h.mem, h.farey.symm, by by_picture [h₁, h₂]⟩

/-- A rung leads from the left of the axis to its right. -/
theorem sides : x ∈ leftOf γ ∧ y ∉ leftOf γ :=
  show Ccw (γ x) x (γ⁻¹ x) ∧ ¬ Ccw (γ y) y (γ⁻¹ y) by by_picture [h.ahead, h.inv.ahead]

theorem shift (k : ℤ) : IsLadderEdge γ ((γ ^ k) x) ((γ ^ k) y) := by
  refine ⟨h.mem, h.farey.map (zpow_mem h.mem k), ?_⟩
  simp only [← succ, zpow_add_one, Perm.mul_apply, (h.order.zpow k).ccw_iff]
  exact h.ahead

/-- Each rung lies beyond all earlier ones. -/
theorem ladder {i j : ℤ} (lt : i < j) :
    Ccw ((γ ^ i) y) ((γ ^ j) y) ((γ ^ j) x) ∧ Ccw ((γ ^ i) y) ((γ ^ j) x) ((γ ^ i) x) := by
  induction j, lt using Int.leInduction with
  | base => simpa [succ] using (h.shift i).ahead
  | succ j _ ih =>
    rw [succ j, succ j]
    by_picture [ih, (h.shift j).ahead]

/-- No cusp lies beyond all rungs, since it can be reached in finitely many steps. -/
theorem exists_passed (z : Cusp) : ∃ n : ℕ, ¬ Ccw ((γ ^ n) x) ((γ ^ n) y) z := by
  by_contra! all
  obtain ⟨w, reach⟩ := exists_walkApex (E := (x, y)) h.farey (all 0)
  induction hn : w.length using Nat.strong_induction_on generalizing w x y with | _ n ih => ?_
  have h' : IsLadderEdge γ (γ x) (γ y) := by simpa using h.shift 1
  obtain ⟨u, step⟩ := exists_walkEdge (E := (x, y)) (F := (γ x, γ y)) h.farey h'.farey ⟨.inr h.ahead.1, .inr h.ahead.2⟩
  obtain ⟨v, rest⟩ := exists_walkApex (E := (γ x, γ y)) h'.farey (by simpa using all 1 : Ccw (γ x) (γ y) z)
  obtain rfl : w = u ++ v := walkApex_injective (E := (x, y)) h.farey <| by
    rw [reach, ← rest, walkApex, walkApex, walkEdge_append, step]
  have : u ≠ [] := by
    rintro rfl
    exact h.ahead.1.ne₁₂ (Prod.mk.inj step).2
  exact ih v.length (by simpa [← hn] using List.length_pos_iff.2 this) h'
    (fun n => by simpa [pow_succ] using all (n + 1)) v rest rfl

/-- Every cusp lies between two consecutive rungs. -/
theorem exists_between (z : Cusp) :
    ∃ k : ℤ, Ccw ((γ ^ k) x) ((γ ^ k) y) z ∧ ¬ Ccw (γ ((γ ^ k) x)) (γ ((γ ^ k) y)) z := by
  by_contra! step
  obtain ⟨k, start⟩ : ∃ k : ℤ, Ccw ((γ ^ k) x) ((γ ^ k) y) z := by
    obtain ⟨n, behind⟩ := h.inv.exists_passed z
    rw [inv_pow, ← zpow_natCast, ← zpow_neg] at behind
    exact ⟨-n - 1, by by_picture [h.ladder (show -(n : ℤ) - 1 < -n by omega), behind]⟩
  obtain ⟨n, passed⟩ := (h.shift k).exists_passed z
  simp only [← Perm.mul_apply, ← zpow_natCast, ← zpow_add] at passed
  induction n with
  | zero => exact passed (by simpa using start)
  | succ n ih =>
    rw [show (n + 1 : ℕ) + k = n + k + 1 by omega, succ, succ] at passed
    exact ih (mt (step _) passed)

/-- A cusp between the left ends of two consecutive rungs moves clockwise. -/
theorem mem_leftOf (between : z = γ x ∨ Ccw (γ x) z x) : z ∈ leftOf γ := by
  have back := h.inv.ahead
  have turn : Ccw (γ (γ x)) (γ x) x := by simpa using h.order h.sides.1
  rcases between with rfl | between
  · simpa [leftOf] using turn
  have before : Ccw x (γ⁻¹ z) (γ⁻¹ x) := by simpa using h.order.inv between
  have next : Ccw (γ y) (γ (γ x)) (γ x) := h.order h.ahead.2
  have apart : Ccw (γ (γ x)) x (γ⁻¹ x) := by by_picture [h.ahead, next, back]
  show Ccw (γ z) z (γ⁻¹ z)
  by_picture [turn, apart, between, before, h.order between]

/-- A cusp on the right of the axis lies, with its image after it, between the right ends of the rungs `-n` and `n`,
once `n` is large. -/
theorem eventually_right (hz : z ∉ leftOf γ) :
    ∃ N : ℕ, ∀ n ≥ N, Ccw ((γ⁻¹ ^ n) y) z (γ z) ∧ Ccw ((γ⁻¹ ^ n) y) (γ z) ((γ ^ n) y) := by
  obtain ⟨k, between⟩ := h.exists_between z
  have right : z = γ ((γ ^ k) y) ∨ Ccw ((γ ^ k) y) z (γ ((γ ^ k) y)) := by
    by_picture [(h.shift k).ahead, between, mt (h.shift k).mem_leftOf hz]
  have right' := right.imp (congrArg γ) (h.order ·)
  simp only [← succ] at right right'
  have ordered (i j l : ℤ) (hij : i < j) (hjl : j < l) : Ccw ((γ ^ i) y) ((γ ^ j) y) ((γ ^ l) y) := by
    by_picture [h.ladder hij, h.ladder hjl]
  refine ⟨k.natAbs + 3, fun n hn => ?_⟩
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  have h₁ := ordered (-n) k (k + 1) (by omega) (by omega)
  have h₂ := ordered (-n) (k + 1) (k + 1 + 1) (by omega) (by omega)
  have h₃ := ordered (-n) (k + 1 + 1) n (by omega) (by omega)
  by_picture [h₁, h₂, h₃, right, right']

end IsLadderEdge

end MappingClasses
