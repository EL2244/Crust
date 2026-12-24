import ThreeXors.KinderWorld.Definitions

/-! # The three moves

An *unknown term* is an unknown bit times a known coefficient. The reduction has three identities that move such terms around a
circuit. It can drop a multiple of an entry of T, which goes into the secret s, and a product of the right distribution, which
goes into the noise E. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Complexity Cryptography BeyondAlekhnovich

variable {κ V L R : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup L] [Module F2 L] [AddCommGroup R] [Module F2 R]

/-! ## Arithmetic modulo 2 -/

theorem zero_or_one : ∀ b : F2, b = 0 ∨ b = 1 := by decide

theorem add_same (x : V) : x + x = 0 := by
  rw [← two_smul F2, show (2 : F2) = 0 from rfl, zero_smul]

theorem add_same_left (x y : V) : x + (x + y) = y := by rw [← add_assoc, add_same, zero_add]

/-- Proves an equation between two sums by sorting their terms and cancelling equal pairs. -/
scoped macro "mod_two" : tactic =>
  `(tactic| simp only [add_assoc, add_comm, add_left_comm, add_same, add_same_left, add_zero, zero_add])

theorem combine_add_key [Fintype κ] (T : κ → V) (s s' : κ → F2) : combine T (s + s') = combine T s + combine T s' := by
  simp only [combine, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- All that the garbling needs to know about a product. -/
structure IsBilinear (mul : L × R → V) : Prop where
  add_left : ∀ P P' Q, mul (P + P', Q) = mul (P, Q) + mul (P', Q)
  add_right : ∀ P Q Q', mul (P, Q + Q') = mul (P, Q) + mul (P, Q')

variable {mul : L × R → V}

omit [Module F2 R] in
theorem IsBilinear.smul_left (h : IsBilinear mul) (a : F2) (P : L) (Q : R) : mul (a • P, Q) = a • mul (P, Q) := by
  obtain rfl | rfl := zero_or_one a
  · simpa only [zero_smul, add_same] using h.add_left P P Q
  · simp only [one_smul]

omit [Module F2 L] in
theorem IsBilinear.smul_right (h : IsBilinear mul) (b : F2) (P : L) (Q : R) : mul (P, b • Q) = b • mul (P, Q) := by
  obtain rfl | rfl := zero_or_one b
  · simpa only [zero_smul, add_same] using h.add_right P Q Q
  · simp only [one_smul]

/-! ## The moves -/

/-- **Changing a coefficient.** If A + Y is made an entry of T, then the term w·A becomes w·Y. -/
theorem change_coefficient (w : F2) (A Y : V) : w • A = w • (A + Y) + w • Y := by
  rw [smul_add]
  mod_two

/-- **Going down through a gate.** The term ab·PQ is a product of masked factors, plus a known product, plus terms at a and b.
This is the central identity of the paper, where the masks M and M' are called R and R'. -/
theorem down_through_gate (h : IsBilinear mul) (a b : F2) (P M : L) (Q M' : R) :
    (a * b) • mul (P, Q) = mul (M + a • P, M' + b • Q) + mul (M, M') + (a • mul (P, M') + b • mul (M, Q)) := by
  simp only [h.add_left, h.add_right, h.smul_left, h.smul_right, smul_add, smul_smul, mul_comm b a]
  mod_two

/-- **Leaving an input.** With the sum of two pads as its coefficient, the term at an input is the selected pad, up to a known
summand. -/
theorem leave_input (c : F2) (Y : F2 → V) : c • (Y 0 + Y 1) = Y 0 + Y c := by
  obtain rfl | rfl := zero_or_one c
  · rw [zero_smul, add_same]
  · rw [one_smul]

end ThreeXors.KinderWorld
