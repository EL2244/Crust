import RelationGap.RelationModule.Braids

/-!
# Computations in SL₂(𝔽₃)

Lean's kernel checks these facts by going through the 24 matrices.
-/

open scoped commutatorElement MatrixGroups

namespace RelationGap

abbrev SL₂₃ : Type := SL(2, ZMod 3)

namespace SL₂₃

/-- The matrix with rows (a, b) and (c, d). -/
def of (a b c d : ZMod 3) (h : a * d - b * c = 1 := by decide) : SL₂₃ :=
  ⟨!![a, b; c, d], (Matrix.det_fin_two _).trans h⟩

theorem det (x : SL₂₃) : x.1 0 0 * x.1 1 1 - x.1 0 1 * x.1 1 0 = 1 := (Matrix.det_fin_two _).symm.trans x.2

def u : SL₂₃ := of 1 1 0 1
def v : SL₂₃ := of 1 0 (-1) 1
def z : SL₂₃ := of (-1) 0 0 (-1)

theorem braid : Braid u v := by unfold Braid; decide +kernel
theorem u_cube : u ^ 3 = 1 := by decide +kernel
theorem uv_cube : (u * v) ^ 3 = z := by decide +kernel
theorem z_mul_z : z * z = 1 := by decide +kernel
theorem z_central : ∀ x : SL₂₃, x * z = z * x := by decide +kernel

/-- The retraction of Lemma 6.3, as a map onto ℤ/3. It sends u and v to the generator. -/
def retraction : SL₂₃ →* Multiplicative (ZMod 3) :=
  .mk' (fun x => .ofAdd ((1 - x.1 1 0 ^ 2) * x.1 0 1 * x.1 1 1 + x.1 1 0 * (x.1 0 0 + x.1 1 1))) (by decide +kernel)

open Subgroup in
/-- The group is solvable: the kernel of the retraction is the quaternion group, which is abelian modulo the centre. -/
instance : Group.IsSolvable SL₂₃ := by
  have quaternions : ∀ x, retraction x = 1 → ∀ y, retraction y = 1 → ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = z := by decide +kernel
  have first : derivedSeries SL₂₃ 1 ≤ retraction.ker := Abelianization.commutator_subset_ker _
  have second : derivedSeries SL₂₃ 2 ≤ center SL₂₃ := commutator_le.2 fun x hx y hy => by
    rcases quaternions x (first hx) y (first hy) with h | h <;> rw [h]
    exacts [one_mem _, mem_center_iff.2 z_central]
  exact ⟨3, le_bot_iff.1 <| commutator_le.2 fun x _ y hy =>
    commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 (second hy) x)⟩

/-- Conjugation by the diagonal matrix with entries 1 and −1. -/
def twist : SL₂₃ →* SL₂₃ :=
  .mk' (fun x => of (x.1 0 0) (-x.1 0 1) (-x.1 1 0) (x.1 1 1) (by simpa using det x)) (by decide +kernel)

theorem twist_twist : ∀ x, twist (twist x) = x := by decide +kernel
theorem twist_u : twist u = u⁻¹ := by decide +kernel
theorem twist_z : twist z = z := by decide +kernel

/-- A sign, which tells x from −x: the first nonzero entry of the top row is 1. -/
def positive (x : SL₂₃) : Bool := x.1 0 0 = 1 ∨ x.1 0 0 = 0 ∧ x.1 0 1 = 1

theorem positive_z_mul : ∀ x, positive (z * x) = !positive x := by decide +kernel

end SL₂₃

end RelationGap
