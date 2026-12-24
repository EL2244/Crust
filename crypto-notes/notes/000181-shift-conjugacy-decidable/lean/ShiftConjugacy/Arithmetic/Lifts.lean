import ShiftConjugacy.Arithmetic.SmallBasis
import ShiftConjugacy.Arithmetic.FiniteIndex
/-!
# Lifting from the quotient

Passing between Λ[1/a] and its quotient by the radical. An element that is invertible in the quotient is invertible.
-/
namespace ShiftConjugacy.Arithmetic.Order.Basis
open Matrix
variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {O : Order V} (b : O.Basis ι)
  {e e' x y : O.ring} {g g' : Matrix ι ι ℚ} {f : Frame ι} {n l : ℕ} {H : Submonoid O.ring}

/-- Up to a power of `a`, the element `x` acts on the quotient by `g`. -/
def Lifts (x : O.ring) (g : Matrix ι ι ℚ) : Prop := ∃ k : ℕ, b.right x = g * b.a.val ^ k

theorem cancel_pow {k : ℕ} : g * b.a.val ^ k = g' * b.a.val ^ k ↔ g = g' := (b.a.isUnit.pow k).mul_left_inj

/-- **An element that has an inverse modulo the radical has an inverse**, by a short geometric series. -/
theorem exists_pair_of_right (hV : Fintype.card V ≤ n) (forth : e * x = x * e') (mul : b.right (x * y) = b.a.val ^ l)
    (mul' : b.right (y * x) = b.a.val ^ l) : ∃ y', IsPair O.a e e' x y' ((l + 1) * n + (l + 1) * n) := by
  have invertible {w} (h : b.right w = b.a.val ^ l) :
      ∃ z, O.a * w * z = O.a ^ ((l + 1) * n) ∧ z * (O.a * w) = O.a ^ ((l + 1) * n) := by
    have radical : O.Radical (O.a ^ l - w) := b.right_eq_zero.1 (by rw [map_sub, map_pow, h, right_a, sub_self])
    simpa only [mul_sub, ← pow_succ', sub_sub_cancel] using
      exists_inverse_of_nilpotent O.central (radical.nilpotent hV) (l + 1)
  obtain ⟨z, right, -⟩ := invertible mul
  obtain ⟨z', -, left⟩ := invertible mul'
  rw [(O.central x).left_comm, mul_assoc] at right
  rw [← mul_assoc, ← mul_assoc] at left
  exact ⟨_, .of_inverses O.central forth right left⟩

variable {b}

namespace Lifts

theorem commute (h : b.Lifts x g) (ha : Commute b.a.val g') (hx : Commute (b.right x) g') : Commute g g' := by
  obtain ⟨k, h⟩ := h
  refine (b.cancel_pow (k := k)).1 ?_
  rw [mul_assoc, ← ha.pow_left k, ← mul_assoc, ← h, hx, h, mul_assoc]

theorem central (h : b.Lifts x g) : Commute b.a.val g := (h.commute (.refl _) (b.central x).symm).symm

theorem mul (h : b.Lifts x g) (h' : b.Lifts y g') : b.Lifts (x * y) (g * g') := by
  obtain ⟨k, e⟩ := h
  obtain ⟨k', e'⟩ := id h'
  exact ⟨k + k', by rw [map_mul, e, e', (h'.central.pow_left k).mul_mul_mul_comm, pow_add]⟩

theorem inv (h : b.Lifts x f.val) (mul : x * y = O.a ^ l) : ∃ k : ℕ, b.Lifts (O.a ^ k * y) f⁻¹.val := by
  obtain ⟨k, h⟩ := h
  refine ⟨k, l, ?_⟩
  rw [Units.eq_inv_mul_iff_mul_eq, map_mul, map_pow, right_a, ← mul_assoc, ← h, ← map_mul, mul, map_pow, right_a]

/-- A lift of an invertible matrix is part of a pair, if the inverse lifts too. -/
theorem exists_pair (h : b.Lifts x f.val) (h' : b.Lifts y f⁻¹.val) (forth : e * x = x * e') :
    ∃ y l, IsPair O.a e e' x y l ∧ b.Lifts y f⁻¹.val := by
  obtain ⟨k, hx⟩ := id h
  obtain ⟨k', hy⟩ := id h'
  obtain ⟨y, pair⟩ := b.exists_pair_of_right (y := y) (l := k + k') le_rfl forth
    (by rw [map_mul, hx, hy, (h'.central.pow_left k).mul_mul_mul_comm, Units.mul_inv, one_mul, pow_add])
    (by rw [map_mul, hx, hy, (h.central.pow_left k').mul_mul_mul_comm, Units.inv_mul, one_mul, add_comm, pow_add])
  obtain ⟨j, lifts⟩ := h.inv pair.mul
  exact ⟨_, _, by simpa only [pow_zero, mul_one] using pair.trans O.central (.powers O.central e' 0 j), lifts⟩

end Lifts

variable (b)

/-- The image of `H` in the quotient. -/
def image (index : IndexLE O.a e H n) : Subgroup (Frame ι) where
  carrier := {f | ∃ x ∈ H, b.Lifts x f.val}
  one_mem' := ⟨1, one_mem _, 0, by simp⟩
  mul_mem' := fun ⟨_, hx, h⟩ ⟨_, hy, h'⟩ => ⟨_, mul_mem hx hy, h.mul h'⟩
  inv_mem' := fun ⟨x, hx, h⟩ =>
    let ⟨_, hy, _, pair⟩ := index.inverse x hx
    let ⟨k, h⟩ := h.inv pair.mul
    ⟨_, mul_mem (pow_mem index.a_mem k) hy, h⟩

end ShiftConjugacy.Arithmetic.Order.Basis
