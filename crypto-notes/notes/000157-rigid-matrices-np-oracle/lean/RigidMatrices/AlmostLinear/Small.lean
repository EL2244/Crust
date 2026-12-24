import RigidMatrices.AlmostLinear.Descriptions

/-!
# Integer matrices with short entries

The verifier computes traces only modulo a power of `p`. That determines them if the entries are known to be small.
Conversely, a small sum of squares shows that the entries are small.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

/-- An integer matrix of order `N = 2 ^ ν`. -/
abbrev IntMatrix (ν : ℕ) : Type := Square (2 ^ ν) ℤ

variable {p ν b b' : ℕ} {X Y : IntMatrix ν}

/-- The entries have about `b` bits. -/
def Small (b : ℕ) (X : IntMatrix ν) : Prop := ∀ u v, |X u v| ≤ 2 ^ b

/-- The Frobenius norm is at most `2 ^ b`. -/
def SmallNorm (b : ℕ) (X : IntMatrix ν) : Prop := pairing X X ≤ 2 ^ b * 2 ^ b

theorem small_iff : Small b X ↔ ∀ u v, (X u v).natAbs ≤ 2 ^ b :=
  forall₂_congr fun u v => by rw [Int.abs_eq_natAbs]; norm_cast

theorem abs_sum_le_two_pow {f : Fin (2 ^ ν) → ℤ} (h : ∀ t, |f t| ≤ 2 ^ b) : |∑ t, f t| ≤ 2 ^ (ν + b) :=
  (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun t _ => h t).trans_eq (by simp [pow_add]))

theorem abs_mul_le_two_pow {x y : ℤ} (hx : |x| ≤ 2 ^ b) (hy : |y| ≤ 2 ^ b') : |x * y| ≤ 2 ^ (b + b') := by
  rw [abs_mul, pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

namespace Small

theorem mono (h : Small b X) (le : b ≤ b') : Small b' X := fun u v => (h u v).trans (pow_le_pow_right₀ (by omega) le)

theorem zero : Small b (0 : IntMatrix ν) := fun _ _ => abs_zero.trans_le (by positivity)

theorem add (h : Small b X) (h' : Small b Y) : Small (b + 1) (X + Y) := fun u v =>
  (abs_add_le (X u v) (Y u v)).trans ((add_le_add (h u v) (h' u v)).trans_eq (by ring))

theorem hadamard (h : Small b X) (h' : Small b' Y) : Small (b + b') (X ⊙ Y) := fun u v =>
  abs_mul_le_two_pow (h u v) (h' u v)

theorem mul (h : Small b X) (h' : Small b' Y) : Small (ν + (b + b')) (X * Y) := fun u v =>
  abs_sum_le_two_pow fun t => abs_mul_le_two_pow (h u t) (h' t v)

theorem abs_pairing (h : Small b X) (h' : Small b' Y) : |pairing X Y| ≤ 2 ^ (ν + (ν + (b + b'))) :=
  abs_sum_le_two_pow fun u => abs_sum_le_two_pow (h.hadamard h' u)

theorem smallNorm (h : Small b X) : SmallNorm (ν + b) X := (le_abs_self _).trans ((h.abs_pairing h).trans_eq (by ring))

end Small

/-- A small sum of squares has small terms. -/
theorem SmallNorm.small (h : SmallNorm b X) : Small b X := fun u v => by
  have : X u v * X u v ≤ pairing X X :=
    (single_le_sum (f := fun v => X u v * X u v) (fun _ _ => mul_self_nonneg _) (mem_univ v)).trans
      (single_le_sum (f := fun u => ∑ v, X u v * X u v) (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)
        (mem_univ u))
  exact abs_le_of_sq_le_sq (by simpa only [sq] using this.trans h) (by positivity)

/-- A small matrix is stored with an offset. -/
def signed (S : Square (2 ^ ν) (Fin (2 * 2 ^ b + 1))) : IntMatrix ν := .of fun u v => (S u v).val - (2 ^ b : ℕ)

theorem small_signed (S : Square (2 ^ ν) (Fin (2 * 2 ^ b + 1))) : Small b (signed S) :=
  small_iff.2 fun u v => by rw [signed, of_apply]; omega

theorem Small.exists_signed (h : Small b X) : ∃ S : Square (2 ^ ν) (Fin (2 * 2 ^ b + 1)), signed S = X := by
  rw [small_iff] at h
  refine ⟨.of fun u v => ⟨(X u v + (2 ^ b : ℕ)).toNat, by have := h u v; omega⟩, Matrix.ext fun u v => ?_⟩
  have := h u v
  simp only [signed, of_apply]
  omega

/-! ## Described matrices over the integers -/

/-- A matrix of natural numbers, read over the integers. -/
def integers (M : Square (2 ^ ν) ℕ) : IntMatrix ν := M.map Nat.cast

theorem Description.small (F : Description p ν) : Small (ν + 2 * p + 1) (integers F.value) := fun u v => by
  rw [integers, map_apply, Nat.abs_cast]
  exact_mod_cast (F.value_lt u v).le

/-- A description of the zero matrix. -/
def Description.zero (p : ℕ) [NeZero p] : Description p ν := .simple p (fun u => u) (fun _ => false) false

/-- A description of the identity matrix. -/
def Description.one (p : ℕ) [NeZero p] : Description p ν := .simple p (fun u => u) (fun _ => true) false

@[simp] theorem Description.integers_zero [Fact p.Prime] : integers (zero p : Description p ν).value = 0 := by
  ext u v
  simp [integers, zero, value_simple]

@[simp] theorem Description.integers_one [Fact p.Prime] : integers (one p : Description p ν).value = 1 := by
  ext u v
  simp [integers, one, value_simple, Matrix.one_apply]

end RigidMatrices.AlmostLinear
