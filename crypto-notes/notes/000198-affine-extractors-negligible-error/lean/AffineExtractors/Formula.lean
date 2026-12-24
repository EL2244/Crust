import AffineExtractors.Definitions

/-!
# The size of the formula `Ψ`

The recursion of Definition 7.6 as equations, and inequality (7.1).
-/

namespace AffineExtractors

open Finset

variable {A B : Type*} [CommSemiring A] [CommSemiring B] {R : ℕ}

/-- Induction along the recursion that defines `Ψ`. -/
theorem halving_induction {motive : ℕ → Prop} (leaf : ∀ R, R ≤ 1 → motive R)
    (node : ∀ R, 1 < R → motive ((R + 1) / 2) → motive (R / 2) → motive R) (R : ℕ) : motive R :=
  if h : R ≤ 1 then leaf R h else node R (by omega) (halving_induction leaf node _) (halving_induction leaf node _)

theorem leaves_leaf (h : R ≤ 1) : leaves R = 1 := by rw [leaves, ite_eq_left h]

theorem leaves_node (h : 1 < R) : leaves R = 5 * (leaves ((R + 1) / 2) + leaves (R / 2)) := by
  rw [leaves, ite_eq_right h.not_ge]

theorem Ψ_leaf (h : R ≤ 1) (y : ℕ → A) : Ψ R y = y 0 := by rw [Ψ, ite_eq_left h]

theorem Ψ_node (h : 1 < R) (y : ℕ → A) :
    Ψ R y = ∑ i ∈ range 5, Ψ ((R + 1) / 2) (fun e => y ((leaves ((R + 1) / 2) + leaves (R / 2)) * i + e)) *
      Ψ (R / 2) fun e => y ((leaves ((R + 1) / 2) + leaves (R / 2)) * i + leaves ((R + 1) / 2) + e) := by
  rw [Ψ, ite_eq_right h.not_ge]

theorem map_Ψ {F : Type*} [FunLike F A B] [RingHomClass F A B] (φ : F) (R : ℕ) (y : ℕ → A) :
    φ (Ψ R y) = Ψ R fun e => φ (y e) := by
  induction R using halving_induction generalizing y with
  | leaf R h => simp only [Ψ_leaf h]
  | node R h left right => simp only [Ψ_node h, map_sum, map_mul, left, right]

theorem leaves_pos (R : ℕ) : 0 < leaves R := by
  induction R using halving_induction with
  | leaf R h => simp [leaves_leaf h]
  | node R h left _ => rw [leaves_node h]; omega

theorem le_leaves (R : ℕ) : R ≤ leaves R := by
  induction R using halving_induction with
  | leaf R h => rwa [leaves_leaf h]
  | node R h left right => rw [leaves_node h]; omega

/-- Doubling the degree takes ten times as many variables. -/
theorem leaves_le_ten_pow {k : ℕ} (h : R ≤ 2 ^ k) : leaves R ≤ 10 ^ k := by
  induction k generalizing R with
  | zero => exact (leaves_leaf h).le
  | succ k ih =>
    obtain small | large := le_or_gt R 1
    · exact (leaves_leaf small).trans_le (Nat.one_le_pow _ _ (by norm_num))
    · have := ih (R := (R + 1) / 2) (by omega)
      have := ih (R := R / 2) (by omega)
      rw [leaves_node large]
      omega

/-- Inequality (7.1): `ℓ(R) ≤ (2R) ^ (10/3)`. -/
theorem leaves_cube_le (pos : 0 < R) : leaves R ^ 3 ≤ (2 * R) ^ 10 :=
  calc leaves R ^ 3 ≤ (10 ^ (R.log2 + 1)) ^ 3 := Nat.pow_le_pow_left (leaves_le_ten_pow Nat.lt_log2_self.le) 3
    _ ≤ (2 ^ (R.log2 + 1)) ^ 10 := by
        rw [pow_right_comm 10, pow_right_comm 2]
        exact Nat.pow_le_pow_left (by norm_num) _
    _ ≤ (2 * R) ^ 10 := Nat.pow_le_pow_left (by have := Nat.log2_self_le pos.ne'; omega) 10

end AffineExtractors
