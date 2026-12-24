import RigidMatrices.Decomposition.Rigidity
import Shared.Complexity.PolyTime.Bridge
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.LinearAlgebra.GrowthTactic

/-!
# The output of the algorithm

On input `1ⁿ` the prover works at an order `N = s ^ 33`, a power of two within a constant factor of `n`. A matrix at
which it aborts withstands `Ω(N s)` changes, and `1 / 33 > 0.03`. It remains to pad the matrix with zeros.
-/

noncomputable section

namespace RigidMatrices

open Complexity Filter Real

variable {F : Type} [Field F]

/-- The matrices at which the prover of the main theorem aborts. -/
def Incompressible (c ν n : ℕ) (M : Square n F) : Prop := n = 2 ^ ν ∧ ¬Decomposable (2 ^ ν / c / 2) (2 ^ (ν / 33) / 2) M

/-- On input `1ⁿ`, the order `N` is the largest power of `2 ^ 33` that is at most `n`. This is its logarithm. -/
def logOrderFor (n : ℕ) : ℕ := 33 * (n.log2 / 33)

/-- The matrix of order `n` that has `M` in its upper left corner and zeros elsewhere. -/
def pad (n : ℕ) (M : Σ m, Square m F) : Square n F :=
  .of fun u v => if hu : u.val < M.1 then if hv : v.val < M.1 then M.2 ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0

theorem polyTime_logOrderFor : PolyTime logOrderFor := PTime.polyTime (by unfold logOrderFor; ptime)

theorem polyTime_pad [Coded F] : PolyTime fun x : ℕ × Σ m, Square m F => (⟨x.1, pad x.1 x.2⟩ : Σ n, Square n F) :=
  PTime.polyTime (by unfold pad; ptime)

theorem two_pow_logOrderFor_le_self {n : ℕ} (pos : n ≠ 0) : 2 ^ logOrderFor n ≤ n :=
  (Nat.le_log2 pos).1 (Nat.mul_div_le ..)

theorem two_pow_logOrderFor_le : ∀ n, 2 ^ logOrderFor n ≤ n + 1
  | 0 => by simp [logOrderFor]
  | n + 1 => (two_pow_logOrderFor_le_self n.succ_ne_zero).trans (Nat.le_succ _)

theorem eventually_le_logOrderFor (ν : ℕ) : ∀ᶠ n in atTop, ν ≤ logOrderFor n := by
  filter_upwards [eventually_ge_atTop (2 ^ (33 * ν))] with n large
  have := (Nat.le_log2 ((Nat.two_pow_pos _).trans_le large).ne').2 large
  unfold logOrderFor
  omega

theorem lt_two_pow_logOrderFor (n : ℕ) : n < 2 ^ (33 + logOrderFor n) :=
  Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos (by unfold logOrderFor; omega))

/-- A third of the rank at which the prover decomposes matrices is still linear in `n`. -/
theorem rank_linear {c n : ℕ} (pos : 0 < c) (large : 6 * c ≤ logOrderFor n) :
    n ≤ 2 ^ 33 * (12 * c) * (2 ^ logOrderFor n / c / 2 / 3) := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_assoc]
  refine ((lt_two_pow_logOrderFor n).le.trans_eq (Nat.pow_add ..)).trans (Nat.mul_le_mul_left _ ?_)
  have := @Nat.lt_two_pow_self (logOrderFor n)
  have quotient : 0 < 2 ^ logOrderFor n / (c * (2 * 3)) := Nat.div_pos (by omega) (by omega)
  linarith [Nat.lt_mul_div_succ (2 ^ logOrderFor n) (show 0 < c * (2 * 3) by omega), Nat.le_mul_of_pos_right c quotient]

/-- The sparsity at which the prover decomposes matrices is `Ω(n ^ (1/33))`. -/
theorem sparsity_large {n : ℕ} (large : 33 ≤ logOrderFor n) :
    (n : ℝ) ^ (1 / 33 : ℝ) ≤ 8 * (2 ^ (logOrderFor n / 33) / 2 : ℕ) := by
  have : 2 ^ 1 ≤ 2 ^ (logOrderFor n / 33) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have power : n ≤ (8 * (2 ^ (logOrderFor n / 33) / 2)) ^ 33 := by
    have close := lt_two_pow_logOrderFor n
    rw [show 33 + logOrderFor n = (logOrderFor n / 33 + 1) * 33 by unfold logOrderFor; omega, Nat.pow_mul] at close
    exact close.le.trans (Nat.pow_le_pow_left (by omega) 33)
  rw [one_div, rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity), rpow_ofNat]
  exact_mod_cast power

/-- Padding does not lower the rigidity. -/
theorem Rigid.pad {m n : ℕ} {M : Square m F} {r t : ℝ} (h : Rigid M r t) (le : m ≤ n) : Rigid (pad n ⟨m, M⟩) r t := by
  have corner : (RigidMatrices.pad n ⟨m, M⟩).submatrix (Fin.castLE le) (Fin.castLE le) = M :=
    Matrix.ext fun u v => (dite_eq_left u.2).trans (dite_eq_left v.2)
  exact .of_submatrix (Fin.castLE_injective le) (by rwa [corner])

/-- **The output is rigid.** -/
theorem rigid_of_incompressible {c : ℕ} (pos : 0 < c) : ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ M : Σ m, Square m F,
    Incompressible c (logOrderFor n) M.1 M.2 → Rigid (pad n M) (ε * n) ((n : ℝ) ^ (1.03 : ℝ)) := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 2 ^ 33 * (12 * c) := ⟨_, rfl⟩
  have C_pos : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  refine ⟨(C : ℝ)⁻¹, inv_pos.2 C_pos, ?_⟩
  have exponent : ∀ᶠ n : ℕ in atTop, 8 * C * (n : ℝ) ^ (3 / 100 : ℝ) ≤ (n : ℝ) ^ (1 / 33 : ℝ) := by growth
  filter_upwards [exponent, eventually_le_logOrderFor (6 * c + 33), eventually_gt_atTop 0]
    with n exponent large n_pos ⟨m, M⟩ ⟨order, hard⟩
  obtain rfl : m = _ := order
  have rank : (C : ℝ)⁻¹ * n ≤ (2 ^ logOrderFor n / c / 2 / 3 : ℕ) := by
    rw [inv_mul_le_iff₀ C_pos, ← Nat.cast_mul, Nat.cast_le, hC]
    exact rank_linear pos (by omega)
  have sparsity := sparsity_large (n := n) (by omega)
  have rigid := rigid_of_not_decomposable fun easy => hard (easy.mono (Nat.mul_div_le ..) le_rfl)
  refine (rigid.mono rank ?_).pad (two_pow_logOrderFor_le_self n_pos.ne')
  calc (n : ℝ) ^ (1.03 : ℝ) = (C : ℝ)⁻¹ * n * (C * (n : ℝ) ^ (3 / 100 : ℝ)) := by
        rw [show (1.03 : ℝ) = 1 + 3 / 100 by norm_num, rpow_add (Nat.cast_pos.2 n_pos), rpow_one]
        field_simp
    _ ≤ _ := mul_le_mul rank (by linarith) (by positivity) (Nat.cast_nonneg _)

end RigidMatrices
