import Shared.LinearAlgebra.Logb

/-!
# The parameters of the proof

As in Section 4, the constant `η` and the large integer `P` are implicit in all later statements, and every other
parameter is a power of `P`. The proof does not need `P` to be a power of two.
-/

noncomputable section
namespace FunctionInversion

/-- The two parameters. -/
class Parameters where
  /-- The fraction of the points that the inverter finds. -/
  η : ℝ
  /-- A small power of the number of queries. -/
  P : ℕ
  η_pos : 0 < η
  η_le_one : η ≤ 1
  /-- This is what "sufficiently large in terms of `η`" means. -/
  P_large : 10 ^ 6 ≤ η ^ 2 * P

export Parameters (η P η_pos η_le_one P_large)

variable [Parameters]

/-- The length of a run. -/
def L : ℕ := P ^ 240
/-- The number of segments in a run. -/
def I : ℕ := P ^ 22
/-- The length of a segment. -/
def t : ℕ := P ^ 218
/-- Two runs have a large intersection if they share `κL` points, where `κ = 1 / P ^ 4`. -/
def κL : ℕ := P ^ 236
/-- The number of trials in a round. -/
def k : ℕ := P ^ 11

theorem L_eq : L = P ^ 240 := by rw [L]
theorem I_mul_t : I * t = L := by rw [I, t, L, ← pow_add]
theorem pow_mul_κL : P ^ 4 * κL = L := by rw [κL, L, ← pow_add]

theorem cast_L : (L : ℝ) = (P : ℝ) ^ 240 := by rw [L, Nat.cast_pow]
theorem cast_I : (I : ℝ) = (P : ℝ) ^ 22 := by rw [I, Nat.cast_pow]
theorem cast_t : (t : ℝ) = (P : ℝ) ^ 218 := by rw [t, Nat.cast_pow]
theorem cast_κL : (κL : ℝ) = (P : ℝ) ^ 236 := by rw [κL, Nat.cast_pow]
theorem cast_k : (k : ℝ) = (P : ℝ) ^ 11 := by rw [k, Nat.cast_pow]

/-! ## Consequences of `P` being large -/

theorem η_mul_P_large : 10 ^ 6 ≤ η * P :=
  P_large.trans (mul_le_mul_of_nonneg_right (by nlinarith only [η_pos, η_le_one]) (Nat.cast_nonneg _))

theorem million_le_P : (10 : ℝ) ^ 6 ≤ P := η_mul_P_large.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) η_le_one)

theorem one_le_P : (1 : ℝ) ≤ P := le_trans (by norm_num) million_le_P
theorem P_pos : (0 : ℝ) < P := zero_lt_one.trans_le one_le_P
theorem L_pos : (0 : ℝ) < L := by rw [cast_L]; exact pow_pos P_pos _
theorem I_pos : (0 : ℝ) < I := by rw [cast_I]; exact pow_pos P_pos _
theorem t_pos : (0 : ℝ) < t := by rw [cast_t]; exact pow_pos P_pos _
theorem κL_pos : (0 : ℝ) < κL := by rw [cast_κL]; exact pow_pos P_pos _
theorem k_pos : (0 : ℝ) < k := by rw [cast_k]; exact pow_pos P_pos _

positivity_lemma η_pos P_pos L_pos I_pos t_pos κL_pos k_pos

instance : NeZero P := ⟨(Nat.cast_pos.1 P_pos).ne'⟩
instance : NeZero L := ⟨(Nat.cast_pos.1 L_pos).ne'⟩
instance : NeZero I := ⟨(Nat.cast_pos.1 I_pos).ne'⟩
instance : NeZero t := ⟨(Nat.cast_pos.1 t_pos).ne'⟩
instance : NeZero κL := ⟨(Nat.cast_pos.1 κL_pos).ne'⟩

attribute [irreducible] L I t κL k

/-- One more factor `P` absorbs any constant up to a million. -/
theorem mul_pow_le_pow {c : ℝ} {a b : ℕ} (hc : c ≤ 10 ^ 6) (h : a < b) : c * (P : ℝ) ^ a ≤ (P : ℝ) ^ b :=
  calc c * (P : ℝ) ^ a ≤ P * (P : ℝ) ^ a := mul_le_mul_of_nonneg_right (hc.trans million_le_P) (pow_pos P_pos a).le
    _ = (P : ℝ) ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ (P : ℝ) ^ b := pow_le_pow_right₀ one_le_P h

theorem P_le_L : (P : ℝ) ≤ L := by rw [cast_L]; exact le_self_pow₀ one_le_P (by norm_num)
theorem one_le_L : (1 : ℝ) ≤ L := one_le_P.trans P_le_L
theorem t_le_L : (t : ℝ) ≤ L := by rw [cast_t, cast_L]; exact pow_le_pow_right₀ one_le_P (by norm_num)

theorem nine_le_log_P : 9 ≤ Real.log P := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 18) (le_trans (by norm_num) million_le_P)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  linarith [Real.log_two_gt_d9]

/-- The logarithm of `P` is negligible next to `η P`, even when it is squared. -/
theorem log_P_sq_le : 50 * Real.log P ^ 2 ≤ η * P := by
  have root : 1000 ≤ η * √(P : ℝ) := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg η_pos.le (Real.sqrt_nonneg _))
    (by rw [mul_pow, Real.sq_sqrt P_pos.le]; exact le_trans (by norm_num) P_large)
  have log : Real.log P ≤ 4 * √√(P : ℝ) := by
    have h := Real.log_le_self (Real.sqrt_nonneg √(P : ℝ))
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt P_pos.le] at h
    linarith
  calc 50 * Real.log P ^ 2 ≤ 50 * (4 * √√(P : ℝ)) ^ 2 := by gcongr
    _ = 800 * √(P : ℝ) := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; ring
    _ ≤ η * √(P : ℝ) * √(P : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ = η * P := by rw [mul_assoc, Real.mul_self_sqrt P_pos.le]

end FunctionInversion
