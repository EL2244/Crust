import UnconditionalEncryption.Estimates
import UnconditionalEncryption.ToPermutation

/-!
# The scheme uses the hard word length

The lower bound names a word length `w` and a number `d ≤ w` that is far above `log² p`. This file checks that the scheme has
look-ups of length `w`, and that there are enough of them to make up for the gates and the correlation that the reduction loses.
-/

noncomputable section
namespace UnconditionalEncryption

variable {ℓ c₀ n p d w : ℕ} {D : Design ℓ}

theorem Regime.isWordLength (regime : Regime n ℓ p) (power : w.isPowerOfTwo) (long : (Nat.clog 2 p + 1) * 400 ≤ w)
    (short : w ≤ p) : IsWordLength n ℓ p w := by
  refine ⟨power, regime.lt.le.trans (Nat.mul_le_mul_right _ ?_), short⟩
  have succ_le : p + 1 ≤ 2 ^ (Nat.clog 2 p + 1) :=
    (Nat.le_pow_clog one_lt_two p).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  generalize 400 = e at long ⊢
  calc (p + 1) ^ e ≤ (2 ^ (Nat.clog 2 p + 1)) ^ e := Nat.pow_le_pow_left succ_le _
    _ ≤ 2 ^ w := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos long

theorem le_two_pow_extraAddressBits (c₀ : ℕ) : 1024 * c₀ ≤ 2 ^ extraAddressBits c₀ := Nat.le_pow_clog one_lt_two _

namespace Design.IsStandard
variable (std : D.IsStandard c₀ n p) (j : Fin D.lengths)
include std

/-- The databases of one word length hold `k N ν` bits. -/
theorem database_bits : (D.layout j).groups * (2 ^ extraAddressBits c₀ * 2 ^ (D.layout j).w) * (D.layout j).w =
    D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N :=
  calc _ = (D.layout j).groups * 2 ^ (D.layout j).v * (D.layout j).w := by rw [std.v_eq, pow_add]; ring
    _ = (D.layout j).groups * (D.layout j).groupSize * D.protocol.N * ((D.layout j).perCell * (D.layout j).w) := by
      rw [← std.groupSize_eq]; ring
    _ = _ := by rw [(D.layout j).split, std.perCell_eq]

/-- The number of groups is a large power of two, since there are exponentially many executions and a group is small. -/
theorem exists_hasShape (pos : 0 < ℓ) (exponential : 2 ^ p ^ 399 ≤ ℓ) (short : extraAddressBits c₀ ≤ (D.layout j).w) :
    ∃ t : ℕ, t.isPowerOfTwo ∧ (D.layout j).HasShape D.protocol.N (extraAddressBits c₀) t := by
  have le_k := std.le_k pos
  have long : 4 ≤ extraAddressBits c₀ := by
    have c₀_pos : 0 < c₀ := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega) std.k_le)
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans (by omega) (le_two_pow_extraAddressBits c₀))
  have w_le : (D.layout j).w ≤ p := ((std.w_iff _).1 ⟨j, rfl⟩).2.2
  obtain ⟨i, k_eq⟩ := std.k_pow
  obtain ⟨a, -, groups_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ ((D.layout j).split.trans k_eq))
  have exponents : p * 4 ≤ a + (extraAddressBits c₀ + (D.layout j).w) + (D.layout j).w :=
    calc p * 4 ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ p ^ 399 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := (Nat.pow_le_pow_iff_right one_lt_two).1 <|
        calc 2 ^ p ^ 399 ≤ D.k * 1 * 1 := exponential.trans (by omega)
          _ ≤ D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ std.N_pos) (Nat.two_pow_pos _)
          _ ≤ _ := by
            rw [← std.database_bits j, groups_eq, pow_add, pow_add, pow_add]
            exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  exact ⟨2 ^ (a - extraAddressBits c₀), ⟨_, rfl⟩,
    { v_eq := std.v_eq j, long, short
      groups_eq := by rw [groups_eq, ← pow_add]; exact congrArg _ (by omega)
      groupSize_eq := by rw [std.groupSize_eq, std.v_eq, pow_add, mul_comm] }⟩

/-- For the hard word length, the predictor has `t · 2 ^ w` words. These are more than `3d` for each cell, and `d³` gates for each
of their bits are more than `(d + 2) n`. -/
theorem exists_hard_layout (regime : Regime n ℓ p) (est : Estimates n ℓ p D.k D.protocol.N (bitsPerCell n p D.k D.protocol.N))
    (power : w.isPowerOfTwo) (large : 400 * (2 ^ extraAddressBits c₀) ^ 2 * (Nat.clog 2 p + 1) ^ 2 ≤ d) (d_le : d ≤ w)
    (w_le : w ≤ p) :
    ∃ (j : Fin D.lengths) (t : ℕ), (D.layout j).w = w ∧ t.isPowerOfTwo ∧ (D.layout j).HasShape D.protocol.N (extraAddressBits c₀) t ∧
      3 * (D.k * D.protocol.N) * d ≤ t * 2 ^ w ∧ d * n + 2 * n ≤ d ^ 3 * (t * w * 2 ^ w) := by
  obtain ⟨E, E_eq⟩ : ∃ E, E = (2 ^ extraAddressBits c₀) ^ 2 := ⟨_, rfl⟩
  have g_lt : extraAddressBits c₀ < E := E_eq ▸ Nat.lt_two_pow_self.trans_le (Nat.le_self_pow two_ne_zero _)
  rw [← E_eq] at large
  have E_le : 400 * E ≤ d := (Nat.le_mul_of_pos_right _ (by positivity)).trans large
  have log_le : (Nat.clog 2 p + 1) * 400 ≤ d :=
    (mul_comm _ _).trans_le ((Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)).trans large)
  obtain ⟨j, rfl⟩ := (std.w_iff w).2 (regime.isWordLength power (log_le.trans d_le) w_le)
  obtain ⟨t, t_power, shape⟩ := std.exists_hasShape j regime.pos est.le_ℓ (by omega)
  have bits : D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N = t * (D.layout j).w * 2 ^ (D.layout j).w * E := by
    rw [← std.database_bits j, shape.groups_eq, E_eq]; ring
  refine ⟨j, t, rfl, t_power, shape, ?words, ?gates⟩
  case words =>
    refine Nat.le_of_mul_le_mul_right (c := (D.layout j).w * E) ?_ (Nat.mul_pos (by omega) (by omega))
    have cube_le : p ^ 3 ≤ bitsPerCell n p D.k D.protocol.N := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans est.le_ν
    calc _ = D.k * D.protocol.N * (d * (D.layout j).w * (3 * E)) := by ring
      _ ≤ D.k * D.protocol.N * (p * p * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) w_le) (by omega))
      _ ≤ D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N := Nat.mul_le_mul_left _ (le_trans (le_of_eq (by ring)) cube_le)
      _ = _ := by rw [bits]; ring
  case gates =>
    calc d * n + 2 * n = (d + 2) * n := by ring
      _ ≤ 3 * d * (2 * (D.k * D.protocol.N * bitsPerCell n p D.k D.protocol.N * Nat.clog 2 p ^ 2)) :=
        Nat.mul_le_mul (by omega) est.lt_lookups.le
      _ = 1 * d * (6 * E * Nat.clog 2 p ^ 2) * (t * (D.layout j).w * 2 ^ (D.layout j).w) := by rw [bits]; ring
      _ ≤ d * d * d * (t * (D.layout j).w * 2 ^ (D.layout j).w) :=
        Nat.mul_le_mul_right _ <| Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) <|
          (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.le_succ _) 2)).trans large
      _ = _ := by ring

end Design.IsStandard
end UnconditionalEncryption
