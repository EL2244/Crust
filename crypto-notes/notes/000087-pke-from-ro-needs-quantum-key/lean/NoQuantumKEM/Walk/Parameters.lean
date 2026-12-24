import Mathlib

/-!
# The parameters of the walk

A move makes up to `R` attempts at repair, and each of its measurements repeats the test `r` times to reach the error
`1 / m`. We take `R = ⌈2 J / ε⌉`, `m = 64 R²` and `r = O(J m² k²)`. Then the errors of the `J` moves add up to at most
`ε`, and the walk makes `O(J⁸)` queries, as in the paper.
-/

namespace NoQuantumKEM
open Real (exp)

theorem exists_walk_parameters {n k J : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hJ : 64 * n ^ 2 * k ^ 2 / ε ^ 5 ≤ J) :
    ∃ R m r : ℕ, 1 ≤ R ∧ 1 ≤ m ∧ 2 * J * (8 * (2 * R + 1) / m + 1 / (2 * R)) ≤ ε ∧
      exp (-(2 * r * (ε ^ 2 / (4 * k) / (2 * m)) ^ 2)) ≤ 1 / m ∧ J * ((2 * R + 1) * (4 * n * r)) ≤ 2 ^ 27 * J ^ 8 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 2 ≤ u ∧ ε = 1 / u := ⟨1 / ε, (le_div_iff₀ hε).2 (by linarith), by simp⟩
  have u_pos : 0 < u := by linarith
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hJ : 64 * n ^ 2 * k ^ 2 * u ^ 5 ≤ J := le_of_eq_of_le (by field_simp) hJ
  have fifth : u ^ 5 ≤ J :=
    calc _ = 1 * 1 ^ 2 * 1 ^ 2 * u ^ 5 := by ring
      _ ≤ 64 * n ^ 2 * k ^ 2 * u ^ 5 := by gcongr; norm_num
      _ ≤ _ := hJ
  have one_le_J : (1 : ℝ) ≤ J := (one_le_pow₀ (by linarith)).trans fifth
  have one_le_Ju : 1 ≤ J * u := one_le_mul_of_one_le_of_one_le one_le_J (by linarith)
  obtain ⟨R, R_large, R_small⟩ : ∃ R : ℕ, 2 * J * u ≤ R ∧ R ≤ 3 * J * u :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩
  have hR : (1 : ℝ) ≤ R := by linarith
  have R_pos : 0 < R := Nat.one_le_cast.1 hR
  refine ⟨R, 64 * R ^ 2, 704 * J * (64 * R ^ 2) ^ 2 * k ^ 2, R_pos, Nat.succ_le_of_lt (by positivity), ?_, ?_, ?_⟩
  · push_cast
    calc _ ≤ 2 * J * (8 * (2 * R + 2 * R) / (64 * R ^ 2) + 1 / (2 * R) : ℝ) := by gcongr; linarith
      _ = 2 * J / R := by field_simp; ring
      _ ≤ _ := (div_le_div_iff₀ (by positivity) u_pos).2 (by linarith)
  · have u_le : u ≤ J / u ^ 4 := (le_div_iff₀ (by positivity)).2 (by linarith)
    have sharp : 64 * R ^ 2 ≤ exp ((22 : ℕ) * (J / u ^ 4)) :=
      calc _ ≤ 64 * (4 * J * u) ^ 2 := by gcongr; linarith
        _ = 2 ^ 10 * u ^ 10 * (J / u ^ 4) ^ 2 := by field_simp; ring
        _ ≤ (J / u ^ 4) ^ 10 * (J / u ^ 4) ^ 10 * (J / u ^ 4) ^ 2 := by gcongr; exact hu.trans u_le
        _ = (J / u ^ 4) ^ 22 := by ring
        _ ≤ exp (J / u ^ 4) ^ 22 := by gcongr; linarith [Real.add_one_le_exp (J / u ^ 4)]
        _ = _ := (Real.exp_nat_mul _ _).symm
    push_cast at sharp ⊢
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (sharp.trans_eq (congrArg exp (by field_simp; ring)))
  · rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc _ ≤ J * ((2 * R + R) * (4 * n ^ 2 * (704 * J * (64 * R ^ 2) ^ 2 * k ^ 2)) : ℝ) := by
          gcongr; exact le_self_pow₀ hn two_ne_zero
      _ = 34603008 * J ^ 2 * n ^ 2 * k ^ 2 * R ^ 5 := by ring
      _ ≤ 34603008 * J ^ 2 * n ^ 2 * k ^ 2 * (3 * J * u) ^ 5 := by gcongr
      _ = 131383296 * J ^ 7 * (64 * n ^ 2 * k ^ 2 * u ^ 5) := by ring
      _ ≤ 2 ^ 27 * J ^ 7 * J := by gcongr; norm_num
      _ = _ := by ring

end NoQuantumKEM
