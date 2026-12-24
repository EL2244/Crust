import SemiHonest.Deterministic.Rehearsal.Setting

/-!
# The numbers of one step

Every parameter is a power of one large integer `a`, of order `nR / δ`. The error is `ζ = a⁻⁴`, and there are `a³` rehearsals.
-/

noncomputable section
namespace SemiHonest.Deterministic

/-- The budget for `R` messages and a learner with `Q` queries. -/
def Budget.ofBase (R Q a : ℕ) (two_le : 2 ≤ R) (Q_pos : 0 < Q) (large : 1000 * R ≤ a) : Budget :=
  have R_le : (2 : ℝ) ≤ R := by exact_mod_cast two_le
  have a_le : (1000 : ℝ) * R ≤ a := by exact_mod_cast large
  have R_pos : (0 : ℝ) < R := by linarith
  have a_pos : (0 : ℝ) < a := by linarith
  { R, Q, two_le
    S₀ := Q * a ^ 17
    N := a ^ 6
    S := Q * a ^ 40
    τ := 1 / (1000 * R)
    ζ := 1 / a ^ 4
    τ_eq := rfl
    ζ_pos := by positivity
    ζ_le := by gcongr; exact a_le.trans (le_self_pow₀ (by linarith) (by norm_num))
    S₀_pos := Nat.mul_pos Q_pos (Nat.pow_pos (by omega))
    S₀_large := calc 4 * (Q : ℝ) ≤ a * Q := by gcongr; linarith
      _ = _ := by push_cast; field_simp
    N_large := calc 1 ≤ ((a : ℝ) / (64 * R)) ^ 2 := one_le_pow₀ ((one_le_div (by positivity)).2 (by linarith))
      _ = _ := by push_cast; field_simp
    S_large := calc 4 * ((a ^ 6 * (Q * a ^ 17) + Q : ℕ) : ℝ) = Q * (4 * a ^ 23 + 4) := by push_cast; ring
      _ ≤ Q * (a * a ^ 23) := by gcongr; nlinarith [one_le_pow₀ (n := 23) (show (1 : ℝ) ≤ a by linarith)]
      _ = _ := by push_cast; field_simp }

variable {n R a δ : ℝ}

theorem exists_base (hn : 1 ≤ n) (hR : 1 ≤ R) (pos : 0 < δ) (lt : δ < 1) :
    ∃ a : ℕ, 50000 * n * (R + 1) ≤ a * δ ∧ 14000 * (R + 1) ≤ a ∧ a ≤ (2 * n * R / δ) ^ 21 := by
  have eq : 2 * n * R / δ * δ = 2 * n * R := div_mul_cancel₀ _ pos.ne'
  have le : 2 * R ≤ 2 * n * R / δ := by rw [le_div_iff₀ pos]; nlinarith
  generalize 2 * n * R / δ = x at *
  have above := Nat.le_ceil (50000 * x)
  refine ⟨⌈50000 * x⌉₊, by nlinarith, by linarith, ?_⟩
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 50000 * x by linarith),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two (show 2 ≤ x by linarith) 20) (show 0 ≤ x by linarith)]

/-- There are enough rehearsals to bring the distance between the adjacent cells that survive them down to about `1 / a`. -/
theorem enough_rehearsals (hR : 1 ≤ R) (large : 14000 * R ≤ a) :
    2 / a ^ 3 + 12 * (1 / a ^ 4) ≤ (1 / a) ^ 2 * (1 / (1000 * R)) := by
  have : 0 < a := by linarith
  have : 0 < R := by linarith
  calc 2 / a ^ 3 + 12 * (1 / a ^ 4) = (1 / a) ^ 2 * ((2 + 12 / a) / a) := by field_simp
    _ ≤ (1 / a) ^ 2 * ((2 + 12 / 1) / (14000 * R)) := by gcongr; linarith
    _ = _ := by ring

/-- The rehearsals and the cut together separate adjacent cells with probability `O(nR / a)`. -/
theorem small_error (hn : 1 ≤ n) (hR : 1 ≤ R) (ha : 1 ≤ a) (large : 50000 * n * R ≤ a * δ) :
    a ^ 3 * (R * (29 * (1 / a ^ 4))) + (n + n + 1) * ((7 * (1 / a ^ 4) + 1 / a) / (1 / (1000 * R) / 2) + 1 / a ^ 4) ≤ δ := by
  have a_pos : 0 < a := by linarith
  have : 0 < R := by linarith
  have : 0 < n := by linarith
  have ζ_le : 1 / a ^ 4 ≤ 1 / a := one_div_le_one_div_of_le a_pos (le_self_pow₀ ha (by norm_num))
  calc _ ≤ a ^ 3 * (R * (29 * (1 / a ^ 4))) + (n + n + 1) * ((7 * (1 / a) + 1 / a) / (1 / (1000 * R) / 2) + 1 / a) := by gcongr
    _ = (29 * R + (n + n + 1) * (16000 * R + 1)) / a := by field_simp; ring
    _ ≤ δ := by rw [div_le_iff₀ a_pos]; nlinarith

end SemiHonest.Deterministic
