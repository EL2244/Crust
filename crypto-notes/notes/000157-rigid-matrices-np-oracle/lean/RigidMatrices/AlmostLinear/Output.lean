import RigidMatrices.AlmostLinear.Descriptions
import RigidMatrices.Decomposition.Rigidity

/-!
# The constants of the second theorem

The prover aborts at an order `n > s = N ^ (1/2 - o(1))`, so `√(log n)` is about `0.7 √ν` or more. The rank is
`Ω(n / K)`, and the number of changes is `s` times that, which is `Ω((n / K) ^ (3/2))`.
-/

namespace RigidMatrices.AlmostLinear

open Real

/-- A lower bound `l` on `√(log s)` such that `K` is well below `2 ^ (8 l)`, and `K ^ (3/2)` well below `2 ^ (11 l)`. -/
theorem exists_root {ν : ℕ} (large : 10000 ≤ ν) : ∃ l, l * l ≤ logSparsity ν ∧ logRatio ν + 3 ≤ 8 * l ∧
    3 * logRatio ν + 10 ≤ 22 * l ∧ logRatio ν + 2 ≤ logSparsity ν := by
  have root : 100 ≤ ν.sqrt := Nat.le_sqrt.2 large
  have square := ν.sqrt_le
  have := Nat.mul_le_mul_right ν.sqrt root
  obtain ⟨l, hl⟩ : ∃ l, l = 3 * ν.sqrt / 5 := ⟨_, rfl⟩
  have : 25 * (l * l) ≤ 9 * ν := by linarith [Nat.mul_self_le_mul_self (show 5 * l ≤ 3 * ν.sqrt by omega)]
  exact ⟨l, by unfold logSparsity logRank logRatio; omega⟩

/-- The losses in the theorem can be compared with whole powers of two. -/
theorem div_loss_le {l n t : ℕ} {x : ℝ} (k : ℕ) (large : 2 ^ (l * l) ≤ n) (le : x ≤ (t * 2 ^ (k * l) : ℕ)) :
    x / 2 ^ (k * √(logb 2 n)) ≤ t := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 ((Nat.two_pow_pos _).trans_le large)
  have loss : (2 : ℝ) ^ (k * l) ≤ 2 ^ (k * √(logb 2 n)) := by
    rw [← rpow_natCast, Nat.cast_mul]
    refine rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_) k.cast_nonneg)
    rw [le_logb_iff_rpow_le one_lt_two pos, sq, ← Nat.cast_mul, rpow_natCast]
    exact_mod_cast large
  refine (div_le_iff₀ (by positivity)).2 (le_trans ?_ (mul_le_mul_of_nonneg_left loss t.cast_nonneg))
  exact_mod_cast le

/-- Rounding `n / 3 K` down leaves at least `n / 8 K`. -/
theorem le_third_mul {n κ : ℕ} (large : 2 ^ (κ + 2) ≤ n) : n ≤ n / 2 ^ κ / 3 * 2 ^ (κ + 3) := by
  have : 4 ≤ n / 2 ^ κ := (Nat.le_div_iff_mul_le (Nat.two_pow_pos κ)).2 (by rw [Nat.pow_add] at large; omega)
  calc n ≤ 2 ^ κ * (n / 2 ^ κ + 1) := (Nat.lt_mul_div_succ n (Nat.two_pow_pos κ)).le
    _ ≤ 2 ^ κ * (8 * (n / 2 ^ κ / 3)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- A matrix at which the prover aborts has the order and the rigidity that the second theorem asks for. -/
theorem rigid_of_hard {F : Type} [Field F] {n₀ n : ℕ} {M : Square n F} (large : 10000 ≤ n₀.log2)
    (above : 2 ^ logSparsity n₀.log2 < n) (below : n ≤ 2 ^ n₀.log2)
    (hard : ¬Decomposable (n / 2 ^ logRatio n₀.log2) (2 ^ logSparsity n₀.log2) M) :
    (n₀ : ℝ) ^ (1 / 3 : ℝ) < n ∧ n ≤ n₀ ∧
      Rigid M (n / 2 ^ (8 * √(logb 2 n))) ((n : ℝ) ^ (3 / 2 : ℝ) / 2 ^ (11 * √(logb 2 n))) := by
  have lower : 2 ^ n₀.log2 ≤ n₀ := Nat.log2_self_le (by rintro rfl; simp at large)
  have upper := @Nat.lt_log2_self n₀
  generalize n₀.log2 = ν at *
  obtain ⟨l, square, forRank, forChanges, room⟩ := exists_root large
  have total : ν ≤ 2 * logSparsity ν + logRatio ν + 1 := by have := parameters ν; unfold logSparsity; omega
  generalize logSparsity ν = σ, logRatio ν = κ at *
  have le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right Nat.two_pos h
  obtain ⟨r, third, rank⟩ : ∃ r, r = n / 2 ^ κ / 3 ∧ n ≤ r * 2 ^ (κ + 3) :=
    ⟨_, rfl, le_third_mul ((le room).trans above.le)⟩
  have order : n₀ < n ^ 3 :=
    upper.trans_le ((le (show _ ≤ σ * 3 by omega)).trans (Nat.pow_mul .. ▸ Nat.pow_le_pow_left above.le 3))
  have changes : n ^ 3 ≤ (r * 2 ^ σ * 2 ^ (11 * l)) ^ 2 :=
    calc n ^ 2 * n ≤ (r * 2 ^ (κ + 3)) ^ 2 * 2 ^ ν := Nat.mul_le_mul (Nat.pow_le_pow_left rank 2) below
      _ = r ^ 2 * 2 ^ (2 * κ + 6 + ν) := by ring
      _ ≤ r ^ 2 * 2 ^ (2 * σ + 22 * l) := Nat.mul_le_mul_left _ (le (by omega))
      _ = _ := by ring
  -- It remains to take roots.
  refine ⟨?_, below.trans lower,
    (rigid_of_not_decomposable (r := r) fun easy => hard (easy.mono (by omega) le_rfl)).mono ?_ ?_⟩
  · rw [one_div, rpow_inv_lt_iff_of_pos n₀.cast_nonneg n.cast_nonneg three_pos]
    exact_mod_cast order
  · exact div_loss_le 8 ((le square).trans above.le) (Nat.cast_le.2 (rank.trans (Nat.mul_le_mul_left r (le forRank))))
  · refine (div_loss_le (t := r * 2 ^ σ) 11 ((le square).trans above.le) ?_).trans_eq (by norm_cast)
    rw [div_eq_mul_inv, rpow_mul n.cast_nonneg, rpow_inv_le_iff_of_pos (by positivity) (by positivity) two_pos]
    exact_mod_cast changes

end RigidMatrices.AlmostLinear
