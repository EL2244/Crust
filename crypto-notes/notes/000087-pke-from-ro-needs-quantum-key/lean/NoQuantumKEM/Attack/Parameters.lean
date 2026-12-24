import Mathlib

/-!
# The parameters of the attack

These are the choices at the start of Section 10. Section 4.3 explains how four polynomial losses compound:
`ε ≈ 1 / n²`, then `J ≈ n¹² k²` blocks, then `Q ≈ J⁸` queries for the walk, and last `Q⁵ k⁴` classical queries.
-/

noncomputable section
namespace NoQuantumKEM

/-- The number `n` of honest queries, a number `k` somewhat above the length of the keys, and the error `δ` that is
allowed in one step of the proof. -/
structure Parameters where
  (n k : ℕ)
  δ : ℝ
  one_le_n : 1 ≤ n
  one_le_k : 1 ≤ k
  δ_pos : 0 < δ
  δ_le_one : δ ≤ 1

namespace Parameters
variable (p : Parameters)

/-- The fraction of blocks that may stay invented, up to a factor 3. -/
def ε : ℝ := p.δ ^ 2 / (64 * p.n ^ 2)

/-- The number of blocks. -/
def J : ℕ := ⌈64 * p.n ^ 2 * p.k ^ 2 / p.ε ^ 5⌉₊

/-- Eve reads the points on which Bob has more weight than this. -/
def θ : ℝ := 1 / (2 ^ 19 * p.n ^ 5 * p.J ^ 8)

/-- Eve's quantum queries: the walk, and then one decryption. -/
def quantumQueries : ℕ := 2 ^ 27 * p.J ^ 8 + p.n

/-- The queries of the algorithm that plays both Bob and Eve. -/
def Q : ℕ := p.n + p.quantumQueries

/-- Eve's classical queries, as Lemma 9.3 counts them. -/
def classicalQueries : ℝ := 4 * p.k / p.δ ^ 2 * (2 ^ 26 * p.Q ^ 5 * p.k ^ 3 / p.δ ^ 3 + p.k * (2 * p.n / p.θ + 1))

theorem n_pos : (0 : ℝ) < p.n := Nat.cast_pos.2 p.one_le_n

theorem ε_pos : 0 < p.ε := div_pos (pow_pos p.δ_pos 2) (mul_pos (by norm_num) (pow_pos p.n_pos 2))

theorem n_mul_ε_le : p.n * p.ε ≤ p.δ / 64 := by
  have := p.δ_pos
  have := p.δ_le_one
  have : (1 : ℝ) ≤ p.n := Nat.one_le_cast.2 p.one_le_n
  calc _ = p.δ * p.δ / (64 * p.n) := by rw [ε]; field_simp
    _ ≤ p.δ * 1 / (64 * 1) := by gcongr
    _ = _ := by simp

theorem ε_le : p.ε ≤ p.δ / 64 := (le_mul_of_one_le_left p.ε_pos.le (Nat.one_le_cast.2 p.one_le_n)).trans p.n_mul_ε_le

theorem le_J : 64 * p.n ^ 2 * p.k ^ 2 / p.ε ^ 5 ≤ p.J := Nat.le_ceil _

theorem one_le_J_mul_ε : 1 ≤ p.J * p.ε := by
  have := p.ε_pos
  have : (1 : ℝ) ≤ p.n := Nat.one_le_cast.2 p.one_le_n
  have : (1 : ℝ) ≤ p.k := Nat.one_le_cast.2 p.one_le_k
  have : p.ε ≤ 1 := by linarith [p.ε_le, p.δ_le_one]
  calc (1 : ℝ) ≤ 64 * 1 ^ 2 * 1 ^ 2 / 1 ^ 4 := by norm_num
    _ ≤ 64 * p.n ^ 2 * p.k ^ 2 / p.ε ^ 4 := by gcongr
    _ = 64 * p.n ^ 2 * p.k ^ 2 / p.ε ^ 5 * p.ε := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right p.le_J p.ε_pos.le

theorem n_le_J : 64 * p.n ≤ p.J := by
  have : 64 * p.n * p.ε ≤ p.J * p.ε := by linarith [p.one_le_J_mul_ε, p.n_mul_ε_le, p.δ_le_one]
  exact_mod_cast le_of_mul_le_mul_right this p.ε_pos

theorem seven_le_J : 7 ≤ p.J := by have := p.n_le_J; have := p.one_le_n; omega

theorem J_pos : (0 : ℝ) < p.J := Nat.cast_pos.2 (by have := p.seven_le_J; omega)

theorem θ_pos : 0 < p.θ := by have := p.n_pos; have := p.J_pos; rw [θ]; positivity

/-! ## The exponents -/

theorem J_le : p.J ≤ 2 ^ 37 * p.n ^ 12 * p.k ^ 2 / p.δ ^ 10 := by
  have := p.δ_pos
  have := p.n_pos
  have := p.ε_pos
  have rounding : (p.J : ℝ) < 64 * p.n ^ 2 * p.k ^ 2 / p.ε ^ 5 + 1 := Nat.ceil_lt_add_one (by positivity)
  have seven : (7 : ℝ) ≤ p.J := by exact_mod_cast p.seven_le_J
  calc (p.J : ℝ) ≤ 2 * (64 * p.n ^ 2 * p.k ^ 2 / p.ε ^ 5) := by linarith
    _ = _ := by rw [ε]; field_simp; norm_num

theorem Q_le : (p.Q : ℝ) ≤ 2 ^ 28 * p.J ^ 8 := by
  have := p.n_le_J
  have := Nat.le_self_pow (by norm_num : 8 ≠ 0) p.J
  have : p.Q ≤ 2 ^ 28 * p.J ^ 8 := by rw [Q, quantumQueries]; omega
  exact_mod_cast this

theorem classicalQueries_le : p.classicalQueries ≤ 2 ^ 169 * p.J ^ 40 * p.k ^ 4 / p.δ ^ 6 := by
  have δ_pos := p.δ_pos
  have := p.n_pos
  have one_le_k : (1 : ℝ) ≤ p.k := Nat.one_le_cast.2 p.one_le_k
  have n_le_J : (p.n : ℝ) ≤ p.J := Nat.cast_le.2 (by have := p.n_le_J; omega)
  have one_le_J : (1 : ℝ) ≤ p.J := (Nat.one_le_cast.2 p.one_le_n).trans n_le_J
  have := p.θ_pos
  have := p.Q_le
  have : p.δ ^ 3 ≤ p.δ ^ 2 := pow_le_pow_of_le_one δ_pos.le p.δ_le_one (by norm_num)
  have rounds : (p.k : ℝ) ≤ p.k ^ 3 / p.δ ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ δ_pos.le p.δ_le_one)).trans
      (le_self_pow₀ one_le_k (by norm_num))
  have heavy : 2 * p.n / p.θ + 1 ≤ 2 ^ 166 * p.J ^ 40 :=
    calc _ = 2 ^ 20 * (p.n : ℝ) ^ 6 * p.J ^ 8 * 1 ^ 26 + 1 ^ 40 := by rw [θ, div_div_eq_mul_div]; ring
      _ ≤ 2 ^ 20 * (p.J : ℝ) ^ 6 * p.J ^ 8 * p.J ^ 26 + p.J ^ 40 := by gcongr
      _ = (2 ^ 20 + 1) * (p.J : ℝ) ^ 40 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  calc _ ≤ 4 * p.k / p.δ ^ 3 * (2 ^ 26 * (2 ^ 28 * p.J ^ 8) ^ 5 * p.k ^ 3 / p.δ ^ 3 +
          p.k ^ 3 / p.δ ^ 3 * (2 ^ 166 * p.J ^ 40)) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) this) (by gcongr) (by positivity)
          (by positivity)
    _ = _ := by ring

/-- The counts of equation (10.1), if `k = O(K)` and the whole attack may lose `16 δ`. -/
theorem counts : ∃ C : ℝ, ∀ (p : Parameters) (K δ : ℝ), p.k ≤ 9 * K → p.δ = δ / 16 →
    p.classicalQueries ≤ C * p.n ^ 480 * K ^ 84 / δ ^ 406 ∧ p.quantumQueries ≤ C * p.n ^ 96 * K ^ 16 / δ ^ 80 := by
  obtain ⟨b, b_def⟩ : ∃ b : ℝ, b = 2 ^ 37 * 9 ^ 2 * 16 ^ 10 := ⟨_, rfl⟩
  refine ⟨max (2 ^ 169 * b ^ 40 * 9 ^ 4 * 16 ^ 6) (2 ^ 28 * b ^ 8), fun p K δ hk hδ => ?_⟩
  have δ_pos : 0 < δ := by linarith [p.δ_pos]
  have K_pos : 0 < K := by linarith [(Nat.one_le_cast (α := ℝ)).2 p.one_le_k]
  have blocks : p.J ≤ b * p.n ^ 12 * K ^ 2 / δ ^ 10 :=
    calc _ ≤ 2 ^ 37 * p.n ^ 12 * (9 * K) ^ 2 / (δ / 16) ^ 10 := p.J_le.trans (by rw [hδ]; gcongr)
      _ = _ := by rw [b_def]; ring
  constructor
  · calc _ ≤ 2 ^ 169 * (b * p.n ^ 12 * K ^ 2 / δ ^ 10) ^ 40 * (9 * K) ^ 4 / (δ / 16) ^ 6 :=
          p.classicalQueries_le.trans (by rw [hδ]; gcongr)
      _ = 2 ^ 169 * b ^ 40 * 9 ^ 4 * 16 ^ 6 * p.n ^ 480 * K ^ 84 / δ ^ 406 := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc _ ≤ (p.Q : ℝ) := Nat.cast_le.2 (Nat.le_add_left _ _)
      _ ≤ 2 ^ 28 * (b * p.n ^ 12 * K ^ 2 / δ ^ 10) ^ 8 := p.Q_le.trans (by gcongr)
      _ = 2 ^ 28 * b ^ 8 * p.n ^ 96 * K ^ 16 / δ ^ 80 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end Parameters

end NoQuantumKEM
