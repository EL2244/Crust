import EquivalenceEncryption.Background.Codes

/-! # Rigidity needs a prime of size about `B⁴` (Proposition 9.7) -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Matrix LinearCode
variable {p : OddPrime} {n k B : ℕ} {C : Code p n}

/-- For a self-dual code of dimension `k`, the inclusion `C X ⊆ C` follows from the `k²` linear conditions `G X Gᵀ = 0`. -/
theorem exists_linear_conditions (hC : SelfDual C) (dimension : dim C = k) :
    ∃ G : Matrix (Fin k) (Fin n) (𝔽 p), ∀ X : Table p n, G * X * Gᵀ = 0 → C ⬝ X ≤ C := by
  obtain ⟨G, spans, -⟩ := exists_generator C dimension
  rw [ofGenerator_eq_range] at spans
  refine ⟨G, fun X zero => imageCode_le_iff.2 fun v hv => hC.mem_iff.2 fun u hu => ?_⟩
  obtain ⟨x, rfl⟩ := spans.ge hv
  obtain ⟨y, rfl⟩ := spans.ge hu
  rw [vecMulLinear_apply, vecMulLinear_apply, ← dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, vecMul_vecMul,
    ← Matrix.mul_assoc, zero, vecMul_zero, dotProduct_zero]

/-- Of the `B ^ (n² - 1)` matrices with entries in `[0, B)` and first entry 0, two give the conditions the same values. Their
difference preserves the code and is not scalar. -/
theorem not_rigid_of_pow_lt (hC : SelfDual C) (pos : 0 < n) (many : p.val ^ (dim C * dim C) < B ^ (n * n - 1)) : ¬Rigid B C := by
  obtain ⟨G, conditions⟩ := exists_linear_conditions hC rfl
  let first : Fin n := ⟨0, pos⟩
  let matrix (x : {z : Fin n × Fin n // z ≠ (first, first)} → Fin B) : Matrix (Fin n) (Fin n) ℤ :=
    of fun i j => if h : (i, j) = (first, first) then 0 else (x ⟨(i, j), h⟩).val
  have range (x i j) : 0 ≤ matrix x i j ∧ matrix x i j ≤ B := by
    simp only [matrix, of_apply]
    split_ifs <;> omega
  obtain ⟨x, y, different, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (β := Fin (dim C) → Fin (dim C) → 𝔽 p)
    (fun x => G * ((matrix x).map Int.cast : Table p n) * Gᵀ) (by simpa [Fintype.card_subtype_compl, pow_mul] using many)
  intro rigid
  obtain ⟨a, scalar⟩ := rigid (matrix x - matrix y)
    (fun i j => abs_le.2 (by have := range x i j; have := range y i j; rw [Matrix.sub_apply]; omega)) <| conditions _ <| by
      rw [Matrix.map_sub _ Int.cast_sub, Matrix.mul_sub, Matrix.sub_mul]
      exact sub_eq_zero.2 same
  obtain rfl : 0 = a := by simpa [matrix] using congrFun₂ scalar first first
  rw [zero_smul, sub_eq_zero] at scalar
  refine different (funext fun ⟨(i, j), h⟩ => Fin.ext ?_)
  simpa only [matrix, of_apply, dite_eq_right h, Nat.cast_inj] using congrFun₂ scalar i j

/-- The hypothesis of Proposition 9.7, raised to the power `k² = n² / 4`. -/
theorem pow_lt_pow_of_lt_rpow {q : ℕ} (half : 2 * k = n) (pos : 0 < n) (small : q < (B : ℝ) ^ (4 * (1 - 1 / n ^ 2) : ℝ)) :
    q ^ (k * k) < B ^ (n * n - 1) := by
  have hk : 0 < k := by omega
  have exponent : (4 * (1 - 1 / n ^ 2) : ℝ) * (k * k : ℕ) = (n * n - 1 : ℕ) := by
    rw [Nat.cast_sub (Nat.mul_pos pos pos), ← half]
    push_cast
    field_simp
    ring
  have raised := pow_lt_pow_left₀ small q.cast_nonneg (Nat.mul_pos hk hk).ne'
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul B.cast_nonneg, exponent, Real.rpow_natCast] at raised
  exact_mod_cast raised

end EquivalenceEncryption.Rigidity
