import RowLevels.InnerLevelRows
/-! A kernel checker for the inequalities of an inner level of the block proof; lam is its bits per round. -/
section
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests
lemma eta_le {q J D R l τ : ℕ} {θ : ℕ → ℚ} (h0 : ∀ i, 0 ≤ θ i)
    (h : ∀ i < R, ((q * J : ℚ) / D) ^ 3 * ((l : ℚ) / q) ^ τ ≤ θ i ^ (i + 1)) :
    (eta q J D R (((l : ℕ) / q) ^ τ) : ℝ) ≤ (∑ i ∈ range R, θ i : ℚ) := by
  rw [FoldTowerTests.eta, NNReal.coe_sum, Rat.cast_sum]
  refine sum_le_sum fun i hi => le_of_pow_le_pow_left₀ (n := i + 1) (by omega)
    (by exact_mod_cast h0 i) ?_
  rw [← NNReal.coe_pow, NNReal.rpow_inv_natCast_pow _ (Nat.succ_ne_zero i)]
  have := (Rat.cast_le (K := ℝ)).2 (h i (mem_range.1 hi))
  push_cast at this ⊢
  exact this

def th (u i : ℕ) : ℚ := (if i = 3 then u else 1 : ℕ) / (2 ^ 128 : ℕ)
def chk (x : LRow) (u : ℕ) : Prop :=
  let k := 2 ^ x.ν * x.H
  let η₁ : ℚ := (((2 ^ 128 : ℕ) * JJ x.ℓ k x.a : ℚ) / x.D) ^ 3 * (((3 + x.lc : ℕ) : ℚ) / (2 ^ 128 : ℕ)) ^ 7
  ((1 ≤ x.D ∧ x.D ≤ 2 ^ 128) ∧ x.As ≤ x.ℓ ∧ x.a + (x.j₁ + 4 * x.j) ≤ x.As ∧ k + 2 * (x.j₁ + 4 * x.j) ≤ x.As ∧
    k + 4 * 2 ^ x.ν + 9 - 1 ≤ x.As ∧
    2 ^ 128 * (x.ℓ.descFactorial 9 / Nat.factorial 9) ≤ (2 ^ 32) ^ 9 * ((x.j₁ + 1).descFactorial 9 / Nat.factorial 9) ∧
    x.ℓ * (k - 1) < x.a ^ 2 ∧ x.ℓ * (k + 4 * 2 ^ x.ν + 9 - 1 - 1) < x.As ^ 2 ∧
    x.ℓ * (k + 4 * 2 ^ x.ν + 2 * (4 - 1) - 1) < (x.As - x.j₁) ^ 2) ∧
  (k ≤ 2 ^ x.lc ∧ x.ℓ ≤ 2 ^ 32 ∧ 0 < x.e1 ∧ 0 < x.e2 ∧ 133 ≤ x.lam ∧ 2 ≤ k ∧ k < x.ℓ) ∧ (∀ i < 4, η₁ ≤ th u i ^ (i + 1)) ∧
  ∑ i ∈ range 4, th u i + η₁ ≤ 2 ^ x.gf / 2 ^ x.lam ∧
  (x.D + cc x.ℓ (x.a + x.j) x.j : ℕ) / (2 ^ 128 : ℕ) + ∑ i ∈ range 4, th u i +
    ((k + 4 * 2 ^ x.ν + 9 - 1 + 4 * (4 * 2 ^ x.ν + 9) : ℕ) / (2 ^ 128 - 2 ^ 64 : ℕ) : ℚ) ^ x.τ' *
    (((2 ^ 128 : ℕ) * JJ x.ℓ (k + 4 * 2 ^ x.ν + 2 * (4 - 1)) (x.As - x.j₁)) ^ 2 +
      (JJ x.ℓ (k + 4 * 2 ^ x.ν + 9 - 1) x.As / (x.e1 / 2 ^ 150)) ^ (4 + 1) / (x.e2 / 2 ^ 150)) + 2 / 2 ^ 128 ≤
    2 ^ x.gf / 2 ^ x.lam ∧
  (x.e1 / 2 ^ 150 + x.e2 / 2 ^ 150 + 2 / (2 ^ 128 : ℕ) + (4 * x.τ' + x.H + 2 * 4 - 2 : ℕ) / (2 ^ 128 - 2 ^ 64 : ℕ) : ℚ) ≤
    2 ^ x.gz / 2 ^ x.lam ∧
  ((x.As - 1 : ℕ) * (1 / x.ℓ + 1 / 2 ^ 64) : ℚ) ^ x.t + 1 / 2 ^ 128 ≤ 2 ^ x.gq / 2 ^ x.lam

theorem chk_sound {x : LRow} {u : ℕ} (h : chk x u) : x.Holds := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b, c, d1, d2, d3, d4⟩ := h
  have e := eta_le (fun i => by unfold th; positivity) c
  rw [← Rat.cast_le (K := ℝ)] at d1 d2 d3 d4
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_one] at d1 d2 d3 d4
  refine ⟨⟨by omega, by omega, a1, a2, a3, a4, a5, by
    simpa only [Nat.choose_eq_descFactorial_div_factorial] using a6, a7, a8, a9⟩, b, ?_, ?_, ?_, ?_⟩ <;>
  rw [← NNReal.coe_le_coe] <;>
  simp only [errS, errF, errX, errRounds, LRow.κ, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_one]
  · exact (add_le_add e le_rfl).trans d1
  · exact (add_le_add (add_le_add (add_le_add le_rfl e) le_rfl) le_rfl).trans d2
  · exact d3
  · exact d4
end BlockRowFolds.BlockRowProofs
end

namespace BlockRowFolds.BlockRowProofs
instance (x : LRow) (u : ℕ) : Decidable (chk x u) := by unfold chk; infer_instance
theorem levels_hold : ∀ x ∈ levels, x.Holds := fun x hx =>
  chk_sound ((by decide +kernel : ∀ x ∈ levels, chk x x.u) x hx)

/-- Control: one more column of A fails. -/
theorem control : ¬ chk ⟨134, 15, 71, 22, 30670848, 61, 8688602, 8513605, 43713, 191, 144, 9, 23, 16, 13, 45438293, 9087658, 254⟩ 254 := by decide +kernel
end BlockRowFolds.BlockRowProofs
