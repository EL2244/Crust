import RowLevels.LevelRowDefinitions
import LayoutProtocol.RowInequalityChecker
open Finset
namespace FoldedRowStep.FoldedRowProofs
open FoldTowerTests ClaimLayer ClaimLayer.LayerProofs
set_option maxRecDepth 100000
noncomputable section
def bq (n d A ν : ℕ) : ℚ := ch n (d + ν) / ch (A - ν) d
lemma bq_eq (n d A ν : ℕ) : bb n d A ν = bq n d A ν := by simp [bb, bq, ch_eq]
def okH (x : HRow) : Bool := decide (
  (x.μ * x.H + 3 * x.μ + 3 ≤ x.N ∧ x.N ≤ x.As ∧ x.As ≤ x.n ∧ x.μ * x.H + 2 * x.j ≤ x.As ∧
    ch x.n 4 * 2 ^ 192 ≤ ch (x.j + 1) 4 * (2 ^ 64) ^ 4 ∧ x.n * x.N < (x.As - x.j) ^ 2 ∧
    x.μ = 2 ^ x.μ.log2 ∧ x.n ≤ 2 ^ 32) ∧
  ((x.N + 9 * x.μ + 12 : ℕ) / 2 ^ 191 : ℚ) ^ 5 * ((2 ^ 192 * JJ x.n (x.N + 1) (x.As - x.j)) ^ 2 +
    JJ x.n x.N x.As ^ 4 / (7 / 2 ^ 136) ^ 5) ≤ 1 / 2 ^ 168 ∧
  (2 * (7 / 2 ^ 136) + (x.N / x.μ + 23 : ℕ) / 2 ^ 191 : ℚ) ≤ 1 / 2 ^ 132 ∧
  (1 + x.n / 2 ^ 64 : ℚ) ^ x.t * ((x.As - 1 : ℕ) / x.n : ℚ) ^ x.t / 2 ^ x.g ≤ 1 / 2 ^ 132)
def okL (x : LRow) : Bool := force (x.μ * x.k₀ - 1 + 3 * x.μ) fun d => decide (d + x.r < x.As ∧
  (((d + 3 * x.μ + 2 * x.r + x.w : ℕ) / 2 ^ 192) ^ x.ℓ * ((2 ^ 64 : ℕ) * (∑ ν ∈ Icc 1 (x.r + 1), bq x.n d x.As ν) /
    (((2 ^ 64 : ℕ) - 1) * (1 / (3 * 2 ^ 132)))) ^ 2 : ℚ) ≤ 1 / 2 ^ 132 ∧
  bq x.n d x.As (x.r + 1) / (2 ^ 64) ^ (x.r + 1) + 1 / (3 * 2 ^ 132) +
    (x.k₀ + 2 * x.r + 2 * (3 * x.μ) : ℕ) / (2 ^ 192 - 2 ^ 128) ≤ 1 / 2 ^ 132 ∧
  (1 + x.n / 2 ^ 64 : ℚ) ^ x.t * ((x.As - 1 : ℕ) / x.n : ℚ) ^ x.t / 2 ^ x.g ≤ 1 / 2 ^ 132)
end
theorem rowsH_hold : ∀ x ∈ rowsH, x.Holds := fun x hx => by
  have := List.all_eq_true.1 (by decide +kernel : rowsH.all okH) x hx
  simp only [okH, decide_eq_true_eq, ch_eq, ← Rat.cast_le (K := ℝ), Rat.cast_div, Rat.cast_mul, Rat.cast_add,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] at this
  exact this
theorem rowsL_hold : ∀ x ∈ rowsL, x.Holds := fun x hx => by
  have := List.all_eq_true.1 (by decide +kernel : rowsL.all okL) x hx
  simp only [okL, force_eq, decide_eq_true_eq, ← Rat.cast_le (K := ℝ), Rat.cast_div, Rat.cast_mul, Rat.cast_add,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum, ← bq_eq] at this
  exact this
end FoldedRowStep.FoldedRowProofs
