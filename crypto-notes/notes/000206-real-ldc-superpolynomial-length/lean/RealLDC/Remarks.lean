import RealLDC.Codes.Decoders
import Shared.LinearAlgebra.Logb

/-!
# Two remarks of Section 1

They mark the limits of the theorem: it needs every message in `𝔽ᵏ` to be decoded, and it says nothing new until `k` is
enormous.
-/

noncomputable section

namespace RealLDC

open Finset Real

/-! ## Messages of bits -/

/-- If only messages of bits had to be decoded, one query would be enough at any length. Every position stores the whole
message, as the number `∑ 2ʲ xⱼ`. -/
theorem bits_decodable (k n : ℕ) [NeZero n] (ρ : ℝ) : ∃ A : Fin k → Decoder ℝ n 1, ∀ (x : Fin k → Fin 2) j w,
    hammingDist w (fun _ => ∑ i : Fin k, 2 ^ i.val * ((x i).val : ℝ)) ≤ ρ * n → (A j).Outputs w (x j).val (1 - ρ) := by
  have injective : Function.Injective fun x : Fin k → Fin 2 => ∑ i : Fin k, 2 ^ i.val * ((x i).val : ℝ) := by
    simpa [Function.comp_def, mul_comm] using
      (Nat.cast_injective (R := ℝ)).comp (Fin.val_injective.comp (finFunctionFinEquiv (m := 2) (n := k)).injective)
  obtain ⟨unpack, inverse⟩ := injective.hasLeftInverse
  refine ⟨fun j => .sample fun y => (unpack y j).val, fun x j w close => ?_⟩
  simpa only [inverse x] using Decoder.sample_outputs (fun y => ((unpack y j).val : ℝ)) close

/-! ## When the gain begins -/

/-- In a code of quadratic length, the walk is long. Here `L = log Δ` and `y = log N`. -/
private theorem le_sq_walk_length {L y κ : ℝ} {ℓ : ℕ} (L0 : 0 < L) (small : L ≤ 2 ^ 48) (square : 2 * L ≤ y)
    (cube : 3 * L ≤ y + 2 ^ 40) (hκ : κ⁻¹ = 960 * (y / L)) (hℓ : 10 / κ * logb 2 (y / κ) ≤ ℓ) :
    L ≤ 26 * (2 * ℓ + 1) ^ 2 := by
  have long (a : ℝ) (m : ℕ) (a0 : 0 < a) (hy : a * L ≤ y) (h : 2 ^ m ≤ a * L * (960 * a)) :
      (19200 * a * m : ℝ) ^ 2 ≤ (2 * ℓ + 1) ^ 2 := by
    have inv : 960 * a ≤ κ⁻¹ := by linarith [(le_div_iff₀ L0).2 hy]
    have inside : 2 ^ m ≤ y / κ := h.trans (mul_le_mul hy inv (by positivity) (by linarith))
    have log : m ≤ logb 2 (y / κ) := (le_logb_iff_pow_le one_lt_two (inside.trans_lt' (by positivity))).2 inside
    have : 10 * (960 * a) * m ≤ 10 / κ * logb 2 (y / κ) := by
      rw [div_eq_mul_inv 10]
      exact mul_le_mul (by linarith) log m.cast_nonneg (by linarith)
    gcongr
    linarith
  -- Three values of `m` cover the range.
  rcases le_or_gt L 26 with h | h
  · nlinarith [ℓ.cast_nonneg (α := ℝ)]
  rcases le_or_gt L 9e12 with h' | h'
  · linarith [show (19200 * 2 * 16 : ℝ) ^ 2 ≤ _ from long 2 16 two_pos square (by linarith)]
  rcases le_or_gt L 2e14 with h'' | h''
  · linarith [show (19200 * 2.8 * 55 : ℝ) ^ 2 ≤ _ from long 2.8 55 (by norm_num) (by linarith) (by linarith)]
  · linarith [show (19200 * 2.99 * 60 : ℝ) ^ 2 ≤ _ from long 2.99 60 (by norm_num) (by linarith) (by linarith)]

/-- With three queries and `log k ≤ 2⁴⁸`, Theorem 4.1 rules out no length `n ≥ c k²`, for any constant `c` with
`log(1/c) ≤ 2⁴⁰`: its conclusion holds by arithmetic alone. The hypergraph of a code has `D = 1`, `μ = 0`, `k ≤ n` and at most
`k n` edges, so that `Δ ≤ k`. -/
theorem no_gain {k n N Δ c : ℝ} (hΔ : 1 < Δ) (le : Δ ≤ k) (linear : k ≤ n) (c0 : 0 < c) (hc : logb 2 c⁻¹ ≤ 2 ^ 40)
    (length : c * k ^ 2 ≤ n) (degree : Δ ≤ N / n) (small : logb 2 k ≤ 2 ^ 48) :
    let κ : ℝ := 1 / (40 * 3 * 2 ^ 3) * (logb 2 Δ / logb 2 N)
    let ℓ : ℕ := ⌈10 / κ * logb 2 (logb 2 N / κ)⌉₊
    let b : ℝ := 64 * 3 * 4 ^ 3
    1 / b ^ (2 * ℓ + 1) ^ 2 ≤ 1 / √Δ := by
  intro κ ℓ b
  obtain ⟨Δ0, k0, n0⟩ : 0 < Δ ∧ 0 < k ∧ 0 < n := ⟨by linarith, by linarith, by linarith⟩
  have L0 := logb_pos one_lt_two hΔ
  have Lk := logb_two_le_logb_two Δ0 le
  have edges := logb_two_le_logb_two (mul_pos Δ0 n0) ((le_div_iff₀ n0).1 degree)
  have quadratic := logb_two_le_logb_two (by positivity) length
  rw [logb_mul Δ0.ne' n0.ne'] at edges
  rw [logb_mul c0.ne' (by positivity), logb_pow, Nat.cast_two] at quadratic
  rw [logb_inv] at hc
  have long := le_sq_walk_length (y := logb 2 N) (κ := κ) (ℓ := ℓ) L0 (Lk.trans small)
    (by linarith [logb_two_le_logb_two k0 linear]) (by linarith) (by rw [mul_inv, inv_div, inv_div]; norm_num) (Nat.le_ceil _)
  have b0 : 0 < b := by positivity
  have base := (le_logb_iff_pow_le (k := 13) one_lt_two b0).2 (by norm_num [b])
  clear_value ℓ b
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [← logb_le_logb one_lt_two (by positivity) (by positivity), logb_sqrt Δ0.le, logb_pow]
  push_cast at base ⊢
  linarith [mul_le_mul_of_nonneg_left base (sq_nonneg (2 * (ℓ : ℝ) + 1))]

end RealLDC
