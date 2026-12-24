import MaskedHiding.HybridAveraging
import MaskedHiding.LongCoinSimulation
/-! Inverse queries, leaves on true coins.  e = nδ.
ξ = (transcript points with words in Ws) / (values), μ = mass of y*, ζ = (all points) / (values). -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open MaskedHiding Reproofs Law
variable {B Val Nn Sn St Wd Rc X P0 : Type} [LinearOrder Nn] [Fintype B] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)] [∀ x, Finite (A x)]
  [∀ x, Finite (Z x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]
  [LinearOrder (Pts P0 St Wd Sn Nn)] {m : X → ℝ} {e δ : ℝ} {d T C T' C' N : ℕ}

/-- a closed upper bound on the terms after √(2Nnδ); l = nonces, κ = 2^-790 in numbersBackward -/
theorem tail_closed {ξ μ ζ κ l : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ δ) (h2 : δ ≤ 1) (h3 : l * μ ≤ 3 * δ)
    (μ0 : 0 ≤ μ) (h4 : μ ≤ κ) (h5 : 4 * μ ≤ κ ^ 2) (hd : d ≤ max T' 1) :
    2 * (√(N * δ * (8 * d * (1 + ξ) * T + 4 * ξ * C)) + N * ((C + N) * δ))
      + (2 * √(d * (T' * (N * μ))) + C' * (N * μ) + N * (ζ + 2 * N * l * μ))
    ≤ 8 * √(d * T * N * δ) + 5 * (T + C + 2 * N) * N * δ + N * ζ + (T' + C') * N * κ := by
  have δ0 : 0 ≤ δ := h0.trans h1
  have κ0 : 0 ≤ κ := μ0.trans h4
  have a : √(N * δ * (8 * d * (1 + ξ) * T + 4 * ξ * C)) ≤ 4 * √(d * T * N * δ) + N * ((C + N) * δ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have s := Real.sq_sqrt (show (0 : ℝ) ≤ d * T * N * δ by positivity)
    have x1 : (4 * N * C : ℝ) ≤ (N * (C + N)) ^ 2 := by
      have : 4 * N * C ≤ (N * (C + N)) ^ 2 := by
        rcases Nat.eq_zero_or_pos N with rfl | p
        · simp
        · calc 4 * N * C ≤ (C + N) ^ 2 := by nlinarith [sq_nonneg ((C : ℤ) - N)]
            _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ p) 2
      exact_mod_cast this
    have x2 := mul_le_mul_of_nonneg_right x1 (sq_nonneg δ)
    have x3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * N * C * δ by positivity)
    have x4 := mul_le_mul_of_nonneg_left (h1.trans h2) (show (0 : ℝ) ≤ d * T * N * δ by positivity)
    have x5 : 0 ≤ √(d * T * N * δ) * (N * ((C + N) * δ)) := by positivity
    nlinarith
  have b : √(d * (T' * (N * μ))) ≤ T' * N * κ / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have x1 : (d * T' * N : ℝ) ≤ (T' * N) ^ 2 := by
      have : d * T' * N ≤ (T' * N) ^ 2 := by
        rcases Nat.eq_zero_or_pos T' with rfl | p
        · simp
        · have : d ≤ T' := by omega
          calc d * T' * N ≤ T' * T' * (N * N) := Nat.mul_le_mul (by gcongr) (Nat.le_mul_self N)
            _ = _ := by ring
      exact_mod_cast this
    have x2 := mul_le_mul_of_nonneg_right x1 μ0
    have x3 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (T' * N : ℝ))
    nlinarith
  have c := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ C' * N by positivity)
  have f := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ N * N by positivity)
  have g : (0 : ℝ) ≤ T * N * δ := by positivity
  have g' : (0 : ℝ) ≤ C * N * δ := by positivity
  nlinarith

set_option exponentiation.threshold 2000 in
/-- the sizes for tail_closed: 2^256 states, 2^384 words in Ws, at most 2^64 step numbers, 2^32 nonces,
μ ≤ 2^(8-1600), 2^1336 points -/
theorem numbersBackward : let δ : ℝ := 1 / 2 ^ 384; let μ : ℝ := 1 / 2 ^ 1592; let κ : ℝ := 1 / 2 ^ 790
    2 ^ 256 * 2 ^ 384 * 2 ^ 64 * (2 ^ 32 / 2 ^ 1600) ≤ δ ∧ δ ≤ 1 ∧ 2 ^ 32 * μ ≤ 3 * δ ∧ μ ≤ κ ∧ 4 * μ ≤ κ ^ 2 ∧
    (2 ^ 1336 / 2 ^ 1600 : ℝ) = 1 / 2 ^ 264 := by norm_num
end MaskedHiding.HidingStatements
